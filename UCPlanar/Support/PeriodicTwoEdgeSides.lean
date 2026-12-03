import UCPlanar.Support.FiniteTwoEdgeMaximal
import UCPlanar.Support.PeriodicFiniteEdgeBoundary
import UCPlanar.Support.PeriodicTwoEdgeSideBound

/-!
# Periodic families of maximal finite two-edge sides

The inclusion-maximal sides cover all finite two-edge sides. They form a periodic
family of pairwise separated sets and leave some vertices outside the family.
-/

namespace UCPlanar.PeriodicGraph

open UCPlanar.Support

variable {V : Type*} (P : PeriodicGraph V)

/-- The inclusion-maximal finite vertex sets with exactly two boundary edges. -/
def maximalFiniteTwoEdgeSides : Set (Finset V) :=
  {S | (finiteEdgeBoundary P.graph S).card = 2 ∧
    ∀ U : Finset V, S ⊆ U → (finiteEdgeBoundary P.graph U).card = 2 → S = U}

/-- Every finite set with two boundary edges is contained in a maximal one. -/
theorem exists_mem_maximalFiniteTwoEdgeSides (hP : P.graph.IsEdgeConnected 2)
    (S : Finset V) (hS : (finiteEdgeBoundary P.graph S).card = 2) :
    ∃ T ∈ P.maximalFiniteTwoEdgeSides, S ⊆ T := by
  obtain ⟨N, hN⟩ := P.exists_uniform_card_of_finiteEdgeBoundary_eq_two hP
  obtain ⟨T, hST, hT⟩ := exists_maximal_finiteEdgeBoundary_card_eq_two P.graph hN S hS
  exact ⟨T, hT, hST⟩

/-- Two different maximal sides have disjoint vertex sets and no connecting edge. -/
theorem disjoint_nonadj_of_mem_maximalFiniteTwoEdgeSides (hP : P.graph.IsEdgeConnected 2)
    {S T : Finset V} (hS : S ∈ P.maximalFiniteTwoEdgeSides) (hT : T ∈ P.maximalFiniteTwoEdgeSides)
    (hne : S ≠ T) : Disjoint S T ∧ ∀ u ∈ S, ∀ v ∈ T, ¬ P.graph.Adj u v := by
  haveI : Infinite V := infinite_of_periodic P
  exact disjoint_nonadj_of_maximal_finiteEdgeBoundary_card_eq_two P.graph hP hne
    hS.1 hT.1 hS.2 hT.2

/-- The family of maximal finite two-edge sides is closed under periodic shifts. -/
theorem image_shift_mem_maximalFiniteTwoEdgeSides [DecidableEq V] (z : LatticeProb.Site 2)
    {S : Finset V} (hS : S ∈ P.maximalFiniteTwoEdgeSides) :
    S.image (P.shift z) ∈ P.maximalFiniteTwoEdgeSides :=
  P.image_shift_maximal_finiteEdgeBoundary_card_eq_two z S hS.1 hS.2

/-- There is a vertex outside every maximal finite two-edge side. -/
theorem exists_outside_maximalFiniteTwoEdgeSides (hP : P.graph.IsEdgeConnected 2) :
    ∃ x : V, ∀ S ∈ P.maximalFiniteTwoEdgeSides, x ∉ S := by
  classical
  by_contra! hall
  obtain ⟨x⟩ := P.connected.nonempty
  obtain ⟨S, hS, _⟩ := hall x
  have hcard : (finiteEdgeBoundary P.graph S).card = 2 := hS.1
  obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < (finiteEdgeBoundary P.graph S).card)
  have hno (u v : V) (hu : u ∈ S) (hv : v ∉ S) (huv : P.graph.Adj u v) : False := by
    obtain ⟨T, hT, hvT⟩ := hall v
    have hne : S ≠ T := fun h => hv (h.symm ▸ hvT)
    exact (P.disjoint_nonadj_of_mem_maximalFiniteTwoEdgeSides hP hS hT hne).2 u hu v hvT huv
  induction e using Sym2.inductionOn with
  | _ u v =>
    obtain ⟨huv, h⟩ := (mem_finiteEdgeBoundary P.graph S u v).mp he
    rcases h with ⟨hu, hv⟩ | ⟨hv, hu⟩
    · exact hno u v hu hv huv
    · exact hno v u hv hu huv.symm

end UCPlanar.PeriodicGraph
