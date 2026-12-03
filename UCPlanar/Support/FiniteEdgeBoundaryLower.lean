import UCPlanar.Support.FiniteEdgeBoundary
import Mathlib.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity

/-!
# Lower bounds for finite edge boundaries

Deleting the edge boundary separates a finite vertex set from its complement.
Consequently, a nonempty proper finite set has at least two boundary edges in a
2-edge-connected graph.
-/

namespace UCPlanar.Support

variable {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]

/-- Deleting the edge boundary separates a set from its complement. -/
theorem not_reachable_deleteEdges_finiteEdgeBoundary (S : Finset V) {u v : V}
    (hu : u ∈ S) (hv : v ∉ S) :
    ¬ (G.deleteEdges (finiteEdgeBoundary G S : Set (Sym2 V))).Reachable u v := by
  intro h
  rw [SimpleGraph.reachable_eq_reflTransGen] at h
  apply hv
  clear hv
  induction h with
  | refl => exact hu
  | tail _ hadj ih =>
      by_contra hnot
      have hcross := (mem_finiteEdgeBoundary G S _ _).2
        ⟨SimpleGraph.deleteEdges_adj.mp hadj |>.1, Or.inl ⟨ih, hnot⟩⟩
      exact (SimpleGraph.deleteEdges_adj.mp hadj).2 hcross

/-- A nonempty proper finite set in a 2-edge-connected graph has at least two boundary edges. -/
theorem two_le_card_finiteEdgeBoundary (S : Finset V) (hG : G.IsEdgeConnected 2)
    (hS : S.Nonempty) (hSc : ∃ v, v ∉ S) : 2 ≤ (finiteEdgeBoundary G S).card := by
  obtain ⟨u, hu⟩ := hS
  obtain ⟨v, hv⟩ := hSc
  by_contra hcard
  have hlt : (finiteEdgeBoundary G S : Set (Sym2 V)).encard < 2 := by
    rw [Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast Nat.lt_of_not_ge hcard
  exact not_reachable_deleteEdges_finiteEdgeBoundary G S hu hv (hG u v hlt)

end UCPlanar.Support
