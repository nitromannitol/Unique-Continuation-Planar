import UCPlanar.Support.LiouPeriodic
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps

/-!
# Finite obstructions to periodic translations

A finite collection of vertices can meet a finite forbidden set under only finitely many
lattice translations. Consequently all sufficiently remote translations of a finite walk
avoid the forbidden set.
-/

open scoped Classical

namespace UCPlanar.PeriodicGraph

variable {V : Type*} (P : PeriodicGraph V)

/-- Only finitely many shifts of a finite collection meet a finite forbidden set. -/
theorem finite_shifts_meeting (S F : Finset V) :
    {a : LatticeProb.Site 2 | ∃ v ∈ S, P.shift a v ∈ F}.Finite := by
  have h : (⋃ v ∈ (S : Set V), (fun a => P.shift a v) ⁻¹' (F : Set V)).Finite :=
    S.finite_toSet.biUnion fun v _ => F.finite_toSet.preimage (P.shift_injective_at v).injOn
  convert h using 1
  ext a
  simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_preimage, Finset.mem_coe, exists_prop]

/-- All shifts taking a vertex in `S` into `F` lie in a common coordinate box. -/
theorem exists_coordBox_of_shifts_meeting (S F : Finset V) :
    ∃ k : ℕ, ∀ a : LatticeProb.Site 2, (∃ v ∈ S, P.shift a v ∈ F) →
      a ∈ coordBox k := by
  let T := (P.finite_shifts_meeting S F).toFinset
  refine ⟨T.sup fun a => Finset.univ.sup fun i : Fin 2 => (a i).natAbs, ?_⟩
  intro a ha
  have haT : a ∈ T := by simpa [T] using ha
  rw [mem_coordBox]
  intro i
  have hi : (a i).natAbs ≤ Finset.univ.sup (fun i : Fin 2 => (a i).natAbs) :=
    Finset.le_sup (f := fun i : Fin 2 => (a i).natAbs) (Finset.mem_univ i)
  have hT := Finset.le_sup (f := fun a : LatticeProb.Site 2 =>
    Finset.univ.sup fun i : Fin 2 => (a i).natAbs) haT
  rw [Int.abs_eq_natAbs]
  exact_mod_cast hi.trans hT

/-- Beyond a common coordinate box, every translate of `S` avoids `F`. -/
theorem exists_coordBox_shift_disjoint (S F : Finset V) :
    ∃ k : ℕ, ∀ a ∉ coordBox k, ∀ v ∈ S, P.shift a v ∉ F := by
  obtain ⟨k, hk⟩ := P.exists_coordBox_of_shifts_meeting S F
  exact ⟨k, fun a ha v hv h => ha (hk a ⟨v, hv, h⟩)⟩

/-- A translate of a finite walk avoids a finite forbidden set outside a sufficiently large box. -/
theorem exists_coordBox_shift_walk_avoids (F : Finset V) {u v : V}
    (p : P.graph.Walk u v) :
    ∃ k : ℕ, ∀ a ∉ coordBox k, ∀ w ∈ p.support, P.shift a w ∉ F := by
  obtain ⟨k, hk⟩ := P.exists_coordBox_shift_disjoint p.support.toFinset F
  exact ⟨k, fun a ha w hw => hk a ha w (List.mem_toFinset.mpr hw)⟩

/-- A vertex box containing `F` can be chosen so that translations outside its
coordinate box carry every vertex in `S` away from `F`. -/
theorem exists_boxSet_superset_shift_disjoint (o : V) (S F : Finset V) :
    ∃ k : ℕ, F ⊆ P.boxSet o k ∧
      ∀ a ∉ coordBox k, ∀ v ∈ S, P.shift a v ∉ F := by
  obtain ⟨k, hk⟩ := P.exists_coordBox_of_shifts_meeting (S ∪ P.baseReps o) F
  refine ⟨k, ?_, ?_⟩
  · intro x hx
    obtain ⟨v, hv, a, ha⟩ := P.covers_baseReps o x
    rw [P.mem_boxSet]
    refine ⟨v, hv, a, hk a ⟨v, Finset.mem_union_right S hv, ?_⟩, ha⟩
    rwa [ha]
  · intro a ha v hv h
    exact ha (hk a ⟨v, Finset.mem_union_left _ hv, h⟩)

end UCPlanar.PeriodicGraph
