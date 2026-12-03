import UCPlanar.Support.PeriodicCutDistance
import UCPlanar.Support.PeriodicDeletionBound
import UCPlanar.Support.ZeroAssemble

/-!
# Uniform size of the finite components of two-edge cuts

A periodic translation puts the endpoints of every minimal two-edge cut in a fixed
finite region. The one-endedness argument bounds every finite component of every
cut in this region at once.
-/

namespace UCPlanar.PeriodicGraph

open SimpleGraph

/-- A periodic translation identifies two-edge deletions. -/
noncomputable def shiftDeleteTwoEdgesIso {V : Type*} (P : PeriodicGraph V)
    (z : LatticeProb.Site 2) (a b c d : V) :
    P.graph.deleteEdges {s(a, b), s(c, d)} ≃g
      P.graph.deleteEdges {s(P.shift z a, P.shift z b), s(P.shift z c, P.shift z d)} where
  toEquiv := (P.shiftDeleteEdgeIso z a b).toEquiv
  map_rel_iff' := by
    intro x y
    change (P.graph.deleteEdges {s(P.shift z a, P.shift z b), s(P.shift z c, P.shift z d)}).Adj
      (P.shift z x) (P.shift z y) ↔ (P.graph.deleteEdges {s(a, b), s(c, d)}).Adj x y
    simp only [SimpleGraph.deleteEdges_adj, Set.mem_insert_iff, Set.mem_singleton_iff,
      P.shift_adj, Sym2.eq_iff, (P.shift_injective z).eq_iff]

/-- The finite components cut off by two jointly disconnecting non-bridges have
uniformly bounded cardinality. -/
theorem exists_uniform_finite_two_edge_component_card {V : Type*} (P : PeriodicGraph V) :
    ∃ N : ℕ, ∀ {a b c d : V}, P.graph.Adj a b →
      ¬ P.graph.IsBridge s(a, b) → ¬ P.graph.IsBridge s(c, d) →
      ¬ (P.graph.deleteEdges {s(a, b), s(c, d)}).Connected →
      ∀ C : (P.graph.deleteEdges {s(a, b), s(c, d)}).ConnectedComponent,
        C.supp.Finite → C.supp.ncard ≤ N := by
  classical
  obtain ⟨o⟩ := P.connected.nonempty
  obtain ⟨R, hR⟩ := P.exists_uniform_dist_of_two_edge_cut
  let F := (P.baseReps o).biUnion fun v => P.ball v (R + 1)
  obtain ⟨B, hB⟩ := P.exists_finite_component_deleteEdges_subset F
  refine ⟨B.card, ?_⟩
  intro a b c d hab hab' hcd' hsep C hC
  obtain ⟨hc, hd⟩ := hR hab hab' hcd' hsep
  obtain ⟨v, hv, z, hz⟩ := P.covers_baseReps o a
  have hza : P.shift (-z) a = v := by
    rw [← hz, ← P.shift_add, neg_add_cancel, P.shift_zero]
  have hmem (x : V) (hx : P.graph.dist a x ≤ R + 1) : P.shift (-z) x ∈ F := by
    refine Finset.mem_biUnion.mpr ⟨v, hv, (UCPlanar.Support.mem_ball_iff_dist P _ _ _).mpr ?_⟩
    rw [← hza]
    exact (UCPlanar.Support.dist_shift_le_dist P (-z) a x).trans hx
  have ha' := hmem a (by simp)
  have hb' := hmem b (by rw [SimpleGraph.dist_eq_one_iff_adj.mpr hab]; omega)
  have hc' := hmem c (by omega)
  have hd' := hmem d (by omega)
  let A : Finset (Sym2 V) :=
    {s(P.shift (-z) a, P.shift (-z) b), s(P.shift (-z) c, P.shift (-z) d)}
  have hA : ∀ e ∈ A, ∀ x ∈ e, x ∈ F := by
    intro e he x hx
    rcases Finset.mem_insert.mp he with rfl | he
    · rcases Sym2.mem_iff.mp hx with rfl | rfl
      · exact ha'
      · exact hb'
    · obtain rfl := Finset.mem_singleton.mp he
      rcases Sym2.mem_iff.mp hx with rfl | rfl
      · exact hc'
      · exact hd'
  have hAcoe : (A : Set (Sym2 V)) =
      {s(P.shift (-z) a, P.shift (-z) b), s(P.shift (-z) c, P.shift (-z) d)} :=
    Finset.coe_pair
  have h := hB A hA
  rw [hAcoe] at h
  let φ := P.shiftDeleteTwoEdgesIso (-z) a b c d
  let D := φ.connectedComponentEquiv C
  let e : C.supp ≃ D.supp := C.isoEquivSupp φ
  haveI : Finite C.supp := Set.finite_coe_iff.mpr hC
  haveI : Finite D.supp := Finite.of_injective e.symm e.symm.injective
  have hD : D.supp ⊆ (B : Set V) := h D (Set.finite_coe_iff.mp inferInstance)
  calc
    C.supp.ncard = D.supp.ncard := Set.ncard_congr' e
    _ ≤ (B : Set V).ncard := Set.ncard_le_ncard hD B.finite_toSet
    _ = B.card := Set.ncard_coe_finset B

end UCPlanar.PeriodicGraph
