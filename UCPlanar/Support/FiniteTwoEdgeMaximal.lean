import UCPlanar.Support.FiniteTwoEdgeUnion

/-!
# Maximal finite sets with two boundary edges

A uniform size bound gives a maximal superset of every finite set with two boundary
edges. Distinct maximal sets are disjoint and have no connecting edge.
-/

namespace UCPlanar.Support

variable {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]

/-- A finite set with two boundary edges is contained in an inclusion-maximal such set
if the sizes of all such sets are bounded. -/
theorem exists_maximal_finiteEdgeBoundary_card_eq_two {N : ℕ}
    (hN : ∀ U : Finset V, (finiteEdgeBoundary G U).card = 2 → U.card ≤ N)
    (S : Finset V) (hS : (finiteEdgeBoundary G S).card = 2) :
    ∃ T : Finset V, S ⊆ T ∧ (finiteEdgeBoundary G T).card = 2 ∧
      ∀ U : Finset V, T ⊆ U → (finiteEdgeBoundary G U).card = 2 → T = U := by
  classical
  let Q : ℕ → Prop := fun n => ∃ U : Finset V,
    S ⊆ U ∧ (finiteEdgeBoundary G U).card = 2 ∧ U.card = n
  have hQ : Q (Nat.findGreatest Q N) :=
    Nat.findGreatest_spec (hN S hS) (show Q S.card from ⟨S, Finset.Subset.refl S, hS, rfl⟩)
  obtain ⟨T, hST, hT, hcard⟩ := hQ
  refine ⟨T, hST, hT, fun U hTU hU => Finset.eq_of_subset_of_card_le hTU ?_⟩
  rw [hcard]
  exact Nat.le_findGreatest (hN U hU) (show Q U.card from ⟨U, hST.trans hTU, hU, rfl⟩)

/-- Distinct maximal finite sets with two boundary edges do not meet and have no edge
between them. -/
theorem disjoint_nonadj_of_maximal_finiteEdgeBoundary_card_eq_two [Infinite V]
    (hG : G.IsEdgeConnected 2) {S T : Finset V} (hne : S ≠ T)
    (hS : (finiteEdgeBoundary G S).card = 2) (hT : (finiteEdgeBoundary G T).card = 2)
    (hSmax : ∀ U : Finset V, S ⊆ U → (finiteEdgeBoundary G U).card = 2 → S = U)
    (hTmax : ∀ U : Finset V, T ⊆ U → (finiteEdgeBoundary G U).card = 2 → T = U) :
    Disjoint S T ∧ ∀ u ∈ S, ∀ v ∈ T, ¬ G.Adj u v := by
  classical
  have hno : ¬ ((S ∩ T).Nonempty ∨ ∃ u ∈ S, ∃ v ∈ T, G.Adj u v) := by
    intro hlink
    have hU := card_finiteEdgeBoundary_union_eq_two G S T hG hS hT hlink
    exact hne ((hSmax _ Finset.subset_union_left hU).trans
      (hTmax _ Finset.subset_union_right hU).symm)
  refine ⟨Finset.disjoint_left.mpr ?_, ?_⟩
  · intro u hu h'u
    exact hno (Or.inl ⟨u, Finset.mem_inter.mpr ⟨hu, h'u⟩⟩)
  · intro u hu v hv huv
    exact hno (Or.inr ⟨u, hu, v, hv, huv⟩)

end UCPlanar.Support
