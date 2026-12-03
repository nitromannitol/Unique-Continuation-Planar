import UCPlanar.Support.FiniteEdgeBoundaryLower

/-!
# Unions of finite sets with two boundary edges

Two such sets can be combined when they intersect or are joined by an edge.
-/

namespace UCPlanar.Support

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite]

/-- Every edge leaving a union leaves at least one of its two sets. -/
private theorem finiteEdgeBoundary_union_subset (S T : Finset V) :
    finiteEdgeBoundary G (S ∪ T) ⊆ finiteEdgeBoundary G S ∪ finiteEdgeBoundary G T := by
  intro e he
  induction e using Sym2.inductionOn with
  | _ u v =>
    simp only [Finset.mem_union, mem_finiteEdgeBoundary] at he ⊢
    tauto

/-- The union of two finite sets with two boundary edges has two boundary edges if the
sets intersect or if an edge joins them. -/
theorem card_finiteEdgeBoundary_union_eq_two [Infinite V] (S T : Finset V)
    (hG : G.IsEdgeConnected 2)
    (hS : (finiteEdgeBoundary G S).card = 2) (hT : (finiteEdgeBoundary G T).card = 2)
    (hlink : (S ∩ T).Nonempty ∨ ∃ u ∈ S, ∃ v ∈ T, G.Adj u v) :
    (finiteEdgeBoundary G (S ∪ T)).card = 2 := by
  classical
  have hproper (A : Finset V) : ∃ v, v ∉ A := A.finite_toSet.infinite_compl.nonempty
  have hU : (S ∪ T).Nonempty := by
    rcases hlink with ⟨u, hu⟩ | ⟨u, hu, v, hv, huv⟩
    · exact ⟨u, Finset.mem_union_left T (Finset.mem_inter.mp hu).1⟩
    · exact ⟨u, Finset.mem_union_left T hu⟩
  have hlower := two_le_card_finiteEdgeBoundary G (S ∪ T) hG hU (hproper _)
  apply le_antisymm _ hlower
  by_cases hI : (S ∩ T).Nonempty
  · have hi := two_le_card_finiteEdgeBoundary G (S ∩ T) hG hI (hproper _)
    have hsub := card_finiteEdgeBoundary_union_add_inter_le G S T
    omega
  · obtain ⟨u, hu, v, hv, huv⟩ := hlink.resolve_left hI
    have huT : u ∉ T := fun h => hI ⟨u, Finset.mem_inter.mpr ⟨hu, h⟩⟩
    have hvS : v ∉ S := fun h => hI ⟨v, Finset.mem_inter.mpr ⟨h, hv⟩⟩
    have heS := (mem_finiteEdgeBoundary G S u v).mpr ⟨huv, Or.inl ⟨hu, hvS⟩⟩
    have heT := (mem_finiteEdgeBoundary G T u v).mpr ⟨huv, Or.inr ⟨hv, huT⟩⟩
    have he : s(u, v) ∉ finiteEdgeBoundary G (S ∪ T) := by
      simp [Finset.mem_union_left T hu, Finset.mem_union_right S hv]
    have hsub : finiteEdgeBoundary G (S ∪ T) ⊆
        (finiteEdgeBoundary G S ∪ finiteEdgeBoundary G T).erase s(u, v) := by
      intro f hf
      exact Finset.mem_erase.mpr ⟨fun h => he (h ▸ hf),
        finiteEdgeBoundary_union_subset G S T hf⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_union_left _ heS)] at hcard
    have hi : 0 < (finiteEdgeBoundary G S ∩ finiteEdgeBoundary G T).card :=
      Finset.card_pos.mpr ⟨s(u, v), Finset.mem_inter.mpr ⟨heS, heT⟩⟩
    have h := Finset.card_union_add_card_inter (finiteEdgeBoundary G S) (finiteEdgeBoundary G T)
    omega

end UCPlanar.Support
