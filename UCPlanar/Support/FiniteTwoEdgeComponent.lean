import UCPlanar.Support.FiniteEdgeBoundaryLower

/-!
# Finite two-edge components

A finite set with two boundary edges in a 2-edge-connected graph is a component
of the graph obtained by deleting its boundary.
-/

namespace UCPlanar.Support

variable {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]

/-- A nonempty finite set with two boundary edges is a component after deleting them. -/
theorem connectedComponentMk_supp_deleteEdges_finiteEdgeBoundary
    (hG : G.IsEdgeConnected 2) (S : Finset V)
    (hS : (finiteEdgeBoundary G S).card = 2) {x : V} (hx : x ∈ S) :
    ((G.deleteEdges (finiteEdgeBoundary G S : Set (Sym2 V))).connectedComponentMk x).supp =
      (S : Set V) := by
  classical
  let H := G.deleteEdges (finiteEdgeBoundary G S : Set (Sym2 V))
  let C := (H.connectedComponentMk x).supp
  have hxC : x ∈ C := rfl
  have hCS : C ⊆ (S : Set V) := by
    intro y hy
    by_contra hyS
    have hreach : H.Reachable x y :=
      SimpleGraph.ConnectedComponent.exact
        ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp hy).symm
    exact not_reachable_deleteEdges_finiteEdgeBoundary G S hx hyS hreach
  have hproper : ∃ y, y ∉ S := by
    have hn : (finiteEdgeBoundary G S).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨e, he⟩ := hn
    induction e using Sym2.inductionOn with
    | _ u v =>
      obtain ⟨_, h⟩ := (mem_finiteEdgeBoundary G S u v).mp he
      rcases h with ⟨_, hv⟩ | ⟨_, hu⟩
      · exact ⟨v, hv⟩
      · exact ⟨u, hu⟩
  have hCfin : C.Finite := S.finite_toSet.subset hCS
  let T := hCfin.toFinset
  have hT : (T : Set V) = C := hCfin.coe_toFinset
  have hxT : x ∈ T := hCfin.mem_toFinset.mpr hxC
  have hTS : T ⊆ S := by
    intro y hy
    exact hCS (hCfin.mem_toFinset.mp hy)
  have hcross : finiteEdgeBoundary G T ⊆ finiteEdgeBoundary G S := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ u v =>
      obtain ⟨huv, h⟩ := (mem_finiteEdgeBoundary G T u v).mp he
      by_contra hnot
      have hadj : H.Adj u v := SimpleGraph.deleteEdges_adj.mpr ⟨huv, hnot⟩
      have hc := (H.connectedComponentMk x).mem_supp_congr_adj hadj
      rcases h with ⟨hu, hv⟩ | ⟨hv, hu⟩
      · exact hv (hCfin.mem_toFinset.mpr (hc.mp (hCfin.mem_toFinset.mp hu)))
      · exact hu (hCfin.mem_toFinset.mpr (hc.mpr (hCfin.mem_toFinset.mp hv)))
  have hcard : 2 ≤ (finiteEdgeBoundary G T).card :=
    two_le_card_finiteEdgeBoundary G T hG ⟨x, hxT⟩ (by
      obtain ⟨y, hy⟩ := hproper
      exact ⟨y, fun hyT => hy (hTS hyT)⟩)
  have hbound : finiteEdgeBoundary G T = finiteEdgeBoundary G S :=
    Finset.eq_of_subset_of_card_le hcross (by omega)
  have hdiff : S \ T = ∅ := by
    by_contra hne
    have hnonempty : (S \ T).Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
    have hempty : finiteEdgeBoundary G (S \ T) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro e he
      induction e using Sym2.inductionOn with
      | _ u v =>
        obtain ⟨huv, h⟩ := (mem_finiteEdgeBoundary G (S \ T) u v).mp he
        have hno (u v : V) (huv : G.Adj u v) (hu : u ∈ S \ T)
            (hv : v ∉ S \ T) : False := by
          have huS : u ∈ S := (Finset.mem_sdiff.mp hu).1
          have huT : u ∉ T := (Finset.mem_sdiff.mp hu).2
          by_cases hvS : v ∈ S
          · have hvT : v ∈ T := by
              by_contra hvT
              exact hv (Finset.mem_sdiff.mpr ⟨hvS, hvT⟩)
            have hnot : s(u, v) ∉ finiteEdgeBoundary G S := by
              simp only [mem_finiteEdgeBoundary]
              tauto
            have hadj : H.Adj u v := SimpleGraph.deleteEdges_adj.mpr ⟨huv, hnot⟩
            have hc := (H.connectedComponentMk x).mem_supp_congr_adj hadj
            exact huT (hCfin.mem_toFinset.mpr (hc.mpr (hCfin.mem_toFinset.mp hvT)))
          · have heS : s(u, v) ∈ finiteEdgeBoundary G S :=
              (mem_finiteEdgeBoundary G S u v).mpr ⟨huv, Or.inl ⟨huS, hvS⟩⟩
            have heT : s(u, v) ∈ finiteEdgeBoundary G T := hbound.symm ▸ heS
            obtain ⟨_, hc⟩ := (mem_finiteEdgeBoundary G T u v).mp heT
            have hvT : v ∉ T := fun hvT => hvS (hTS hvT)
            tauto
        rcases h with ⟨hu, hv⟩ | ⟨hv, hu⟩
        · exact hno u v huv hu hv
        · exact hno v u huv.symm hv hu
    have hlo := two_le_card_finiteEdgeBoundary G (S \ T) hG hnonempty
      ⟨x, by simp [hxT]⟩
    simp [hempty] at hlo
  have hST : S ⊆ T := Finset.sdiff_eq_empty_iff_subset.mp hdiff
  change C = (S : Set V)
  rw [← hT]
  exact Set.Subset.antisymm hTS hST

end UCPlanar.Support
