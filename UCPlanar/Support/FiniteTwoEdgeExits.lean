import UCPlanar.Support.FiniteEdgeBoundary

/-!
# Exits of a finite two-edge boundary

Two distinct exterior vertices attached to a finite set exhaust the exits when
the edge boundary has cardinality two.
-/

namespace UCPlanar.Support

variable {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]

/-- If a finite edge boundary has two edges and two distinct exterior vertices
are attached to the set, every edge leaving the set ends at one of them. -/
theorem eq_or_eq_of_adj_of_card_finiteEdgeBoundary_eq_two (S : Finset V)
    (hS : (finiteEdgeBoundary G S).card = 2) {u v : V}
    (hu : u ∉ S) (hv : v ∉ S) (huv : u ≠ v)
    (huattach : ∃ a ∈ S, G.Adj a u) (hvattach : ∃ b ∈ S, G.Adj b v) :
    ∀ x ∈ S, ∀ y, G.Adj x y → y ∉ S → y = u ∨ y = v := by
  classical
  obtain ⟨a, ha, hau⟩ := huattach
  obtain ⟨b, hb, hbv⟩ := hvattach
  have hne : s(a, u) ≠ s(b, v) := by
    intro heq
    rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩
    · exact huv h
    · exact hv (h ▸ ha)
  have hpair : finiteEdgeBoundary G S = {s(a, u), s(b, v)} := by
    apply (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · exact (mem_finiteEdgeBoundary G S a u).2 ⟨hau, Or.inl ⟨ha, hu⟩⟩
      · exact (mem_finiteEdgeBoundary G S b v).2 ⟨hbv, Or.inl ⟨hb, hv⟩⟩
    · rw [hS, Finset.card_pair hne]
  intro x hx y hxy hy
  have he : s(x, y) ∈ finiteEdgeBoundary G S :=
    (mem_finiteEdgeBoundary G S x y).2 ⟨hxy, Or.inl ⟨hx, hy⟩⟩
  rw [hpair] at he
  simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at he
  rcases he with (⟨_, h⟩ | ⟨h, _⟩) | (⟨_, h⟩ | ⟨h, _⟩)
  · exact Or.inl h
  · exact False.elim (hu (h ▸ hx))
  · exact Or.inr h
  · exact False.elim (hv (h ▸ hx))

end UCPlanar.Support
