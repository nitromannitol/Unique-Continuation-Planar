import UCPlanar.Support.PeriodicBridge
import UCPlanar.Support.FiniteEdgeBoundary

/-!
# Periodic shifts of finite edge boundaries

Translation carries the boundary of a finite vertex set to the boundary of its translate.
-/

namespace UCPlanar.PeriodicGraph

open UCPlanar.Support

variable {V : Type*} [DecidableEq V] (P : PeriodicGraph V)

/-- Translating a finite set translates each of its boundary edges. -/
theorem finiteEdgeBoundary_image_shift (z : LatticeProb.Site 2) (S : Finset V) :
    finiteEdgeBoundary P.graph (S.image (P.shift z)) =
      (finiteEdgeBoundary P.graph S).image (Sym2.map (P.shift z)) := by
  classical
  have hs (x : V) : P.shift z x ∈ S.image (P.shift z) ↔ x ∈ S := by
    rw [Finset.mem_image]
    constructor
    · rintro ⟨y, hy, he⟩
      rwa [P.shift_injective z he] at hy
    · exact fun hx => ⟨x, hx, rfl⟩
  have hpair := Sym2.map.injective (P.shift_injective z)
  have hsur (x : V) : ∃ y, P.shift z y = x :=
    ⟨P.shift (-z) x, by rw [← P.shift_add, add_neg_cancel, P.shift_zero]⟩
  ext e
  induction e using Sym2.inductionOn with
  | _ a b =>
    obtain ⟨u, rfl⟩ := hsur a
    obtain ⟨v, rfl⟩ := hsur b
    have hm : s(P.shift z u, P.shift z v) ∈ finiteEdgeBoundary P.graph (S.image (P.shift z)) ↔
        s(u, v) ∈ finiteEdgeBoundary P.graph S := by
      simp only [mem_finiteEdgeBoundary, P.shift_adj, hs]
    rw [hm, ← Sym2.map_mk (P.shift z) u v, Finset.mem_image]
    constructor
    · exact fun he => ⟨_, he, rfl⟩
    · rintro ⟨f, hf, hfe⟩
      rwa [hpair hfe] at hf

/-- The size of a finite edge boundary is invariant under periodic shift. -/
theorem card_finiteEdgeBoundary_image_shift (z : LatticeProb.Site 2) (S : Finset V) :
    (finiteEdgeBoundary P.graph (S.image (P.shift z))).card =
      (finiteEdgeBoundary P.graph S).card := by
  classical
  rw [P.finiteEdgeBoundary_image_shift]
  exact Finset.card_image_of_injective _ (Sym2.map.injective (P.shift_injective z))

end UCPlanar.PeriodicGraph
