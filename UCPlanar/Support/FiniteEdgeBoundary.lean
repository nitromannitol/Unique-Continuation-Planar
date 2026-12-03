import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# Finite edge boundaries

The edge boundary of a finite vertex set in a locally finite graph is finite,
and its cardinality is submodular.
-/

namespace UCPlanar.Support

open Finset
open scoped BigOperators

variable {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]

/-- The edges with exactly one endpoint in a finite vertex set. -/
noncomputable def finiteEdgeBoundary (S : Finset V) : Finset (Sym2 V) := by
  classical
  exact S.biUnion fun u => ((G.neighborFinset u).filter fun v => v ∉ S).image fun v => s(u, v)

@[simp] theorem mem_finiteEdgeBoundary (S : Finset V) (u v : V) :
    s(u, v) ∈ finiteEdgeBoundary G S ↔
      G.Adj u v ∧ ((u ∈ S ∧ v ∉ S) ∨ (v ∈ S ∧ u ∉ S)) := by
  classical
  simp only [finiteEdgeBoundary, mem_biUnion, mem_image, mem_filter,
    SimpleGraph.mem_neighborFinset, Sym2.eq_iff]
  constructor
  · rintro ⟨a, ha, b, ⟨hab, hb⟩, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
    · exact ⟨hab, Or.inl ⟨ha, hb⟩⟩
    · exact ⟨hab.symm, Or.inr ⟨ha, hb⟩⟩
  · rintro ⟨hab, (⟨hu, hv⟩ | ⟨hv, hu⟩)⟩
    · exact ⟨u, hu, v, ⟨hab, hv⟩, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨v, hv, u, ⟨hab.symm, hu⟩, Or.inr ⟨rfl, rfl⟩⟩

/-- The cardinality of the finite edge boundary is submodular. -/
theorem card_finiteEdgeBoundary_union_add_inter_le [DecidableEq V] (S T : Finset V) :
    (finiteEdgeBoundary G (S ∪ T)).card + (finiteEdgeBoundary G (S ∩ T)).card ≤
      (finiteEdgeBoundary G S).card + (finiteEdgeBoundary G T).card := by
  classical
  let U := finiteEdgeBoundary G (S ∪ T) ∪ finiteEdgeBoundary G (S ∩ T) ∪
    finiteEdgeBoundary G S ∪ finiteEdgeBoundary G T
  have hsub (A : Finset (Sym2 V)) (h : A = finiteEdgeBoundary G (S ∪ T) ∨
      A = finiteEdgeBoundary G (S ∩ T) ∨ A = finiteEdgeBoundary G S ∨
      A = finiteEdgeBoundary G T) : A ⊆ U := by
    rcases h with rfl | rfl | rfl | rfl <;> intro e he <;>
      simp only [U, mem_union] <;> tauto
  rw [Finset.card_eq_sum_ite (hsub _ (Or.inl rfl)),
    Finset.card_eq_sum_ite (hsub _ (Or.inr (Or.inl rfl))),
    Finset.card_eq_sum_ite (hsub _ (Or.inr (Or.inr (Or.inl rfl)))),
    Finset.card_eq_sum_ite (hsub _ (Or.inr (Or.inr (Or.inr rfl))))]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro e he
  induction e using Sym2.inductionOn with
  | _ u v =>
    simp only [mem_finiteEdgeBoundary, mem_union, mem_inter]
    by_cases h : G.Adj u v <;> by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;>
      by_cases hu' : u ∈ T <;> by_cases hv' : v ∈ T <;>
      simp [h, hu, hv, hu', hv']

end UCPlanar.Support
