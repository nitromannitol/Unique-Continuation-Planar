import UCPlanar.Support.StepOne

/-!
# Symmetry of effective conductance

The effective conductance of a finite set with two boundary vertices is independent
of the order of those vertices.
-/

namespace UCPlanar.Support

open LatticeProb.Network

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]

/-- The effective conductance of a finite set with two boundary vertices is symmetric. -/
theorem effCond_symm (hG : G.Connected) [Infinite V] {c : V → V → ℝ} (hc : IsCond G c)
    (S : Finset V) {x₁ x₂ : V} (h₁ : x₁ ∉ S) (h₂ : x₂ ∉ S) (hne : x₁ ≠ x₂)
    (hcut : ∀ x ∈ S, ∀ y, G.Adj x y → y ∉ S → y = x₁ ∨ y = x₂) :
    effCond G c S x₁ x₂ = effCond G c S x₂ x₁ := by
  classical
  obtain ⟨f, hf, hboundary⟩ :=
    exists_harmonicOn_eq_off hG hc S (fun x => if x = x₂ then 1 else 0)
  have hf₁ : f x₁ = 0 := by simpa only [if_neg hne] using hboundary x₁ h₁
  have hf₂ : f x₂ = 1 := by rw [hboundary x₂ h₂, if_pos rfl]
  have hcut' : ∀ x ∈ S, ∀ y, G.Adj x y → y ∉ S → y = x₂ ∨ y = x₁ :=
    fun x hx y hxy hy => (hcut x hx y hxy hy).symm
  have hforward := (inflow_eq_effCond hG hc S h₁ h₂ hne hcut hf).2
  have hreverse := (inflow_eq_effCond hG hc S h₂ h₁ hne.symm hcut' hf).1
  simp only [hf₁, hf₂, zero_sub, mul_neg, mul_one] at hforward hreverse
  exact neg_injective (hforward.symm.trans hreverse)

end UCPlanar.Support
