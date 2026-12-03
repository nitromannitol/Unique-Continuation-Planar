import UCPlanar.Support.PeriodicTwoEdgeReducedConductance
import UCPlanar.Support.PeriodicTwoEdgeEffectivePositive
import UCPlanar.Support.FiniteTwoEdgeExits
import UCPlanar.Support.FiniteTwoEdgeEffectiveSymmetry

/-!
# Admissibility of the reduced conductance

The original conductances and the effective conductances of the attached sides
form a conductance on the two-edge reduction graph.
-/

namespace UCPlanar.PeriodicGraph

open LatticeProb.Network UCPlanar.Support
open scoped BigOperators

variable {V : Type*} (P : PeriodicGraph V)

/-- The reduced conductance is admissible on the two-edge reduction graph. -/
theorem isCond_twoEdgeReducedConductance (hP : P.graph.IsEdgeConnected 2)
    {c : V → V → ℝ} (hc : IsCond P.graph c) :
    IsCond P.twoEdgeReductionGraph (P.twoEdgeReducedConductance hP c) := by
  classical
  haveI : Infinite V := infinite_of_periodic P
  have hpositive (u v : P.TwoEdgeRemainder) (hne : u ≠ v) (S : Finset V)
      (hS : S ∈ P.maximalFiniteTwoEdgeSidesBetween hP u v) :
      0 < effCond P.graph c S u.val v.val := by
    obtain ⟨hS, ⟨x, hx, hxu⟩, ⟨y, hy, hyv⟩⟩ :=
      (P.mem_maximalFiniteTwoEdgeSidesBetween hP u v S).1 hS
    exact P.effCond_pos_of_mem_maximalFiniteTwoEdgeSides hP hc hne hS hx hy hxu hyv
  refine ⟨?_, ?_, ?_⟩
  · intro u v
    by_cases hne : u ≠ v
    · have hsets : P.maximalFiniteTwoEdgeSidesBetween hP u v =
          P.maximalFiniteTwoEdgeSidesBetween hP v u := by
        ext S
        simp only [P.mem_maximalFiniteTwoEdgeSidesBetween]
        tauto
      have hsum : (∑ S ∈ P.maximalFiniteTwoEdgeSidesBetween hP u v,
          effCond P.graph c S u.val v.val) =
          ∑ S ∈ P.maximalFiniteTwoEdgeSidesBetween hP v u,
            effCond P.graph c S v.val u.val := by
        rw [← hsets]
        apply Finset.sum_congr rfl
        intro S hS
        obtain ⟨hS, hu, hv⟩ := (P.mem_maximalFiniteTwoEdgeSidesBetween hP u v S).1 hS
        have huv : u.val ≠ v.val := fun h => hne (Subtype.ext h)
        exact effCond_symm P.connected hc S (u.property S hS) (v.property S hS) huv
          (eq_or_eq_of_adj_of_card_finiteEdgeBoundary_eq_two P.graph S hS.1
            (u.property S hS) (v.property S hS) huv hu hv)
      simp only [twoEdgeReducedConductance, if_pos hne, if_pos hne.symm,
        hc.symm u.val v.val, hsum]
    · have huv : u = v := not_ne_iff.mp hne
      subst v
      rfl
  · intro u v huv
    obtain ⟨hne, hadj | ⟨S, hS, x, hx, y, hy, hxu, hyv⟩⟩ :=
      (P.twoEdgeReductionGraph_adj_iff u v).1 huv
    · rw [twoEdgeReducedConductance, if_pos hne]
      exact add_pos_of_pos_of_nonneg (hc.pos hadj)
        (Finset.sum_nonneg (fun S hS => (hpositive u v hne S hS).le))
    · have hmem : S ∈ P.maximalFiniteTwoEdgeSidesBetween hP u v :=
        (P.mem_maximalFiniteTwoEdgeSidesBetween hP u v S).2
          ⟨hS, ⟨x, hx, hxu⟩, ⟨y, hy, hyv⟩⟩
      rw [twoEdgeReducedConductance, if_pos hne]
      exact add_pos_of_nonneg_of_pos (hc.nonneg u.val v.val)
        (Finset.sum_pos' (fun T hT => (hpositive u v hne T hT).le)
          ⟨S, hmem, hpositive u v hne S hmem⟩)
  · intro u v huv
    have hnot : ¬ P.graph.Adj u.val v.val :=
      fun h => huv (P.twoEdgeReductionGraph_adj_of_adj h)
    by_cases hne : u ≠ v
    · have hempty : P.maximalFiniteTwoEdgeSidesBetween hP u v = ∅ := by
        apply Finset.eq_empty_iff_forall_not_mem.mpr
        intro S hS
        obtain ⟨hS, ⟨x, hx, hxu⟩, ⟨y, hy, hyv⟩⟩ :=
          (P.mem_maximalFiniteTwoEdgeSidesBetween hP u v S).1 hS
        exact huv ((P.twoEdgeReductionGraph_adj_iff u v).2
          ⟨hne, Or.inr ⟨S, hS, x, hx, y, hy, hxu, hyv⟩⟩)
      simp only [twoEdgeReducedConductance, hc.zero_of_not_adj hnot, if_pos hne,
        hempty, Finset.sum_empty, add_zero]
    · simp only [twoEdgeReducedConductance, hc.zero_of_not_adj hnot, if_neg hne, add_zero]

end UCPlanar.PeriodicGraph
