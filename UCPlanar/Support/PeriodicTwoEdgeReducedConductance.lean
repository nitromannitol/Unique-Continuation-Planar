import UCPlanar.Support.PeriodicTwoEdgeFiniteAttachments
import UCPlanar.Support.StepOne

/-!
# Conductance of the periodic two-edge reduction

Each maximal finite side attached to two retained vertices contributes its effective
conductance to the original conductance between those vertices.
-/

namespace UCPlanar.PeriodicGraph

open UCPlanar.Support
open scoped BigOperators

variable {V : Type*} (P : PeriodicGraph V)

/-- The maximal finite two-edge sides attached to both retained vertices. -/
noncomputable def maximalFiniteTwoEdgeSidesBetween (hP : P.graph.IsEdgeConnected 2)
    (u v : P.TwoEdgeRemainder) : Finset (Finset V) := by
  classical
  exact (P.finite_maximalFiniteTwoEdgeSides_adjacent hP u).toFinset.filter
    (fun S => ∃ y ∈ S, P.graph.Adj y v.val)

/-- Membership means being a maximal side adjacent to both vertices. -/
theorem mem_maximalFiniteTwoEdgeSidesBetween (hP : P.graph.IsEdgeConnected 2)
    (u v : P.TwoEdgeRemainder) (S : Finset V) :
    S ∈ P.maximalFiniteTwoEdgeSidesBetween hP u v ↔
      S ∈ P.maximalFiniteTwoEdgeSides ∧
        (∃ x ∈ S, P.graph.Adj x u.val) ∧ (∃ y ∈ S, P.graph.Adj y v.val) := by
  classical
  simp only [maximalFiniteTwoEdgeSidesBetween, Finset.mem_filter, Set.Finite.mem_toFinset,
    Set.mem_setOf_eq, and_assoc]

/-- The original conductance plus the contributions of all maximal sides between distinct
retained vertices. -/
noncomputable def twoEdgeReducedConductance (hP : P.graph.IsEdgeConnected 2)
    (c : V → V → ℝ) (u v : P.TwoEdgeRemainder) : ℝ := by
  classical
  exact c u.val v.val + if u ≠ v then
    ∑ S ∈ P.maximalFiniteTwoEdgeSidesBetween hP u v, effCond P.graph c S u.val v.val
  else 0

end UCPlanar.PeriodicGraph
