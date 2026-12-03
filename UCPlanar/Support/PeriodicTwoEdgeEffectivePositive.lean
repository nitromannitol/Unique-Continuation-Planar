import UCPlanar.Support.PeriodicTwoEdgeReductionMetric
import UCPlanar.Support.StepOne

/-!
# Positive effective conductance for a maximal two-edge side

A maximal finite two-edge side joining two distinct retained vertices has positive
effective conductance between those vertices.
-/

namespace UCPlanar.PeriodicGraph

open LatticeProb.Network UCPlanar.Support

variable {V : Type*} (P : PeriodicGraph V)

/-- A maximal side attached to distinct retained vertices has positive effective conductance. -/
theorem effCond_pos_of_mem_maximalFiniteTwoEdgeSides
    (hP : P.graph.IsEdgeConnected 2) {c : V → V → ℝ} (hc : IsCond P.graph c)
    {u v : P.TwoEdgeRemainder} (hne : u ≠ v) {S : Finset V}
    (hS : S ∈ P.maximalFiniteTwoEdgeSides) {x y : V} (hx : x ∈ S) (hy : y ∈ S)
    (hxu : P.graph.Adj x u.val) (hyv : P.graph.Adj y v.val) :
    0 < effCond P.graph c S u.val v.val := by
  haveI : Infinite V := infinite_of_periodic P
  obtain ⟨p, _, hp, _⟩ := P.exists_path_in_finiteTwoEdgeSide hP S hS.1 hx hy
  exact effCond_pos P.connected hc S (u.property S hS) (v.property S hS)
    (fun h => hne (Subtype.ext h)) hx hxu.symm hyv p hp

end UCPlanar.PeriodicGraph
