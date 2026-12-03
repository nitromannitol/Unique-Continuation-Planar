import UCPlanar.Support.PeriodicTwoEdgeReductionBalls

/-!
# The periodic two-edge reduction

The graph obtained by reducing maximal finite two-edge sides inherits the
periodic structure of the original graph.
-/

namespace UCPlanar.PeriodicGraph

variable {V : Type*} (P : PeriodicGraph V)

/-- The two-edge reduction is a periodic graph on the retained vertices. -/
noncomputable def twoEdgeReducedPeriodicGraph (hP : P.graph.IsEdgeConnected 2) :
    PeriodicGraph P.TwoEdgeRemainder where
  graph := P.twoEdgeReductionGraph
  locallyFinite := P.twoEdgeReductionGraph_locallyFinite hP
  connected := P.twoEdgeReductionGraph_connected hP
  pos := P.twoEdgeRemainderPos
  pos_injective := P.twoEdgeRemainderPos_injective
  period := P.period
  shift := P.twoEdgeRemainderShift
  shift_zero := P.twoEdgeRemainderShift_zero
  shift_add := P.twoEdgeRemainderShift_add
  shift_adj := P.twoEdgeReductionGraph_shift_adj
  pos_shift := P.twoEdgeRemainderPos_shift
  representatives := P.twoEdgeRemainderRepresentatives
  covers := P.twoEdgeRemainder_covers
  finite_squares := P.twoEdgeRemainder_finite_squares
  finite_balls := P.twoEdgeReductionGraph_finite_balls hP

end UCPlanar.PeriodicGraph
