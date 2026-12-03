import UCPlanar.Frozen.Unconditional.LiouvilleOfPeriodic
import UCPlanar.Frozen.Unconditional.UniformlyBounded
import UCPlanar.Frozen.Unconditional.ZeroCase
import UCPlanar.Frozen.Unconditional.PolynomialApproximation
import UCPlanar.Frozen.Unconditional.ThreeBall
import UCPlanar.Frozen.Unconditional.PeriodicLowerBound
import UCPlanar.Proved.MoserEstimate
import UCPlanar.Proved.ZeroRemark
import UCPlanar.Proved.StepOne
import UCPlanar.Support.PeriodicBridge
import UCPlanar.Support.PeriodicTwoEdgeCut
import UCPlanar.Support.TopoDualCut
import UCPlanar.Support.PeriodicTwoEdgeSides
import UCPlanar.Support.PeriodicTwoEdgeReductionConnected
import UCPlanar.Support.PeriodicTwoEdgeReductionMetric
import UCPlanar.Support.PeriodicTwoEdgeReducedPeriodicGraph
import UCPlanar.Support.PeriodicTwoEdgeFiniteAttachments
import UCPlanar.Support.PeriodicTwoEdgeEffectivePositive
import UCPlanar.Support.FiniteTwoEdgeExits
import UCPlanar.Support.FiniteTwoEdgeEffectiveSymmetry
import UCPlanar.Support.PeriodicTwoEdgeReducedConductance
import UCPlanar.Support.PeriodicTwoEdgeReducedIsCond

/-!
# Axioms audit

Building this module prints the axiom dependencies of the four main theorems of
`UCPlanar/MainTheorems.lean`.  Each must report exactly the three standard foundational axioms
of Mathlib: `propext`, `Classical.choice`, `Quot.sound`.

The unconditional forms use the proved topology and Moser estimates. The remark after
Theorem 1.3 and Step 1 of its proof are reported as well.

This file is not imported by the library root; the report runs when it is built explicitly
(`lake build UCPlanar.Meta.AxiomsAudit`), as continuous integration does on every push.
-/

#print axioms UCPlanar.liouville
#print axioms UCPlanar.uniformlyBounded
#print axioms UCPlanar.zeroCase
#print axioms UCPlanar.counterexample

#print axioms UCPlanar.Support.edgeSplitting_holds
#print axioms UCPlanar.Support.unicoherence_of_connected_graph
#print axioms UCPlanar.Support.unicoherence_holds
#print axioms UCPlanar.Proved.moserEstimate
#print axioms UCPlanar.Proved.liouville_of_periodic
#print axioms UCPlanar.Proved.uniformlyBounded
#print axioms UCPlanar.Proved.zeroCase
#print axioms UCPlanar.Proved.polynomialApproximation
#print axioms UCPlanar.Proved.threeBall
#print axioms UCPlanar.Proved.periodicLowerBound
#print axioms UCPlanar.Proved.zeroCase_of_sparseShell
#print axioms UCPlanar.Proved.eq_zero_of_sparseShells
#print axioms UCPlanar.Proved.stepOne_cutVertex
#print axioms UCPlanar.Proved.stepOne_twoExits
#print axioms UCPlanar.PeriodicGraph.exists_boxSet_complement_reachable
#print axioms UCPlanar.PeriodicGraph.existsUnique_infinite_component_deleteEdges
#print axioms UCPlanar.PeriodicGraph.bridge_deleteEdges_components
#print axioms UCPlanar.PeriodicGraph.exists_finite_bridge_side
#print axioms UCPlanar.PeriodicGraph.exists_uniform_finite_bridge_component_card
#print axioms UCPlanar.PeriodicGraph.exists_finite_two_edge_cut_side
#print axioms UCPlanar.Support.not_connected_deleteEdges_of_shared_faces
#print axioms UCPlanar.Support.exists_finite_two_edge_cut_side_of_shared_faces
#print axioms UCPlanar.Support.exists_regular_point_arcOf
#print axioms UCPlanar.Support.exists_opposite_halfBalls_of_shared_edge
#print axioms UCPlanar.Support.faces_on_opposite_sides_of_cycle
#print axioms UCPlanar.Support.common_frontier_subset_walkTrace_of_shared_edge

#print axioms UCPlanar.Frozen.liouville_of_periodic
#print axioms UCPlanar.Frozen.uniformlyBounded_unconditional
#print axioms UCPlanar.Frozen.zeroCase_unconditional
#print axioms UCPlanar.Frozen.polynomialApproximation_unconditional
#print axioms UCPlanar.Frozen.threeBall_unconditional
#print axioms UCPlanar.Frozen.periodicLowerBound_unconditional

-- Maximal finite sides of two-edge cuts
#print axioms UCPlanar.PeriodicGraph.exists_uniform_dist_of_two_edge_cut
#print axioms UCPlanar.PeriodicGraph.exists_finite_component_deleteEdges_subset
#print axioms UCPlanar.PeriodicGraph.shiftDeleteTwoEdgesIso
#print axioms UCPlanar.PeriodicGraph.exists_uniform_finite_two_edge_component_card
#print axioms UCPlanar.Support.finiteEdgeBoundary
#print axioms UCPlanar.Support.mem_finiteEdgeBoundary
#print axioms UCPlanar.Support.card_finiteEdgeBoundary_union_add_inter_le
#print axioms UCPlanar.Support.not_reachable_deleteEdges_finiteEdgeBoundary
#print axioms UCPlanar.Support.two_le_card_finiteEdgeBoundary
#print axioms UCPlanar.Support.connectedComponentMk_supp_deleteEdges_finiteEdgeBoundary
#print axioms UCPlanar.Support.card_finiteEdgeBoundary_union_eq_two
#print axioms UCPlanar.Support.exists_maximal_finiteEdgeBoundary_card_eq_two
#print axioms UCPlanar.Support.disjoint_nonadj_of_maximal_finiteEdgeBoundary_card_eq_two
#print axioms UCPlanar.PeriodicGraph.finiteEdgeBoundary_image_shift
#print axioms UCPlanar.PeriodicGraph.card_finiteEdgeBoundary_image_shift
#print axioms UCPlanar.PeriodicGraph.image_shift_maximal_finiteEdgeBoundary_card_eq_two
#print axioms UCPlanar.PeriodicGraph.exists_uniform_card_of_finiteEdgeBoundary_eq_two
#print axioms UCPlanar.PeriodicGraph.maximalFiniteTwoEdgeSides
#print axioms UCPlanar.PeriodicGraph.exists_mem_maximalFiniteTwoEdgeSides
#print axioms UCPlanar.PeriodicGraph.disjoint_nonadj_of_mem_maximalFiniteTwoEdgeSides
#print axioms UCPlanar.PeriodicGraph.image_shift_mem_maximalFiniteTwoEdgeSides
#print axioms UCPlanar.PeriodicGraph.exists_outside_maximalFiniteTwoEdgeSides

-- The graph on the retained vertices of the two-edge reduction
#print axioms UCPlanar.PeriodicGraph.twoEdgeRemainder
#print axioms UCPlanar.PeriodicGraph.TwoEdgeRemainder
#print axioms UCPlanar.PeriodicGraph.twoEdgeRemainder_nonempty
#print axioms UCPlanar.PeriodicGraph.shift_mem_twoEdgeRemainder_iff
#print axioms UCPlanar.PeriodicGraph.twoEdgeRemainderShift
#print axioms UCPlanar.PeriodicGraph.twoEdgeRemainderShift_val
#print axioms UCPlanar.PeriodicGraph.twoEdgeRemainderShift_zero
#print axioms UCPlanar.PeriodicGraph.twoEdgeRemainderShift_add
#print axioms UCPlanar.PeriodicGraph.twoEdgeRemainderPos
#print axioms UCPlanar.PeriodicGraph.twoEdgeRemainderPos_injective
#print axioms UCPlanar.PeriodicGraph.twoEdgeRemainderPos_shift
#print axioms UCPlanar.PeriodicGraph.twoEdgeRemainderRepresentatives
#print axioms UCPlanar.PeriodicGraph.twoEdgeRemainder_covers
#print axioms UCPlanar.PeriodicGraph.twoEdgeRemainder_finite_squares
#print axioms UCPlanar.PeriodicGraph.twoEdgeReductionGraph
#print axioms UCPlanar.PeriodicGraph.twoEdgeReductionGraph_adj_iff
#print axioms UCPlanar.PeriodicGraph.twoEdgeReductionGraph_adj_of_adj
#print axioms UCPlanar.PeriodicGraph.twoEdgeReductionGraph_shift_adj
#print axioms UCPlanar.PeriodicGraph.twoEdgeReductionGraph_connected
#print axioms UCPlanar.PeriodicGraph.exists_path_in_finiteTwoEdgeSide
#print axioms UCPlanar.PeriodicGraph.exists_uniform_twoEdgeReductionGraph_walk
#print axioms UCPlanar.PeriodicGraph.twoEdgeReductionGraph_locallyFinite

-- The metric and periodic structure on the retained graph
#print axioms UCPlanar.PeriodicGraph.exists_uniform_twoEdgeReductionGraph_dist
#print axioms UCPlanar.PeriodicGraph.twoEdgeReductionGraph_finite_balls
#print axioms UCPlanar.PeriodicGraph.twoEdgeReducedPeriodicGraph

-- The attachment families and two-exit conductances
#print axioms UCPlanar.PeriodicGraph.finite_maximalFiniteTwoEdgeSides_adjacent
#print axioms UCPlanar.PeriodicGraph.effCond_pos_of_mem_maximalFiniteTwoEdgeSides
#print axioms UCPlanar.Support.eq_or_eq_of_adj_of_card_finiteEdgeBoundary_eq_two
#print axioms UCPlanar.Support.effCond_symm

-- The conductance on the simultaneous reduction graph
#print axioms UCPlanar.PeriodicGraph.maximalFiniteTwoEdgeSidesBetween
#print axioms UCPlanar.PeriodicGraph.mem_maximalFiniteTwoEdgeSidesBetween
#print axioms UCPlanar.PeriodicGraph.twoEdgeReducedConductance
#print axioms UCPlanar.PeriodicGraph.isCond_twoEdgeReducedConductance
