import UCPlanar.Support.PeriodicTwoEdgeReductionMetric
import UCPlanar.Support.PeriodicTwoEdgeReductionConnected

/-!
# Balls in the two-edge reduction

Distances in the original graph are bounded by a fixed multiple of distances in
its two-edge reduction. Consequently, balls in the reduced graph are finite.
-/

namespace UCPlanar.PeriodicGraph

open SimpleGraph

variable {V : Type*} (P : PeriodicGraph V)

/-- The inclusion of retained vertices has uniformly bounded metric distortion. -/
theorem exists_uniform_twoEdgeReductionGraph_dist (hP : P.graph.IsEdgeConnected 2) :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ u v : P.TwoEdgeRemainder,
      P.graph.dist u.val v.val ≤ L * P.twoEdgeReductionGraph.dist u v := by
  obtain ⟨L, hLpos, hL⟩ := P.exists_uniform_twoEdgeReductionGraph_walk hP
  refine ⟨L, hLpos, ?_⟩
  have hwalk : ∀ {u v : P.TwoEdgeRemainder} (p : P.twoEdgeReductionGraph.Walk u v),
      P.graph.dist u.val v.val ≤ L * p.length := by
    intro u v p
    induction p with
    | nil => simp only [Walk.length_nil, Nat.mul_zero, SimpleGraph.dist_self, le_refl]
    | @cons u v w huv p ih =>
      obtain ⟨q, hq⟩ := hL u v huv
      calc
        P.graph.dist u.val w.val ≤ P.graph.dist u.val v.val + P.graph.dist v.val w.val :=
          P.connected.dist_triangle
        _ ≤ L + L * p.length := Nat.add_le_add ((SimpleGraph.dist_le q).trans hq) ih
        _ = L * (Walk.cons huv p).length := by
          simp only [Walk.length_cons, Nat.mul_succ]
          exact Nat.add_comm _ _
  intro u v
  obtain ⟨p, hp⟩ := (P.twoEdgeReductionGraph_connected hP).exists_walk_length_eq_dist u v
  simpa only [hp] using hwalk p

/-- Every closed ball of the reduced graph is finite. -/
theorem twoEdgeReductionGraph_finite_balls (hP : P.graph.IsEdgeConnected 2)
    (u : P.TwoEdgeRemainder) (n : ℕ) :
    (LatticeProb.Graph.closedBall P.twoEdgeReductionGraph u n).Finite := by
  obtain ⟨L, _, hL⟩ := P.exists_uniform_twoEdgeReductionGraph_dist hP
  apply ((P.finite_balls u.val (L * n)).preimage Subtype.val_injective.injOn).subset
  intro v hv
  change P.twoEdgeReductionGraph.edist v u ≤ (n : ℕ∞) at hv
  change P.graph.edist v.val u.val ≤ (L * n : ℕ)
  rw [← (P.connected v.val u.val).coe_dist_eq_edist]
  rw [← ((P.twoEdgeReductionGraph_connected hP) v u).coe_dist_eq_edist] at hv
  have hv' : P.twoEdgeReductionGraph.dist v u ≤ n := by exact_mod_cast hv
  exact_mod_cast (hL v u).trans (Nat.mul_le_mul_left L hv')

end UCPlanar.PeriodicGraph
