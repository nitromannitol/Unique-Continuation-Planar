import UCPlanar.Support.PeriodicTwoEdgeRemainder

/-!
# The periodic two-edge reduction graph

Keep original edges between retained vertices and join distinct retained exits
of each maximal finite two-edge side.
-/

namespace UCPlanar.PeriodicGraph

variable {V : Type*} (P : PeriodicGraph V)

/-- The graph obtained by replacing each maximal side by an edge between its exits. -/
def twoEdgeReductionGraph : SimpleGraph P.TwoEdgeRemainder where
  Adj u v := u ≠ v ∧ (P.graph.Adj u.val v.val ∨
    ∃ S ∈ P.maximalFiniteTwoEdgeSides, ∃ x ∈ S, ∃ y ∈ S,
      P.graph.Adj x u.val ∧ P.graph.Adj y v.val)
  symm := by
    constructor
    rintro u v ⟨hne, h | ⟨S, hS, x, hx, y, hy, hxu, hyv⟩⟩
    · exact ⟨hne.symm, Or.inl h.symm⟩
    · exact ⟨hne.symm, Or.inr ⟨S, hS, y, hy, x, hx, hyv, hxu⟩⟩
  loopless := by
    constructor
    intro u h
    exact h.1 rfl

/-- Adjacency consists of retained original edges and pairs of distinct exits. -/
theorem twoEdgeReductionGraph_adj_iff (u v : P.TwoEdgeRemainder) :
    P.twoEdgeReductionGraph.Adj u v ↔ u ≠ v ∧ (P.graph.Adj u.val v.val ∨
      ∃ S ∈ P.maximalFiniteTwoEdgeSides, ∃ x ∈ S, ∃ y ∈ S,
        P.graph.Adj x u.val ∧ P.graph.Adj y v.val) := Iff.rfl

/-- An original edge whose endpoints are retained is an edge of the reduction. -/
theorem twoEdgeReductionGraph_adj_of_adj {u v : P.TwoEdgeRemainder}
    (h : P.graph.Adj u.val v.val) : P.twoEdgeReductionGraph.Adj u v := by
  exact ⟨fun huv => h.ne (congrArg Subtype.val huv), Or.inl h⟩

/-- Translation preserves adjacency in the reduction graph. -/
theorem twoEdgeReductionGraph_shift_adj (a : LatticeProb.Site 2)
    (u v : P.TwoEdgeRemainder) :
    P.twoEdgeReductionGraph.Adj (P.twoEdgeRemainderShift a u)
      (P.twoEdgeRemainderShift a v) ↔ P.twoEdgeReductionGraph.Adj u v := by
  classical
  have forward (a : LatticeProb.Site 2) (u v : P.TwoEdgeRemainder)
      (h : P.twoEdgeReductionGraph.Adj u v) :
      P.twoEdgeReductionGraph.Adj (P.twoEdgeRemainderShift a u)
        (P.twoEdgeRemainderShift a v) := by
    rcases h with ⟨hne, h | ⟨S, hS, x, hx, y, hy, hxu, hyv⟩⟩
    · apply P.twoEdgeReductionGraph_adj_of_adj
      exact (P.shift_adj a u.val v.val).2 h
    · refine ⟨?_, Or.inr ⟨S.image (P.shift a),
        P.image_shift_mem_maximalFiniteTwoEdgeSides a hS, P.shift a x,
        Finset.mem_image.mpr ⟨x, hx, rfl⟩, P.shift a y,
        Finset.mem_image.mpr ⟨y, hy, rfl⟩, (P.shift_adj a x u.val).2 hxu,
        (P.shift_adj a y v.val).2 hyv⟩⟩
      intro heq
      apply hne
      apply Subtype.ext
      have heq' := congrArg (P.shift (-a)) (congrArg Subtype.val heq)
      simpa only [twoEdgeRemainderShift_val, ← P.shift_add, neg_add_cancel, P.shift_zero] using heq'
  constructor
  · intro h
    have h' := forward (-a) _ _ h
    simpa only [← P.twoEdgeRemainderShift_add, neg_add_cancel,
      P.twoEdgeRemainderShift_zero] using h'
  · exact forward a u v

end UCPlanar.PeriodicGraph
