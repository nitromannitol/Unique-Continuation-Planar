import UCPlanar.Support.PeriodicTwoEdgeReductionGraph

/-!
# Metric bounds for the two-edge reduction

Each edge of the reduced graph lifts to a uniformly short original walk.
Consequently the reduced graph is locally finite.
-/

namespace UCPlanar.PeriodicGraph

open SimpleGraph UCPlanar.Support

variable {V : Type*} (P : PeriodicGraph V)

/-- Vertices in a finite two-edge side are joined by a simple path inside it. -/
theorem exists_path_in_finiteTwoEdgeSide (hP : P.graph.IsEdgeConnected 2)
    (S : Finset V) (hS : (finiteEdgeBoundary P.graph S).card = 2)
    {x y : V} (hx : x ∈ S) (hy : y ∈ S) :
    ∃ p : P.graph.Walk x y, p.IsPath ∧ (∀ z ∈ p.support, z ∈ S) ∧
      p.length + 1 ≤ S.card := by
  classical
  let H := P.graph.deleteEdges (finiteEdgeBoundary P.graph S : Set (Sym2 V))
  have hs := connectedComponentMk_supp_deleteEdges_finiteEdgeBoundary P.graph hP S hS hx
  have hyc : y ∈ (H.connectedComponentMk x).supp := by rw [hs]; exact hy
  have hr : H.Reachable x y :=
    ConnectedComponent.exact ((ConnectedComponent.mem_supp_iff _ _).mp hyc).symm
  obtain ⟨p, hp⟩ := hr.exists_isPath
  let q := p.mapLe (P.graph.deleteEdges_le _)
  have hq : q.IsPath := Walk.IsPath.mk' (by
    simpa only [q, Walk.support_mapLe_eq_support] using hp.support_nodup)
  have hsub : ∀ z ∈ q.support, z ∈ S := by
    intro z hz
    have hz' : z ∈ p.support := by
      simpa only [q, Walk.support_mapLe_eq_support] using hz
    have hzc : z ∈ (H.connectedComponentMk x).supp :=
      (ConnectedComponent.mem_supp_iff _ _).mpr
        (ConnectedComponent.sound ⟨p.takeUntil z hz'⟩).symm
    rw [hs] at hzc
    exact hzc
  have hc : q.support.toFinset ⊆ S := by
    intro z hz
    exact hsub z (List.mem_toFinset.mp hz)
  have hn := Finset.card_le_card hc
  rw [List.toFinset_card_of_nodup hq.support_nodup, q.length_support] at hn
  exact ⟨q, hq, hsub, hn⟩

/-- Every reduced edge lifts to an original walk of a uniformly bounded length. -/
theorem exists_uniform_twoEdgeReductionGraph_walk (hP : P.graph.IsEdgeConnected 2) :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ u v : P.TwoEdgeRemainder,
      P.twoEdgeReductionGraph.Adj u v → ∃ p : P.graph.Walk u.val v.val, p.length ≤ L := by
  obtain ⟨N, hN⟩ := P.exists_uniform_card_of_finiteEdgeBoundary_eq_two hP
  refine ⟨N + 1, by omega, ?_⟩
  intro u v h
  rcases h.2 with huv | ⟨S, hS, x, hx, y, hy, hxu, hyv⟩
  · exact ⟨Walk.cons huv Walk.nil, by simp⟩
  · obtain ⟨p, _, _, hp⟩ := P.exists_path_in_finiteTwoEdgeSide hP S hS.1 hx hy
    refine ⟨(p.cons hxu.symm).concat hyv, ?_⟩
    simp only [Walk.length_concat, Walk.length_cons]
    have hn := hN S hS.1
    omega

/-- The reduced graph has finite neighbor sets. -/
@[reducible] noncomputable def twoEdgeReductionGraph_locallyFinite (hP : P.graph.IsEdgeConnected 2) :
    P.twoEdgeReductionGraph.LocallyFinite := by
  classical
  let L := Classical.choose (P.exists_uniform_twoEdgeReductionGraph_walk hP)
  have hL := (Classical.choose_spec (P.exists_uniform_twoEdgeReductionGraph_walk hP)).2
  intro u
  apply Set.Finite.fintype
  apply ((P.finite_balls u.val L).preimage Subtype.val_injective.injOn).subset
  intro v hv
  obtain ⟨p, hp⟩ := hL u v hv
  change P.graph.edist v.val u.val ≤ (L : ℕ∞)
  exact (SimpleGraph.edist_le p.reverse).trans (by
    rw [Walk.length_reverse]
    exact_mod_cast hp)

end UCPlanar.PeriodicGraph
