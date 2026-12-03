import UCPlanar.Support.TopoDualCycle
import UCPlanar.Support.PeriodicTwoEdgeCut

/-!
# Edge deletion for two faces sharing two edges

A cycle through one of the two shared edges places those faces on opposite sides,
so the other shared edge lies on the same cycle.
-/

open Set SimpleGraph

namespace UCPlanar.Support

/-- Two distinct primal edges incident to the same two distinct faces disconnect the
primal graph when deleted together. -/
theorem not_connected_deleteEdges_of_shared_faces {V : Type*}
    (Q : UCPlanar.PeriodicPlaneGraph V) {a b c d : V}
    (hab : Q.graph.Adj a b) (hcd : Q.graph.Adj c d) (hne : s(a, b) ≠ s(c, d))
    {F H : Set UCPlanar.Plane} (hF : Q.embedding.IsFace F) (hH : Q.embedding.IsFace H)
    (hFH : F ≠ H) (habFaces : Q.embedding.arcOf s(a, b) ⊆ frontier F ∩ frontier H)
    (hcdFaces : Q.embedding.arcOf s(c, d) ⊆ frontier F ∩ frontier H) :
    ¬ (Q.graph.deleteEdges {s(a, b), s(c, d)}).Connected := by
  intro hconn
  let J := Q.graph.deleteEdges {s(c, d)}
  have habJ : J.Adj a b :=
    deleteEdges_adj.mpr ⟨hab, fun h => hne (Set.mem_singleton_iff.mp h)⟩
  have hreach : (J.deleteEdges {s(a, b)}).Reachable a b := by
    change ((Q.graph.deleteEdges {s(c, d)}).deleteEdges {s(a, b)}).Reachable a b
    rw [deleteEdges_deleteEdges, Set.union_comm, Set.singleton_union]
    exact hconn a b
  obtain ⟨o, w, hw, hew⟩ :=
    adj_and_reachable_delete_edges_iff_exists_cycle.mp ⟨habJ, hreach⟩
  have hle : J ≤ Q.graph := deleteEdges_le _
  let γ := w.mapLe hle
  have hγ : γ.IsCycle := hw.mapLe hle
  have habγ : s(a, b) ∈ γ.edges := by
    simpa only [γ, Walk.edges_mapLe_eq_edges] using hew
  have hcdγ : s(c, d) ∉ γ.edges := by
    intro he
    have hwcd : s(c, d) ∈ w.edges := by simpa only [γ, Walk.edges_mapLe_eq_edges] using he
    have hadj : J.Adj c d := J.mem_edgeSet.mp (w.edges_subset_edgeSet hwcd)
    exact (deleteEdges_adj.mp hadj).2 (Set.mem_singleton _)
  have hcd_edge : s(c, d) ∈ Q.graph.edgeSet := Q.graph.mem_edgeSet.mpr hcd
  obtain ⟨p, hp, hpv, -⟩ := exists_regular_point_arcOf Q hcd_edge
  have hpγ := common_frontier_subset_walkTrace_of_shared_edge Q γ hγ habγ hF hH hFH
    habFaces (hcdFaces hp)
  have hpv' : p ∉ Set.range Q.embedding.pos := by
    rintro ⟨v, hv⟩
    exact hpv v hv.symm
  obtain ⟨x, y, hxy, hpxy, -, -, hexy⟩ :=
    exists_edge_of_mem_walkTrace_edges Q.embedding γ hpγ hpv'
  by_cases hEq : s(c, d) = s(x, y)
  · exact hcdγ (hEq.symm ▸ hexy)
  · have hpxy' : p ∈ Q.embedding.arcOf s(x, y) := by
      rw [arcOf_eq Q.embedding hxy]
      exact hpxy
    obtain ⟨v, -, -, hv⟩ := arcOf_inter_arcOf Q.embedding hcd_edge
      (γ.edges_subset_edgeSet hexy) hEq hp hpxy'
    exact hpv v hv

/-- The two primal edges corresponding to parallel dual edges bound a finite component
when each primal edge is a non-bridge. -/
theorem exists_finite_two_edge_cut_side_of_shared_faces {V : Type*}
    (Q : UCPlanar.PeriodicPlaneGraph V) {a b c d : V}
    (hab : Q.graph.Adj a b) (hcd : Q.graph.Adj c d) (hne : s(a, b) ≠ s(c, d))
    (hab' : ¬ Q.graph.IsBridge s(a, b)) (hcd' : ¬ Q.graph.IsBridge s(c, d))
    {F H : Set UCPlanar.Plane} (hF : Q.embedding.IsFace F) (hH : Q.embedding.IsFace H)
    (hFH : F ≠ H) (habFaces : Q.embedding.arcOf s(a, b) ⊆ frontier F ∩ frontier H)
    (hcdFaces : Q.embedding.arcOf s(c, d) ⊆ frontier F ∩ frontier H) :
    let G := Q.graph.deleteEdges {s(a, b), s(c, d)}
    ∃ C : G.ConnectedComponent, C.supp.Finite ∧
      (∀ x ∈ C.supp, ∀ y ∉ C.supp, Q.graph.Adj x y →
        s(x, y) = s(a, b) ∨ s(x, y) = s(c, d)) ∧
      (∃ x ∈ C.supp, ∃ y ∉ C.supp, s(x, y) = s(a, b)) ∧
      (∃ x ∈ C.supp, ∃ y ∉ C.supp, s(x, y) = s(c, d)) :=
  Q.toPeriodicGraph.exists_finite_two_edge_cut_side hab' hcd'
    (not_connected_deleteEdges_of_shared_faces Q hab hcd hne hF hH hFH habFaces hcdFaces)

end UCPlanar.Support
