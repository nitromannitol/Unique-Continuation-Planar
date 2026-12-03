import UCPlanar.Support.PeriodicBridge
import UCPlanar.Support.PlanarMetric

/-!
# Distance between the edges of a minimal two-edge cut

A periodic graph has bounded detours around the non-bridges. In a minimal
two-edge cut every such detour around either edge uses the other edge.
-/

namespace UCPlanar.PeriodicGraph

open SimpleGraph

/-- One graph-dependent radius contains both endpoints of the second cut edge,
as measured from the first endpoint of the first cut edge. -/
theorem exists_uniform_dist_of_two_edge_cut {V : Type*} (P : PeriodicGraph V) :
    ∃ R : ℕ, ∀ {a b c d : V}, P.graph.Adj a b →
      ¬ P.graph.IsBridge s(a, b) → ¬ P.graph.IsBridge s(c, d) →
      ¬ (P.graph.deleteEdges {s(a, b), s(c, d)}).Connected →
      P.graph.dist a c ≤ R ∧ P.graph.dist a d ≤ R := by
  classical
  obtain ⟨o⟩ := P.connected.nonempty
  let len := fun v : V => fun w : V => (P.graph.deleteEdges {s(v, w)}).dist v w
  let R := (P.baseReps o).sup fun v => (P.graph.neighborFinset v).sup (len v)
  refine ⟨R, ?_⟩
  intro a b c d hab hab' hcd' hsep
  obtain ⟨v, hv, w, hw, z, rfl, rfl⟩ := P.exists_shift_base_neighbor o hab
  let e := s(P.shift z v, P.shift z w)
  let f := s(c, d)
  let J := P.graph.deleteEdges {e}
  have hJ : J.Reachable (P.shift z v) (P.shift z w) :=
    not_not.mp (by simpa only [J, e, isBridge_iff] using hab')
  let φ := P.shiftDeleteEdgeIso z v w
  have hbase : (P.graph.deleteEdges {s(v, w)}).Reachable v w :=
    (SimpleGraph.Iso.reachable_iff (φ := φ)).mp hJ
  obtain ⟨p, hp⟩ := hbase.exists_walk_length_eq_dist
  let q : J.Walk (P.shift z v) (P.shift z w) := p.map φ.toHom
  have hdetour : ¬ (J.deleteEdges {f}).Reachable (P.shift z v) (P.shift z w) := by
    intro hreach
    have hreach' : ((P.graph.deleteEdges {f}).deleteEdges {e}).Reachable
        (P.shift z v) (P.shift z w) := by
      rw [deleteEdges_deleteEdges, Set.union_comm, ← deleteEdges_deleteEdges]
      exact hreach
    have hnbridge : ¬ (P.graph.deleteEdges {f}).IsBridge
        s(P.shift z v, P.shift z w) :=
      not_not.mpr hreach'
    have hconn := P.connected.connected_delete_edge_of_not_isBridge hcd'
    have hconn' := hconn.connected_delete_edge_of_not_isBridge hnbridge
    apply hsep
    change (P.graph.deleteEdges {e, f}).Connected
    rw [← Set.singleton_union, Set.union_comm, ← deleteEdges_deleteEdges]
    exact hconn'
  have hmem : f ∈ q.edges := q.mem_edges_of_not_reachable_deleteEdges hdetour
  let q' := q.mapLe (G' := P.graph) (deleteEdges_le _)
  have hmem' : s(c, d) ∈ q'.edges := by
    simpa only [q', Walk.edges_mapLe_eq_edges] using hmem
  have hlen : q'.length = len v w := by
    calc
      q'.length = q.length := Walk.length_map (Hom.ofLE (deleteEdges_le _)) q
      _ = p.length := Walk.length_map φ.toHom p
      _ = len v w := hp
  have hR₁ := Finset.le_sup (f := len v) hw
  have hR₂ := Finset.le_sup
    (f := fun v => (P.graph.neighborFinset v).sup (len v)) hv
  have hR : q'.length ≤ R := hlen.le.trans (hR₁.trans hR₂)
  exact ⟨(UCPlanar.Support.dist_le_length_of_mem_support q'
      (q'.fst_mem_support_of_mem_edges hmem')).trans hR,
    (UCPlanar.Support.dist_le_length_of_mem_support q'
      (q'.snd_mem_support_of_mem_edges hmem')).trans hR⟩

end UCPlanar.PeriodicGraph
