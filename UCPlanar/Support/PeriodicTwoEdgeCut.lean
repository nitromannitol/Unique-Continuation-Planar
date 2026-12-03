import UCPlanar.Support.PeriodicEdgeDeletion

/-!
# Two-edge cuts of a periodic graph

A minimal two-edge cut in a connected rank-two periodic graph bounds a finite component
whose only attachments to the rest of the graph are the two cut edges.
-/

namespace UCPlanar.PeriodicGraph

open SimpleGraph

private theorem exists_crossing_edge {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) {S : Set V} {x y : V} (hx : x ∈ S) (hy : y ∉ S) :
    ∃ u ∈ S, ∃ v ∉ S, G.Adj u v := by
  by_contra! h
  have hp := hG x y
  rw [reachable_eq_reflTransGen] at hp
  exact hy (by
    clear hy
    induction hp with
    | refl => exact hx
    | tail _ hAdj ih =>
        by_contra hv
        exact h _ ih _ hv hAdj)

/-- If deleting two non-bridge edges disconnects a periodic graph, there is
a finite component of the deleted graph with exactly those two edges crossing to
its complement. Each crossing edge is witnessed with its endpoint in the component first. -/
theorem exists_finite_two_edge_cut_side {V : Type*} (P : PeriodicGraph V)
    {a b c d : V} (hab' : ¬ P.graph.IsBridge s(a, b))
    (hcd' : ¬ P.graph.IsBridge s(c, d))
    (hsplit : ¬ (P.graph.deleteEdges {s(a, b), s(c, d)}).Connected) :
    let H := P.graph.deleteEdges {s(a, b), s(c, d)}
    ∃ C : H.ConnectedComponent, C.supp.Finite ∧
      (∀ x ∈ C.supp, ∀ y ∉ C.supp, P.graph.Adj x y →
        s(x, y) = s(a, b) ∨ s(x, y) = s(c, d)) ∧
      (∃ x ∈ C.supp, ∃ y ∉ C.supp, s(x, y) = s(a, b)) ∧
      (∃ x ∈ C.supp, ∃ y ∉ C.supp, s(x, y) = s(c, d)) := by
  classical
  dsimp only
  let H := P.graph.deleteEdges {s(a, b), s(c, d)}
  have hdelete :
      (P.graph.deleteEdges {s(a, b)}).deleteEdges {s(c, d)} = H := by
    rw [deleteEdges_deleteEdges, Set.singleton_union]
  have hsep : H.connectedComponentMk c ≠ H.connectedComponentMk d := by
    intro heq
    have hreach : H.Reachable c d := ConnectedComponent.exact heq
    have hnbridge : ¬ (P.graph.deleteEdges {s(a, b)}).IsBridge s(c, d) := by
      rw [isBridge_iff, hdelete]
      exact not_not.mpr hreach
    have hconn := P.connected.connected_delete_edge_of_not_isBridge hab'
    apply hsplit
    change H.Connected
    rw [← hdelete]
    exact hconn.connected_delete_edge_of_not_isBridge hnbridge
  have hunique : ∃! C : H.ConnectedComponent, C.supp.Infinite := by
    have hpair : ((↑({s(a, b), s(c, d)} : Finset (Sym2 V)) : Set (Sym2 V))) =
        {s(a, b), s(c, d)} := Finset.coe_pair
    have h := P.existsUnique_infinite_component_deleteEdges
      ({s(a, b), s(c, d)} : Finset (Sym2 V))
    rw [hpair] at h
    exact h
  obtain ⟨I, _, hI⟩ := hunique
  have hfinite : (H.connectedComponentMk c).supp.Finite ∨
      (H.connectedComponentMk d).supp.Finite := by
    by_contra! hinf
    exact hsep ((hI _ hinf.1).trans (hI _ hinf.2).symm)
  have finish (C : H.ConnectedComponent) (hfinite : C.supp.Finite)
      {u v : V} (hu : u ∈ C.supp) (hv : v ∉ C.supp) :
      C.supp.Finite ∧
        (∀ x ∈ C.supp, ∀ y ∉ C.supp, P.graph.Adj x y →
          s(x, y) = s(a, b) ∨ s(x, y) = s(c, d)) ∧
        (∃ x ∈ C.supp, ∃ y ∉ C.supp, s(x, y) = s(a, b)) ∧
        (∃ x ∈ C.supp, ∃ y ∉ C.supp, s(x, y) = s(c, d)) := by
    have hcross (x : V) (hx : x ∈ C.supp) (y : V) (hy : y ∉ C.supp)
        (hxy : P.graph.Adj x y) :
        s(x, y) = s(a, b) ∨ s(x, y) = s(c, d) := by
      by_contra! h
      have hadj : H.Adj x y := deleteEdges_adj.mpr ⟨hxy, by
        simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] using h⟩
      exact hy ((C.mem_supp_congr_adj hadj).mp hx)
    obtain ⟨x, hx, y, hy, hxy⟩ := exists_crossing_edge
      (P.connected.connected_delete_edge_of_not_isBridge hcd') hu hv
    obtain ⟨r, hr, t, ht, hrt⟩ := exists_crossing_edge
      (P.connected.connected_delete_edge_of_not_isBridge hab') hu hv
    obtain ⟨hxyG, hxy'⟩ := deleteEdges_adj.mp hxy
    obtain ⟨hrtG, hrt'⟩ := deleteEdges_adj.mp hrt
    exact ⟨hfinite, hcross,
      ⟨x, hx, y, hy, (hcross x hx y hy hxyG).resolve_right
        (fun h => hxy' (Set.mem_singleton_iff.mpr h))⟩,
      ⟨r, hr, t, ht, (hcross r hr t ht hrtG).resolve_left
        (fun h => hrt' (Set.mem_singleton_iff.mpr h))⟩⟩
  rcases hfinite with hc | hd
  · exact ⟨H.connectedComponentMk c, finish _ hc (u := c) (v := d) rfl
      (fun h => hsep ((ConnectedComponent.mem_supp_iff _ _).mp h).symm)⟩
  · exact ⟨H.connectedComponentMk d, finish _ hd (u := d) (v := c) rfl
      (fun h => hsep ((ConnectedComponent.mem_supp_iff _ _).mp h))⟩

end UCPlanar.PeriodicGraph
