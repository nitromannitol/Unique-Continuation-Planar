import UCPlanar.Support.PeriodicEdgeDeletion

/-!
# Bridge deletion in a periodic graph

A bridge separates a connected periodic graph into two components, one finite and
attached to the rest of the graph at the opposite endpoint of the bridge.
-/

open scoped Classical

namespace UCPlanar.PeriodicGraph

/-- Deleting a bridge leaves precisely its endpoint components. -/
theorem bridge_deleteEdges_components {V : Type*} (P : PeriodicGraph V)
    {a b : V} (hab : P.graph.Adj a b) (hbridge : P.graph.IsBridge s(a, b)) :
    let H := P.graph.deleteEdges {s(a, b)}
    H.connectedComponentMk a ≠ H.connectedComponentMk b ∧
      ∀ C : H.ConnectedComponent, C = H.connectedComponentMk a ∨
        C = H.connectedComponentMk b := by
  classical
  dsimp only
  constructor
  · intro h
    exact (SimpleGraph.isBridge_iff.mp hbridge) (SimpleGraph.ConnectedComponent.exact h)
  · intro C
    induction C using SimpleGraph.ConnectedComponent.ind with
    | h w =>
      obtain ⟨p, hp⟩ := P.connected.exists_isPath w a
      by_cases he : s(a, b) ∈ p.edges
      · have hb := p.snd_mem_support_of_mem_edges he
        let q := p.takeUntil b hb
        have ha := SimpleGraph.Walk.endpoint_notMem_support_takeUntil hp hb hab.ne
        have heq : s(a, b) ∉ q.edges := fun h => ha (q.fst_mem_support_of_mem_edges h)
        right
        apply SimpleGraph.ConnectedComponent.sound
        exact ⟨q.toDeleteEdges {s(a, b)} (by grind)⟩
      · left
        apply SimpleGraph.ConnectedComponent.sound
        exact ⟨p.toDeleteEdges {s(a, b)} (by grind)⟩

/-- One component of a deleted bridge is finite, with the other endpoint as its sole exit. -/
theorem exists_finite_bridge_side {V : Type*} (P : PeriodicGraph V) {a b : V}
    (hab : P.graph.Adj a b) (hbridge : P.graph.IsBridge s(a, b)) :
    let H := P.graph.deleteEdges {s(a, b)}
    ∃ (i t : V) (K : Finset V), s(i, t) = s(a, b) ∧
      (K : Set V) = (H.connectedComponentMk i).supp ∧ i ∈ K ∧ t ∉ K ∧
      (∀ x ∈ K, ∀ y, P.graph.Adj x y → y ∉ K → s(x, y) = s(a, b)) ∧
      ∀ x ∈ K, ∀ y, P.graph.Adj x y → y ∉ K → y = t := by
  classical
  dsimp only
  let H := P.graph.deleteEdges {s(a, b)}
  have hne := (bridge_deleteEdges_components P hab hbridge).1
  have hunique : ∃! C : H.ConnectedComponent, C.supp.Infinite := by
    have h := P.existsUnique_infinite_component_deleteEdges ({s(a, b)} : Finset (Sym2 V))
    rw [Finset.coe_singleton] at h
    exact h
  obtain ⟨C, _, hunique⟩ := hunique
  have hfinite : (H.connectedComponentMk a).supp.Finite ∨
      (H.connectedComponentMk b).supp.Finite := by
    by_contra h
    push Not at h
    have ha : (H.connectedComponentMk a).supp.Infinite := h.1
    have hb : (H.connectedComponentMk b).supp.Infinite := h.2
    exact hne ((hunique _ ha).trans (hunique _ hb).symm)
  have hside : ∀ (i t : V), (H.connectedComponentMk i).supp.Finite →
      H.connectedComponentMk i ≠ H.connectedComponentMk t → s(i, t) = s(a, b) →
      ∃ K : Finset V, (K : Set V) = (H.connectedComponentMk i).supp ∧ i ∈ K ∧
        t ∉ K ∧
        (∀ x ∈ K, ∀ y, P.graph.Adj x y → y ∉ K → s(x, y) = s(a, b)) ∧
        ∀ x ∈ K, ∀ y, P.graph.Adj x y → y ∉ K → y = t := by
    intro i t hfin hneit heq
    let K := hfin.toFinset
    have hK : (K : Set V) = (H.connectedComponentMk i).supp := hfin.coe_toFinset
    refine ⟨K, hK, ?_, ?_, ?_, ?_⟩
    · change i ∈ (K : Set V)
      rw [hK]
      rfl
    · intro ht
      have ht' : t ∈ (H.connectedComponentMk i).supp := hK ▸ ht
      exact hneit ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp ht').symm
    · intro x hx y hxy hy
      have hx' : x ∈ (H.connectedComponentMk i).supp := hK ▸ hx
      have hy' : y ∉ (H.connectedComponentMk i).supp :=
        fun hy' => hy (hfin.mem_toFinset.mpr hy')
      by_contra he
      have hxy' : H.Adj x y := SimpleGraph.deleteEdges_adj.mpr ⟨hxy, by simpa using he⟩
      exact hy' ((SimpleGraph.ConnectedComponent.mem_supp_congr_adj _ hxy').mp hx')
    · intro x hx y hxy hy
      have hx' : x ∈ (H.connectedComponentMk i).supp := hK ▸ hx
      have he : s(x, y) = s(a, b) := by
        by_contra he
        have hxy' : H.Adj x y := SimpleGraph.deleteEdges_adj.mpr ⟨hxy, by simpa using he⟩
        have hy' := (SimpleGraph.ConnectedComponent.mem_supp_congr_adj _ hxy').mp hx'
        exact hy (hfin.mem_toFinset.mpr hy')
      have he' : s(x, y) = s(i, t) := he.trans heq.symm
      rcases Sym2.eq_iff.mp he' with ⟨rfl, rfl⟩ | ⟨hxt, _⟩
      · rfl
      · subst x
        exact (hneit ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp hx').symm).elim
  rcases hfinite with ha | hb
  · obtain ⟨K, hK⟩ := hside a b ha hne rfl
    exact ⟨a, b, K, rfl, hK⟩
  · obtain ⟨K, hK⟩ := hside b a hb hne.symm Sym2.eq_swap
    exact ⟨b, a, K, Sym2.eq_swap, hK⟩

end UCPlanar.PeriodicGraph
