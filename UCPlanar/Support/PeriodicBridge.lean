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
    have hcross : ∀ x ∈ K, ∀ y, P.graph.Adj x y → y ∉ K → s(x, y) = s(a, b) := by
      intro x hx y hxy hy
      have hx' : x ∈ (H.connectedComponentMk i).supp := hK ▸ hx
      have hy' : y ∉ (H.connectedComponentMk i).supp :=
        fun hy' => hy (hfin.mem_toFinset.mpr hy')
      by_contra he
      have hxy' : H.Adj x y := SimpleGraph.deleteEdges_adj.mpr ⟨hxy, by simpa using he⟩
      exact hy' ((SimpleGraph.ConnectedComponent.mem_supp_congr_adj _ hxy').mp hx')
    refine ⟨K, hK, ?_, ?_, hcross, ?_⟩
    · change i ∈ (K : Set V)
      rw [hK]
      rfl
    · intro ht
      have ht' : t ∈ (H.connectedComponentMk i).supp := hK ▸ ht
      exact hneit ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp ht').symm
    · intro x hx y hxy hy
      have hx' : x ∈ (H.connectedComponentMk i).supp := hK ▸ hx
      have he' : s(x, y) = s(i, t) := (hcross x hx y hxy hy).trans heq.symm
      rcases Sym2.eq_iff.mp he' with ⟨rfl, rfl⟩ | ⟨hxt, _⟩
      · rfl
      · subst x
        exact (hneit ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp hx').symm).elim
  rcases hfinite with ha | hb
  · obtain ⟨K, hK⟩ := hside a b ha hne rfl
    exact ⟨a, b, K, rfl, hK⟩
  · obtain ⟨K, hK⟩ := hside b a hb hne.symm Sym2.eq_swap
    exact ⟨b, a, K, Sym2.eq_swap, hK⟩

/-- Every oriented edge is a translate of an edge adjacent to a base representative. -/
theorem exists_shift_base_neighbor {V : Type*} (P : PeriodicGraph V) (o : V)
    {x y : V} (hxy : P.graph.Adj x y) :
    ∃ v ∈ P.baseReps o, ∃ w ∈ P.graph.neighborFinset v,
      ∃ a : LatticeProb.Site 2, P.shift a v = x ∧ P.shift a w = y := by
  classical
  obtain ⟨v, hv, a, ha⟩ := P.covers_baseReps o x
  have hy : y ∈ P.graph.neighborFinset (P.shift a v) := by
    rw [ha, SimpleGraph.mem_neighborFinset]
    exact hxy
  rw [P.neighborFinset_shift] at hy
  obtain ⟨w, hw, haw⟩ := Finset.mem_image.mp hy
  exact ⟨v, hv, w, hw, a, ha, haw⟩

/-- Shifting the endpoints gives an isomorphism of the singleton-deleted graphs. -/
noncomputable def shiftDeleteEdgeIso {V : Type*} (P : PeriodicGraph V)
    (a : LatticeProb.Site 2) (v w : V) :
    P.graph.deleteEdges {s(v, w)} ≃g
      P.graph.deleteEdges {s(P.shift a v, P.shift a w)} where
  toEquiv :=
    { toFun := P.shift a
      invFun := P.shift (-a)
      left_inv := fun x => by rw [← P.shift_add, neg_add_cancel, P.shift_zero]
      right_inv := fun x => by rw [← P.shift_add, add_neg_cancel, P.shift_zero] }
  map_rel_iff' := by
    intro x y
    change (P.graph.deleteEdges {s(P.shift a v, P.shift a w)}).Adj
      (P.shift a x) (P.shift a y) ↔ (P.graph.deleteEdges {s(v, w)}).Adj x y
    simp only [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, P.shift_adj,
      Sym2.eq_iff, (P.shift_injective a).eq_iff]

/-- A shift sends the support of an endpoint component to the corresponding support. -/
theorem shift_deleteEdge_component_supp {V : Type*} (P : PeriodicGraph V)
    (a : LatticeProb.Site 2) (v w u : V) :
    ((P.graph.deleteEdges {s(P.shift a v, P.shift a w)}).connectedComponentMk
      (P.shift a u)).supp =
    P.shift a '' ((P.graph.deleteEdges {s(v, w)}).connectedComponentMk u).supp := by
  let e := P.shiftDeleteEdgeIso a v w
  have hm : ∀ x, P.shift a x ∈
      ((P.graph.deleteEdges {s(P.shift a v, P.shift a w)}).connectedComponentMk
        (P.shift a u)).supp ↔
      x ∈ ((P.graph.deleteEdges {s(v, w)}).connectedComponentMk u).supp := by
    intro x
    simp only [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
    exact SimpleGraph.Iso.reachable_iff (φ := e)
  ext x
  obtain ⟨y, rfl⟩ : ∃ y, P.shift a y = x :=
    ⟨P.shift (-a) x, by rw [← P.shift_add, add_neg_cancel, P.shift_zero]⟩
  constructor
  · intro hx
    exact ⟨y, (hm y).mp hx, rfl⟩
  · rintro ⟨z, hz, hzy⟩
    have : z = y := P.shift_injective a hzy
    subst z
    exact (hm y).mpr hz

/-- Finite components cut off by bridges have uniformly bounded cardinality. -/
theorem exists_uniform_finite_bridge_component_card {V : Type*} (P : PeriodicGraph V) :
    ∃ N : ℕ, ∀ (x y : V), P.graph.Adj x y → P.graph.IsBridge s(x, y) →
      ∀ C : (P.graph.deleteEdges {s(x, y)}).ConnectedComponent,
        C.supp.Finite → C.supp.ncard ≤ N := by
  classical
  obtain ⟨o⟩ := P.connected.nonempty
  let f : V → V → V → ℕ := fun v w u =>
    if h : ((P.graph.deleteEdges {s(v, w)}).connectedComponentMk u).supp.Finite then
      h.toFinset.card else 0
  let N := (P.baseReps o).sup fun v => (P.graph.neighborFinset v).sup fun w =>
    max (f v w v) (f v w w)
  refine ⟨N, ?_⟩
  intro x y hxy hbridge C hfinite
  obtain ⟨v, hv, w, hw, a, rfl, rfl⟩ := P.exists_shift_base_neighbor o hxy
  have hbound (u : V) (hu : u = v ∨ u = w)
      (hfin : ((P.graph.deleteEdges {s(P.shift a v, P.shift a w)}).connectedComponentMk
        (P.shift a u)).supp.Finite) :
      ((P.graph.deleteEdges {s(P.shift a v, P.shift a w)}).connectedComponentMk
        (P.shift a u)).supp.ncard ≤ N := by
    have hs : ((P.graph.deleteEdges {s(v, w)}).connectedComponentMk u).supp.Finite := by
      apply Set.Finite.of_finite_image _ (P.shift_injective a).injOn
      rw [← P.shift_deleteEdge_component_supp a v w u]
      exact hfin
    have hc : ((P.graph.deleteEdges {s(P.shift a v, P.shift a w)}).connectedComponentMk
        (P.shift a u)).supp.ncard = f v w u := by
      rw [P.shift_deleteEdge_component_supp, Set.ncard_image_of_injective _
        (P.shift_injective a), Set.ncard_eq_toFinset_card _ hs]
      simp only [f, dif_pos hs]
    have hle : f v w u ≤ max (f v w v) (f v w w) := by
      rcases hu with rfl | rfl
      · exact le_max_left _ _
      · exact le_max_right _ _
    rw [hc]
    have h₁ : max (f v w v) (f v w w) ≤
        (P.graph.neighborFinset v).sup (fun z => max (f v z v) (f v z z)) :=
      Finset.le_sup (f := fun z => max (f v z v) (f v z z)) hw
    have h₂ : (P.graph.neighborFinset v).sup (fun z => max (f v z v) (f v z z)) ≤ N :=
      Finset.le_sup (f := fun q => (P.graph.neighborFinset q).sup
        (fun z => max (f q z q) (f q z z))) hv
    exact hle.trans (h₁.trans h₂)
  rcases (P.bridge_deleteEdges_components hxy hbridge).2 C with hC | hC
  · subst C
    exact hbound v (Or.inl rfl) hfinite
  · subst C
    exact hbound w (Or.inr rfl) hfinite

end UCPlanar.PeriodicGraph
