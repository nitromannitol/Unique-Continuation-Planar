import UCPlanar.Support.PeriodicCutCard
import UCPlanar.Support.FiniteTwoEdgeComponent

/-!
# Uniform bounds for finite sides of two-edge cuts

In a 2-edge-connected periodic graph, finite vertex sets with exactly two
boundary edges have uniformly bounded cardinality.
-/

namespace UCPlanar.PeriodicGraph

open SimpleGraph UCPlanar.Support

/-- Finite sets with exactly two boundary edges have uniformly bounded size. -/
theorem exists_uniform_card_of_finiteEdgeBoundary_eq_two {V : Type*} (P : PeriodicGraph V)
    (hP : P.graph.IsEdgeConnected 2) :
    ∃ N : ℕ, ∀ S : Finset V, (finiteEdgeBoundary P.graph S).card = 2 → S.card ≤ N := by
  classical
  obtain ⟨N, hN⟩ := P.exists_uniform_finite_two_edge_component_card
  refine ⟨N, ?_⟩
  intro S hS
  obtain ⟨e, f, _, hpair⟩ := Finset.card_eq_two.mp hS
  induction e using Sym2.inductionOn with
  | _ a b =>
    induction f using Sym2.inductionOn with
    | _ c d =>
      have he : s(a, b) ∈ finiteEdgeBoundary P.graph S := by rw [hpair]; simp
      obtain ⟨hab, habS⟩ := (mem_finiteEdgeBoundary P.graph S a b).mp he
      have hbridge (u v : V) : ¬ P.graph.IsBridge s(u, v) := by
        rw [SimpleGraph.isBridge_iff]
        exact fun h => h ((SimpleGraph.isEdgeConnected_two.mp hP s(u, v)) u v)
      have hset : (finiteEdgeBoundary P.graph S : Set (Sym2 V)) =
          {s(a, b), s(c, d)} := by rw [hpair, Finset.coe_pair]
      obtain ⟨x, y, hx, hy⟩ : ∃ x y, x ∈ S ∧ y ∉ S := by
        rcases habS with ⟨ha, hb⟩ | ⟨hb, ha⟩
        · exact ⟨a, b, ha, hb⟩
        · exact ⟨b, a, hb, ha⟩
      have hsep : ¬ (P.graph.deleteEdges {s(a, b), s(c, d)}).Connected := by
        intro hconn
        apply not_reachable_deleteEdges_finiteEdgeBoundary P.graph S hx hy
        rw [hset]
        exact hconn.preconnected x y
      have hsupp := connectedComponentMk_supp_deleteEdges_finiteEdgeBoundary P.graph hP S hS hx
      rw [hset] at hsupp
      have hfin : ((P.graph.deleteEdges {s(a, b), s(c, d)}).connectedComponentMk x).supp.Finite := by
        rw [hsupp]
        exact S.finite_toSet
      have hbound := hN hab (hbridge a b) (hbridge c d) hsep _ hfin
      rw [hsupp, Set.ncard_coe_finset] at hbound
      exact hbound

end UCPlanar.PeriodicGraph
