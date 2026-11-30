import UCPlanar.Support.PeriodicOneEnd
import UCPlanar.Support.ZeroVolume

/-!
# Finite edge deletion in a periodic graph

Deleting finitely many edges from a connected rank-two periodic graph leaves a unique
infinite connected component.
-/

open scoped Classical

namespace UCPlanar.PeriodicGraph

/-- A finite edge deletion in a periodic graph has exactly one infinite connected component. -/
theorem existsUnique_infinite_component_deleteEdges {V : Type*} (P : PeriodicGraph V)
    (A : Finset (Sym2 V)) :
    ∃! C : (P.graph.deleteEdges (A : Set (Sym2 V))).ConnectedComponent, C.supp.Infinite := by
  let G := P.graph.deleteEdges (A : Set (Sym2 V))
  let F := A.biUnion Sym2.toFinset
  let f : P.graph.induce {v | v ∉ F} →g G :=
    ⟨Subtype.val, by
      intro x y hxy
      refine SimpleGraph.deleteEdges_adj.mpr ⟨SimpleGraph.induce_adj.mp hxy, ?_⟩
      intro hA
      exact x.property (Finset.mem_biUnion.mpr
        ⟨s(x.val, y.val), hA, Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _)⟩)⟩
  obtain ⟨B, _, hreach⟩ := P.exists_boxSet_complement_reachable F
  haveI : Infinite V := UCPlanar.Support.infinite_of_periodic P
  have hinfinite : (B : Set V)ᶜ.Infinite := B.finite_toSet.infinite_compl
  obtain ⟨o, ho⟩ := hinfinite.nonempty
  let C := G.connectedComponentMk o
  have hC : (B : Set V)ᶜ ⊆ C.supp := by
    intro x hx
    obtain ⟨hxF, hoF, hxo⟩ := hreach x hx o ho
    exact (C.mem_supp_iff x).mpr (SimpleGraph.ConnectedComponent.sound (hxo.map f))
  refine ⟨C, hinfinite.mono hC, ?_⟩
  intro D hD
  have hout : ∃ x ∈ D.supp, x ∉ B := by
    by_contra h
    apply hD
    exact B.finite_toSet.subset fun x hx => by
      by_contra hxB
      exact h ⟨x, hx, hxB⟩
  obtain ⟨x, hxD, hxB⟩ := hout
  exact ((D.mem_supp_iff x).mp hxD).symm.trans ((C.mem_supp_iff x).mp (hC hxB))

end UCPlanar.PeriodicGraph
