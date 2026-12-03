import UCPlanar.Support.PeriodicOneEnd
import UCPlanar.Support.ZeroVolume

/-!
# Uniform bounds for finite components after edge deletion

A finite vertex set determines a finite box containing every finite component that arises
when edges with endpoints in that set are deleted.
-/

open scoped Classical

namespace UCPlanar.PeriodicGraph

/-- Finite components after deleting edges supported on `F` lie in a common finite set. -/
theorem exists_finite_component_deleteEdges_subset {V : Type*} (P : PeriodicGraph V)
    (F : Finset V) :
    ∃ B : Finset V, ∀ (A : Finset (Sym2 V)),
      (∀ e ∈ A, ∀ x ∈ e, x ∈ F) →
      ∀ C : (P.graph.deleteEdges (A : Set (Sym2 V))).ConnectedComponent,
        C.supp.Finite → C.supp ⊆ (B : Set V) := by
  obtain ⟨B, _, hreach⟩ := P.exists_boxSet_complement_reachable F
  refine ⟨B, ?_⟩
  intro A hA C hfinite x hxC
  let G := P.graph.deleteEdges (A : Set (Sym2 V))
  let f : P.graph.induce {v | v ∉ F} →g G :=
    ⟨Subtype.val, by
      intro u v huv
      refine SimpleGraph.deleteEdges_adj.mpr ⟨SimpleGraph.induce_adj.mp huv, ?_⟩
      intro hdel
      exact u.property (hA _ hdel _ (Sym2.mem_mk_left _ _))⟩
  haveI : Infinite V := UCPlanar.Support.infinite_of_periodic P
  have hinfinite : (B : Set V)ᶜ.Infinite := B.finite_toSet.infinite_compl
  by_contra hxB
  apply hinfinite
  apply hfinite.subset
  intro y hy
  obtain ⟨hyF, hxF, hyx⟩ := hreach y hy x hxB
  exact (C.mem_supp_iff y).mpr
    ((SimpleGraph.ConnectedComponent.sound (hyx.map f)).trans ((C.mem_supp_iff x).mp hxC))

end UCPlanar.PeriodicGraph
