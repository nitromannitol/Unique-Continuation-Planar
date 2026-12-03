import UCPlanar.Support.PeriodicTwoEdgeRemainder

/-!
# Finite attachments to retained vertices

Only finitely many maximal finite two-edge sides are adjacent to a retained vertex.
-/

namespace UCPlanar.PeriodicGraph

variable {V : Type*} (P : PeriodicGraph V)

/-- A retained vertex is adjacent to only finitely many maximal finite two-edge sides. -/
theorem finite_maximalFiniteTwoEdgeSides_adjacent (hP : P.graph.IsEdgeConnected 2)
    (u : P.TwoEdgeRemainder) :
    {S : Finset V | S ∈ P.maximalFiniteTwoEdgeSides ∧
      ∃ x ∈ S, P.graph.Adj x u.val}.Finite := by
  classical
  let F := {S : Finset V | S ∈ P.maximalFiniteTwoEdgeSides ∧
    ∃ x ∈ S, P.graph.Adj x u.val}
  let f (S : F) : P.graph.neighborSet u.val :=
    ⟨Classical.choose S.property.2, (Classical.choose_spec S.property.2).2.symm⟩
  apply Set.finite_coe_iff.mp
  apply Finite.of_injective f
  intro S T h
  apply Subtype.ext
  by_contra hne
  have hd := (P.disjoint_nonadj_of_mem_maximalFiniteTwoEdgeSides hP
    S.property.1 T.property.1 hne).1
  have hxS := (Classical.choose_spec S.property.2).1
  have hxT := (Classical.choose_spec T.property.2).1
  have heq : Classical.choose S.property.2 = Classical.choose T.property.2 :=
    congrArg Subtype.val h
  exact Finset.disjoint_left.mp hd hxS (heq ▸ hxT)

end UCPlanar.PeriodicGraph
