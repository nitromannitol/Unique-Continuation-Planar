import UCPlanar.Support.PeriodicTwoEdgeReductionGraph

/-!
# Connectivity of the two-edge reduction

Replacing each maximal finite two-edge side by edges between its exits preserves
connectivity.
-/

namespace UCPlanar.PeriodicGraph

open UCPlanar.Support

variable {V : Type*} (P : PeriodicGraph V)

/-- The graph obtained by reducing maximal finite two-edge sides is connected. -/
theorem twoEdgeReductionGraph_connected (hP : P.graph.IsEdgeConnected 2) :
    P.twoEdgeReductionGraph.Connected := by
  classical
  have hexit (S : Finset V) (hS : S ∈ P.maximalFiniteTwoEdgeSides) :
      ∃ v : P.TwoEdgeRemainder, ∃ u ∈ S, P.graph.Adj u v.val := by
    obtain ⟨e, he⟩ := Finset.card_pos.mp (by rw [hS.1]; decide :
      0 < (finiteEdgeBoundary P.graph S).card)
    have hcross (u v : V) (hu : u ∈ S) (hv : v ∉ S) (huv : P.graph.Adj u v) :
        ∃ v : P.TwoEdgeRemainder, ∃ u ∈ S, P.graph.Adj u v.val := by
      have hvr : v ∈ P.twoEdgeRemainder := by
        intro T hT hvT
        have hne : S ≠ T := fun h => hv (h.symm ▸ hvT)
        exact (P.disjoint_nonadj_of_mem_maximalFiniteTwoEdgeSides hP hS hT hne).2
          u hu v hvT huv
      exact ⟨⟨v, hvr⟩, u, hu, huv⟩
    induction e using Sym2.inductionOn with
    | _ u v =>
      obtain ⟨huv, h⟩ := (mem_finiteEdgeBoundary P.graph S u v).mp he
      rcases h with ⟨hu, hv⟩ | ⟨hv, hu⟩
      · exact hcross u v hu hv huv
      · exact hcross v u hv hu huv.symm
  let exit : ∀ S : {S // S ∈ P.maximalFiniteTwoEdgeSides}, P.TwoEdgeRemainder :=
    fun S => Classical.choose (hexit S.val S.property)
  have hexit_spec (S : {S // S ∈ P.maximalFiniteTwoEdgeSides}) :
      ∃ u ∈ S.val, P.graph.Adj u (exit S).val :=
    Classical.choose_spec (hexit S.val S.property)
  have hside (x : V) (hx : x ∉ P.twoEdgeRemainder) :
      ∃ S : {S // S ∈ P.maximalFiniteTwoEdgeSides}, x ∈ S.val := by
    by_contra h
    apply hx
    intro S hS hxS
    exact h ⟨⟨S, hS⟩, hxS⟩
  let side (x : V) (hx : x ∉ P.twoEdgeRemainder) :
      {S // S ∈ P.maximalFiniteTwoEdgeSides} := Classical.choose (hside x hx)
  have hside_spec (x : V) (hx : x ∉ P.twoEdgeRemainder) : x ∈ (side x hx).val :=
    Classical.choose_spec (hside x hx)
  let f (x : V) : P.TwoEdgeRemainder :=
    if hx : x ∈ P.twoEdgeRemainder then ⟨x, hx⟩ else exit (side x hx)
  have hf_ret (x : V) (hx : x ∈ P.twoEdgeRemainder) : (f x).val = x := by
    simp only [f, dif_pos hx]
  have hf_removed (x : V) (hx : x ∉ P.twoEdgeRemainder) :
      f x = exit (side x hx) := by
    simp only [f, dif_neg hx]
  have hmap (x y : V) (hxy : P.graph.Adj x y) :
      f x = f y ∨ P.twoEdgeReductionGraph.Adj (f x) (f y) := by
    by_cases hx : x ∈ P.twoEdgeRemainder
    · by_cases hy : y ∈ P.twoEdgeRemainder
      · right
        apply P.twoEdgeReductionGraph_adj_of_adj
        simpa only [hf_ret x hx, hf_ret y hy] using hxy
      · by_cases heq : f x = f y
        · exact Or.inl heq
        · right
          have hyS := hside_spec y hy
          obtain ⟨z, hz, hzy⟩ := hexit_spec (side y hy)
          refine ⟨heq, Or.inr ⟨(side y hy).val, (side y hy).property,
            y, hyS, z, hz, ?_, ?_⟩⟩
          · simpa only [hf_ret x hx] using hxy.symm
          · simpa only [hf_removed y hy] using hzy
    · by_cases hy : y ∈ P.twoEdgeRemainder
      · by_cases heq : f x = f y
        · exact Or.inl heq
        · right
          have hxS := hside_spec x hx
          obtain ⟨z, hz, hzx⟩ := hexit_spec (side x hx)
          refine ⟨heq, Or.inr ⟨(side x hx).val, (side x hx).property,
            z, hz, x, hxS, ?_, ?_⟩⟩
          · simpa only [hf_removed x hx] using hzx
          · simpa only [hf_ret y hy] using hxy
      · left
        have hsame : side x hx = side y hy := by
          by_contra hne
          have hne' : (side x hx).val ≠ (side y hy).val := fun h => hne (Subtype.ext h)
          exact (P.disjoint_nonadj_of_mem_maximalFiniteTwoEdgeSides hP
            (side x hx).property (side y hy).property hne').2
              x (hside_spec x hx) y (hside_spec y hy) hxy
        rw [hf_removed x hx, hf_removed y hy, hsame]
  have hmap_reachable (x y : V) (hreach : P.graph.Reachable x y) :
      P.twoEdgeReductionGraph.Reachable (f x) (f y) := by
    rw [SimpleGraph.reachable_eq_reflTransGen] at hreach
    induction hreach with
    | refl => exact SimpleGraph.Reachable.refl _
    | tail _ hadj ih =>
      rcases hmap _ _ hadj with heq | hadj'
      · exact heq ▸ ih
      · exact ih.trans hadj'.reachable
  haveI : Nonempty P.TwoEdgeRemainder := P.twoEdgeRemainder_nonempty hP
  refine ⟨?_⟩
  intro u v
  have hreach' := hmap_reachable u.val v.val (P.connected u.val v.val)
  have hu : f u.val = u := Subtype.ext (hf_ret u.val u.property)
  have hv : f v.val = v := Subtype.ext (hf_ret v.val v.property)
  simpa only [hu, hv] using hreach'

end UCPlanar.PeriodicGraph
