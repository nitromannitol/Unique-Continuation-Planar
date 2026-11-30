import UCPlanar.Support.LiouPeriodic
import LatticeProb.Graph.Zd
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps

/-!
# Finite obstructions to periodic translations

A finite collection of vertices can meet a finite forbidden set under only finitely many
lattice translations. Consequently all sufficiently remote translations of a finite walk
avoid the forbidden set.
-/

open scoped Classical

namespace UCPlanar.PeriodicGraph

variable {V : Type*} (P : PeriodicGraph V)

/-- Only finitely many shifts of a finite collection meet a finite forbidden set. -/
theorem finite_shifts_meeting (S F : Finset V) :
    {a : LatticeProb.Site 2 | ∃ v ∈ S, P.shift a v ∈ F}.Finite := by
  have h : (⋃ v ∈ (S : Set V), (fun a => P.shift a v) ⁻¹' (F : Set V)).Finite :=
    S.finite_toSet.biUnion fun v _ => F.finite_toSet.preimage (P.shift_injective_at v).injOn
  convert h using 1
  ext a
  simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_preimage, Finset.mem_coe, exists_prop]

/-- All shifts taking a vertex in `S` into `F` lie in a common coordinate box. -/
theorem exists_coordBox_of_shifts_meeting (S F : Finset V) :
    ∃ k : ℕ, ∀ a : LatticeProb.Site 2, (∃ v ∈ S, P.shift a v ∈ F) →
      a ∈ coordBox k := by
  let T := (P.finite_shifts_meeting S F).toFinset
  refine ⟨T.sup fun a => Finset.univ.sup fun i : Fin 2 => (a i).natAbs, ?_⟩
  intro a ha
  have haT : a ∈ T := by simpa [T] using ha
  rw [mem_coordBox]
  intro i
  have hi : (a i).natAbs ≤ Finset.univ.sup (fun i : Fin 2 => (a i).natAbs) :=
    Finset.le_sup (f := fun i : Fin 2 => (a i).natAbs) (Finset.mem_univ i)
  have hT := Finset.le_sup (f := fun a : LatticeProb.Site 2 =>
    Finset.univ.sup fun i : Fin 2 => (a i).natAbs) haT
  rw [Int.abs_eq_natAbs]
  exact_mod_cast hi.trans hT

/-- Beyond a common coordinate box, every translate of `S` avoids `F`. -/
theorem exists_coordBox_shift_disjoint (S F : Finset V) :
    ∃ k : ℕ, ∀ a ∉ coordBox k, ∀ v ∈ S, P.shift a v ∉ F := by
  obtain ⟨k, hk⟩ := P.exists_coordBox_of_shifts_meeting S F
  exact ⟨k, fun a ha v hv h => ha (hk a ⟨v, hv, h⟩)⟩

/-- A translate of a finite walk avoids a finite forbidden set outside a sufficiently large box. -/
theorem exists_coordBox_shift_walk_avoids (F : Finset V) {u v : V}
    (p : P.graph.Walk u v) :
    ∃ k : ℕ, ∀ a ∉ coordBox k, ∀ w ∈ p.support, P.shift a w ∉ F := by
  obtain ⟨k, hk⟩ := P.exists_coordBox_shift_disjoint p.support.toFinset F
  exact ⟨k, fun a ha w hw => hk a ha w (List.mem_toFinset.mpr hw)⟩

/-- A vertex box containing `F` can be chosen so that translations outside its
coordinate box carry every vertex in `S` away from `F`. -/
theorem exists_boxSet_superset_shift_disjoint (o : V) (S F : Finset V) :
    ∃ k : ℕ, F ⊆ P.boxSet o k ∧
      ∀ a ∉ coordBox k, ∀ v ∈ S, P.shift a v ∉ F := by
  obtain ⟨k, hk⟩ := P.exists_coordBox_of_shifts_meeting (S ∪ P.baseReps o) F
  refine ⟨k, ?_, ?_⟩
  · intro x hx
    obtain ⟨v, hv, a, ha⟩ := P.covers_baseReps o x
    rw [P.mem_boxSet]
    refine ⟨v, hv, a, hk a ⟨v, Finset.mem_union_right S hv, ?_⟩, ha⟩
    rwa [ha]
  · intro a ha v hv h
    exact ha (hk a ⟨v, Finset.mem_union_left _ hv, h⟩)

/-- A nearest-neighbor lattice step whose endpoints both lie outside a coordinate box. -/
def exteriorStep (k : ℕ) (a b : LatticeProb.Site 2) : Prop :=
  (LatticeProb.lattice 2).Adj a b ∧ a ∉ coordBox k ∧ b ∉ coordBox k

/-- Exterior steps can be traversed in either direction. -/
theorem exteriorStep_symm (k : ℕ) : Std.Symm (exteriorStep k) := by
  refine ⟨?_⟩
  intro a b h
  exact ⟨h.1.symm, h.2.2, h.2.1⟩

/-- Moving along one axis preserves an exterior bound on a different coordinate. -/
theorem exterior_chain_add_zsmul (k : ℕ) (x : LatticeProb.Site 2)
    (i j : Fin 2) (hij : i ≠ j) (hx : (k : ℤ) < |x j|) (n : ℤ) :
    Relation.ReflTransGen (exteriorStep k) x (x + n • LatticeProb.unit i) := by
  have hout (m : ℤ) : x + m • LatticeProb.unit i ∉ coordBox k := by
    intro h
    have hj := (mem_coordBox.mp h) j
    have hcoord : (x + m • LatticeProb.unit i) j = x j := by
      simp [LatticeProb.unit, Ne.symm hij]
    rw [hcoord] at hj
    omega
  induction n using Int.induction_on with
  | zero => simpa using (Relation.ReflTransGen.refl :
      Relation.ReflTransGen (exteriorStep k) x x)
  | succ n ih =>
    apply ih.tail
    refine ⟨?_, hout _, hout _⟩
    apply LatticeProb.Graph.Zd.adj_iff.mpr
    refine ⟨i, Or.inl ?_⟩
    module
  | pred n ih =>
    apply ih.tail
    refine ⟨?_, hout _, hout _⟩
    apply LatticeProb.Graph.Zd.adj_iff.mpr
    refine ⟨i, Or.inr ?_⟩
    module

/-- Any coordinate can be changed to a prescribed integer while a different exterior coordinate
remains fixed. -/
theorem exterior_chain_update (k : ℕ) (x : LatticeProb.Site 2) (i j : Fin 2)
    (hij : i ≠ j) (hx : (k : ℤ) < |x j|) (t : ℤ) :
    Relation.ReflTransGen (exteriorStep k) x (Function.update x i t) := by
  have h := exterior_chain_add_zsmul k x i j hij hx (t - x i)
  have heq : x + (t - x i) • LatticeProb.unit i = Function.update x i t := by
    funext z
    by_cases hzi : z = i
    · subst z
      simp [LatticeProb.unit]
    · simp [LatticeProb.unit, hzi]
  rwa [heq] at h

/-- Every exterior lattice point can be joined to the upper-right corner of the next box. -/
theorem exterior_chain_corner (k : ℕ) (x : LatticeProb.Site 2) (hx : x ∉ coordBox k) :
    Relation.ReflTransGen (exteriorStep k) x (fun _ => (k : ℤ) + 1) := by
  have hout : ∃ i : Fin 2, (k : ℤ) < |x i| := by
    by_contra h
    apply hx
    rw [mem_coordBox]
    intro i
    by_contra hi
    exact h ⟨i, lt_of_not_ge hi⟩
  obtain ⟨i, hi⟩ := hout
  fin_cases i
  · have h₁ := exterior_chain_update k x 1 0 (by decide) hi ((k : ℤ) + 1)
    have hcoord : (k : ℤ) < |(Function.update x 1 ((k : ℤ) + 1)) 1| := by
      simp only [Function.update_self, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (k : ℤ) + 1)]
      omega
    have h₂ := exterior_chain_update k (Function.update x 1 ((k : ℤ) + 1)) 0 1
      (by decide) hcoord ((k : ℤ) + 1)
    have hend : Function.update (Function.update x 1 ((k : ℤ) + 1)) 0 ((k : ℤ) + 1)
        = (fun _ : Fin 2 => (k : ℤ) + 1) := by
      funext j
      fin_cases j <;> simp
    rw [hend] at h₂
    exact h₁.trans h₂
  · have h₁ := exterior_chain_update k x 0 1 (by decide) hi ((k : ℤ) + 1)
    have hcoord : (k : ℤ) < |(Function.update x 0 ((k : ℤ) + 1)) 0| := by
      simp only [Function.update_self, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (k : ℤ) + 1)]
      omega
    have h₂ := exterior_chain_update k (Function.update x 0 ((k : ℤ) + 1)) 1 0
      (by decide) hcoord ((k : ℤ) + 1)
    have hend : Function.update (Function.update x 0 ((k : ℤ) + 1)) 1 ((k : ℤ) + 1)
        = (fun _ : Fin 2 => (k : ℤ) + 1) := by
      funext j
      fin_cases j <;> simp
    rw [hend] at h₂
    exact h₁.trans h₂

/-- The exterior of a coordinate box is connected by signed lattice unit steps. -/
theorem exterior_chain (k : ℕ) {x y : LatticeProb.Site 2}
    (hx : x ∉ coordBox k) (hy : y ∉ coordBox k) :
    Relation.ReflTransGen (exteriorStep k) x y := by
  have hxy := exterior_chain_corner k x hx
  have hyx := exterior_chain_corner k y hy
  have hrev : Relation.ReflTransGen (exteriorStep k) (fun _ => (k : ℤ) + 1) y := by
    letI : Std.Symm (exteriorStep k) := exteriorStep_symm k
    exact Std.Symm.symm _ _ hyx
  exact hxy.trans hrev

/-- A translated walk avoiding a forbidden set gives a walk in its induced complement. -/
theorem reachable_shift_walk (F : Finset V) {u v : V} (p : P.graph.Walk u v)
    (a : LatticeProb.Site 2) (hu : P.shift a u ∉ F) (hv : P.shift a v ∉ F)
    (h : ∀ w ∈ p.support, P.shift a w ∉ F) :
    (P.graph.induce {w | w ∉ F}).Reachable ⟨P.shift a u, hu⟩ ⟨P.shift a v, hv⟩ := by
  let f : P.graph →g P.graph := ⟨P.shift a, fun h => (P.shift_adj a _ _).mpr h⟩
  let q := p.map f
  have hq : ∀ w ∈ q.support, w ∈ {w | w ∉ F} := by
    intro w hw
    change w ∉ F
    simp only [q, SimpleGraph.Walk.support_map] at hw
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hw
    exact h z hz
  exact ⟨q.induce _ hq⟩

/-- Exterior lattice chains lift through translated generator walks that avoid the forbidden set. -/
theorem reachable_shift_of_exterior_chain (F : Finset V) (o : V) (k : ℕ)
    (p : ∀ i : Fin 2, P.graph.Walk o (P.shift (LatticeProb.unit i) o))
    (havoid : ∀ a ∉ coordBox k, ∀ i w, w ∈ (p i).support → P.shift a w ∉ F)
    (a b : LatticeProb.Site 2) (ha : a ∉ coordBox k) (hb : b ∉ coordBox k) :
    ∃ (ha' : P.shift a o ∉ F) (hb' : P.shift b o ∉ F),
      (P.graph.induce {w | w ∉ F}).Reachable ⟨P.shift a o, ha'⟩ ⟨P.shift b o, hb'⟩ := by
  have hanchor (c : LatticeProb.Site 2) (hc : c ∉ coordBox k) : P.shift c o ∉ F :=
    havoid c hc 0 o (p 0).start_mem_support
  let anchor (c : LatticeProb.Site 2) (hc : c ∉ coordBox k) : ({w : V | w ∉ F} : Set V) :=
    ⟨P.shift c o, hanchor c hc⟩
  have hgen (c : LatticeProb.Site 2) (hc : c ∉ coordBox k) (i : Fin 2)
      (hd : c + LatticeProb.unit i ∉ coordBox k) :
      (P.graph.induce {w | w ∉ F}).Reachable (anchor c hc)
        (anchor (c + LatticeProb.unit i) hd) := by
    have hend : P.shift c (P.shift (LatticeProb.unit i) o) ∉ F := by
      rw [← P.shift_add]
      exact hanchor _ hd
    have h := P.reachable_shift_walk F (p i) c (hanchor c hc) hend
      (fun w hw => havoid c hc i w hw)
    have heq : (⟨P.shift c (P.shift (LatticeProb.unit i) o), hend⟩ : ({w : V | w ∉ F} : Set V)) =
        anchor (c + LatticeProb.unit i) hd := by
      apply Subtype.ext
      exact (P.shift_add c (LatticeProb.unit i) o).symm
    rw [heq] at h
    exact h
  have hstep {c d : LatticeProb.Site 2} (h : exteriorStep k c d) :
      (P.graph.induce {w | w ∉ F}).Reachable (anchor c h.2.1) (anchor d h.2.2) := by
    obtain ⟨i, hi | hi⟩ := LatticeProb.Graph.Zd.adj_iff.mp h.1
    · have hd : c + LatticeProb.unit i ∉ coordBox k := by simpa [hi] using h.2.2
      have hp := hgen c h.2.1 i hd
      simpa only [hi] using hp
    · have hc : d + LatticeProb.unit i ∉ coordBox k := by
        have heq : d + LatticeProb.unit i = c := by rw [hi]; abel
        simpa only [heq] using h.2.1
      have hp := (hgen d h.2.2 i hc).symm
      have heq : d + LatticeProb.unit i = c := by rw [hi]; abel
      simpa only [heq] using hp
  have hlift : ∀ {c d : LatticeProb.Site 2}, Relation.ReflTransGen (exteriorStep k) c d →
      ∀ (hc : c ∉ coordBox k) (hd : d ∉ coordBox k),
        (P.graph.induce {w | w ∉ F}).Reachable (anchor c hc) (anchor d hd) := by
    intro c d h
    induction h with
    | refl =>
      intro hc hd
      exact SimpleGraph.Reachable.refl _
    | tail h hs ih =>
      intro hc hd
      exact (ih hc hs.2.1).trans (hstep hs)
  exact ⟨hanchor a ha, hanchor b hb, hlift (exterior_chain k ha hb) ha hb⟩

/-- Outside a finite vertex box, all vertices are connected while avoiding the forbidden set. -/
theorem exists_boxSet_complement_reachable (F : Finset V) :
    ∃ B : Finset V, F ⊆ B ∧ ∀ x ∉ B, ∀ y ∉ B,
      ∃ (hx : x ∉ F) (hy : y ∉ F),
        (P.graph.induce {w | w ∉ F}).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
  obtain ⟨o⟩ := P.connected.nonempty
  let p (i : Fin 2) : P.graph.Walk o (P.shift (LatticeProb.unit i) o) :=
    (P.connected.preconnected o (P.shift (LatticeProb.unit i) o)).some
  let r (v : V) : P.graph.Walk o v := (P.connected.preconnected o v).some
  let S : Finset V := insert o ((Finset.univ.biUnion fun i : Fin 2 => (p i).support.toFinset) ∪
    (P.baseReps o).biUnion fun v => (r v).support.toFinset)
  obtain ⟨k, hFB, havoid⟩ := P.exists_boxSet_superset_shift_disjoint o S F
  have hanchor (a : LatticeProb.Site 2) (ha : a ∉ coordBox k) : P.shift a o ∉ F :=
    havoid a ha o (Finset.mem_insert_self _ _)
  have hgen (a : LatticeProb.Site 2) (ha : a ∉ coordBox k) (i : Fin 2) (w : V)
      (hw : w ∈ (p i).support) : P.shift a w ∉ F := by
    apply havoid a ha w
    apply Finset.mem_insert_of_mem
    apply Finset.mem_union_left
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, List.mem_toFinset.mpr hw⟩
  have hrep (a : LatticeProb.Site 2) (ha : a ∉ coordBox k) (v : V)
      (hv : v ∈ P.baseReps o) (w : V) (hw : w ∈ (r v).support) : P.shift a w ∉ F := by
    apply havoid a ha w
    apply Finset.mem_insert_of_mem
    apply Finset.mem_union_right
    exact Finset.mem_biUnion.mpr ⟨v, hv, List.mem_toFinset.mpr hw⟩
  refine ⟨P.boxSet o k, hFB, ?_⟩
  intro x hx y hy
  have hxF : x ∉ F := fun h => hx (hFB h)
  have hyF : y ∉ F := fun h => hy (hFB h)
  obtain ⟨u, hu, a, hau⟩ := P.covers_baseReps o x
  obtain ⟨v, hv, b, hbv⟩ := P.covers_baseReps o y
  have ha : a ∉ coordBox k := by
    intro h
    exact hx (P.mem_boxSet.mpr ⟨u, hu, a, h, hau⟩)
  have hb : b ∉ coordBox k := by
    intro h
    exact hy (P.mem_boxSet.mpr ⟨v, hv, b, h, hbv⟩)
  have hauF : P.shift a u ∉ F := by rwa [hau]
  have hbvF : P.shift b v ∉ F := by rwa [hbv]
  have hleft := P.reachable_shift_walk F (r u) a (hanchor a ha) hauF (hrep a ha u hu)
  have hright := P.reachable_shift_walk F (r v) b (hanchor b hb) hbvF (hrep b hb v hv)
  obtain ⟨_, _, hmid⟩ := P.reachable_shift_of_exterior_chain F o k p hgen a b ha hb
  refine ⟨hxF, hyF, ?_⟩
  have hx_eq : (⟨P.shift a u, hauF⟩ : ({w : V | w ∉ F} : Set V)) = ⟨x, hxF⟩ := Subtype.ext hau
  have hy_eq : (⟨P.shift b v, hbvF⟩ : ({w : V | w ∉ F} : Set V)) = ⟨y, hyF⟩ := Subtype.ext hbv
  rw [hx_eq] at hleft
  rw [hy_eq] at hright
  exact hleft.symm.trans (hmid.trans hright)

end UCPlanar.PeriodicGraph
