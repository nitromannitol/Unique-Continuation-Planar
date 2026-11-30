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

end UCPlanar.PeriodicGraph
