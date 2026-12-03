import UCPlanar.Support.PeriodicTwoEdgeSides

/-!
# Vertices outside maximal finite two-edge sides

The vertices left after removing all maximal finite two-edge sides form a nonempty
periodic set with finitely many orbits and proper restricted coordinates.
-/

namespace UCPlanar.PeriodicGraph

variable {V : Type*} (P : PeriodicGraph V)

/-- The vertices outside all maximal finite two-edge sides. -/
def twoEdgeRemainder : Set V :=
  {x | ∀ S ∈ P.maximalFiniteTwoEdgeSides, x ∉ S}

/-- The retained vertex type. -/
abbrev TwoEdgeRemainder := P.twoEdgeRemainder

/-- The retained vertex type is nonempty in a two-edge-connected graph. -/
theorem twoEdgeRemainder_nonempty (hP : P.graph.IsEdgeConnected 2) :
    Nonempty P.TwoEdgeRemainder := by
  obtain ⟨x, hx⟩ := P.exists_outside_maximalFiniteTwoEdgeSides hP
  exact ⟨⟨x, hx⟩⟩

/-- A shift preserves membership in the retained vertex set. -/
theorem shift_mem_twoEdgeRemainder_iff (a : LatticeProb.Site 2) (x : V) :
    P.shift a x ∈ P.twoEdgeRemainder ↔ x ∈ P.twoEdgeRemainder := by
  classical
  have forward (a : LatticeProb.Site 2) (x : V) (hx : x ∈ P.twoEdgeRemainder) :
      P.shift a x ∈ P.twoEdgeRemainder := by
    intro S hS hxS
    have hT := P.image_shift_mem_maximalFiniteTwoEdgeSides (-a) hS
    apply hx _ hT
    apply Finset.mem_image.mpr
    exact ⟨P.shift a x, hxS, by rw [← P.shift_add, neg_add_cancel, P.shift_zero]⟩
  constructor
  · intro hx
    have h := forward (-a) (P.shift a x) hx
    rwa [← P.shift_add, neg_add_cancel, P.shift_zero] at h
  · exact forward a x

/-- The translation induced on retained vertices. -/
def twoEdgeRemainderShift (a : LatticeProb.Site 2) (x : P.TwoEdgeRemainder) :
    P.TwoEdgeRemainder :=
  ⟨P.shift a x, (P.shift_mem_twoEdgeRemainder_iff a x).2 x.property⟩

@[simp] theorem twoEdgeRemainderShift_val (a : LatticeProb.Site 2) (x : P.TwoEdgeRemainder) :
    (P.twoEdgeRemainderShift a x : V) = P.shift a x := rfl

@[simp] theorem twoEdgeRemainderShift_zero (x : P.TwoEdgeRemainder) :
    P.twoEdgeRemainderShift 0 x = x := by
  apply Subtype.ext
  exact P.shift_zero x

/-- The restricted translations form an action of the rank-two lattice. -/
theorem twoEdgeRemainderShift_add (a b : LatticeProb.Site 2) (x : P.TwoEdgeRemainder) :
    P.twoEdgeRemainderShift (a + b) x = P.twoEdgeRemainderShift a
      (P.twoEdgeRemainderShift b x) := by
  apply Subtype.ext
  exact P.shift_add a b x

/-- The position map restricted to retained vertices. -/
def twoEdgeRemainderPos (x : P.TwoEdgeRemainder) : UCPlanar.Plane := P.pos x

/-- Restricted coordinates remain injective. -/
theorem twoEdgeRemainderPos_injective : Function.Injective P.twoEdgeRemainderPos := by
  intro x y h
  exact Subtype.ext (P.pos_injective h)

/-- Restricted coordinates transform by the original rank-two periods. -/
theorem twoEdgeRemainderPos_shift (a : LatticeProb.Site 2) (x : P.TwoEdgeRemainder) :
    P.twoEdgeRemainderPos (P.twoEdgeRemainderShift a x) =
      P.twoEdgeRemainderPos x + P.period (fun i => (a i : ℝ)) :=
  P.pos_shift a x

/-- The original representatives that lie in the retained vertex set. -/
noncomputable def twoEdgeRemainderRepresentatives : Finset P.TwoEdgeRemainder := by
  classical
  exact P.representatives.subtype (· ∈ P.twoEdgeRemainder)

/-- The retained representatives cover the retained vertex set under shifts. -/
theorem twoEdgeRemainder_covers (x : P.TwoEdgeRemainder) :
    ∃ v ∈ P.twoEdgeRemainderRepresentatives, ∃ a, P.twoEdgeRemainderShift a v = x := by
  classical
  obtain ⟨v, hv, a, ha⟩ := P.covers x
  have hvr : v ∈ P.twoEdgeRemainder := (P.shift_mem_twoEdgeRemainder_iff a v).1 (ha ▸ x.property)
  refine ⟨⟨v, hvr⟩, ?_, a, ?_⟩
  · exact Finset.mem_subtype.mpr hv
  · exact Subtype.ext ha

/-- Restricted coordinates have finite square preimages. -/
theorem twoEdgeRemainder_finite_squares (R : ℝ) :
    {x : P.TwoEdgeRemainder | ∀ i, |P.twoEdgeRemainderPos x i| ≤ R}.Finite := by
  exact (P.finite_squares R).preimage Subtype.val_injective.injOn

end UCPlanar.PeriodicGraph
