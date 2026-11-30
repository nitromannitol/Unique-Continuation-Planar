import UCPlanar.Vendored.PlaneUnicoherence
import UCPlanar.Support.TopoUnicoherenceReduction
import UCPlanar.Support.TopoProper

/-!
# Unicoherence of the plane

`UCPlanar.Support.PlaneUnicoherence` holds: for a closed preconnected set `K` of the Euclidean
plane, the frontier of every bounded component of the complement of `K` is preconnected.  The
proof transports the unicoherence theorem for closed connected subsets of the coordinate plane
(`UCPlanar.Vendored.isPreconnected_frontier_connectedComponentIn_compl`, copied from
Lattice-Probability) along `UCPlanar.Support.planeHomeo`.  The boundedness of the component forces
`K` to be nonempty, hence connected.

The cited statement `UCPlanar.External.Unicoherence` also holds for the drawing of any
connected graph. The closures of a complementary component and its complement are
preconnected and cover the complex plane. Their intersection is the frontier.
-/

open Set

namespace UCPlanar.Support

/-- **Unicoherence of the plane.**  For a closed preconnected set of the Euclidean plane, the
frontier of every bounded component of its complement is preconnected. -/
theorem planeUnicoherence_holds : PlaneUnicoherence := by
  intro K hK hKp p hp hb
  set e := planeHomeo
  have hne : K.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    rw [compl_empty, connectedComponentIn_univ,
      PreconnectedSpace.connectedComponent_eq_univ] at hb
    exact NormedSpace.unbounded_univ ℝ Schoenflies.Plane hb
  have hpre : e ⁻¹' K = e.symm '' K := (congrFun e.image_symm K).symm
  have hA : IsClosed (e ⁻¹' K) := hK.preimage e.continuous
  have hAc : IsConnected (e ⁻¹' K) := by
    rw [hpre]
    exact ⟨hne.image _, hKp.image _ e.symm.continuous.continuousOn⟩
  have hq : e.symm p ∉ e ⁻¹' K := by
    simpa only [mem_preimage, Homeomorph.apply_symm_apply] using hp
  have hfr := UCPlanar.Vendored.isPreconnected_frontier_connectedComponentIn_compl hA hAc hq
  have himage : e '' connectedComponentIn (e ⁻¹' K)ᶜ (e.symm p) = connectedComponentIn Kᶜ p := by
    rw [e.image_connectedComponentIn (show e.symm p ∈ (e ⁻¹' K)ᶜ from hq),
      image_compl_eq e.bijective, e.image_preimage, e.apply_symm_apply]
  rw [← himage, ← e.image_frontier]
  exact hfr.image e e.continuous.continuousOn

private theorem frontier_component_compl_subset_closure {X : Set ℂ} {p : ℂ} :
    frontier (connectedComponentIn Xᶜ p) ⊆ closure X := by
  intro z hz
  by_contra hzX
  let U := connectedComponentIn (closure X)ᶜ z
  have hUopen : IsOpen U := isClosed_closure.isOpen_compl.connectedComponentIn
  have hzU : z ∈ U := mem_connectedComponentIn hzX
  obtain ⟨w, hwU, hw⟩ := mem_closure_iff_nhds.1 (frontier_subset_closure hz) U
    (hUopen.mem_nhds hzU)
  have hUX : U ⊆ Xᶜ := fun q hq hqX =>
    connectedComponentIn_subset _ _ hq (subset_closure hqX)
  have hsub : U ⊆ connectedComponentIn Xᶜ p := by
    rw [connectedComponentIn_eq hw]
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hwU hUX
  exact hz.2 (interior_maximal hsub hUopen hzU)

private theorem isPreconnected_component_union {X : Set ℂ} (hX : IsPreconnected X)
    (hne : X.Nonempty) {p : ℂ} (hp : p ∉ X) :
    IsPreconnected (connectedComponentIn Xᶜ p ∪ X) := by
  let W := connectedComponentIn Xᶜ p
  have hpW : p ∈ W := mem_connectedComponentIn hp
  have hWX : W ⊆ Xᶜ := connectedComponentIn_subset _ _
  have hW : IsPreconnected W := isPreconnected_connectedComponentIn
  have hfrontier : (frontier W).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty, ← isClopen_iff_frontier_eq_empty] at h
    rcases isClopen_iff.1 h with h | h
    · exact (show W.Nonempty from ⟨p, hpW⟩).ne_empty h
    · obtain ⟨x, hx⟩ := hne
      exact hWX (h ▸ mem_univ x) hx
  obtain ⟨z, hz⟩ := hfrontier
  by_cases hzX : z ∈ X
  · have hWz : IsPreconnected (insert z W) :=
      hW.subset_closure (subset_insert _ _) (insert_subset (frontier_subset_closure hz) subset_closure)
    have hunion := hWz.union z (mem_insert z W) hzX hX
    have hzUnion : z ∈ W ∪ X := Or.inr hzX
    rwa [insert_union, insert_eq_of_mem hzUnion] at hunion
  · have hsub : W ⊆ closure W ∩ Xᶜ := fun q hq => ⟨subset_closure hq, hWX hq⟩
    have hclose : closure W ∩ Xᶜ ⊆ W :=
      (hW.subset_closure hsub inter_subset_left).subset_connectedComponentIn (hsub hpW)
        inter_subset_right
    have hzW := hclose ⟨frontier_subset_closure hz, hzX⟩
    have hXz : IsPreconnected (insert z X) := hX.subset_closure (subset_insert _ _)
      (insert_subset (frontier_component_compl_subset_closure hz) subset_closure)
    have hunion := hW.union z hzW (mem_insert z X) hXz
    have hzUnion : z ∈ W ∪ X := Or.inl hzW
    rwa [union_insert, insert_eq_of_mem hzUnion] at hunion

/-- The frontier of a complementary component of a connected plane set is preconnected.
The plane set itself can be nonclosed. -/
theorem isPreconnected_frontier_component_compl {X : Set ℂ} (hX : IsConnected X)
    {p : ℂ} : IsPreconnected (frontier (connectedComponentIn Xᶜ p)) := by
  obtain ⟨x, hx⟩ := hX.nonempty
  let W := connectedComponentIn Xᶜ p
  have hcompl : IsPreconnected Wᶜ := by
    refine isPreconnected_of_forall x fun y hy => ?_
    have hXW : X ⊆ Wᶜ := fun z hz hzW => connectedComponentIn_subset _ _ hzW hz
    by_cases hyX : y ∈ X
    · exact ⟨X, hXW, hx, hyX, hX.isPreconnected⟩
    have hyV := mem_connectedComponentIn (show y ∈ Xᶜ from hyX)
    refine ⟨connectedComponentIn Xᶜ y ∪ X, ?_, Or.inr hx, Or.inl hyV,
      isPreconnected_component_union hX.isPreconnected hX.nonempty hyX⟩
    rintro z (hz | hz)
    · intro hzp
      apply hy
      change y ∈ connectedComponentIn Xᶜ p
      rw [connectedComponentIn_eq hzp, ← connectedComponentIn_eq hz]
      exact hyV
    · exact hXW hz
  rw [frontier_eq_closure_inter_closure]
  refine UCPlanar.Vendored.Topology.isPreconnected_inter_of_union_eq_univ
    isClosed_closure isClosed_closure isPreconnected_connectedComponentIn.closure hcompl.closure
    (eq_univ_of_forall fun z => ?_)
  by_cases hz : z ∈ W
  · exact Or.inl (subset_closure hz)
  · exact Or.inr (subset_closure hz)

/-- The exact unicoherence input for a connected graph drawing. -/
theorem unicoherence_of_connected_graph {V : Type*} {G : SimpleGraph V}
    (E : UCPlanar.PlaneEmbedding G) : UCPlanar.External.Unicoherence E := by
  intro hG F hF _
  obtain ⟨p, hp, rfl⟩ := hF
  let e := UCPlanar.Vendored.Janiszewski.planeEquiv.toHomeomorph
  let X := e '' E.trace
  have hcompl : e '' E.traceᶜ = Xᶜ := e.toEquiv.image_compl _
  have hX : IsConnected X := by
    obtain ⟨v⟩ := hG.nonempty
    exact ⟨⟨e (E.pos v), E.pos v, Or.inl ⟨v, rfl⟩, rfl⟩,
      (isPreconnected_trace_of_connected E hG).image e e.continuous.continuousOn⟩
  have himage : e '' connectedComponentIn E.traceᶜ p = connectedComponentIn Xᶜ (e p) := by
    rw [e.image_connectedComponentIn hp, hcompl]
  have h := isPreconnected_frontier_component_compl (p := e p) hX
  rw [← himage, ← e.image_frontier] at h
  exact e.isPreconnected_image.mp h

/-- **Unicoherence for the drawing of a periodic plane graph.**  The cited statement
`UCPlanar.External.Unicoherence` holds for the embedding of every periodic plane graph. -/
theorem unicoherence_holds {V : Type*} (P : UCPlanar.PeriodicPlaneGraph V) :
    UCPlanar.External.Unicoherence P.embedding :=
  unicoherence_of_connected_graph P.embedding

end UCPlanar.Support
