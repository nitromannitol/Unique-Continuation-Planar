import UCPlanar.Support.TopoArcLocal
import UCPlanar.Support.TopoJordan
import UCPlanar.Support.TopoPolyCycle

/-! Regular points on the edges of a periodic plane drawing. -/

open Set
open scoped Classical

namespace UCPlanar.Support

variable {V : Type*}

/-- Every edge has a nonvertex point at which the drawing and that edge are locally the same
straight line. -/
theorem exists_regular_point_arcOf (Q : UCPlanar.PeriodicPlaneGraph V) {e : Sym2 V}
    (he : e ∈ Q.graph.edgeSet) :
    ∃ p ∈ Q.embedding.arcOf e, (∀ v : V, p ≠ Q.embedding.pos v) ∧
      ∃ ε > 0, ∃ l : ℝ × ℝ × ℝ, (l.1 ≠ 0 ∨ l.2.1 ≠ 0) ∧
        Metric.ball p ε ∩ Q.embedding.trace = Metric.ball p ε ∩ Q.embedding.arcOf e ∧
        Metric.ball p ε ∩ Q.embedding.trace = Metric.ball p ε ∩ lineSet l := by
  classical
  induction e with
  | _ a b =>
    have hab : Q.graph.Adj a b := by simpa using he
    obtain ⟨r, hr⟩ := (isCompact_arcOf Q.embedding he).isBounded.subset_ball (0 : UCPlanar.Plane)
    obtain ⟨S, hSfin, hS⟩ := exists_finite_singular Q 0 r
    have hinf : (arcParam Q.embedding hab '' Set.Ioo (0 : ℝ) 1).Infinite :=
      (Set.Ioo_infinite zero_lt_one).image
        ((injOn_arcParam Q.embedding hab).mono Set.Ioo_subset_Icc_self)
    obtain ⟨p, ⟨t, ht, rfl⟩, hpS⟩ := hinf.exists_notMem_finite
      (hSfin.union ((Set.finite_singleton (Q.embedding.pos a)).union
        (Set.finite_singleton (Q.embedding.pos b))))
    have hpa : arcParam Q.embedding hab t ∈ Q.embedding.arcOf s(a, b) := by
      rw [arcOf_eq Q.embedding hab]
      exact arcParam_mem Q.embedding hab t
    have hpS' : arcParam Q.embedding hab t ∉ S := fun h => hpS (Or.inl h)
    have hpv : ∀ v : V, arcParam Q.embedding hab t ≠ Q.embedding.pos v := by
      intro v hv
      have hv' : Q.embedding.pos v ∈ Set.range (Q.embedding.edge hab) := by
        rw [← hv]
        exact arcParam_mem Q.embedding hab t
      rcases Q.embedding.vertex_on_edge hab v hv' with rfl | rfl
      · exact hpS (Or.inr (Or.inl hv))
      · exact hpS (Or.inr (Or.inr hv))
    obtain ⟨ε₁, hε₁, hlocal⟩ := exists_ball_trace_eq_arcOf Q he hpa hpv
    obtain ⟨ε₂, hε₂, l, hl, htrace, hline⟩ :=
      hS _ (hr hpa) (arcOf_subset_trace Q.embedding hpa) hpS'
    refine ⟨_, hpa, hpv, min ε₁ ε₂, lt_min hε₁ hε₂, l, hl, ?_, ?_⟩
    · ext q
      constructor <;> intro hq
      · have hq' : q ∈ Metric.ball _ ε₁ ∩ Q.embedding.trace :=
          ⟨Metric.ball_subset_ball (min_le_left _ _) hq.1, hq.2⟩
        rw [hlocal] at hq'
        exact ⟨hq.1, hq'.2⟩
      · have hq' : q ∈ Metric.ball _ ε₁ ∩ Q.embedding.arcOf s(a, b) :=
          ⟨Metric.ball_subset_ball (min_le_left _ _) hq.1, hq.2⟩
        rw [← hlocal] at hq'
        exact ⟨hq.1, hq'.2⟩
    · ext q
      constructor <;> intro hq
      · exact ⟨hq.1, htrace ⟨Metric.ball_subset_ball (min_le_right _ _) hq.1, hq.2⟩⟩
      · exact ⟨hq.1, hline ⟨Metric.ball_subset_ball (min_le_right _ _) hq.1, hq.2⟩⟩

/-- A face incident to a locally straight piece contains one of its open half-balls. -/
private theorem exists_halfBall_subset_face (Q : UCPlanar.PeriodicPlaneGraph V)
    {F : Set UCPlanar.Plane} (hF : Q.embedding.IsFace F)
    {p : UCPlanar.Plane} {ε : ℝ} (hε : 0 < ε) {l : ℝ × ℝ × ℝ}
    (hlocal : Metric.ball p ε ∩ Q.embedding.trace = Metric.ball p ε ∩ lineSet l)
    (hp : p ∈ frontier F) :
    ∃ s : Bool, Metric.ball p ε ∩ halfPlane s l ⊆ F := by
  obtain ⟨p₀, hp₀, rfl⟩ := hF
  obtain ⟨q, hqb, hqF⟩ := (mem_closure_iff.mp (frontier_subset_closure hp))
    (Metric.ball p ε) Metric.isOpen_ball (Metric.mem_ball_self hε)
  have hqt : q ∉ Q.embedding.trace := connectedComponentIn_subset _ _ hqF
  have hql : q ∉ lineSet l := by
    intro hqline
    have h : q ∈ Metric.ball p ε ∩ Q.embedding.trace := by
      rw [hlocal]
      exact ⟨hqb, hqline⟩
    exact hqt h.2
  obtain ⟨s, hs⟩ := exists_mem_halfPlane hql
  refine ⟨s, ?_⟩
  have hconv : Convex ℝ (Metric.ball p ε ∩ halfPlane s l) :=
    (convex_ball p ε).inter (convex_halfPlane s l)
  have hsub : Metric.ball p ε ∩ halfPlane s l ⊆ Q.embedding.traceᶜ := by
    rintro x ⟨hxb, hxs⟩ hxt
    have hxline : x ∈ lineSet l := by
      have hx : x ∈ Metric.ball p ε ∩ Q.embedding.trace := ⟨hxb, hxt⟩
      rw [hlocal] at hx
      exact hx.2
    exact halfPlane_subset_compl_lineSet s l hxs hxline
  have hcomp : Metric.ball p ε ∩ halfPlane s l ⊆
      connectedComponentIn Q.embedding.traceᶜ q :=
    hconv.isPreconnected.subset_connectedComponentIn ⟨hqb, hs⟩ hsub
  rw [connectedComponentIn_eq hqF]
  exact hcomp

/-- Distinct faces incident to a locally straight piece contain opposite half-balls. -/
private theorem opposite_halfBalls_of_faces (Q : UCPlanar.PeriodicPlaneGraph V)
    {F H : Set UCPlanar.Plane} (hF : Q.embedding.IsFace F) (hH : Q.embedding.IsFace H)
    (hFH : F ≠ H) {p : UCPlanar.Plane} {ε : ℝ} (hε : 0 < ε)
    {l : ℝ × ℝ × ℝ} (hl : l.1 ≠ 0 ∨ l.2.1 ≠ 0)
    (hp : p ∈ Q.embedding.trace)
    (hlocal : Metric.ball p ε ∩ Q.embedding.trace = Metric.ball p ε ∩ lineSet l)
    (hpF : p ∈ frontier F) (hpH : p ∈ frontier H) :
    ∃ s : Bool, Metric.ball p ε ∩ halfPlane s l ⊆ F ∧
      Metric.ball p ε ∩ halfPlane (!s) l ⊆ H := by
  have hpL : p ∈ lineSet l := by
    have h : p ∈ Metric.ball p ε ∩ Q.embedding.trace := ⟨Metric.mem_ball_self hε, hp⟩
    rw [hlocal] at h
    exact h.2
  have hne : ∀ s : Bool, (Metric.ball p ε ∩ halfPlane s l).Nonempty := by
    intro s
    have hcl := lineSet_subset_closure_halfPlane l hl s hpL
    obtain ⟨q, hqb, hqs⟩ := (mem_closure_iff.mp hcl)
      (Metric.ball p ε) Metric.isOpen_ball (Metric.mem_ball_self hε)
    exact ⟨q, hqb, hqs⟩
  obtain ⟨s, hs⟩ := exists_halfBall_subset_face Q hF hε hlocal hpF
  obtain ⟨t, ht⟩ := exists_halfBall_subset_face Q hH hε hlocal hpH
  have hst : s ≠ t := by
    intro heq
    obtain ⟨q, hq⟩ := hne s
    apply hFH
    apply isFace_eq_of_mem Q.embedding hF hH (hs hq)
    apply ht
    simpa only [← heq] using hq
  have hts : t = !s := by
    cases s <;> cases t <;> simp_all
  refine ⟨s, hs, ?_⟩
  simpa only [hts] using ht

/-- Two distinct faces sharing an edge occupy opposite sides of its drawing near a nonvertex
point of that edge. -/
theorem exists_opposite_halfBalls_of_shared_edge (Q : UCPlanar.PeriodicPlaneGraph V)
    {F H : Set UCPlanar.Plane} (hF : Q.embedding.IsFace F) (hH : Q.embedding.IsFace H)
    (hFH : F ≠ H) {e : Sym2 V} (he : e ∈ Q.graph.edgeSet)
    (hinc : Q.embedding.arcOf e ⊆ frontier F ∩ frontier H) :
    ∃ p ∈ Q.embedding.arcOf e, (∀ v : V, p ≠ Q.embedding.pos v) ∧
      ∃ ε > 0, ∃ l : ℝ × ℝ × ℝ, (l.1 ≠ 0 ∨ l.2.1 ≠ 0) ∧
        Metric.ball p ε ∩ Q.embedding.trace = Metric.ball p ε ∩ Q.embedding.arcOf e ∧
        Metric.ball p ε ∩ Q.embedding.trace = Metric.ball p ε ∩ lineSet l ∧
        ∃ s : Bool, Metric.ball p ε ∩ halfPlane s l ⊆ F ∧
          Metric.ball p ε ∩ halfPlane (!s) l ⊆ H := by
  obtain ⟨p, hp, hpv, ε, hε, l, hl, harc, hline⟩ := exists_regular_point_arcOf Q he
  obtain ⟨s, hsF, hsH⟩ := opposite_halfBalls_of_faces Q hF hH hFH hε hl
    (arcOf_subset_trace Q.embedding hp) hline (hinc hp).1 (hinc hp).2
  exact ⟨p, hp, hpv, ε, hε, l, hl, harc, hline, s, hsF, hsH⟩

end UCPlanar.Support
