module

public import SymPlGH.Geometry.CircleChart
public import PlanarHom.PlanarityLRRealizationGermPieces

/-!
# Cutting the edges at a vertex on a small circle

Let `D` be a plane drawing of a graph on `Option X` whose vertex `none`
(the apex) carries exactly the edges `outerEdge i`, each leaving the apex
along a straight germ in the unit direction `r i`. A circle of small radius
`ρ` about the apex meets the drawing only in the n points
`c i = apex + ρ r i` of these germs. Cutting the outer edges at the circle,
deleting the apex and applying the chart of `CircleChart` (pole `P`, off
every `r i`) gives a plane drawing of the cut graph (`cutGraph`): the cut
points are new vertices on the axis at the abscissae `height P (r i)`,
joined to the old ends of the outer edges, and every other vertex and every
open edge lies strictly above the axis (`exists_cutDrawing`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.ApexCut

open PlanarHom PlanarHom.MultiGraph PlanarHom.CirclePoleChart PlanarHom.RadialPottsAssemblyGeometry
open PlanarHom.PlanarityLRRealization SymPlGH.CircleChart unitInterval

/-! ### Positive lower bounds -/

/-- Finitely many positive numbers have a positive lower bound. -/
theorem exists_pos_le {ι : Type} [Finite ι] (c : ι → ℝ) (hc : ∀ i, 0 < c i) :
    ∃ m : ℝ, 0 < m ∧ ∀ i, m ≤ c i := by
  rcases isEmpty_or_nonempty ι with h | h
  · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
  · obtain ⟨i0, hi0⟩ := Finite.exists_min c
    exact ⟨c i0, hc i0, hi0⟩

/-- A positive function on a finite set has a positive lower bound. -/
theorem exists_pos_le_on {S : Set I} (hS : IsCompact S) {f : I → ℝ} (hf : Continuous f)
    (pos : ∀ t ∈ S, 0 < f t) : ∃ m : ℝ, 0 < m ∧ ∀ t ∈ S, m ≤ f t := by
  rcases S.eq_empty_or_nonempty with h | h
  · exact ⟨1, one_pos, fun t ht => by rw [h] at ht; exact ht.elim⟩
  · obtain ⟨t0, ht0, min⟩ := hS.exists_isMinOn h hf.continuousOn
    exact ⟨f t0, pos t0 ht0, fun t ht => min ht⟩

/-! ### The cut graph -/

variable {X E : Type} {n : ℕ}

/-- The edges away from the apex. -/
abbrev Inner (outerEdge : Fin n → E) := {e : E // ∀ i, e ≠ outerEdge i}

/-- The vertex of a nonapex end. -/
def unwrap {o : Option X} (h : o ≠ none) : X := o.get (Option.isSome_iff_ne_none.mpr h)

/-- Unwrapping an option that is not `none` and rewrapping gives it back. -/
theorem some_unwrap {o : Option X} (h : o ≠ none) : some (unwrap h) = o := Option.some_get _

/-- **The cut graph**: the new vertices `inl i` (cut points), the old
nonapex vertices `inr x`; the inner edges, and the pendant edges `inr i`
from the cut point `i` to the old end of `outerEdge i`. -/
def cutGraph (Γ : MultiGraph (Option X) E) (outerEdge : Fin n → E)
    (srcNe : ∀ e : Inner outerEdge, Γ.src e.1 ≠ none) (dstNe : ∀ e : Inner outerEdge, Γ.dst e.1 ≠ none)
    (outerNe : ∀ i, Γ.dst (outerEdge i) ≠ none) :
    MultiGraph (Fin n ⊕ X) (Inner outerEdge ⊕ Fin n) where
  src
    | .inl e => .inr (unwrap (srcNe e))
    | .inr i => .inl i
  dst
    | .inl e => .inr (unwrap (dstNe e))
    | .inr i => .inr (unwrap (outerNe i))

/-! ### The reparametrized tail of an edge -/

/-- `s ↦ t₀ + s (1 - t₀)`. -/
def tail (t0 : ℝ) (h0 : 0 ≤ t0) (h1 : t0 ≤ 1) : C(I, I) where
  toFun s := ⟨t0 + (s : ℝ) * (1 - t0), by
    constructor
    · have := s.2.1; nlinarith
    · have := s.2.2; nlinarith⟩
  continuous_toFun := by fun_prop

/-- The tail parameter at `s` is `t0 + s * (1 - t0)`. -/
theorem tail_val (t0 : ℝ) (h0 : 0 ≤ t0) (h1 : t0 ≤ 1) (s : I) :
    ((tail t0 h0 h1 s : I) : ℝ) = t0 + (s : ℝ) * (1 - t0) := rfl

/-! ### The construction -/

/-- The squared distance from `a` to `a + c r` is `c ^ 2` for a unit vector `r`. -/
theorem distSq_smul (a r : Plane) (c : ℝ) (hr : rayLength r = 1) :
    distSq a (a + c • r) = c ^ 2 := by
  have := unit_sq hr
  simp only [distSq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    add_sub_cancel_left]
  nlinarith [this]

/-- The pole point is at distance `ρ` from `a`. -/
theorem distSq_polePoint (a P : Plane) (ρ : ℝ) (hP : rayLength P = 1) :
    distSq a (polePoint a P ρ) = ρ ^ 2 := by
  have := unit_sq hP
  simp only [distSq, polePoint, add_sub_cancel_left]
  nlinarith [this]

/-- **Cutting the apex edges on a small circle.** -/
theorem exists_cutDrawing [Finite X] [Finite E] (Γ : MultiGraph (Option X) E) (D : PlaneDrawing Γ)
    (outerEdge : Fin n → E) (outerInj : Function.Injective outerEdge)
    (outerNe : ∀ i, Γ.dst (outerEdge i) ≠ none)
    (srcNe : ∀ e : Inner outerEdge, Γ.src e.1 ≠ none) (dstNe : ∀ e : Inner outerEdge, Γ.dst e.1 ≠ none)
    (r : Fin n → Plane) (hr : ∀ i, rayLength (r i) = 1) (rInj : Function.Injective r)
    (germ : ∀ i, StraightGerm (D.curve (outerEdge i)) (D.point none) (r i))
    (P : Plane) (hP : rayLength P = 1) (hPr : ∀ i, r i ≠ P) :
    ∃ D' : PlaneDrawing (cutGraph Γ outerEdge srcNe dstNe outerNe),
      (∀ i, D'.point (.inl i) = (height P (r i), 0)) ∧
      (∀ x, 0 < (D'.point (.inr x)).2) ∧
      (∀ e t, Inside t → 0 < (D'.curve e t).2) := by
  classical
  have _ := Fintype.ofFinite X
  have _ := Fintype.ofFinite E
  set a := D.point none with ha
  choose ε k εpos kpos germEq using germ
  -- the germ region `[0, s i]`, with `s i ≤ 1/2`
  let s (i : Fin n) : ℝ := min (ε i) (1 / 2)
  have spos (i : Fin n) : 0 < s i := lt_min (εpos i) (by norm_num)
  have sle (i : Fin n) : s i ≤ 1 / 2 := min_le_right _ _
  have germ' (i : Fin n) (t : I) (ht : (t : ℝ) ≤ s i) :
      D.curve (outerEdge i) t = a + (k i * t) • r i := germEq i t (ht.trans (min_le_left _ _))
  -- the drawing away from the apex
  have pointNe (x : X) : D.point (some x) ≠ a := fun h => by
    have := D.point_injective h; simp at this
  have avoidA (e : E) (t : I) (ht : Inside t) : D.curve e t ≠ a := D.interior_avoids e t ht none
  -- lower bounds for the squared distance to the apex
  have distPos {z : Plane} (hz : z ≠ a) : 0 < distSq a z := by
    simp only [distSq]
    by_contra h
    push Not at h
    apply hz
    have h1 : (z.1 - a.1) ^ 2 = 0 := by nlinarith [sq_nonneg (z.1 - a.1), sq_nonneg (z.2 - a.2)]
    have h2 : (z.2 - a.2) ^ 2 = 0 := by nlinarith [sq_nonneg (z.1 - a.1), sq_nonneg (z.2 - a.2)]
    exact Prod.ext (by nlinarith [pow_eq_zero_iff (n := 2) (two_ne_zero) |>.mp h1])
      (by nlinarith [pow_eq_zero_iff (n := 2) (two_ne_zero) |>.mp h2])
  have contDist (e : E) : Continuous fun t : I => distSq a (D.curve e t) := by
    unfold distSq; fun_prop
  obtain ⟨m1, m1pos, hm1⟩ := exists_pos_le (fun x : X => distSq a (D.point (some x)))
    (fun x => distPos (pointNe x))
  have innerFar (e : Inner outerEdge) : ∃ m : ℝ, 0 < m ∧ ∀ t ∈ (Set.univ : Set I),
      m ≤ distSq a (D.curve e.1 t) := by
    refine exists_pos_le_on isCompact_univ (contDist e.1) fun t _ => distPos ?_
    by_cases hin : Inside t
    · exact avoidA e.1 t hin
    · rcases eq_or_lt_of_le t.2.1 with h0 | h0
      · have : t = 0 := Subtype.ext h0.symm
        rw [this, D.curve_zero, ← some_unwrap (srcNe e)]; exact pointNe _
      · have h1 : (t : ℝ) = 1 := by
          by_contra hne; exact hin ⟨h0, lt_of_le_of_ne t.2.2 hne⟩
        have : t = 1 := Subtype.ext h1
        rw [this, D.curve_one, ← some_unwrap (dstNe e)]; exact pointNe _
  choose m2 m2pos hm2 using innerFar
  obtain ⟨m2', m2'pos, hm2'⟩ := exists_pos_le m2 m2pos
  have outerFar (i : Fin n) : ∃ m : ℝ, 0 < m ∧ ∀ t ∈ {t : I | s i ≤ (t : ℝ)},
      m ≤ distSq a (D.curve (outerEdge i) t) := by
    refine exists_pos_le_on (isClosed_le continuous_const continuous_subtypeVal).isCompact
      (contDist _) fun t ht => distPos ?_
    by_cases h1 : (t : ℝ) = 1
    · have : t = 1 := Subtype.ext h1
      rw [this, D.curve_one, ← some_unwrap (outerNe i)]; exact pointNe _
    · exact avoidA _ t ⟨lt_of_lt_of_le (spos i) ht, lt_of_le_of_ne t.2.2 h1⟩
  choose m3 m3pos hm3 using outerFar
  obtain ⟨m3', m3'pos, hm3'⟩ := exists_pos_le m3 m3pos
  -- the radius
  let m := min m1 (min m2' m3')
  have mpos : 0 < m := lt_min m1pos (lt_min m2'pos m3'pos)
  obtain ⟨g, gpos, hg⟩ := exists_pos_le (fun i => k i * s i) (fun i => mul_pos (kpos i) (spos i))
  let ρ := min (Real.sqrt m / 2) (g / 2)
  have ρpos : 0 < ρ := lt_min (by have := Real.sqrt_pos.mpr mpos; linarith) (by linarith)
  have ρsq : ρ ^ 2 < m := by
    have h1 : ρ ≤ Real.sqrt m / 2 := min_le_left _ _
    have h2 : (Real.sqrt m) ^ 2 = m := Real.sq_sqrt mpos.le
    have h3 := Real.sqrt_pos.mpr mpos
    nlinarith
  have ρlt (i : Fin n) : ρ < k i * s i := lt_of_le_of_lt (min_le_right _ _)
    (by have := hg i; linarith)
  have farPoint (x : X) : ρ ^ 2 < distSq a (D.point (some x)) :=
    lt_of_lt_of_le ρsq ((min_le_left _ _).trans (hm1 x))
  have farInner (e : Inner outerEdge) (t : I) : ρ ^ 2 < distSq a (D.curve e.1 t) :=
    lt_of_lt_of_le ρsq (((min_le_right _ _).trans (min_le_left _ _)).trans
      ((hm2' e).trans (hm2 e t (Set.mem_univ _))))
  -- the cut parameters
  let tc (i : Fin n) : ℝ := ρ / k i
  have tcpos (i : Fin n) : 0 < tc i := div_pos ρpos (kpos i)
  have tclt (i : Fin n) : tc i < s i := by
    rw [div_lt_iff₀ (kpos i)]; have := ρlt i; linarith
  have tcle (i : Fin n) : tc i ≤ 1 := by have := sle i; have := tclt i; linarith
  have farOuter (i : Fin n) (t : I) (ht : tc i < (t : ℝ)) :
      ρ ^ 2 < distSq a (D.curve (outerEdge i) t) := by
    by_cases hs : (t : ℝ) ≤ s i
    · rw [germ' i t hs, distSq_smul _ _ _ (hr i)]
      have : ρ < k i * t := by
        have := mul_lt_mul_of_pos_left ht (kpos i)
        simp only [tc] at this
        rwa [mul_div_cancel₀ _ (kpos i).ne'] at this
      nlinarith
    · push Not at hs
      exact lt_of_lt_of_le ρsq (((min_le_right _ _).trans (min_le_right _ _)).trans
        ((hm3' i).trans (hm3 i t hs.le)))
  let cutT (i : Fin n) : I := ⟨tc i, (tcpos i).le, tcle i⟩
  have cutPoint (i : Fin n) : D.curve (outerEdge i) (cutT i) = a + ρ • r i := by
    rw [germ' i (cutT i) (tclt i).le]
    congr 2
    simp only [cutT, tc]
    field_simp [(kpos i).ne']
  have cutInside (i : Fin n) : Inside (cutT i) :=
    ⟨tcpos i, by have := sle i; have := tclt i; change tc i < 1; linarith⟩
  -- the chart and its pole
  let Φ := chart a P ρ
  let pp := polePoint a P ρ
  have offRim {z : Plane} (hz : ρ ^ 2 < distSq a z) : z ≠ pp := by
    rintro rfl; rw [distSq_polePoint _ _ _ hP] at hz; exact lt_irrefl _ hz
  have cutNe (i : Fin n) : a + ρ • r i ≠ pp := by
    intro h
    apply hPr i
    have h' := congrArg (offset a ρ) h
    have e1 : offset a ρ (a + ρ • r i) = r i := by
      simp only [offset, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        add_sub_cancel_left]
      ext <;> field_simp
    have e2 : offset a ρ pp = P := (offset_eq_iff ρpos pp).mpr rfl
    rw [e1, e2] at h'
    exact h'
  have cutDist (i : Fin n) : distSq a (a + ρ • r i) = ρ ^ 2 := distSq_smul _ _ _ (hr i)
  have offsetCut (i : Fin n) : offset a ρ (a + ρ • r i) = r i := by
    simp only [offset, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      add_sub_cancel_left]
    ext <;> field_simp
  -- the tails of the outer edges
  let tl (i : Fin n) : C(I, I) := tail (tc i) (tcpos i).le (tcle i)
  have tl_zero (i : Fin n) : tl i 0 = cutT i := Subtype.ext (by simp [tl, tail_val, cutT])
  have tl_one (i : Fin n) : tl i 1 = 1 := Subtype.ext (by simp [tl, tail_val])
  have tl_gt (i : Fin n) (u : I) (hu : 0 < (u : ℝ)) : tc i < (tl i u : ℝ) := by
    rw [tail_val]
    have : 0 < (u : ℝ) * (1 - tc i) := mul_pos hu (by have := sle i; have := tclt i; linarith)
    linarith
  have tl_inside (i : Fin n) (u : I) (hu : Inside u) : Inside (tl i u) := by
    refine ⟨(tcpos i).trans (tl_gt i u hu.1), ?_⟩
    rw [tail_val]
    have h1 : 0 < 1 - tc i := by have := sle i; have := tclt i; linarith
    have : (u : ℝ) * (1 - tc i) < 1 - tc i := by nlinarith [hu.2]
    linarith
  have tl_inj (i : Fin n) {u u' : I} (h : tl i u = tl i u') : u = u' := by
    have := congrArg Subtype.val h
    simp only [tl, tail_val] at this
    have h1 : 0 < 1 - tc i := by have := sle i; have := tclt i; linarith
    exact Subtype.ext (by
      have : ((u : ℝ) - u') * (1 - tc i) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · linarith)
  have tailFar (i : Fin n) (u : I) : D.curve (outerEdge i) (tl i u) ≠ pp := by
    rcases eq_or_lt_of_le u.2.1 with h0 | h0
    · have : u = 0 := Subtype.ext h0.symm
      rw [this, tl_zero, cutPoint]; exact cutNe i
    · exact offRim (farOuter i _ (tl_gt i u h0))
  have cont := chart_continuousOn (a := a) hP ρpos
  let G' := cutGraph Γ outerEdge srcNe dstNe outerNe
  let pt : Fin n ⊕ X → Plane := Sum.elim (fun i => Φ (a + ρ • r i)) (fun x => Φ (D.point (some x)))
  let cv : (Inner outerEdge ⊕ Fin n) → C(I, Plane)
    | .inl e => ⟨fun t => Φ (D.curve e.1 t),
        cont.comp_continuous (D.curve e.1).continuous fun t => offRim (farInner e t)⟩
    | .inr i => ⟨fun u => Φ (D.curve (outerEdge i) (tl i u)),
        cont.comp_continuous ((D.curve (outerEdge i)).continuous.comp (tl i).continuous)
          fun u => tailFar i u⟩
  have inj {z z' : Plane} (hz : z ≠ pp) (hz' : z' ≠ pp) (h : Φ z = Φ z') : z = z' :=
    chart_injOn hP ρpos hz hz' h
  let D' : PlaneDrawing G' :=
    { point := pt
      point_injective := by
        intro v w h
        rcases v with i | x <;> rcases w with j | y
        · have h' := inj (cutNe i) (cutNe j) h
          have := congrArg (offset a ρ) h'
          rw [offsetCut, offsetCut] at this
          rw [rInj this]
        · have h' := inj (cutNe i) (offRim (farPoint y)) h
          have := farPoint y; rw [← h', cutDist] at this; exact absurd this (lt_irrefl _)
        · have h' := inj (offRim (farPoint x)) (cutNe j) h
          have := farPoint x; rw [h', cutDist] at this; exact absurd this (lt_irrefl _)
        · have h' := inj (offRim (farPoint x)) (offRim (farPoint y)) h
          have := D.point_injective h'
          simp only [Option.some.injEq] at this
          rw [this]
      curve := cv
      curve_zero := by
        rintro (e | i)
        · change Φ (D.curve e.1 0) = pt (.inr (unwrap (srcNe e)))
          rw [D.curve_zero]; simp only [pt, Sum.elim_inr, some_unwrap]
        · change Φ (D.curve (outerEdge i) (tl i 0)) = pt (.inl i)
          rw [tl_zero, cutPoint]; rfl
      curve_one := by
        rintro (e | i)
        · change Φ (D.curve e.1 1) = pt (.inr (unwrap (dstNe e)))
          rw [D.curve_one]; simp only [pt, Sum.elim_inr, some_unwrap]
        · change Φ (D.curve (outerEdge i) (tl i 1)) = pt (.inr (unwrap (outerNe i)))
          rw [tl_one, D.curve_one]; simp only [pt, Sum.elim_inr, some_unwrap]
      interior_injective := by
        intro e f u v hu hv h
        rcases e with e | i <;> rcases f with f | j
        · have h' := inj (offRim (farInner e u)) (offRim (farInner f v)) h
          obtain ⟨h1, h2⟩ := D.interior_injective _ _ _ _ hu hv h'
          exact ⟨congrArg Sum.inl (Subtype.ext h1), h2⟩
        · have h' := inj (offRim (farInner e u)) (tailFar j v) h
          exact absurd (D.interior_injective _ _ _ _ hu (tl_inside j v hv) h').1 (e.2 j)
        · have h' := inj (tailFar i u) (offRim (farInner f v)) h
          exact absurd (D.interior_injective _ _ _ _ (tl_inside i u hu) hv h').1.symm (f.2 i)
        · have h' := inj (tailFar i u) (tailFar j v) h
          obtain ⟨h1, h2⟩ := D.interior_injective _ _ _ _ (tl_inside i u hu) (tl_inside j v hv) h'
          have hij := outerInj h1
          subst hij
          exact ⟨rfl, tl_inj i h2⟩
      interior_avoids := by
        intro e t ht v h
        rcases v with j | x
        · rcases e with e | i
          · have h' := inj (offRim (farInner e t)) (cutNe j) h
            rw [← cutPoint j] at h'
            exact (e.2 j) (D.interior_injective _ _ _ _ ht (cutInside j) h').1
          · have h' := inj (tailFar i t) (cutNe j) h
            rw [← cutPoint j] at h'
            obtain ⟨h1, h2⟩ := D.interior_injective _ _ _ _ (tl_inside i t ht) (cutInside j) h'
            have hij := outerInj h1
            subst hij
            have e2 := congrArg Subtype.val h2
            have := tl_gt i t ht.1
            simp only [cutT] at e2
            linarith
        · rcases e with e | i
          · have h' := inj (offRim (farInner e t)) (offRim (farPoint x)) h
            exact D.interior_avoids _ _ ht _ h'
          · have h' := inj (tailFar i t) (offRim (farPoint x)) h
            exact D.interior_avoids _ _ (tl_inside i t ht) _ h' }
  refine ⟨D', fun i => ?_, fun x => ?_, fun e t ht => ?_⟩
  · show chart a P ρ (a + ρ • r i) = _
    rw [chart_circle hP ρpos (cutDist i), offsetCut]
  · exact chart_snd_pos hP ρpos (farPoint x)
  · rcases e with e | i
    · exact chart_snd_pos hP ρpos (farInner e t)
    · exact chart_snd_pos hP ρpos (farOuter i _ (tl_gt i t ht.1))

end SymPlGH.ApexCut
