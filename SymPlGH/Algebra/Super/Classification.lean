module

public import SymPlGH.Algebra.Super.CoreQueer
public import SymPlGH.Algebra.Super.Frames
public import SymPlGH.Algebra.Super.MinimalProjectionK
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# (S2) Classification of graded-simple subalgebras

Let `A ⊆ End(ℂ^n)` be graded-simple, spanned by a finite set `s` of matrices with entries in a
good field `F`. Take a minimal projection `f` of the even part `A₀` with entries in `F`
(`exists_minimalProjectionK`); then `f A₀ f = ℂ f`.
* If `f A₁ f = 0` (matrix type), then `f A f = ℂ f`. Trace-orthonormal bases of `A₀ f` and
  `A₁ f`, rescaled by `√(tr f)`, give `g_i` with `g_iᴴ g_j = δ_{ij} f`; isometries onto the
  ranges of `f Π₊` and `f Π₋` give `V`; `matrix_core` concludes.
* Otherwise an odd `y₁ = f y f ≠ 0` gives a self-adjoint odd `h ∈ f A f` with `h² = c f`, `c > 0`,
  and `j = c^{-1/2} h` has `j² = f` and `f A f = ℂ f + ℂ j` (queer type). A rescaled
  trace-orthonormal basis of `A₀ f` gives `g`; an isometry onto the range of `f Π₊` gives `V`
  with `V Vᴴ + j V Vᴴ j = f`; `queer_core` concludes.
Every step stays inside `F`, so the unitary has entries in `F` (`classification_k`). With `F = ℂ`
this is (S2) (`graded_classification`); with `F` the algebraic numbers it is the algebraic clause
(`gradedClassification_algebraic`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Algebra.Super

open Matrix
open scoped BigOperators Kronecker ComplexOrder

variable {n : Type} [Fintype n] [DecidableEq n] {par : n → ZMod 2}

/-- The even part of a graded `*`-subalgebra. -/
def evenSub (A : GradedStarSub par) : Subalgebra ℂ (Matrix n n ℂ) where
  carrier := {x | x ∈ A.carrier ∧ IsHom par 0 x}
  mul_mem' := fun ha hb => ⟨A.carrier.mul_mem ha.1 hb.1, by simpa using ha.2.mul hb.2⟩
  add_mem' := fun ha hb => ⟨A.carrier.add_mem ha.1 hb.1, ha.2.add hb.2⟩
  algebraMap_mem' c := ⟨A.carrier.algebraMap_mem c, by
    rw [Algebra.algebraMap_eq_smul_one]; exact isHom_one.smul c⟩

/-- The even and odd grading projections are orthogonal. -/
theorem evenProj_mul_oddProj : evenProj par * oddProj par = 0 := by
  rw [oddProj, Matrix.mul_sub, Matrix.mul_one, evenProj_mul_self, sub_self]

/-- The odd projection is idempotent. -/
theorem oddProj_mul_self : oddProj par * oddProj par = oddProj par := by
  rw [oddProj, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, evenProj_mul_self,
    sub_self, sub_zero]

/-- The odd grading projection is Hermitian. -/
theorem oddProj_herm : (oddProj par)ᴴ = oddProj par := by
  rw [oddProj, conjTranspose_sub, conjTranspose_one, evenProj_herm]

/-- The odd grading projection has entries in the good field. -/
theorem KMat.oddProj (F : GoodField) : KMat F (oddProj par) :=
  KMat.sub KMat.one (KMat.evenProj F)

/-- For an even orthogonal projection `f` and a diagonal projection `E` (`Π₊` or `Π₋`), `f E` is
an orthogonal projection. -/
theorem proj_mul_proj {f E : Matrix n n ℂ} (hff : f * f = f) (hfh : fᴴ = f) (hEE : E * E = E)
    (hEh : Eᴴ = E) (hc : E * f = f * E) :
    (f * E) * (f * E) = f * E ∧ (f * E)ᴴ = f * E := by
  constructor
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc E, hc, Matrix.mul_assoc, hEE, ← Matrix.mul_assoc, hff]
  · rw [conjTranspose_mul, hfh, hEh, hc]

/-- **(S2) over a good field.** -/
theorem classification_k (F : GoodField) (A : GradedStarSub par) (hA : GradedSimple A)
    (s : Set (Matrix n n ℂ)) (hfin : s.Finite)
    (hspan : Submodule.span ℂ s = Subalgebra.toSubmodule A.carrier) (hK : ∀ x ∈ s, KMat F x) :
    (∃ (p q m : ℕ) (parM : Fin m → ZMod 2) (W : Matrix n ((Fin p ⊕ Fin q) × Fin m) ℂ),
        Wᴴ * W = 1 ∧ W * Wᴴ = 1 ∧
        (∀ i j, W i j ≠ 0 → par i = Sum.elim (fun _ => 0) (fun _ => 1) j.1 + parM j.2) ∧
        (fun x => Wᴴ * x * W) '' (A.carrier : Set (Matrix n n ℂ)) = matrixModel p q m ∧
        KMat F W) ∨
    (∃ (k m : ℕ) (parM : Fin m → ZMod 2) (W : Matrix n ((Fin k × Fin 2) × Fin m) ℂ),
        Wᴴ * W = 1 ∧ W * Wᴴ = 1 ∧
        (∀ i j, W i j ≠ 0 → par i = ((j.1.2 : ℕ) : ZMod 2) + parM j.2) ∧
        (fun x => Wᴴ * x * W) '' (A.carrier : Set (Matrix n n ℂ)) = queerModel k m ∧
        KMat F W) := by
  classical
  have memSpan : ∀ x ∈ A.carrier, x ∈ Submodule.span ℂ s := fun x hx => by
    rw [hspan]; exact hx
  have sA : ∀ y ∈ s, y ∈ A.carrier := fun y hy => by
    have := Submodule.subset_span (R := ℂ) hy
    rw [hspan] at this; exact this
  -- the empty case
  by_cases hn : IsEmpty n
  · left
    refine ⟨0, 0, 0, Fin.elim0, 0, ?_, ?_, ?_, ?_, ?_⟩
    · ext i; exact Fin.elim0 i.2
    · ext i; exact isEmptyElim i
    · intro i; exact isEmptyElim i
    · ext X; constructor
      · intro _; exact ⟨0, by ext i; exact Fin.elim0 i.2⟩
      · intro _; exact ⟨0, A.carrier.zero_mem, by ext i; exact Fin.elim0 i.2⟩
    · intro i; exact isEmptyElim i
  have h1 : (1 : Matrix n n ℂ) ≠ 0 := by
    rw [not_isEmpty_iff] at hn
    obtain ⟨a⟩ := hn
    intro h; have := congrFun (congrFun h a) a; simp at this
  -- a minimal projection of the even part
  have hspan0 : Submodule.span ℂ (evenPart par '' s) = Subalgebra.toSubmodule (evenSub A) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨evenPart_mem (sA y hy), isHom_evenPart y⟩
    · intro x hx
      have hx' : x ∈ evenSub A := hx
      have ex : evenPart par x = x := by rw [hx'.2.evenPart_eq]; exact ite_eq_left rfl
      rw [← ex]
      have hxs := memSpan x hx'.1
      clear ex hx hx'
      induction hxs using Submodule.span_induction with
      | mem y hy => exact Submodule.subset_span ⟨y, hy, rfl⟩
      | zero => rw [evenPart_zero']; exact Submodule.zero_mem _
      | add x y _ _ hx hy => rw [evenPart_add]; exact Submodule.add_mem _ hx hy
      | smul c x _ hx => rw [evenPart_smul]; exact Submodule.smul_mem _ c hx
  obtain ⟨f, hfS, hff, hfh, hf0, hfK, hfmin⟩ := exists_minimalProjectionK F (evenSub A)
    (fun x hx => ⟨A.star_mem x hx.1, hx.2.conjTranspose⟩) (evenPart par '' s) hspan0
    (by rintro _ ⟨y, hy, rfl⟩; exact (hK y hy).evenPart) h1
  have hfA : f ∈ A.carrier := hfS.1
  have hfhom : IsHom par 0 f := hfS.2
  have scalar : ∀ x ∈ A.carrier, IsHom par 0 x → f * x * f = x → ∃ c : ℂ, x = c • f := by
    intro x hx hxh hfx
    obtain ⟨c, hc⟩ := hfmin x ⟨hx, hxh⟩
    exact ⟨c, hfx ▸ hc⟩
  have fstar : ∀ x : Matrix n n ℂ, x * f = x → f * xᴴ = xᴴ := by
    intro x hx; conv_rhs => rw [← hx]
    rw [conjTranspose_mul, hfh]
  -- the span of `A₀ f`
  set H0 := (fun y => evenPart par y * f) '' s with hH0
  have memH0 : ∀ x ∈ A.carrier, evenPart par x * f ∈ Submodule.span ℂ H0 := by
    intro x hx
    have hxs := memSpan x hx
    clear hx
    induction hxs using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span ⟨y, hy, rfl⟩
    | zero => rw [evenPart_zero', Matrix.zero_mul]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [evenPart_add, Matrix.add_mul]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [evenPart_smul, Matrix.smul_mul]; exact Submodule.smul_mem _ c hx
  have spanH0 : ∀ x ∈ Submodule.span ℂ H0, x ∈ A.carrier ∧ IsHom par 0 x ∧ x * f = x := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y, hy, rfl⟩ := hx
      refine ⟨A.carrier.mul_mem (evenPart_mem (sA y hy)) hfA, by
        simpa using (isHom_evenPart y).mul hfhom, by rw [Matrix.mul_assoc, hff]⟩
    | zero => exact ⟨A.carrier.zero_mem, isHom_zero 0, Matrix.zero_mul _⟩
    | add x y _ _ hx hy =>
      exact ⟨A.carrier.add_mem hx.1 hy.1, hx.2.1.add hy.2.1, by rw [Matrix.add_mul, hx.2.2, hy.2.2]⟩
    | smul c x _ hx =>
      exact ⟨A.carrier.smul_mem hx.1 c, hx.2.1.smul c, by rw [Matrix.smul_mul, hx.2.2]⟩
  have evenFix : ∀ x ∈ A.carrier, IsHom par 0 x → x * f = x → x ∈ Submodule.span ℂ H0 := by
    intro x hx hxh hxf
    have := memH0 x hx
    rwa [hxh.evenPart_eq, ite_eq_left rfl, hxf] at this
  have H0fin : H0.Finite := hfin.image _
  have H0K : ∀ x ∈ H0, KMat F x := by
    rintro _ ⟨y, hy, rfl⟩; exact (hK y hy).evenPart.mul hfK
  -- a frame of a span of homogeneous elements of `A f`
  have frame : ∀ (H : Set (Matrix n n ℂ)) (e : ZMod 2), H.Finite → (∀ x ∈ H, KMat F x) →
      (∀ x ∈ Submodule.span ℂ H, x ∈ A.carrier ∧ IsHom par e x ∧ x * f = x) →
      (∀ x ∈ A.carrier, IsHom par 0 x → f * x * f = x → ∃ c : ℂ, x = c • f) →
      ∃ (k : ℕ) (g : Fin k → Matrix n n ℂ), (∀ i, g i ∈ A.carrier) ∧ (∀ i, IsHom par e (g i)) ∧
        (∀ i, g i * f = g i) ∧ (∀ i l, (g i)ᴴ * g l = if i = l then f else 0) ∧
        (∀ i, KMat F (g i)) ∧
        ∀ x ∈ Submodule.span ℂ H, ∃ c : Fin k → ℂ, x = ∑ i, c i • g i := by
    intro H e Hfin HK Hprop sc
    obtain ⟨k, B, Borth, Bspan, BK⟩ := exists_orthonormal_matrices F H Hfin HK
    have Bp : ∀ i, B i ∈ A.carrier ∧ IsHom par e (B i) ∧ B i * f = B i := fun i =>
      Hprop _ (Bspan ▸ Submodule.subset_span ⟨i, rfl⟩)
    obtain ⟨t, ht0, htK, horth⟩ := exists_frame_of_traceOrthonormal F hff hfh hf0 hfK B Borth
      (fun i l => sc _ (A.carrier.mul_mem (A.star_mem _ (Bp i).1) (Bp l).1)
        (by simpa [← two_mul, show (2 : ZMod 2) = 0 by decide] using
          (Bp i).2.1.conjTranspose.mul (Bp l).2.1)
        (by simp only [Matrix.mul_assoc, (Bp l).2.2]
            rw [← Matrix.mul_assoc, fstar _ (Bp i).2.2]))
    refine ⟨k, fun i => t • B i, fun i => A.carrier.smul_mem (Bp i).1 t,
      fun i => (Bp i).2.1.smul t, fun i => by rw [Matrix.smul_mul, (Bp i).2.2], horth,
      fun i => (BK i).smul htK, fun x hx => ?_⟩
    rw [← Bspan] at hx
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hx
    refine ⟨fun i => c i * t⁻¹, ?_⟩
    rw [← hc]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul, mul_assoc, inv_mul_cancel₀ ht0, mul_one]
  by_cases hq : ∃ y ∈ s, f * oddPart par y * f ≠ 0
  · /- queer type -/
    right
    obtain ⟨y, hys, hy⟩ := hq
    set y1 := f * oddPart par y * f with hy1
    have yA : y1 ∈ A.carrier :=
      A.carrier.mul_mem (A.carrier.mul_mem hfA (oddPart_mem (sA y hys))) hfA
    have y1hom : IsHom par 1 y1 := by simpa using (hfhom.mul (isHom_oddPart y)).mul hfhom
    have y1K : KMat F y1 := (hfK.mul (hK y hys).oddPart).mul hfK
    have fy1 : f * y1 = y1 := by simp only [hy1, ← Matrix.mul_assoc, hff]
    have y1f : y1 * f = y1 := by simp only [hy1, Matrix.mul_assoc, hff]
    have fy1h : f * y1ᴴ = y1ᴴ := fstar _ y1f
    have y1hf : y1ᴴ * f = y1ᴴ := by
      have := congrArg conjTranspose fy1
      rwa [conjTranspose_mul, hfh] at this
    -- a self-adjoint odd element of `f A f`
    obtain ⟨h, hA', hhom, hhh, hhK, hh0, fh, hf'⟩ : ∃ h : Matrix n n ℂ, h ∈ A.carrier ∧
        IsHom par 1 h ∧ hᴴ = h ∧ KMat F h ∧ h ≠ 0 ∧ f * h = h ∧ h * f = h := by
      by_cases hs : y1 + y1ᴴ = 0
      · have hsub : IsHom par 1 (y1 - y1ᴴ) := by
          rw [sub_eq_add_neg, ← neg_one_smul ℂ]; exact y1hom.add (y1hom.conjTranspose.smul _)
        refine ⟨Complex.I • (y1 - y1ᴴ), A.carrier.smul_mem
          (A.carrier.sub_mem yA (A.star_mem _ yA)) _, hsub.smul _, ?_,
          (y1K.sub y1K.conjTranspose).smul F.I_mem, ?_, ?_, ?_⟩
        · rw [conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose, Complex.star_def,
            Complex.conj_I, neg_smul, ← smul_neg, neg_sub]
        · intro h0
          rw [smul_eq_zero] at h0
          rcases h0 with h0 | h0
          · exact Complex.I_ne_zero h0
          · apply hy
            have e : (2 : ℂ) • y1 = (y1 + y1ᴴ) + (y1 - y1ᴴ) := by rw [two_smul]; abel
            rw [hs, h0, add_zero, smul_eq_zero] at e
            exact e.resolve_left two_ne_zero
        · rw [Matrix.mul_smul, Matrix.mul_sub, fy1, fy1h]
        · rw [Matrix.smul_mul, Matrix.sub_mul, y1f, y1hf]
      · refine ⟨y1 + y1ᴴ, A.carrier.add_mem yA (A.star_mem _ yA), y1hom.add y1hom.conjTranspose,
          ?_, y1K.add y1K.conjTranspose, hs, ?_, ?_⟩
        · rw [conjTranspose_add, conjTranspose_conjTranspose, add_comm]
        · rw [Matrix.mul_add, fy1, fy1h]
        · rw [Matrix.add_mul, y1f, y1hf]
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    have hhA : h * h ∈ A.carrier := A.carrier.mul_mem hA' hA'
    have hheven : IsHom par 0 (h * h) := by have := hhom.mul hhom; rwa [h11] at this
    obtain ⟨c, hc⟩ := scalar (h * h) hhA hheven (by
      rw [← Matrix.mul_assoc, fh, Matrix.mul_assoc, hf'])
    -- `c` is a positive real in `F`
    obtain ⟨b0, a, hba⟩ : ∃ b a, f b a ≠ 0 := by
      by_contra hne
      exact hf0 (Matrix.ext fun b a => by by_contra hba; exact hne ⟨b, a, hba⟩)
    set rf := ∑ b, Complex.normSq (f b a) with hrf
    set rh := ∑ b, Complex.normSq (h b a) with hrh
    have rf_pos : 0 < rf := Finset.sum_pos' (fun b _ => Complex.normSq_nonneg _)
      ⟨b0, Finset.mem_univ _, Complex.normSq_pos.2 hba⟩
    have rh_nn : 0 ≤ rh := Finset.sum_nonneg fun b _ => Complex.normSq_nonneg _
    have faa : f a a = (rf : ℂ) := by
      rw [← conjTranspose_mul_self_diag, hfh, hff]
    have hhaa : (h * h) a a = (rh : ℂ) := by
      rw [← conjTranspose_mul_self_diag, hhh]
    have ceq : c * rf = rh := by
      have := congrFun (congrFun hc a) a
      rw [Matrix.smul_apply, smul_eq_mul, faa, hhaa] at this
      exact this.symm
    have c_real : c = ((rh / rf : ℝ) : ℂ) := by
      push_cast
      rw [← ceq, mul_div_assoc, div_self (by exact_mod_cast rf_pos.ne'), mul_one]
    set r := rh / rf with hr
    have r_pos : 0 < r := by
      rcases (div_nonneg rh_nn rf_pos.le).lt_or_eq with hlt | heq
      · exact hlt
      · exfalso
        apply hh0
        have : h * h = 0 := by rw [hc, c_real, hr, ← heq]; simp
        rw [← conjTranspose_mul_self_eq_zero, hhh]; exact this
    have cK : c ∈ F.K := by
      have e : c = (h * h) a a / f a a := by
        rw [faa, hhaa, ← ceq, mul_div_assoc, div_self (by exact_mod_cast rf_pos.ne'), mul_one]
      rw [e]; exact F.K.div_mem ((hhK.mul hhK) a a) (hfK a a)
    have rK : (r : ℂ) ∈ F.K := c_real ▸ cK
    set t : ℂ := (((Real.sqrt r)⁻¹ : ℝ) : ℂ) with ht
    have tK : t ∈ F.K := by
      rw [ht, Complex.ofReal_inv]; exact F.K.inv_mem (F.sqrt_mem r r_pos.le rK)
    have tt : t * t * c = 1 := by
      rw [ht, c_real, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← mul_inv,
        Real.mul_self_sqrt r_pos.le, inv_mul_cancel₀ r_pos.ne', Complex.ofReal_one]
    have tstar : star t = t := by rw [ht, Complex.star_def, Complex.conj_ofReal]
    set j := t • h with hj
    have jA : j ∈ A.carrier := A.carrier.smul_mem hA' t
    have jhom : IsHom par 1 j := hhom.smul t
    have jh : jᴴ = j := by rw [hj, conjTranspose_smul, tstar, hhh]
    have jj : j * j = f := by
      rw [hj, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc, smul_smul, tt, one_smul]
    have fj : f * j = j := by rw [hj, Matrix.mul_smul, fh]
    have jf : j * f = j := by rw [hj, Matrix.smul_mul, hf']
    have jK : KMat F j := hhK.smul tK
    -- `f A f = ℂ f + ℂ j`
    have corner : ∀ x ∈ A.carrier, ∃ a b : ℂ, f * x * f = a • f + b • j := by
      intro x hx
      obtain ⟨a, ha⟩ := hfmin _ ⟨evenPart_mem hx, isHom_evenPart x⟩
      set o := f * oddPart par x * f with ho
      have oA : o ∈ A.carrier :=
        A.carrier.mul_mem (A.carrier.mul_mem hfA (oddPart_mem hx)) hfA
      have ohom : IsHom par 1 o := by simpa using (hfhom.mul (isHom_oddPart x)).mul hfhom
      have fo : f * o = o := by simp only [ho, ← Matrix.mul_assoc, hff]
      have of : o * f = o := by simp only [ho, Matrix.mul_assoc, hff]
      obtain ⟨b, hb⟩ := scalar (o * j) (A.carrier.mul_mem oA jA)
        (by have := ohom.mul jhom; rwa [h11] at this)
        (by rw [← Matrix.mul_assoc, fo, Matrix.mul_assoc, jf])
      refine ⟨a, b, ?_⟩
      have oeq : o = b • j := by
        rw [← of, ← jj, ← Matrix.mul_assoc, hb, Matrix.smul_mul, fj]
      conv_lhs => rw [← evenPart_add_oddPart (par := par) x]
      rw [Matrix.mul_add, Matrix.add_mul, ha, ← ho, oeq]
    -- the frame `g`
    obtain ⟨k, g, gA, ghom, gf, gorth, gK, gcomb⟩ := frame H0 0 H0fin H0K spanH0 scalar
    have gspan : ∀ u ∈ A.carrier, u * f = u →
        ∃ c d : Fin k → ℂ, u = ∑ i, c i • g i + ∑ i, d i • (g i * j) := by
      intro u hu huf
      have u0 : evenPart par u * f = evenPart par u := by
        rw [← evenPart_mul_even hfhom, huf]
      have u1 : oddPart par u * f = oddPart par u := by
        rw [← oddPart_mul_even hfhom, huf]
      obtain ⟨c, hc⟩ := gcomb _ (u0 ▸ memH0 u hu)
      obtain ⟨d, hd⟩ := gcomb _ (evenFix (oddPart par u * j)
        (A.carrier.mul_mem (oddPart_mem hu) jA)
        (by have := (isHom_oddPart (par := par) u).mul jhom; rwa [h11] at this)
        (by rw [Matrix.mul_assoc, jf]))
      refine ⟨c, d, ?_⟩
      conv_lhs => rw [← evenPart_add_oddPart (par := par) u]
      congr 1
      rw [← u1, ← jj, ← Matrix.mul_assoc, hd, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by rw [Matrix.smul_mul]
    -- the isometry `V` onto the range of `f Π₊`
    have Ecomm : evenProj par * f = f * evenProj par := evenProj_comm_of_even hfhom
    obtain ⟨PP, Ph⟩ := proj_mul_proj hff hfh evenProj_mul_self evenProj_herm Ecomm
    obtain ⟨m, V, Viso, VVh, VK⟩ := exists_isometryK F PP Ph (hfK.mul (KMat.evenProj F))
    have PV : f * evenProj par * V = V := by rw [← VVh, Matrix.mul_assoc, Viso, Matrix.mul_one]
    have fV : f * V = V := by rw [← PV, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hff]
    have EV : evenProj par * V = V := by
      rw [← PV, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Ecomm, Matrix.mul_assoc f,
        evenProj_mul_self]
    have Vproj : V * Vᴴ + j * (V * Vᴴ) * j = f := by
      rw [VVh, ← Matrix.mul_assoc j f, jf, Matrix.mul_assoc j, evenProj_mul_of_odd jhom,
        ← Matrix.mul_assoc, jj, ← Matrix.mul_add, evenProj_add_oddProj, Matrix.mul_one]
    obtain ⟨W1, W2, W3, W4⟩ := queer_core hA hfA hff hfh hf0 hfhom jA jhom jh jj fj jf corner g gA
      ghom gf gorth gspan V Viso Vproj fV (fun a μ h => par_eq_zero_of_evenProj EV a μ h)
    refine ⟨k, m, fun _ => 0, _, W1, W2, W3, W4, ?_⟩
    intro a iμ
    have JK : ∀ s, KMat F (jSel f j s) := fun s => by unfold jSel; split_ifs <;> assumption
    exact (((gK iμ.1.1).mul (JK iμ.1.2)).mul VK) a iμ.2
  · /- matrix type -/
    left
    have oddZero : ∀ x ∈ A.carrier, f * oddPart par x * f = 0 := by
      intro x hx
      have hxs := memSpan x hx
      clear hx
      induction hxs using Submodule.span_induction with
      | mem y hy => by_contra hne; exact hq ⟨y, hy, hne⟩
      | zero => rw [oddPart_zero', Matrix.mul_zero, Matrix.zero_mul]
      | add x y _ _ hx hy => rw [oddPart_add, Matrix.mul_add, Matrix.add_mul, hx, hy, add_zero]
      | smul c x _ hx => rw [oddPart_smul, Matrix.mul_smul, Matrix.smul_mul, hx, smul_zero]
    have corner : ∀ x ∈ A.carrier, ∃ c : ℂ, f * x * f = c • f := by
      intro x hx
      obtain ⟨a, ha⟩ := hfmin _ ⟨evenPart_mem hx, isHom_evenPart x⟩
      refine ⟨a, ?_⟩
      conv_lhs => rw [← evenPart_add_oddPart (par := par) x]
      rw [Matrix.mul_add, Matrix.add_mul, ha, oddZero x hx, add_zero]
    have scalarAll : ∀ x ∈ A.carrier, IsHom par 0 x → f * x * f = x → ∃ c : ℂ, x = c • f :=
      fun x hx _ hfx => by obtain ⟨c, hc⟩ := corner x hx; exact ⟨c, hfx ▸ hc⟩
    set H1 := (fun y => oddPart par y * f) '' s with hH1
    have memH1 : ∀ x ∈ A.carrier, oddPart par x * f ∈ Submodule.span ℂ H1 := by
      intro x hx
      have hxs := memSpan x hx
      clear hx
      induction hxs using Submodule.span_induction with
      | mem y hy => exact Submodule.subset_span ⟨y, hy, rfl⟩
      | zero => rw [oddPart_zero', Matrix.zero_mul]; exact Submodule.zero_mem _
      | add x y _ _ hx hy => rw [oddPart_add, Matrix.add_mul]; exact Submodule.add_mem _ hx hy
      | smul c x _ hx => rw [oddPart_smul, Matrix.smul_mul]; exact Submodule.smul_mem _ c hx
    have spanH1 : ∀ x ∈ Submodule.span ℂ H1, x ∈ A.carrier ∧ IsHom par 1 x ∧ x * f = x := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨y, hy, rfl⟩ := hx
        refine ⟨A.carrier.mul_mem (oddPart_mem (sA y hy)) hfA, by
          simpa using (isHom_oddPart y).mul hfhom, by rw [Matrix.mul_assoc, hff]⟩
      | zero => exact ⟨A.carrier.zero_mem, isHom_zero 1, Matrix.zero_mul _⟩
      | add x y _ _ hx hy =>
        exact ⟨A.carrier.add_mem hx.1 hy.1, hx.2.1.add hy.2.1, by
          rw [Matrix.add_mul, hx.2.2, hy.2.2]⟩
      | smul c x _ hx =>
        exact ⟨A.carrier.smul_mem hx.1 c, hx.2.1.smul c, by rw [Matrix.smul_mul, hx.2.2]⟩
    have H1K : ∀ x ∈ H1, KMat F x := by
      rintro _ ⟨y, hy, rfl⟩; exact (hK y hy).oddPart.mul hfK
    obtain ⟨p, g0, g0A, g0hom, g0f, g0orth, g0K, g0comb⟩ :=
      frame H0 0 H0fin H0K spanH0 scalarAll
    obtain ⟨q, g1, g1A, g1hom, g1f, g1orth, g1K, g1comb⟩ :=
      frame H1 1 (hfin.image _) H1K spanH1 scalarAll
    let g : Fin p ⊕ Fin q → Matrix n n ℂ := Sum.elim g0 g1
    have cross : ∀ (x y : Matrix n n ℂ), x ∈ A.carrier → y ∈ A.carrier → x * f = x → y * f = y →
        IsHom par 1 (xᴴ * y) → xᴴ * y = 0 := by
      intro x y hx hy hxf hyf hodd
      obtain ⟨c, hc⟩ := corner _ (A.carrier.mul_mem (A.star_mem _ hx) hy)
      have e : f * (xᴴ * y) * f = xᴴ * y := by
        simp only [Matrix.mul_assoc, hyf]
        rw [← Matrix.mul_assoc, fstar _ hxf]
      rw [e] at hc
      rw [hc]
      refine IsHom.eq_zero_of_isHom_one (hfhom.smul c) ?_
      rw [← hc]; exact hodd
    have gorth : ∀ i l, (g i)ᴴ * g l = if i = l then f else 0 := by
      rintro (i | i) (l | l)
      · simp only [g, Sum.elim_inl, g0orth, Sum.inl.injEq]
      · simp only [g, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ↓reduceIte]
        exact cross _ _ (g0A i) (g1A l) (g0f i) (g1f l) (by
          simpa using (g0hom i).conjTranspose.mul (g1hom l))
      · simp only [g, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ↓reduceIte]
        exact cross _ _ (g1A i) (g0A l) (g1f i) (g0f l) (by
          simpa using (g1hom i).conjTranspose.mul (g0hom l))
      · simp only [g, Sum.elim_inr, g1orth, Sum.inr.injEq]
    have gspan : ∀ u ∈ A.carrier, u * f = u → ∃ c : Fin p ⊕ Fin q → ℂ, u = ∑ i, c i • g i := by
      intro u hu huf
      have u0 : evenPart par u * f = evenPart par u := by
        rw [← evenPart_mul_even hfhom, huf]
      have u1 : oddPart par u * f = oddPart par u := by
        rw [← oddPart_mul_even hfhom, huf]
      obtain ⟨c0, hc0⟩ := g0comb _ (u0 ▸ memH0 u hu)
      obtain ⟨c1, hc1⟩ := g1comb _ (u1 ▸ memH1 u hu)
      refine ⟨Sum.elim c0 c1, ?_⟩
      rw [Fintype.sum_sum_type]
      conv_lhs => rw [← evenPart_add_oddPart (par := par) u]
      rw [hc0, hc1]
      rfl
    -- the isometry `V` onto the range of `f`, with homogeneous columns
    have Ecomm : evenProj par * f = f * evenProj par := evenProj_comm_of_even hfhom
    have Ocomm : oddProj par * f = f * oddProj par := oddProj_comm_of_even hfhom
    obtain ⟨PP0, Ph0⟩ := proj_mul_proj hff hfh evenProj_mul_self evenProj_herm Ecomm
    obtain ⟨PP1, Ph1⟩ := proj_mul_proj hff hfh oddProj_mul_self oddProj_herm Ocomm
    obtain ⟨m0, V0, V0iso, V0V, V0K⟩ := exists_isometryK F PP0 Ph0 (hfK.mul (KMat.evenProj F))
    obtain ⟨m1, V1, V1iso, V1V, V1K⟩ := exists_isometryK F PP1 Ph1 (hfK.mul (KMat.oddProj F))
    have PV0 : f * evenProj par * V0 = V0 := by
      rw [← V0V, Matrix.mul_assoc, V0iso, Matrix.mul_one]
    have PV1 : f * oddProj par * V1 = V1 := by
      rw [← V1V, Matrix.mul_assoc, V1iso, Matrix.mul_one]
    have EV0 : evenProj par * V0 = V0 := by
      rw [← PV0, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Ecomm, Matrix.mul_assoc f,
        evenProj_mul_self]
    have OV1 : oddProj par * V1 = V1 := by
      rw [← PV1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Ocomm, Matrix.mul_assoc f,
        oddProj_mul_self]
    have V01 : V0ᴴ * V1 = 0 := by
      rw [← EV0, ← OV1, conjTranspose_mul, evenProj_herm, Matrix.mul_assoc,
        ← Matrix.mul_assoc (evenProj par), evenProj_mul_oddProj, Matrix.zero_mul,
        Matrix.mul_zero]
    have V10 : V1ᴴ * V0 = 0 := by
      rw [← conjTranspose_conjTranspose (V1ᴴ * V0), conjTranspose_mul, conjTranspose_conjTranspose,
        V01, conjTranspose_zero]
    let e : Fin (m0 + m1) ≃ Fin m0 ⊕ Fin m1 := finSumFinEquiv.symm
    let V' : Matrix n (Fin m0 ⊕ Fin m1) ℂ := fromCols V0 V1
    let V : Matrix n (Fin (m0 + m1)) ℂ := V'.submatrix id e
    have V'iso : V'ᴴ * V' = 1 := by
      rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul_fromCols, V0iso, V1iso,
        V01, V10, fromBlocks_one]
    have V'proj : V' * V'ᴴ = f := by
      rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows, V0V, V1V,
        ← Matrix.mul_add, evenProj_add_oddProj, Matrix.mul_one]
    have Viso : Vᴴ * V = 1 := by
      have : Vᴴ * V = (V'ᴴ * V').submatrix e e := by
        rw [conjTranspose_submatrix]
        exact submatrix_mul_equiv V'ᴴ V' e (Equiv.refl n) e
      rw [this, V'iso, submatrix_one_equiv]
    have Vproj : V * Vᴴ = f := by
      have : V * Vᴴ = (V' * V'ᴴ).submatrix id id := by
        rw [conjTranspose_submatrix]
        exact submatrix_mul_equiv V' V'ᴴ id e id
      rw [this, V'proj, submatrix_id_id]
    let parM : Fin (m0 + m1) → ZMod 2 := fun μ => Sum.elim (fun _ => 0) (fun _ => 1) (e μ)
    have Vhom : ∀ a μ, V a μ ≠ 0 → par a = parM μ := by
      intro a μ hV
      change V' a (e μ) ≠ 0 at hV
      change par a = Sum.elim (fun _ => 0) (fun _ => 1) (e μ)
      generalize e μ = z at hV ⊢
      rcases z with i | i
      · exact par_eq_zero_of_evenProj EV0 a i hV
      · exact par_eq_one_of_oddProj OV1 a i hV
    obtain ⟨W1, W2, W3, W4⟩ := matrix_core hA hfA hff hfh hf0 corner g
      (fun i => by rcases i with i | i; exacts [g0A i, g1A i])
      (fun i => by rcases i with i | i; exacts [g0hom i, g1hom i])
      (fun i => by rcases i with i | i; exacts [g0f i, g1f i]) gorth gspan parM V Viso Vproj Vhom
    refine ⟨p, q, m0 + m1, parM, _, W1, W2, W3, W4, ?_⟩
    have gK : ∀ i, KMat F (g i) := fun i => by rcases i with i | i; exacts [g0K i, g1K i]
    have VK : KMat F V := by
      intro a μ
      change V' a (e μ) ∈ F.K
      generalize e μ = z
      rcases z with i | i
      · exact V0K a i
      · exact V1K a i
    intro a iμ
    exact ((gK iμ.1).mul VK) a iμ.2

/-- **(S2)** -/
theorem graded_classification : GradedClassificationStatement := by
  intro n _ _ par A hA
  obtain ⟨S, hS⟩ := IsNoetherian.noetherian (Subalgebra.toSubmodule A.carrier)
  rcases classification_k GoodField.top A hA S S.finite_toSet hS
      (fun _ _ _ _ => Subfield.mem_top _) with
    ⟨p, q, m, parM, W, h1, h2, h3, h4, -⟩ | ⟨k, m, parM, W, h1, h2, h3, h4, -⟩
  · exact Or.inl ⟨p, q, m, parM, W, h1, h2, h3, h4⟩
  · exact Or.inr ⟨k, m, parM, W, h1, h2, h3, h4⟩

/-- **(S2), algebraic clause.** -/
theorem gradedClassification_algebraic : GradedClassificationAlgebraicStatement := by
  intro n _ _ par A hA ⟨s, hs, hsK⟩
  rcases classification_k GoodField.algebraic A hA s s.finite_toSet hs
      (fun x hx i j => GoodField.mem_algebraic_iff.2 (hsK x hx i j)) with
    ⟨p, q, m, parM, W, h1, h2, h3, h4, hW⟩ | ⟨k, m, parM, W, h1, h2, h3, h4, hW⟩
  · exact Or.inl ⟨p, q, m, parM, W, h1, h2, h3, h4,
      fun i j => GoodField.mem_algebraic_iff.1 (hW i j)⟩
  · exact Or.inr ⟨k, m, parM, W, h1, h2, h3, h4,
      fun i j => GoodField.mem_algebraic_iff.1 (hW i j)⟩

end SymPlGH.Algebra.Super
