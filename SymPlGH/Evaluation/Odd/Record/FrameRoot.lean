module

public import SymPlGH.Evaluation.Odd.Record.AvailableRoot
public import SymPlGH.Evaluation.Odd.Record.OldFrameRoot
public import SymPlGH.Core.AlgebraicMatrixEntries
public import SymPlGH.Evaluation.Frames.FrameAlgebraic

/-!
# The root of the record datum chosen at the frame (Section 14)

Theorem 15.1 and Lemmas 14.37 and 15.17
(Lemma 14.37: one fixed number field containing every fixed constant).

The root and the reading block are data of the regular reference alone: a minimal nonzero projection `h` of the
compressed frame algebra available for the actual elements, and a minimal central idempotent `e` under it, both
algebraic (`FrameRootAt`). They exist for every slot resolution with an actuality predicate (`exists_frameRootAt`), on
the reference without letters: a minimal available projection exists, it is algebraic as an idempotent with an
algebraic nonzero multiple (`ComplexRecordData.algebraic_of_smul_idem`, for any reference with algebraic structure
constants; `algebraic_of_smul_idem`), and a minimal central idempotent under it is algebraic. At such
a pair the datum on any old letters with mate carriers, genuine cups and caps and natural actions has its laws
(`FrameRootAt.laws`), the root is a minimal available projection of the datum (`FrameRootAt.minimal_available_proj`),
and every positive actual central element acts on the root by its reading (`FrameRootAt.root_scalar`). The compressed
product and unit are algebraic for algebraic crossings and coordinates (`compMulOf_algebraic`,
`compressedUnit_algebraic`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Frames SymPlGH.Even.Record

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k)

/-- **The root of the regular reference** (Section 15): `h` a minimal nonzero central idempotent of the
compressed frame algebra among those available for the actual elements `Act`, and `e` a minimal central idempotent
under `h`, both algebraic. -/
structure FrameRootAt (Act : (Fin k → ℂ) → Prop) (h e : Fin k → ℂ) : Prop where
  central : CompCentral (R := R) h
  idem : compProd (R := R) h h = h
  act : Act h
  ne_zero : h ≠ 0
  minimal : ∀ p, CompCentral (R := R) p → compProd (R := R) p p = p → (p = 0 ∨ Act p) →
    compProd (R := R) p h = p → p = 0 ∨ p = h
  algebraic : ∀ i, IsAlgebraic ℚ (h i)
  reading_algebraic : ∀ i, IsAlgebraic ℚ (e i)
  under : compProd (R := R) h e = e
  readingCentral : CompCentral (R := R) e
  readingIdem : compProd (R := R) e e = e
  reading_ne_zero : e ≠ 0
  readingMinimal : ∀ z, CompCentral (R := R) z → ∃ c : ℂ, compProd (R := R) z e = c • e

/-- **An idempotent with an algebraic nonzero multiple is algebraic** when the structure constants of the reference
are (Section 15): `c² h = c (c h)` expresses `c` through the entries of `c h`. -/
theorem _root_.SymPlGH.Evaluation.Odd.Record.ComplexRecordData.algebraic_of_smul_idem (C : ComplexRecordData)
    (hmul : ∀ i ab, IsAlgebraic ℚ (C.mul i ab)) {h : Fin C.rdim → ℂ} (hidem : C.prod h h = h) (h0 : h ≠ 0)
    {c : ℂ} (hc : c ≠ 0) (hca : ∀ i, IsAlgebraic ℚ (c * h i)) : ∀ i, IsAlgebraic ℚ (h i) := by
  obtain ⟨i₀, hi₀⟩ : ∃ i, h i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact h0 (funext hall)
  have hsq : ∀ i, (∑ x, ∑ y, C.mul i (x, y) * (c * h x) * (c * h y)) = c * (c * h i) := by
    intro i
    have e : (∑ x, ∑ y, C.mul i (x, y) * (c * h x) * (c * h y)) =
        c * c * ∑ x, ∑ y, C.mul i (x, y) * h x * h y := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [e, show (∑ x, ∑ y, C.mul i (x, y) * h x * h y) = C.prod h h i from rfl, hidem]
    ring
  have halg_sum : IsAlgebraic ℚ (∑ x, ∑ y, C.mul i₀ (x, y) * (c * h x) * (c * h y)) :=
    SymPlGH.AlgEntries.sum _ _ fun x _ => SymPlGH.AlgEntries.sum _ _ fun y _ =>
      ((hmul i₀ (x, y)).mul (hca x)).mul (hca y)
  have hcalg : IsAlgebraic ℚ c := by
    have hv : c * h i₀ ≠ 0 := mul_ne_zero hc hi₀
    have : c = (∑ x, ∑ y, C.mul i₀ (x, y) * (c * h x) * (c * h y)) / (c * h i₀) := by
      rw [hsq, mul_div_assoc, div_self hv, mul_one]
    rw [this]
    exact halg_sum.mul (hca i₀).inv
  intro i
  have : h i = (c * h i) * c⁻¹ := by field_simp
  rw [this]
  exact (hca i).mul hcalg.inv

/-- **The compressed product is algebraic** (for Lemma 14.32) for algebraic crossings and
coordinates of the resolution. -/
theorem compMulOf_algebraic (alg : ∀ s t x y, IsAlgebraic ℚ (F.cross s t x y)) (hι : ∀ x i, IsAlgebraic ℚ (R.ι x i)) :
    ∀ i ab, IsAlgebraic ℚ (F.compMulOf sort R.ι i ab) := by
  have hstar : ∀ x i, IsAlgebraic ℚ (star (R.ι x i)) := fun x i => SymPlGH.AlgEntries.star (hι x i)
  exact fun t xz => SymPlGH.AlgEntries.sum _ _ fun d _ => SymPlGH.AlgEntries.sum _ _ fun e' _ =>
    SymPlGH.AlgEntries.sum _ _ fun f _ =>
      (((hstar d t).mul (F.frameMul_algebraic alg sort d (e', f))).mul (hι e' xz.1)).mul (hι f xz.2)

/-- **The compressed unit is algebraic** (for Lemma 14.32) for algebraic coordinates of the resolution. -/
theorem compressedUnit_algebraic (hι : ∀ x i, IsAlgebraic ℚ (R.ι x i)) :
    ∀ i, IsAlgebraic ℚ ((R.ιᴴ *ᵥ F.frameUnit sort) i) := by
  intro i
  rw [Matrix.mulVec, dotProduct]
  refine SymPlGH.AlgEntries.sum _ _ fun x _ => (SymPlGH.AlgEntries.star (hι x i)).mul ?_
  exact isAlgebraic_one

/-- The inputs of the datum without letters. -/
abbrev frameInputs (k : ℕ) :
    EvenRecordInputs F (EvenLetterFamily.ofOld 0 (fun x => x.elim0) (fun x => x.elim0) id) k where
  slots _ := 0
  slotAction _ := 0
  letterSort x := x.elim0
  reader x := x.elim0
  coupons := 0
  couponIn c := c.elim0
  couponOut c := c.elim0
  coupon c := c.elim0
  cup x := x.elim0
  cap x := x.elim0
  root := 0
  reading := 0

/-- **The reference of the frame**: the datum without letters on the slot resolution. Its product, unit and centre
are those of the compressed frame algebra. -/
abbrev frameReference : ComplexRecordData :=
  evenComplexData (EvenLetterFamily.ofOld 0 (fun x => x.elim0) (fun x => x.elim0) id) sort R.ι
    ((frameInputs (F := F) k).withResolution _ R (fun x => x.elim0))

/-- The frame reference satisfies the reference laws. -/
theorem frameReference_laws : (frameReference R).ReferenceLaws :=
  old_reference_laws R 0 (fun x => x.elim0) (fun x => x.elim0) id (frameInputs k) (fun x => x.elim0)

/-- An algebraic nonzero multiple of an idempotent with algebraic structure constants makes it algebraic
(`ComplexRecordData.algebraic_of_smul_idem` at the reference of the frame). -/
theorem algebraic_of_smul_idem (hmul : ∀ i ab, IsAlgebraic ℚ (F.compMulOf sort R.ι i ab)) {h : Fin k → ℂ}
    (hidem : compProd (R := R) h h = h) (h0 : h ≠ 0) {c : ℂ} (hc : c ≠ 0)
    (hca : ∀ i, IsAlgebraic ℚ (c * h i)) : ∀ i, IsAlgebraic ℚ (h i) :=
  (frameReference R).algebraic_of_smul_idem hmul hidem h0 hc hca

/-- **The root of the regular reference exists** (for Lemma 14.32): a minimal nonzero available projection of the
reference and a minimal central idempotent under it, both algebraic, for an actuality predicate with the unit actual
and every actual element a nonzero multiple of an algebraic one. -/
theorem exists_frameRootAt (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s))
    (hmul : ∀ i ab, IsAlgebraic ℚ (F.compMulOf sort R.ι i ab))
    (hunit : ∀ i, IsAlgebraic ℚ ((R.ιᴴ *ᵥ F.frameUnit sort) i))
    (Act : (Fin k → ℂ) → Prop) (act_unit : Act (R.ιᴴ *ᵥ F.frameUnit sort))
    (act_algebraic : ∀ z, Act z → ∃ c : ℂ, c ≠ 0 ∧ ∀ i, IsAlgebraic ℚ (c * z i)) :
    ∃ h e : Fin k → ℂ, FrameRootAt R Act h e := by
  have ref := frameReference_laws R
  have hu : (frameReference R).unit ≠ 0 := compUnit_ne_zero R (CodeFamily.SlotResolution.pos _ R full)
  obtain ⟨h, hh⟩ := ComplexRecordData.exists_minimalAvailableProj (C := frameReference R) ref hu act_unit
  have hhAct : Act h := hh.1.2.2.resolve_left hh.2.1
  have hc0 : CompCentral (R := R) h := hh.1.1
  have hi0 : compProd (R := R) h h = h := hh.1.2.1
  obtain ⟨c, hc, hca⟩ := act_algebraic h hhAct
  have hha : ∀ i, IsAlgebraic ℚ (h i) := algebraic_of_smul_idem R hmul hi0 hh.2.1 hc hca
  obtain ⟨e, hce, hie, he0, hmin, hea, hhe⟩ :=
    ComplexRecordData.exists_minimal_central_idem_algebraic_under (C := frameReference R) ref hmul hunit hh.1.1
      hh.1.2.1 hh.2.1 hha
  exact ⟨h, e,
    { central := hc0
      idem := hi0
      act := hhAct
      ne_zero := hh.2.1
      minimal := fun p hpc hpi hpa hph => hh.2.2 p ⟨hpc, hpi, hpa⟩ hph
      algebraic := hha
      reading_algebraic := hea
      under := hhe
      readingCentral := hce
      readingIdem := hie
      reading_ne_zero := he0
      readingMinimal := hmin }⟩

variable {R} (letters : ℕ) (oldDim : Fin letters → ℕ) (carrier : ∀ x, F.Carrier (Fin (oldDim x)))
  (dual : Fin letters → Fin letters) (hdim : ∀ a, oldDim (dual a) = oldDim a)
  (I : EvenRecordInputs F (EvenLetterFamily.ofOld letters oldDim carrier dual) k)
  (rd : ∀ a, F.Reader (carrier a) (I.letterSort a)) {Act : (Fin k → ℂ) → Prop} {h e : Fin k → ℂ}

/-- **The root of the reference is a minimal available projection of the datum** on any old letters. -/
theorem FrameRootAt.minimal_available_proj (H : FrameRootAt R Act h e) :
    ComplexRecordData.MinimalAvailableProj (C := oldFrameDatumAt R letters oldDim carrier dual I rd h e) Act h :=
  ⟨⟨H.central, H.idem, Or.inr H.act⟩, H.ne_zero, fun p hp hph => H.minimal p hp.1 hp.2.1 hp.2.2 hph⟩

/-- **The laws of the datum rooted at the root of the reference** (Section 15): on old letters with mate carriers,
genuine cups and caps and the opened readers of natural actions. -/
theorem FrameRootAt.laws (H : FrameRootAt R Act h e) (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s))
    (mate : MateCarriers letters oldDim carrier dual hdim)
    (cups : GenuineCups letters oldDim carrier dual hdim I) (caps : GenuineCaps letters oldDim carrier dual hdim I)
    (right : ActionReadersRight R letters oldDim carrier dual I rd) :
    (oldFrameDatumAt R letters oldDim carrier dual I rd h e).Laws :=
  oldFrameDatumAt_laws R letters oldDim carrier dual hdim I rd full mate cups caps right h e H.central H.idem H.under
    H.readingCentral H.readingIdem H.reading_ne_zero H.readingMinimal

end SymPlGH.Evaluation.Odd.Record
