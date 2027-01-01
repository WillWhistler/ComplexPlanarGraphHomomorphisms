module

public import SymPlGH.Evaluation.Odd.Record.TwistMembership
public import SymPlGH.Evaluation.Odd.Record.TypedTwist

@[expose] public section

attribute [local simp] Function.swap

/-!
# The lifted records of the route in the family of the labelled frame

Section 14 (the coupons of the expression), Lemma 13.28 (the mirror half: reflection takes the
adjoint), Lemma 15.19, read in the labelled frame of Section 14.

* `routeSignatureM`, `routeMatM`: the signature of the untyped route datum with the mirrors of its coupon types.
* `routeLifted_holds_untyped`, `routeLifted_holds_untypedAdj`: at every right lift, every coupon type of the untyped
  datum and its adjoint is a planar map of the typed datum in the coordinates of the typed words: a coupon through the
  typed coupon at that right lift, a cup or a cap through the genuine cup or cap of the typed letter.
* `routeLifted_holds_signatureM`: hence every coupon type of the signature with mirrors.
* `routeLifted_holds_retype`: the retypings of the letters are typed coupons.
* `LiftRecordMem`, `liftRecordMem`: the lifted record of every closed expression over the signature with mirrors, at
  the labels with the masked edges reversed and read on the code legs of the kinds at the lifts, is zero or a member
  of the scaled family of the labelled frame.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.Problem.CaiChen
  SymPlGH.Evaluation.Summation
open PlanarCounting.Statement (ExactFieldPresentation)

variable {R : Type} [Fintype R] [DecidableEq R] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ}

/-- The signature of the untyped route datum with the mirrors of its coupon types. -/
abbrev routeSignatureM (C₀ : EvenDatumCore K' e names dimOf) {L : ExactFieldPresentation} (f : ℂ → L.K)
    (conj : L.K →+* L.K) : CouponSignature (2 * names.length) :=
  (C₀.datum f conj).withMirrors.signature

/-- The matrices of the signature with mirrors of the untyped route datum. -/
abbrev routeMatM (C₀ : EvenDatumCore K' e names dimOf) {L : ExactFieldPresentation} (f : ℂ → L.K)
    (conj : L.K →+* L.K) :
    ∀ k : Fin (routeSignatureM C₀ f conj).coupons,
      Matrix (WordIdx C₀.dim ((routeSignatureM C₀ f conj).output k))
        (WordIdx C₀.dim ((routeSignatureM C₀ f conj).input k)) L.K :=
  (C₀.datum f conj).withMirrors.signatureMat

variable (C : EvenDatumCore K' e (typedNames R names) (typedDimOf dimOf)) {L : ExactFieldPresentation} (f : ℂ → L.K)
  (conj : L.K →+* L.K) (s : Letter → Equiv.Perm R) (laws : (C.datum f conj).Laws) {q : ℕ}
  (CL : RecordCodeLegs (C.datum f conj) laws q) (X : LegGens (C.datum f conj) q) (C₀ : EvenDatumCore K' e names dimOf)

/-- **Every coupon type of the untyped datum, at every right lift, is a planar map of the typed datum** in the
coordinates of the typed words: a coupon through the typed coupon at that right lift (`TypedCouponsOf.lift`), a cup or
a cap through the genuine cup or cap of the typed letter. -/
theorem routeLifted_holds_untyped (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)
    (hf₀ : ∀ z ∈ C₀.complexData.entries, L.complexEmbedding (f z) = z)
    (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z) (φ : K' →+* L.K)
    (hφ : ∀ x, L.complexEmbedding (φ x) = e x) (H : TypedCouponsOf C s C₀) (ρ : Equiv.Perm R)
    (j : Fin (C₀.datum f conj).signature.coupons) :
    (legCalculus (C.datum f conj) laws CL X).Holds (σ := .unit)
      (s := .word ((routeLifted C f conj s).word ((C₀.datum f conj).signature.input j)
        (leftLift (routeLifted C f conj s).σ ((C₀.datum f conj).signature.input j) ρ)))
      (t := .word ((routeLifted C f conj s).word ((C₀.datum f conj).signature.output j)
        (leftLift (routeLifted C f conj s).σ ((C₀.datum f conj).signature.output j) ρ)))
      fun _ => ((C₀.datum f conj).signatureMat j).submatrix
        ((routeLifted C f conj s).wordEquiv ((C₀.datum f conj).signature.output j)
          (leftLift (routeLifted C f conj s).σ ((C₀.datum f conj).signature.output j) ρ))
        ((routeLifted C f conj s).wordEquiv ((C₀.datum f conj).signature.input j)
          (leftLift (routeLifted C f conj s).σ ((C₀.datum f conj).signature.input j) ρ)) := by
  by_cases h1 : j.val < C₀.coupons
  · have h1' : j.val < (C₀.datum f conj).coupons := h1
    refine holds_ofHEq (C.datum f conj) laws CL X (routeLifted C f conj s)
      ((C₀.datum f conj).signature_input_lt _ h1') ((C₀.datum f conj).signature_output_lt _ h1')
      ((C₀.datum f conj).signatureMat_heq_coupon j h1') ?_
    obtain ⟨c, hcw, hct⟩ := H.lift ⟨j.val, h1⟩ ρ
    refine holds_of_table (C.datum f conj) laws CL X (routeLifted C f conj s)
      (tu := (C.datum f conj).couponIn c) (tv := (C.datum f conj).couponOut c) ?_ ?_
      (holds_coupon (C.datum f conj) laws CL X c) (fun o i => φ (C₀.couponTable ⟨j.val, h1⟩ o i)) ?_
      (fun o i => EvenDatumCore.coupon_entry C₀ hf₀ φ hφ ⟨j.val, h1⟩ o i)
    · change (C.datum f conj).couponIn c = (routeLifted C f conj s).word ((C₀.couponWords ⟨j.val, h1⟩).1.map C₀.lo)
        (leftLift (routeLifted C f conj s).σ ((C₀.couponWords ⟨j.val, h1⟩).1.map C₀.lo) ρ)
      rw [EvenDatumCore.datum_couponIn, hcw, leftLift, routeLifted_wordPerm C f conj s C₀,
        routeLifted_word C f conj s C₀]
    · change (C.datum f conj).couponOut c = (routeLifted C f conj s).word ((C₀.couponWords ⟨j.val, h1⟩).2.map C₀.lo)
        (leftLift (routeLifted C f conj s).σ ((C₀.couponWords ⟨j.val, h1⟩).2.map C₀.lo) ρ)
      rw [EvenDatumCore.datum_couponOut, hcw, leftLift, routeLifted_wordPerm C f conj s C₀,
        routeLifted_word C f conj s C₀]
    · intro o i
      rw [EvenDatumCore.coupon_entry C hf φ hφ c o i, hct]
      rfl
  have h1' : ¬ j.val < (C₀.datum f conj).coupons := h1
  by_cases h2 : j.val < C₀.coupons + 2 * names.length
  · have h2' : j.val < (C₀.datum f conj).coupons + (C₀.datum f conj).letters := h2
    refine holds_ofHEq (C.datum f conj) laws CL X (routeLifted C f conj s)
      ((C₀.datum f conj).signature_input_cup h1' h2') ((C₀.datum f conj).signature_output_cup h1' h2')
      ((C₀.datum f conj).signatureMat_heq_cup j h1' h2') ?_
    set b : Fin (2 * names.length) := ⟨j.val - (C₀.datum f conj).coupons, by
      change j.val - C₀.coupons < 2 * names.length; omega⟩
    set l := leftLift (routeLifted C f conj s).σ [b, (C₀.datum f conj).dual b] ρ
    refine holds_of_table (C.datum f conj) laws CL X (routeLifted C f conj s) (tu := [])
      (tv := [(routeLifted C f conj s).lo l b, (C.datum f conj).dual ((routeLifted C f conj s).lo l b)]) rfl ?_
      (holds_cup (C.datum f conj) laws CL X ((routeLifted C f conj s).lo l b))
      (fun o _ => match o with
        | [p, q] => if p = q then 1 else 0
        | _ => 0) ?_ ?_
    · rw [routeLifted_dual C s mate l b]
      rfl
    · rintro ⟨x, y, ⟨⟩⟩ ⟨⟩
      rw [C.cupsGenuine hf]
      simp [idxList]
    · rintro ⟨x, y, ⟨⟩⟩ ⟨⟩
      exact (C₀.cupsGenuine hf₀ b x y).trans (by simp [idxList])
  have h2' : ¬ j.val < (C₀.datum f conj).coupons + (C₀.datum f conj).letters := h2
  have hj : j.val < C₀.coupons + 2 * names.length + 2 * names.length := j.2
  refine holds_ofHEq (C.datum f conj) laws CL X (routeLifted C f conj s)
    ((C₀.datum f conj).signature_input_cap h1' h2') ((C₀.datum f conj).signature_output_cap h1' h2')
    ((C₀.datum f conj).signatureMat_heq_cap j h1' h2') ?_
  set b : Fin (2 * names.length) := ⟨j.val - (C₀.datum f conj).coupons - (C₀.datum f conj).letters, by
    change j.val - C₀.coupons - 2 * names.length < 2 * names.length; omega⟩
  set l := leftLift (routeLifted C f conj s).σ [(C₀.datum f conj).dual b, b] ρ
  set B := (routeLifted C f conj s).lo ((routeLifted C f conj s).σ (dualAt b) * l) b
  have hσ : (routeLifted C f conj s).σ b * ((routeLifted C f conj s).σ (dualAt b) * l) = l := by
    change s (untypedLetter b) * (s (untypedLetter (dualAt b)) * l) = l
    rw [untypedLetter_dualAt]
    have hm := mate (untypedLetter b)
    simp only [dualLetter] at hm ⊢
    rw [hm, mul_inv_cancel_left]
  refine holds_of_table (C.datum f conj) laws CL X (routeLifted C f conj s)
    (tu := [(C.datum f conj).dual B, B]) (tv := []) ?_ rfl (holds_cap (C.datum f conj) laws CL X B)
    (fun _ i => match i with
      | [p, q] => if p = q then 1 else 0
      | _ => 0) ?_ ?_
  · rw [routeLifted_dual C s mate _ b, hσ]
    rfl
  · rintro ⟨⟩ ⟨x, y, ⟨⟩⟩
    rw [C.capsGenuine hf]
    simp [idxList]
  · rintro ⟨⟩ ⟨x, y, ⟨⟩⟩
    exact (C₀.capsGenuine hf₀ b x y).trans (by simp [idxList])

/-- **The adjoint of every coupon type of the untyped datum, at every right lift, is a planar map of the typed datum**
(the mirrors, Lemma 17.24): the adjoint of the typed coupon, cup or cap. -/
theorem routeLifted_holds_untypedAdj (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)
    (hf₀ : ∀ z ∈ C₀.complexData.entries, L.complexEmbedding (f z) = z)
    (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z) (φ : K' →+* L.K)
    (hφ : ∀ x, L.complexEmbedding (φ x) = e x) (H : TypedCouponsOf C s C₀) (ρ : Equiv.Perm R)
    (j : Fin (C₀.datum f conj).signature.coupons) :
    (legCalculus (C.datum f conj) laws CL X).Holds (σ := .unit)
      (s := .word ((routeLifted C f conj s).word ((C₀.datum f conj).signature.output j)
        (leftLift (routeLifted C f conj s).σ ((C₀.datum f conj).signature.output j) ρ)))
      (t := .word ((routeLifted C f conj s).word ((C₀.datum f conj).signature.input j)
        (leftLift (routeLifted C f conj s).σ ((C₀.datum f conj).signature.input j) ρ)))
      fun _ => ((C₀.datum f conj).adj ((C₀.datum f conj).signatureMat j)).submatrix
        ((routeLifted C f conj s).wordEquiv ((C₀.datum f conj).signature.input j)
          (leftLift (routeLifted C f conj s).σ ((C₀.datum f conj).signature.input j) ρ))
        ((routeLifted C f conj s).wordEquiv ((C₀.datum f conj).signature.output j)
          (leftLift (routeLifted C f conj s).σ ((C₀.datum f conj).signature.output j) ρ)) := by
  by_cases h1 : j.val < C₀.coupons
  · have h1' : j.val < (C₀.datum f conj).coupons := h1
    refine holds_ofHEq (C.datum f conj) laws CL X (routeLifted C f conj s)
      ((C₀.datum f conj).signature_output_lt _ h1') ((C₀.datum f conj).signature_input_lt _ h1')
      ((C₀.datum f conj).adj_heq ((C₀.datum f conj).signature_input_lt _ h1')
        ((C₀.datum f conj).signature_output_lt _ h1') ((C₀.datum f conj).signatureMat_heq_coupon j h1')) ?_
    obtain ⟨c, hcw, hct⟩ := H.lift ⟨j.val, h1⟩ ρ
    refine holds_of_table (C.datum f conj) laws CL X (routeLifted C f conj s)
      (tu := (C.datum f conj).couponOut c) (tv := (C.datum f conj).couponIn c) ?_ ?_
      (holds_couponAdj (C.datum f conj) laws CL X c) (fun o i => conj (φ (C₀.couponTable ⟨j.val, h1⟩ i o))) ?_ ?_
    · change (C.datum f conj).couponOut c = (routeLifted C f conj s).word ((C₀.couponWords ⟨j.val, h1⟩).2.map C₀.lo)
        (leftLift (routeLifted C f conj s).σ ((C₀.couponWords ⟨j.val, h1⟩).2.map C₀.lo) ρ)
      rw [EvenDatumCore.datum_couponOut, hcw, leftLift, routeLifted_wordPerm C f conj s C₀,
        routeLifted_word C f conj s C₀]
    · change (C.datum f conj).couponIn c = (routeLifted C f conj s).word ((C₀.couponWords ⟨j.val, h1⟩).1.map C₀.lo)
        (leftLift (routeLifted C f conj s).σ ((C₀.couponWords ⟨j.val, h1⟩).1.map C₀.lo) ρ)
      rw [EvenDatumCore.datum_couponIn, hcw, leftLift, routeLifted_wordPerm C f conj s C₀,
        routeLifted_word C f conj s C₀]
    · intro o i
      change conj ((C.datum f conj).coupon c i o) = _
      rw [EvenDatumCore.coupon_entry C hf φ hφ c i o, hct]
      rfl
    · intro o i
      exact congrArg (⇑conj) (EvenDatumCore.coupon_entry C₀ (conj := conj) hf₀ φ hφ ⟨j.val, h1⟩ i o)
  have h1' : ¬ j.val < (C₀.datum f conj).coupons := h1
  by_cases h2 : j.val < C₀.coupons + 2 * names.length
  · have h2' : j.val < (C₀.datum f conj).coupons + (C₀.datum f conj).letters := h2
    refine holds_ofHEq (C.datum f conj) laws CL X (routeLifted C f conj s)
      ((C₀.datum f conj).signature_output_cup h1' h2') ((C₀.datum f conj).signature_input_cup h1' h2')
      ((C₀.datum f conj).adj_heq ((C₀.datum f conj).signature_input_cup h1' h2')
        ((C₀.datum f conj).signature_output_cup h1' h2') ((C₀.datum f conj).signatureMat_heq_cup j h1' h2')) ?_
    set b : Fin (2 * names.length) := ⟨j.val - (C₀.datum f conj).coupons, by
      change j.val - C₀.coupons < 2 * names.length; omega⟩
    set l := leftLift (routeLifted C f conj s).σ [b, (C₀.datum f conj).dual b] ρ
    refine holds_of_table (C.datum f conj) laws CL X (routeLifted C f conj s)
      (tu := [(routeLifted C f conj s).lo l b, (C.datum f conj).dual ((routeLifted C f conj s).lo l b)]) (tv := [])
      ?_ rfl (holds_cupAdj (C.datum f conj) laws CL X ((routeLifted C f conj s).lo l b))
      (fun _ i => match i with
        | [p, q] => conj (if p = q then 1 else 0)
        | _ => conj 0) ?_ ?_
    · rw [routeLifted_dual C s mate l b]
      rfl
    · rintro ⟨⟩ ⟨x, y, ⟨⟩⟩
      change conj ((C.datum f conj).cup _ (x, y, ()) ()) = _
      rw [C.cupsGenuine hf]
      simp [idxList]
    · rintro ⟨⟩ ⟨x, y, ⟨⟩⟩
      change conj ((C₀.datum f conj).cup b (x, y, ()) ()) = _
      rw [C₀.cupsGenuine hf₀ b x y]
      simp [idxList]
  have h2' : ¬ j.val < (C₀.datum f conj).coupons + (C₀.datum f conj).letters := h2
  have hj : j.val < C₀.coupons + 2 * names.length + 2 * names.length := j.2
  refine holds_ofHEq (C.datum f conj) laws CL X (routeLifted C f conj s)
    ((C₀.datum f conj).signature_output_cap h1' h2') ((C₀.datum f conj).signature_input_cap h1' h2')
    ((C₀.datum f conj).adj_heq ((C₀.datum f conj).signature_input_cap h1' h2')
      ((C₀.datum f conj).signature_output_cap h1' h2') ((C₀.datum f conj).signatureMat_heq_cap j h1' h2')) ?_
  set b : Fin (2 * names.length) := ⟨j.val - (C₀.datum f conj).coupons - (C₀.datum f conj).letters, by
    change j.val - C₀.coupons - 2 * names.length < 2 * names.length; omega⟩
  set l := leftLift (routeLifted C f conj s).σ [(C₀.datum f conj).dual b, b] ρ
  set B := (routeLifted C f conj s).lo ((routeLifted C f conj s).σ (dualAt b) * l) b
  have hσ : (routeLifted C f conj s).σ b * ((routeLifted C f conj s).σ (dualAt b) * l) = l := by
    change s (untypedLetter b) * (s (untypedLetter (dualAt b)) * l) = l
    rw [untypedLetter_dualAt]
    have hm := mate (untypedLetter b)
    simp only [dualLetter] at hm ⊢
    rw [hm, mul_inv_cancel_left]
  refine holds_of_table (C.datum f conj) laws CL X (routeLifted C f conj s) (tu := [])
    (tv := [(C.datum f conj).dual B, B]) rfl ?_ (holds_capAdj (C.datum f conj) laws CL X B)
    (fun o _ => match o with
      | [p, q] => conj (if p = q then 1 else 0)
      | _ => conj 0) ?_ ?_
  · rw [routeLifted_dual C s mate _ b, hσ]
    rfl
  · rintro ⟨x, y, ⟨⟩⟩ ⟨⟩
    change conj ((C.datum f conj).cap _ () (x, y, ())) = _
    rw [C.capsGenuine hf]
    simp [idxList]
  · rintro ⟨x, y, ⟨⟩⟩ ⟨⟩
    change conj ((C₀.datum f conj).cap b () (x, y, ())) = _
    rw [C₀.capsGenuine hf₀ b x y]
    simp [idxList]

/-- **Every coupon type of the signature with mirrors, at every right lift, is a planar map of the typed datum** in
the coordinates of the typed words (the hypothesis `hmat` of `liftRecord_mem_twPlanarFamily`). -/
theorem routeLifted_holds_signatureM (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)
    (hf₀ : ∀ z ∈ C₀.complexData.entries, L.complexEmbedding (f z) = z)
    (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z) (φ : K' →+* L.K)
    (hφ : ∀ x, L.complexEmbedding (φ x) = e x) (H : TypedCouponsOf C s C₀)
    (k : Fin (routeSignatureM C₀ f conj).coupons) (ρ : Equiv.Perm R) :
    (legCalculus (C.datum f conj) laws CL X).Holds (σ := .unit)
      (s := .word ((routeLifted C f conj s).word ((routeSignatureM C₀ f conj).input k)
        (leftLift (routeLifted C f conj s).σ ((routeSignatureM C₀ f conj).input k) ρ)))
      (t := .word ((routeLifted C f conj s).word ((routeSignatureM C₀ f conj).output k)
        (leftLift (routeLifted C f conj s).σ ((routeSignatureM C₀ f conj).output k) ρ)))
      fun _ => (routeMatM C₀ f conj k).submatrix
        ((routeLifted C f conj s).wordEquiv ((routeSignatureM C₀ f conj).output k)
          (leftLift (routeLifted C f conj s).σ ((routeSignatureM C₀ f conj).output k) ρ))
        ((routeLifted C f conj s).wordEquiv ((routeSignatureM C₀ f conj).input k)
          (leftLift (routeLifted C f conj s).σ ((routeSignatureM C₀ f conj).input k) ρ)) := by
  rcases (C₀.datum f conj).embedIdx_or_mirrorOf k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · exact holds_ofHEq (C.datum f conj) laws CL X (routeLifted C f conj s) ((C₀.datum f conj).input_embedIdx j)
      ((C₀.datum f conj).output_embedIdx j) ((C₀.datum f conj).signatureMat_embedIdx j)
      (routeLifted_holds_untyped C f conj s laws CL X C₀ mate hf₀ hf φ hφ H ρ j)
  · exact holds_ofHEq (C.datum f conj) laws CL X (routeLifted C f conj s) ((C₀.datum f conj).input_mirrorOf j)
      ((C₀.datum f conj).output_mirrorOf j) ((C₀.datum f conj).signatureMat_mirrorOf j)
      (routeLifted_holds_untypedAdj C f conj s laws CL X C₀ mate hf₀ hf φ hφ H ρ j)

/-- **The retypings of the letters are planar maps of the typed datum** (the hypothesis `hret` of
`liftRecord_mem_twPlanarFamily`): each is a typed coupon with the identity table (`TypedCouponsOf.retype`). -/
theorem routeLifted_holds_retype (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
    (φ : K' →+* L.K) (hφ : ∀ x, L.complexEmbedding (φ x) = e x) (H : TypedCouponsOf C s C₀)
    (a : Fin (2 * names.length)) (l l' : Equiv.Perm R) :
    (legCalculus (C.datum f conj) laws CL X).Holds (σ := .unit) (s := .word [(routeLifted C f conj s).lo l a])
      (t := .word [(routeLifted C f conj s).lo l' a]) fun _ => (routeLifted C f conj s).retype [a] l l' := by
  obtain ⟨c, hcw, hct⟩ := H.retype a l l'
  refine holds_of_table (C.datum f conj) laws CL X (routeLifted C f conj s) (u := [a]) (v := [a]) (lu := l)
    (lv := l') (tu := (C.datum f conj).couponIn c) (tv := (C.datum f conj).couponOut c) ?_ ?_
    (holds_coupon (C.datum f conj) laws CL X c) (fun o i => if o = i then 1 else 0) ?_ ?_
  · rw [EvenDatumCore.datum_couponIn, hcw]
    rfl
  · rw [EvenDatumCore.datum_couponOut, hcw]
    rfl
  · intro o i
    rw [EvenDatumCore.coupon_entry C hf φ hφ c o i, hct]
    change φ (if idxList (C.datum f conj).letterDim ((C.datum f conj).couponOut c) o =
      idxList (C.datum f conj).letterDim ((C.datum f conj).couponIn c) i then 1 else 0) = _
    split_ifs <;> simp
  · intro o i
    obtain ⟨o, ⟨⟩⟩ := o
    obtain ⟨i, ⟨⟩⟩ := i
    simp [Matrix.one_apply, idxList, Fin.ext_iff]

/-- **The membership of the lifted records with masked reversed edges** (statement): for every closed expression over
the route signature with mirrors and every mask, the block record of the lifted record (root lift `1`, twisted
resolutions) at the labels with the masked edges reversed is zero or a member of the scaled family of the labelled
frame. -/
def LiftRecordMem (A : Equiv.Perm R → Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K)
    (act : Equiv.Perm R → (C.datum f conj).Perms → (C.datum f conj).Perms)
    (readers : Fin (2 * names.length) → ℕ)
    (hreaders : ∀ l a, (C.datum f conj).readerCount ((routeLifted C f conj s).lo l a) = readers a)
    {d : ℕ} (code : (C.datum f conj).Perms ↪ Fin d)
    (E : SymPlGH.Evaluation.Odd.Record.Expr (routeSignatureM C₀ f conj) [] []) (m : ℕ → Bool) : Prop :=
  let T := routeLifted C f conj s
  let kind : Fin (SymPlGH.Evaluation.Odd.Record.Expr.arity E) → LabShape (C.datum f conj).letters :=
    fun j => (T.liftKinds 1 E).get (Fin.cast (T.length_liftKinds 1 E).symm j)
  let F := SymPlGH.Evaluation.Odd.Record.Expr.tupleRecord code fun ℓ =>
    SymPlGH.Evaluation.Odd.Record.Expr.readRoot (C.datum f conj).comul (C.datum f conj).root
      (C.datum f conj).reading
      (SymPlGH.Evaluation.Odd.Record.Expr.liftTerm ((C.datum f conj).regAlgebra laws) T.dim T.σ (T.passage laws)
        (routeMatM C₀ f conj) (twistedResolution (C.datum f conj) A) readers (T.liftedReader readers hreaders) 1 E
        (SymPlGH.Evaluation.Odd.Record.Expr.twInvAt T.σ act 1 E m ℓ))
  blockRecord (fun j => CL.legWidth (kind j)) (fun j => CL.atomBlock code (kind j)) F = 0 ∨
    blockRecord (fun j => CL.legWidth (kind j)) (fun j => CL.atomBlock code (kind j)) F ∈
      (twPlanarFamily CL A act).scaled.functions (∑ j, CL.legWidth (kind j))

/-- **The lifted records of the route with masked reversed edges lie in the family of the labelled frame**
(Lemmas 15.19, 15.23 and 15.24 and Section 14): with twists satisfying the twist laws, the typed datum
carrying the typed coupons of the untyped datum, and reader counts below the code size. -/
theorem liftRecordMem (A : Equiv.Perm R → Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K)
    (act : Equiv.Perm R → (C.datum f conj).Perms → (C.datum f conj).Perms) (hA : TwistLaws (C.datum f conj) A act)
    (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)
    (hf₀ : ∀ z ∈ C₀.complexData.entries, L.complexEmbedding (f z) = z)
    (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z) (φ : K' →+* L.K)
    (hφ : ∀ x, L.complexEmbedding (φ x) = e x) (H : TypedCouponsOf C s C₀) (readers : Fin (2 * names.length) → ℕ)
    (hreaders : ∀ l a, (C.datum f conj).readerCount ((routeLifted C f conj s).lo l a) = readers a)
    {d : ℕ} (code : (C.datum f conj).Perms ↪ Fin d) (hrd : ∀ b, (C.datum f conj).readerCount b ≤ d)
    (E : SymPlGH.Evaluation.Odd.Record.Expr (routeSignatureM C₀ f conj) [] []) (m : ℕ → Bool) :
    LiftRecordMem C f conj s laws CL C₀ A act readers hreaders code E m :=
  liftRecord_mem_twPlanarFamily (C.datum f conj) laws CL code (routeLifted C f conj s) hrd hA (routeMatM C₀ f conj)
    readers hreaders
    (fun k ρ => routeLifted_holds_signatureM C f conj s laws CL (TwGens CL A act) C₀ mate hf₀ hf φ hφ H k ρ)
    (fun a l l' => routeLifted_holds_retype C f conj s laws CL (TwGens CL A act) C₀ hf φ hφ H a l l') E m

section TypedRoute

variable {F₀ : CodeFamily EntranceCode} (σ' : ℕ → Equiv.Perm R) (s₀ : ℕ → LocalCode R)
  (N : ∀ n, n ∈ names → LabelledName F₀ (dimOf n) (σ' n) (s₀ n)) (names_pos : 0 < names.length) {m : ℕ}
  (sort : Fin (m + 2) → LocalCode R) {k : ℕ} (Rs : (localFamily (R := R) F₀).SlotResolution sort k)
  (full : ∀ s, (localFamily (R := R) F₀).slotCount sort s = Fintype.card ((localFamily (R := R) F₀).X s))
  (cross_algebraic : ∀ s t x y, IsAlgebraic ℚ ((localFamily (R := R) F₀).cross s t x y))
  (ι_algebraic : ∀ x i, IsAlgebraic ℚ (Rs.ι x i))
  (carrier_algebraic : ∀ n hn o s u v, IsAlgebraic ℚ (((N n hn).carrier o).pass s u v))
  (reader_algebraic : ∀ n hn x u v, IsAlgebraic ℚ ((N n hn).reader.proj x u v))
  (readerDual_algebraic : ∀ n hn x u v, IsAlgebraic ℚ ((N n hn).readerDual.proj x u v)) (Aact : RangeActuals Rs)

local notation "TD₀" => typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic
  reader_algebraic readerDual_algebraic (Fintype.card (TypedCoupon R C₀.coupons names))
  (fun c => typedCouponWords (typedS σ') C₀.couponWords (typedCouponNumbering R C₀.coupons names c))
  (fun c => typedCouponTable C₀.couponTable (typedCouponNumbering R C₀.coupons names c)) C₀.table_algebraic Aact

end TypedRoute

end SymPlGH.Record.Direct
