module

public import SymPlGH.Evaluation.Odd.Record.ExprMirror
public import SymPlGH.Evaluation.Odd.Record.BendingDatumMatrices

/-!
# The reflection datum of a record datum and of its datum with rotations

See Section 15. A record datum closed under the planar
reflection (`RecordDatum.Mirror`) gives a reflection datum of its signature (`Mirror.toExprMirror`):
the mirror expression of a coupon is its mirror coupon, and the cups and caps are their own mirrors.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Bend
open PlanarCounting.Statement (ExactFieldPresentation)

/-- Entries of heterogeneously equal matrices agree. -/
theorem entry_of_heq {K α α' β β' : Type} {A : Matrix α β K} {A' : Matrix α' β' K} (h : HEq A A')
    (hα : α = α') (hβ : β = β') (y : α) (x : β) : A y x = A' (cast hα y) (cast hβ x) := by
  subst hα; subst hβ; cases h; rfl

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- An original coupon of the signature has the input of the coupon. -/
theorem signature_input_lt (k : Fin R.signature.coupons) (h : k.val < R.coupons) :
    R.signature.input k = R.couponIn ⟨k.val, h⟩ := by simp [signature, h]

/-- An original coupon of the signature has the output of the coupon. -/
theorem signature_output_lt (k : Fin R.signature.coupons) (h : k.val < R.coupons) :
    R.signature.output k = R.couponOut ⟨k.val, h⟩ := by simp [signature, h]

/-- The signature matrix of an original coupon. -/
theorem signatureMat_lt_apply (k : Fin R.signature.coupons) (h : k.val < R.coupons)
    (y : WordIdx R.letterDim (R.signature.output k)) (x : WordIdx R.letterDim (R.signature.input k)) :
    R.signatureMat k y x = R.coupon ⟨k.val, h⟩
      (cast (congrArg (WordIdx R.letterDim) (signature_output_lt k h)) y)
      (cast (congrArg (WordIdx R.letterDim) (signature_input_lt k h)) x) :=
  entry_of_heq (R.signatureMat_heq_coupon k h) _ _ y x

/-- The output of a cup coupon. -/
theorem signature_cup_output (k : Fin R.signature.coupons) (h1 : ¬ k.val < R.coupons)
    (h2 : k.val < R.coupons + R.letters) :
    R.signature.output k = [⟨k.val - R.coupons, by omega⟩, R.dual ⟨k.val - R.coupons, by omega⟩] := by
  simp [signature, h1, h2]

/-- A cup coupon has empty input. -/
theorem signature_cup_input (k : Fin R.signature.coupons) (h1 : ¬ k.val < R.coupons)
    (h2 : k.val < R.coupons + R.letters) : R.signature.input k = [] := by
  simp [signature, h1, h2]

/-- The input of a cap coupon. -/
theorem signature_cap_input (k : Fin R.signature.coupons) (h1 : ¬ k.val < R.coupons)
    (h2 : ¬ k.val < R.coupons + R.letters) :
    R.signature.input k = [R.dual ⟨k.val - R.coupons - R.letters, by
      have := k.2; simp only [signature] at this; omega⟩, ⟨k.val - R.coupons - R.letters, by
      have := k.2; simp only [signature] at this; omega⟩] := by
  simp [signature, h1, h2]

/-- A cap coupon has empty output. -/
theorem signature_cap_output (k : Fin R.signature.coupons) (h1 : ¬ k.val < R.coupons)
    (h2 : ¬ k.val < R.coupons + R.letters) : R.signature.output k = [] := by
  simp [signature, h1, h2]

/-- The signature matrix of a cup coupon. -/
theorem signatureMat_cup_apply (k : Fin R.signature.coupons) (h1 : ¬ k.val < R.coupons)
    (h2 : k.val < R.coupons + R.letters)
    (y : WordIdx R.letterDim (R.signature.output k)) (x : WordIdx R.letterDim (R.signature.input k)) :
    R.signatureMat k y x = R.cup ⟨k.val - R.coupons, by omega⟩
      (cast (congrArg (WordIdx R.letterDim) (signature_cup_output k h1 h2)) y)
      (cast (congrArg (WordIdx R.letterDim) (signature_cup_input k h1 h2)) x) :=
  entry_of_heq (R.signatureMat_heq_cup k h1 h2) _ _ y x

/-- The signature matrix of a cap coupon. -/
theorem signatureMat_cap_apply (k : Fin R.signature.coupons) (h1 : ¬ k.val < R.coupons)
    (h2 : ¬ k.val < R.coupons + R.letters)
    (y : WordIdx R.letterDim (R.signature.output k)) (x : WordIdx R.letterDim (R.signature.input k)) :
    R.signatureMat k y x = R.cap ⟨k.val - R.coupons - R.letters, by
      have := k.2; simp only [signature] at this; omega⟩
      (cast (congrArg (WordIdx R.letterDim) (signature_cap_output k h1 h2)) y)
      (cast (congrArg (WordIdx R.letterDim) (signature_cap_input k h1 h2)) x) :=
  entry_of_heq (R.signatureMat_heq_cap k h1 h2) _ _ y x

namespace Mirror

/-- The index of the mirror coupon in the signature. -/
def mirrorIdx (M : R.Mirror) (k : Fin R.signature.coupons) (h : k.val < R.coupons) : Fin R.signature.coupons :=
  ⟨(M.mirror ⟨k.val, h⟩).val, by
    have := (M.mirror ⟨k.val, h⟩).2
    show (M.mirror ⟨k.val, h⟩).val < R.coupons + R.letters + R.letters; omega⟩

end Mirror

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
