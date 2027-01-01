module

public import SymPlGH.Even.Direct.Compile.CompileForced

/-!
# The cup and cap coupons of the datum are natural

Lemma 14.24 (natural gates), with Lemma 13.19
(`I ⊗ f` is a bimodule map exactly when `c_V (I ⊗ f) = (f ⊗ I) c_Y`) and the laws of the record
datum (the cups and caps pass the reference). A coupon `f : Y → V` that passes the
reference, `c_V (I ⊗ f) = (f ⊗ I) c_Y` (`PassesReference`), has conjugate `c_V^{-1} (f ⊗ I) c_Y = I ⊗ f`,
which commutes with left multiplication (`natural_of_passes`). The cups and caps of the datum pass
the reference by `Laws.cup_natural` and `Laws.cap_natural`; hence the cup and cap coupons of the
signature are natural (`naturalCoupon_datumCup`, `naturalCoupon_datumCap`) and the expansion over the
datum has forced lists as soon as its coupons of list `1` are forced
(`forcedLists_datumExpansion_of_laws`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **A map between words passes the reference** (Lemma 13.19): `c_V (I ⊗ f) = (f ⊗ I) c_Y`, in the
coordinates of the passages through the words. -/
def PassesReference (u v : List (Fin R.letters))
    (f : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim u) L.K) : Prop :=
  ∀ (p : R.Reg × WordIdx R.letterDim u) (q : WordIdx R.letterDim v × R.Reg),
    ∑ x, wordC R.passage v q (p.1, x) * f x p.2 = ∑ y, f q.1 y * wordC R.passage u (y, q.2) p

/-- Passing the reference is preserved by a cast of the matrix type. -/
theorem passesReference_cast {u u' v v' : List (Fin R.letters)} (eu : u = u') (ev : v = v')
    (h : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim u) L.K =
      Matrix (WordIdx R.letterDim v') (WordIdx R.letterDim u') L.K)
    (M : Matrix (WordIdx R.letterDim v') (WordIdx R.letterDim u') L.K) (hM : PassesReference u' v' M) :
    PassesReference u v (Eq.mpr h M) := by
  subst eu ev
  exact hM

/-- The passing law in matrix form. -/
theorem passesReference_matrix (laws : R.Laws) {u v : List (Fin R.letters)}
    {f : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim u) L.K} (hf : PassesReference u v f) :
    (wordPassage (R.refPassage laws) v).c * ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ f) =
      (f ⊗ₖ (1 : Matrix R.Reg R.Reg L.K)) * (wordPassage (R.refPassage laws) u).c := by
  ext ⟨q₁, q₂⟩ ⟨p₁, p₂⟩
  rw [mul_one_kron_apply, kron_one_mul_apply'', wordPassage_c, wordPassage_c]
  exact hf (p₁, p₂) (q₁, q₂)

/-- **A map that passes the reference is natural** (Lemma 13.19): its conjugate by the passages is
`I ⊗ f`, which commutes with left multiplication. -/
theorem natural_of_passes (laws : R.Laws) {u v : List (Fin R.letters)}
    {f : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim u) L.K} (hf : PassesReference u v f)
    (x : R.Reg → L.K) :
    conjugate (wordPassage (R.refPassage laws) u) (wordPassage (R.refPassage laws) v) f *
        (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) =
      (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim v) L.K)) *
        conjugate (wordPassage (R.refPassage laws) u) (wordPassage (R.refPassage laws) v) f := by
  have hconj : conjugate (wordPassage (R.refPassage laws) u) (wordPassage (R.refPassage laws) v) f =
      (1 : Matrix R.Reg R.Reg L.K) ⊗ₖ f := by
    rw [conjugate, Matrix.mul_assoc, ← passesReference_matrix laws hf, ← Matrix.mul_assoc,
      (wordPassage (R.refPassage laws) v).cinv_c, Matrix.one_mul]
  rw [hconj, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    Matrix.one_mul, Matrix.mul_one]

/-- A coupon of the signature whose matrix passes the reference is natural. -/
theorem naturalCoupon_of_passes (laws : R.Laws) (k : Fin R.signature.coupons)
    (hk : PassesReference (R.signature.input k) (R.signature.output k) (R.signatureMat k)) :
    R.NaturalCoupon laws k :=
  natural_of_passes laws hk

/-- **The cup coupons of the datum are natural** (Lemmas 13.19 and 14.24). -/
theorem naturalCoupon_datumCup (laws : R.Laws) (b : Fin R.letters) :
    R.NaturalCoupon laws (datumCup R b) := by
  apply naturalCoupon_of_passes
  have h1 : ¬(datumCup R b).val < R.coupons := by simp [datumCup]
  have h2 : (datumCup R b).val < R.coupons + R.letters := by simp [datumCup]
  simp only [RecordDatum.signatureMat, h1, h2, ↓reduceDIte]
  refine passesReference_cast (datumCup_input R b) rfl _ _ ?_
  refine passesReference_cast rfl (by simp [RecordDatum.signature, datumCup]) _ _ ?_
  intro p q
  exact laws.cup_natural _ p q

/-- **The cap coupons of the datum are natural** (for Lemma 15.23). -/
theorem naturalCoupon_datumCap (laws : R.Laws) (b : Fin R.letters) :
    R.NaturalCoupon laws (datumCap R b) := by
  apply naturalCoupon_of_passes
  have h1 : ¬(datumCap R b).val < R.coupons := by simp [datumCap]; omega
  have h2 : ¬(datumCap R b).val < R.coupons + R.letters := by simp [datumCap]
  have h3 : ¬R.coupons + R.letters + b.val < R.coupons := by omega
  simp only [RecordDatum.signatureMat, h1, h2, ↓reduceDIte]
  refine passesReference_cast (by simp [RecordDatum.signature, datumCap, h3]) rfl _ _ ?_
  refine passesReference_cast rfl (by simp [RecordDatum.signature, datumCap, h3]) _ _ ?_
  intro p q
  exact laws.cap_natural _ p q

end SymPlGH.Record.Direct
