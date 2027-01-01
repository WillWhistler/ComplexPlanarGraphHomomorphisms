module

public import SymPlGH.Evaluation.Odd.Record.Lift.LiftMapSig
public import SymPlGH.Evaluation.Odd.Record.RowsEvalEq
public import SymPlGH.Evaluation.Odd.Record.CompileGood
public import SymPlGH.Evaluation.Odd.Record.LiftedProbeRows

/-!
# Lifted terms of two coupon matrices agreeing on the coupons of an expression

Lemma 14.37 (the probe evaluator at the lifts). Two coupon matrices `mat`, `mat'` on one untyped
signature give the same lifted term, the same consistent labellings, the same value at the unit and the same full rows
at every right lift on an expression every coupon of which has the same matrix in both (`Bend.CouponsIn`). When every
coupon of `mat'` is either that of `mat` or zero, every labelling consistent for `mat'` is consistent for `mat`, on every
expression: a zero coupon is natural at every lift.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace Expr

variable {n : ℕ} {S : CouponSignature n} {G : Type} {readers : Fin n → ℕ}
  {𝕜 : Type} [CommRing 𝕜] {Λ : Type} [Fintype Λ] [DecidableEq Λ] {H : Type} [Group H]
  (A : RegAlgebra Λ 𝕜) (dim : Fin n → ℕ) (σ : Fin n → H) (P : H → ∀ a, RefPassage Λ (Fin (dim a)) 𝕜)
  (Pi : H → G → Matrix (Λ × Λ) (Λ × Λ) 𝕜)
  (Θ : H → ∀ a, Fin (readers a) → Matrix (Λ × WordIdx dim [a]) (Λ × WordIdx dim [a]) 𝕜)

/-- **The lifted terms of two coupon matrices agree on an expression whose coupons have one matrix in both**, at
every right lift and every labelling. -/
theorem liftTerm_eq_of_couponsIn (mat mat' : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜) :
    ∀ (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (ℓ : Labels G readers e),
      Bend.CouponsIn (fun k => mat k = mat' k) e →
      liftTerm A dim σ P mat Pi readers Θ ρ e ℓ = liftTerm A dim σ P mat' Pi readers Θ ρ e ℓ
  | ρ, _, _, coupon k, g, h => by
    change resolve _ (completion A _ _ (mat k)) = resolve _ (completion A _ _ (mat' k))
    rw [show mat k = mat' k from h]
  | _, _, _, id _, _, _ => rfl
  | _, _, _, read _, _, _ => rfl
  | ρ, _, _, comp e e', ℓ, h => by
    change resolve (Pi _ ℓ.1) (compNode A (liftTerm A dim σ P mat Pi readers Θ ρ e' ℓ.2.2)
        (liftTerm A dim σ P mat Pi readers Θ ρ e ℓ.2.1)) =
      resolve (Pi _ ℓ.1) (compNode A (liftTerm A dim σ P mat' Pi readers Θ ρ e' ℓ.2.2)
        (liftTerm A dim σ P mat' Pi readers Θ ρ e ℓ.2.1))
    rw [liftTerm_eq_of_couponsIn mat mat' ρ e ℓ.2.1 h.1, liftTerm_eq_of_couponsIn mat mat' ρ e' ℓ.2.2 h.2]
  | ρ, _, _, tensor (v' := v') e e', ℓ, h => by
    change resolve (Pi _ ℓ.1) ((tensorNodeAt A _ _
        (liftTerm A dim σ P mat Pi readers Θ (leftLift σ v' ρ) e ℓ.2.1)
        (liftTerm A dim σ P mat Pi readers Θ ρ e' ℓ.2.2)).submatrix _ _) =
      resolve (Pi _ ℓ.1) ((tensorNodeAt A _ _
        (liftTerm A dim σ P mat' Pi readers Θ (leftLift σ v' ρ) e ℓ.2.1)
        (liftTerm A dim σ P mat' Pi readers Θ ρ e' ℓ.2.2)).submatrix _ _)
    rw [liftTerm_eq_of_couponsIn mat mat' (leftLift σ v' ρ) e ℓ.2.1 h.1,
      liftTerm_eq_of_couponsIn mat mat' ρ e' ℓ.2.2 h.2]

end Expr

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L)
variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H]

/-- **Consistent labellings for two coupon matrices agree on an expression whose coupons have one matrix in both**,
at every right lift. -/
theorem liftConsistentNode_iff_of_couponsIn (laws : R.Laws) (dim : Fin n → ℕ) (σ : Fin n → H)
    (P : H → ∀ a, RefPassage R.Reg (Fin (dim a)) L.K)
    (mat mat' : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) L.K)
    (B : H → Matrix R.Reg R.Reg L.K) (act : H → R.Perms → R.Perms) (readers : Fin n → ℕ) :
    ∀ (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels R.Perms readers e),
      Bend.CouponsIn (fun k => mat k = mat' k) e →
      (R.LiftConsistentNode laws dim σ P mat B act readers ρ e ℓ ↔
        R.LiftConsistentNode laws dim σ P mat' B act readers ρ e ℓ)
  | ρ, _, _, .coupon k, g, h => by
    change (R.LiftNatural laws dim σ P mat B ρ k → g = 1) ↔ (R.LiftNatural laws dim σ P mat' B ρ k → g = 1)
    unfold LiftNatural
    rw [show mat k = mat' k from h]
  | _, _, _, .id _, _, _ => Iff.rfl
  | _, _, _, .read _, _, _ => Iff.rfl
  | ρ, _, _, .comp f g, ℓ, h => by
    change (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _)
    rw [liftConsistentNode_iff_of_couponsIn laws dim σ P mat mat' B act readers ρ f ℓ.2.1 h.1,
      liftConsistentNode_iff_of_couponsIn laws dim σ P mat mat' B act readers ρ g ℓ.2.2 h.2]
  | ρ, _, _, .tensor (v' := v') f g, ℓ, h => by
    change (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _)
    rw [liftConsistentNode_iff_of_couponsIn laws dim σ P mat mat' B act readers (leftLift σ v' ρ) f ℓ.2.1 h.1,
      liftConsistentNode_iff_of_couponsIn laws dim σ P mat mat' B act readers ρ g ℓ.2.2 h.2]

/-- **A zero coupon is natural at every lift.** -/
theorem liftNatural_of_eq_zero (laws : R.Laws) (dim : Fin n → ℕ) (σ : Fin n → H)
    (P : H → ∀ a, RefPassage R.Reg (Fin (dim a)) L.K)
    (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) L.K)
    (B : H → Matrix R.Reg R.Reg L.K) (ρ : H) (k : Fin S.coupons) (h : mat k = 0) :
    R.LiftNatural laws dim σ P mat B ρ k := by
  unfold LiftNatural TwistedBy
  intro x
  simp [h, conjugate]

/-- **Consistency passes from a matrix with kept or zero coupons**: when every coupon of `mat'` is that of `mat` or
zero, a labelling consistent for `mat'` at a right lift is consistent for `mat`, on every expression. -/
theorem liftConsistentNode_of_keptOrZero (laws : R.Laws) (dim : Fin n → ℕ) (σ : Fin n → H)
    (P : H → ∀ a, RefPassage R.Reg (Fin (dim a)) L.K)
    (mat mat' : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) L.K)
    (B : H → Matrix R.Reg R.Reg L.K) (act : H → R.Perms → R.Perms) (readers : Fin n → ℕ)
    (hk : ∀ k, mat' k = mat k ∨ mat' k = 0) :
    ∀ (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels R.Perms readers e),
      R.LiftConsistentNode laws dim σ P mat' B act readers ρ e ℓ →
        R.LiftConsistentNode laws dim σ P mat B act readers ρ e ℓ
  | ρ, _, _, .coupon k, g, h => by
    change R.LiftNatural laws dim σ P mat' B ρ k → g = 1 at h
    change R.LiftNatural laws dim σ P mat B ρ k → g = 1
    intro hn
    rcases hk k with he | he
    · refine h ?_
      unfold LiftNatural at hn ⊢
      rw [he]
      exact hn
    · exact h (R.liftNatural_of_eq_zero laws dim σ P mat' B ρ k he)
  | _, _, _, .id _, _, h => h
  | _, _, _, .read _, _, h => h
  | ρ, _, _, .comp f g, ℓ, h =>
    ⟨liftConsistentNode_of_keptOrZero laws dim σ P mat mat' B act readers hk ρ f ℓ.2.1 h.1,
      liftConsistentNode_of_keptOrZero laws dim σ P mat mat' B act readers hk ρ g ℓ.2.2 h.2.1, h.2.2⟩
  | ρ, _, _, .tensor (v' := v') f g, ℓ, h =>
    ⟨liftConsistentNode_of_keptOrZero laws dim σ P mat mat' B act readers hk (leftLift σ v' ρ) f ℓ.2.1 h.1,
      liftConsistentNode_of_keptOrZero laws dim σ P mat mat' B act readers hk ρ g ℓ.2.2 h.2.1, h.2.2⟩

end RecordDatum

namespace LiftedLetters

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  {S : CouponSignature n} (laws : R.Laws) (A : H → Matrix R.Reg R.Reg L.K) {readers : Fin n → ℕ}
  (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)

/-- **The values at the unit of two coupon matrices agree on an expression whose coupons have one matrix in
both**, at every right lift. -/
theorem unitL_eq_of_couponsIn (mat mat' : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
    (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels R.Perms readers e)
    (h : Bend.CouponsIn (fun k => mat k = mat' k) e) :
    T.unitL laws mat A readers hreaders ρ e ℓ = T.unitL laws mat' A readers hreaders ρ e ℓ :=
  congrArg (atUnit (R.regAlgebra laws))
    (Expr.liftTerm_eq_of_couponsIn (R.regAlgebra laws) T.dim T.σ (T.passage laws)
      (fun t g => R.conjResolution (A t) g) (T.liftedReader readers hreaders) mat mat' ρ e ℓ h)

/-- **The values in typed coordinates of two coupon matrices agree on an expression whose coupons have one matrix
in both.** -/
theorem typedVal_eq_of_couponsIn (mat mat' : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
    (lin ρ : H) {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels R.Perms readers e) (g : R.Perms) (s : H)
    (h : Bend.CouponsIn (fun k => mat k = mat' k) e) :
    T.typedVal laws mat A readers hreaders lin ρ e ℓ g s = T.typedVal laws mat' A readers hreaders lin ρ e ℓ g s := by
  unfold typedVal
  rw [T.unitL_eq_of_couponsIn laws A hreaders mat mat' ρ e ℓ h]

end LiftedLetters

namespace WordLines

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws} (W : WordLines M)
  {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H) (readers : Fin n → ℕ)
  (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) {S : CouponSignature n}

/-- **The full rows at the lifts of two coupon matrices agree on an expression whose coupons have one matrix in
both.** -/
theorem fullRowOfL_eq_of_couponsIn
    (mat mat' : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
    (A : H → Matrix R.Reg R.Reg L.K) (hsize : ∀ b, 0 < M.size b) (ρ : H) {u v : List (Fin n)} (e : Expr S u v)
    (ℓ : Expr.Labels R.Perms readers e) (g : R.Perms) (s : H) (tu tv : TSel readers) (eu : tu.letters = u)
    (ev : tv.letters = v) (c : Fin M.blocks) (h : Bend.CouponsIn (fun k => mat k = mat' k) e) :
    W.fullRowOfL T readers hreaders mat A hsize ρ e ℓ g s tu tv eu ev c =
      W.fullRowOfL T readers hreaders mat' A hsize ρ e ℓ g s tu tv eu ev c := by
  funext q
  unfold fullRowOfL trueRowL
  rw [T.unitL_eq_of_couponsIn laws A hreaders mat mat' ρ e ℓ h]

end WordLines

end SymPlGH.Evaluation.Odd.Record
