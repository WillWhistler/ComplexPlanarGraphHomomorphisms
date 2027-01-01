module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreMaskFlip
public import SymPlGH.Evaluation.Odd.Record.LoopProbe

/-!
# The loop-enclosed kernel test of a state with reversed inner edges

Lemma 12.7 (the kernel `G(λ, μ)` of a state whose readings contain mirrors: the doubled
test `t* S t`), Section 14 (the loops of a word over the reading block).

The kernel test `P ; P† ; P ; P†` of a state `P` carries its labels before the edges of its mirrors are reversed.
When `P` itself contains mirrors whose edges are reversed by a mask `m` (with the root of `P` unmasked), the mask of the
kernel test reverses `m` on the two copies of `P` and the flipped mask on the two copies of `P†`
(`LiftMirrors.kernelMaskOf`). Reversing it is reversing the ordinary mask of the kernel test at the labels of `P`
reversed by `m` (`LiftedLetters.twInvAt_kernelMaskOf`, from `LiftMirrors.twInvAt_adjE_adjLM`), so the record of the
test enclosed in the loops of a word is the kernel of the state at the reversed labels
(`LoopCaps.twRecord_loopKernelOf`, `LoopCaps.twRecord_loopKernelOf_ne_zero_iff`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

namespace LiftMirrors

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {dim : Fin n → ℕ}
  {S : CouponSignature n} {mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) L.K}
  (M : LiftMirrors R dim S mat)

/-- **The mask of the kernel test of a state with masked inner edges**: `m` on the copies of the state, the flipped
mask on the copies of its adjoint. -/
def kernelMaskOf {w : List (Fin n)} (P : Expr S [] w) (h : M.Good P) (m : ℕ → Bool) : ℕ → Bool :=
  Expr.maskComp false
    (Expr.maskComp false (Expr.maskComp false m (M.adjFlip P h m) (Expr.arity P)) m
      (Expr.arity (Expr.comp P (M.adjE P h))))
    (M.adjFlip P h m) (Expr.arity (Expr.comp (Expr.comp P (M.adjE P h)) P))

end LiftMirrors

namespace LiftedLetters

open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  {S : CouponSignature n} {laws : R.Laws}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms} {readers : Fin n → ℕ}
  (Mr : LiftMirrors R T.dim S mat)

/-- **Reversing the kernel test of a state with reversed inner edges** is reversing the ordinary kernel test at the
labels of the state reversed by its mask, when the root of the state is not masked. -/
theorem twInvAt_kernelMaskOf (lw : R.Laws) (hA : TwistLaws R A act) (ρ : H) {w : List (Fin n)} (P : Expr S [] w)
    (h : Mr.Good P)
    (m : ℕ → Bool) (hm : m 0 = false) (μ lam : Expr.Labels R.Perms readers P) :
    Expr.twInvAt T.σ act ρ (Mr.kernelE P h) (Mr.kernelMaskOf P h m) (Mr.kernelLabels T.σ act ρ P h μ lam) =
      Expr.twInvAt T.σ act ρ (Mr.kernelE P h) (Mr.kernelMask P h)
        (Mr.kernelLabels T.σ act ρ P h (Expr.twInvAt T.σ act ρ P m μ) (Expr.twInvAt T.σ act ρ P m lam)) := by
  have htop : ∀ ℓ : Expr.Labels R.Perms readers P, Expr.top P (Expr.twInvAt T.σ act ρ P m ℓ) = Expr.top P ℓ := by
    intro ℓ
    rw [Expr.top_twInvAt, hm]
    rfl
  have hinv : ∀ t g, act t g⁻¹ = (act t g)⁻¹ := fun t g => RecordDatum.act_inv lw hA t g
  have hact : ∀ t t' g, act t (act t' g) = act (t * t') g := fun t t' g => RecordDatum.act_act lw hA t t' g
  have hone : ∀ g, act 1 g = g := fun g => RecordDatum.one_act lw hA g
  rw [T.twInvAt_kernelLabels Mr ρ P h]
  unfold LiftMirrors.kernelMaskOf
  rw [Expr.twInvAt_comp_maskComp, Expr.twInvAt_comp_maskComp, Expr.twInvAt_comp_maskComp]
  simp only [LiftMirrors.kernelLabels, htop]
  rw [← Mr.twInvAt_adjE_adjLM T.σ act hinv hact hone ρ P h m lam,
    ← Mr.twInvAt_adjE_adjLM T.σ act hinv hact hone ρ P h m μ]
  rfl

end LiftedLetters

namespace LoopCaps

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} (K : LoopCaps R laws T S mat A) {act : H → R.Perms → R.Perms}
  {readers : Fin n → ℕ} {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a} (Mr : LiftMirrors R T.dim S mat)

/-- **The loop-enclosed kernel test with reversed inner edges is the ordinary one at the reversed labels.** -/
theorem twRecord_loopKernelOf (hA : TwistLaws R A act) (W : List (Fin n))
    (pos : (i : Fin (T.word W (leftLift T.σ W 1)).length) →
      Fin (R.readerCount ((T.word W (leftLift T.σ W 1)).get i)))
    {w : List (Fin n)} (P : Expr S [] w) (h : Mr.Good P) (m : ℕ → Bool) (hm : m 0 = false)
    (μ lam : Expr.Labels R.Perms readers P) :
    twRecord R laws T mat A readers (T.liftedReader readers hreaders) (K.loopS W (Mr.kernelE P h))
        (Expr.twInvAt T.σ act 1 (K.loopS W (Mr.kernelE P h)) (loopM W (Mr.kernelE P h) (Mr.kernelMaskOf P h m))
          (K.loopLS hreaders W (leftLift T.σ W 1) pos (Mr.kernelLabels T.σ act (leftLift T.σ W 1) P h μ lam))) =
      twRecord R laws T mat A readers (T.liftedReader readers hreaders) (K.loopS W (Mr.kernelE P h))
        (Expr.twInvAt T.σ act 1 (K.loopS W (Mr.kernelE P h)) (loopM W (Mr.kernelE P h) (Mr.kernelMask P h))
          (K.loopLS hreaders W (leftLift T.σ W 1) pos (Mr.kernelLabels T.σ act (leftLift T.σ W 1) P h
            (Expr.twInvAt T.σ act (leftLift T.σ W 1) P m μ) (Expr.twInvAt T.σ act (leftLift T.σ W 1) P m lam)))) := by
  rw [K.twInvAt_loopS W (leftLift T.σ W 1) pos 1 (Mr.kernelE P h), K.twInvAt_loopS W (leftLift T.σ W 1) pos 1,
    T.twInvAt_kernelMaskOf Mr laws hA (leftLift T.σ W 1) P h m hm μ lam]

/-- **The record of the loop-enclosed kernel test with reversed inner edges is nonzero exactly when the kernel of the
state at the reversed labels is nonzero at the block of the loop** (Section 14). -/
theorem twRecord_loopKernelOf_ne_zero_iff (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (M : MoritaLines R laws) (W : List (Fin n))
    (pos : (i : Fin (T.word W (leftLift T.σ W 1)).length) →
      Fin (R.readerCount ((T.word W (leftLift T.σ W 1)).get i)))
    (hline : ∀ x ∈ T.word W (leftLift T.σ W 1), M.isLine x) {w : List (Fin n)} (P : Expr S [] w) (h : Mr.Good P)
    (m : ℕ → Bool) (hm : m 0 = false) (μ lam : Expr.Labels R.Perms readers P) :
    twRecord R laws T mat A readers (T.liftedReader readers hreaders) (K.loopS W (Mr.kernelE P h))
        (Expr.twInvAt T.σ act 1 (K.loopS W (Mr.kernelE P h)) (loopM W (Mr.kernelE P h) (Mr.kernelMaskOf P h m))
          (K.loopLS hreaders W (leftLift T.σ W 1) pos (Mr.kernelLabels T.σ act (leftLift T.σ W 1) P h μ lam))) ≠ 0 ↔
      ∃ c, M.leftOf (selectedAt (T.word W (leftLift T.σ W 1)) pos) M.readingBlock = some c ∧
        twKernAt R laws T mat A readers (T.liftedReader readers hreaders) M (leftLift T.σ W 1) c P
          (Expr.twInvAt T.σ act (leftLift T.σ W 1) P m μ) (Expr.twInvAt T.σ act (leftLift T.σ W 1) P m lam) ≠ 0 := by
  rw [K.twRecord_loopKernelOf Mr hA W pos P h m hm μ lam]
  exact K.twRecord_loopKernel_ne_zero_iff Mr hA hT M W pos hline P h _ _

end LoopCaps

end SymPlGH.Evaluation.Odd.Record
