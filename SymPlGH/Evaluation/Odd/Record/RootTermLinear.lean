module

public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedInvariants
public import SymPlGH.Evaluation.Odd.Record.RootCoefficient
public import SymPlGH.Evaluation.Odd.Record.TermRules
public import SymPlGH.Evaluation.Odd.Record.ReaderAt
public import SymPlGH.Evaluation.Odd.Record.Chain

@[expose] public section

attribute [local simp] Function.swap

/-!
# Right linearity of record terms with root insertions, and their squares

Lemma 13.19 (completed maps are right linear), Lemmas 15.17 and 15.23.

The root inserted on the reference after a word (`rootInsert`: the loop of the left multiplication by the root
through the passage of the word) is right linear, since left and right multiplications commute
(`rightLin_rootInsert`); so is the root inserted between two words (`rootBetween`, `rightLin_rootBetween`), an
extension by the identity on the right being right linear for the cable passage (`rightLin_extendRight`). So every
composite of record terms, root insertions and adjoints, with recasts of its words, is right linear (`RootTermR`,
`RootTermR.rightLin`, from `term_rightLin` and `rightLin_adj`). For a right linear map `W` from the unit, the square
`W^* W` is right linear on the unit, hence the left multiplication by its value at the unit
(`adj_mul_eq_leftMul_gramValue`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

namespace RecordDatum

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

variable {L : ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws)

/-- **The root inserted on the reference after the word `w`**: `c_w^{-1} (I_w ⊗ L_h) c_w`. -/
def rootInsert (w : List (Fin R.letters)) :
    Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K :=
  (wordPassage (R.refPassage laws) w).cinv *
    ((1 : Matrix (WordIdx R.letterDim w) (WordIdx R.letterDim w) L.K) ⊗ₖ R.leftMul R.root) *
    (wordPassage (R.refPassage laws) w).c

/-- **The root insertion is right linear.** -/
theorem rightLin_rootInsert (w : List (Fin R.letters)) :
    RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) w) (wordPassage (R.refPassage laws) w)
      (R.rootInsert laws w) := by
  intro z
  have hc := (wordPassage (R.refPassage laws) w).c_cinv
  have hcomm : R.leftMul R.root * rightMulR (R.regAlgebra laws) z =
      rightMulR (R.regAlgebra laws) z * R.leftMul R.root := by
    rw [rightMul_eq_rightMulR]
    exact (R.rightMul_comm_leftMul laws z R.root).symm
  set c := (wordPassage (R.refPassage laws) w).c
  set ci := (wordPassage (R.refPassage laws) w).cinv
  set A : Matrix (WordIdx R.letterDim w × R.Reg) (WordIdx R.letterDim w × R.Reg) L.K :=
    (1 : Matrix (WordIdx R.letterDim w) (WordIdx R.letterDim w) L.K) ⊗ₖ R.leftMul R.root
  set B : Matrix (WordIdx R.letterDim w × R.Reg) (WordIdx R.letterDim w × R.Reg) L.K :=
    (1 : Matrix (WordIdx R.letterDim w) (WordIdx R.letterDim w) L.K) ⊗ₖ rightMulR (R.regAlgebra laws) z
  have hAB : A * B = B * A := by
    simp only [A, B]
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hcomm]
  show ci * A * c * (ci * B * c) = ci * B * c * (ci * A * c)
  calc ci * A * c * (ci * B * c) = ci * A * (c * ci) * B * c := by simp only [Matrix.mul_assoc]
    _ = ci * (A * B) * c := by rw [hc, Matrix.mul_one, Matrix.mul_assoc ci A B]
    _ = ci * (B * A) * c := by rw [hAB]
    _ = ci * B * (c * ci) * A * c := by rw [hc, Matrix.mul_one, Matrix.mul_assoc ci B A]
    _ = ci * B * c * (ci * A * c) := by simp only [Matrix.mul_assoc]

/-- **A right linear map extended by the identity of a word on the right is right linear** for the cable passages:
the right action through the cable is the loop of the right action of the word, which the extension passes. -/
theorem rightLin_extendRight {u v : List (Fin R.letters)} (r : List (Fin R.letters))
    {X : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K}
    (hX : RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (wordPassage (R.refPassage laws) v) X) :
    RightLin (R.regAlgebra laws) ((wordPassage (R.refPassage laws) u).cable (wordPassage (R.refPassage laws) r))
      ((wordPassage (R.refPassage laws) v).cable (wordPassage (R.refPassage laws) r))
      (R.extendRight X (WordIdx R.letterDim r)) := by
  intro z
  rw [rightAct_cable_eq, rightAct_cable_eq]
  exact R.extendRight_loopMap_comm laws _ _ hX
    (R.twisted_passRightAct laws _ (R.passLeft_wordPassage laws r) z) (R.slotComm_word laws 1 u)
    (R.slotComm_word laws 1 v)

/-- **The root inserted on the reference between the words `l` and `r`**: `c_l^{-1} (I_l ⊗ L_h) c_l ⊗ I_r` on
`F(l r)`. At `r = []` it is `rootInsert l` up to the coordinates of `l ++ []`. -/
def rootBetween (l r : List (Fin R.letters)) :
    Matrix (R.Reg × WordIdx R.letterDim (l ++ r)) (R.Reg × WordIdx R.letterDim (l ++ r)) L.K :=
  (R.extendRight (R.rootInsert laws l) (WordIdx R.letterDim r)).submatrix
    (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim l r))
    (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim l r))

/-- **The root inserted between two words is right linear.** -/
theorem rightLin_rootBetween (l r : List (Fin R.letters)) :
    RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) (l ++ r)) (wordPassage (R.refPassage laws) (l ++ r))
      (R.rootBetween laws l r) :=
  RightLin.reindex _ _ (R.passRightAct_append laws l r) (R.passRightAct_append laws l r)
    (R.rightLin_extendRight laws r (R.rightLin_rootInsert laws l))

/-- **Composites of record terms, root insertions and adjoints** (the values of the support witness,
Lemma 15.23). -/
inductive RootTermR : ∀ {u v : List (Fin R.letters)},
    Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K → Prop
  | term {u v : List (Fin R.letters)} (e : Expr R.signature u v) (ℓ : Expr.Labels R.Perms R.readerCount e) :
      RootTermR (R.termX laws e ℓ)
  | root (l r : List (Fin R.letters)) : RootTermR (R.rootBetween laws l r)
  | mul {u v w : List (Fin R.letters)}
      {X : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim v) L.K}
      {Y : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K} :
      RootTermR X → RootTermR Y → RootTermR (X * Y)
  | cast {u u' v v' : List (Fin R.letters)} (hu : u = u') (hv : v = v')
      {X : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K} :
      RootTermR X → RootTermR (hu ▸ hv ▸ X : Matrix (R.Reg × WordIdx R.letterDim v') (R.Reg × WordIdx R.letterDim u') L.K)
  | adj {u v : List (Fin R.letters)}
      {X : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K} :
      RootTermR X → RootTermR (R.adj X)

variable {R laws}

/-- **Composites of record terms, root insertions and adjoints are right linear.** -/
theorem RootTermR.rightLin {u v : List (Fin R.letters)}
    {X : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K}
    (h : RootTermR R laws X) :
    RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (wordPassage (R.refPassage laws) v) X := by
  induction h with
  | term e ℓ => exact R.term_rightLin laws e ℓ
  | root l r => exact R.rightLin_rootBetween laws l r
  | mul _ _ ihX ihY => exact ihX.mul ihY
  | cast hu hv _ ih => subst hu hv; exact ih
  | adj _ ih => exact R.rightLin_adj laws ih

variable (R laws)

/-- The value at the unit of the square of a map from the unit. -/
def gramValue {w : List (Fin R.letters)} (W : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K) :
    R.Reg → L.K :=
  fun i => ∑ b, (R.adj W * W) (i, ()) (b, ()) * R.unit b

/-- **The square of a right linear map from the unit is the left multiplication by its value at the unit.** -/
theorem adj_mul_eq_leftMul_gramValue {w : List (Fin R.letters)}
    {W : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K}
    (hW : RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) []) (wordPassage (R.refPassage laws) w) W)
    (i b : R.Reg) :
    (R.adj W * W) (i, ()) (b, ()) = R.leftMul (R.gramValue W) i b := by
  have hG : RightLin (R.regAlgebra laws) (RefPassage.trivial R.Reg L.K) (RefPassage.trivial R.Reg L.K)
      (R.adj W * W) := (R.rightLin_adj laws (u := []) (v := w) hW).mul hW
  rw [R.closed_eq_leftMul laws hG i b, leftMul_apply]
  refine Finset.sum_congr rfl fun t _ => ?_
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  unfold gramValue
  exact Finset.sum_congr rfl fun u _ => mul_comm _ _

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
