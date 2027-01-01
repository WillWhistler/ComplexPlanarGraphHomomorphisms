module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJLiveCorner
public import SymPlGH.Evaluation.Odd.Record.Cell.CellDiagOfWhole
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortsRelationsDiag
public import SymPlGH.Evaluation.Odd.Record.LiveRowsSupport
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCopiedFlipDiag
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.Whole.Notation

/-!
# The support of the live rows is the left multiplication by the relative unit column (Lemma 15.17)

Lemma 15.17 (the
opened code is the whole bundle, only the matching corner acts), Lemma 15.17.

For an isometry `E` (`Eᴴ E = 1`), a row selection `B = Sel E` with `Selᴴ Sel = D` a projection, and an element `a` of a
code whose left multiplication satisfies `E L_a = D E`, the matrix `Bᴴ B = L_a` is an orthogonal projection, it is the
support `kerProj B` (two orthogonal projections with the same kernel agree), and it carries the unit to `a`
(`kerProj_rows_mulVec_unit`).

At a cell, the comparison codes of the whole bundle (the sub-codes `CellDiagData.ofWhole` of the codes of the cell,
scale `1`) have the relative left action `E L_e = D_p E` of `CellWordCode.relLeft` at the copied point pair `p`, with
`e = a|p⟩` the column of the scaled relative unit (`sortsRelD`). The live rows `jLiveRows` are the rows of the opening
at `p`. So `P₀ = kerProj (jLiveRows) = L_e` and **`P₀ η = e`** (`RNatCell.jLiveRows_kerProj_unit`), and `e` is an
idempotent of the code (`RNatCell.wholeRelCol_idem`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes
open SymPlGH.OrderedCoordinateMatrix (ofEquiv ofEquiv_adj ofEquiv_mul mul_ofEquiv)
open scoped Kronecker


/-- A matrix times the identity, written as a matrix equal to `1`. -/
theorem mul_eq_self_of_eq_one {I H : Type} [Fintype H] [DecidableEq H] (A : Matrix I H ℂ) (v : Matrix H H ℂ)
    (hv : v = 1) : A * v = A := by
  rw [hv, Matrix.mul_one]

/-- The adjoint of a matrix equal to `1`, times a matrix. -/
theorem conjTranspose_mul_eq_self_of_eq_one {H J : Type} [Fintype H] [DecidableEq H] (v : Matrix H H ℂ)
    (B : Matrix H J ℂ) (hv : v = 1) : vᴴ * B = B := by
  rw [hv, conjTranspose_one, Matrix.one_mul]

/-! ### The live rows at the cell -/

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.LObjY Notation.CBaseY Notation.XW

/-- The cast of opened coordinates along an equality of words keeps the pin. -/
theorem cast_openedIdx_fst {w₁ w₂ : List (Fin (Charged.dLetters period))} (h : w₁ = w₂) (x : openedIdx S w₁) :
    (Equiv.cast (congrArg (openedIdx S) h) x).1 = x.1 := by
  subst h
  rfl

/-- **The split coordinates of an opened word keep the pin.** -/
theorem cellPinProdE_fst_of_eq {w : List (Fin (Charged.dLetters period))} {X₁ X₂ : Detectors.Alpha.AWords (LObjY)}
    (hw : w = keptWord Y (X₁ ⊗ X₂)) (x : openedIdx S w) : (cellPinProdE Y hw x).1 = x.1 :=
  cast_openedIdx_fst hw x

variable (Dt : RNatSort → OpenedCode S) (L : CrossLaws Dt)

section Whole

variable (hper : 2 < period) (sc : RNatSort → CellSortCode Y)

open scoped Notation.kcW_DdW_etc

/-- The isometry of the sub-code on the whole range is `1` in the coordinates of the range. -/
theorem ofWhole_v (j : Fin 2) : (CellDiagData.ofWhole (sc (.comp j)).Hd).v = 1 :=
  (sc (.comp j)).K.rangeIso_iso

/-- **The embedding of a comparison code of the whole bundle** is the embedding of the code on its range. -/
theorem wholeEmb (j : Fin 2) : (DtW (.comp j)).emb = (sc (.comp j)).K.embR := by
  exact mul_eq_self_of_eq_one (sc (.comp j)).K.embR _ (Y.ofWhole_v sc j)

/-- **The product of a comparison code of the whole bundle** is the product of the code on its range. -/
theorem wholeMul (j : Fin 2) : (DtW (.comp j)).code.m = (sc (.comp j)).K.codeR.m := by
  show (CellDiagData.ofWhole (sc (.comp j)).Hd).vᴴ * ((CellDiagData.ofWhole (sc (.comp j)).Hd).v *
      ((CellDiagData.ofWhole (sc (.comp j)).Hd).κ • ((CellDiagData.ofWhole (sc (.comp j)).Hd).Dmᴴ *
        (sc (.comp j)).K.code.m * ((CellDiagData.ofWhole (sc (.comp j)).Hd).Dm ⊗ₖ
          (CellDiagData.ofWhole (sc (.comp j)).Hd).Dm))) *
      ((CellDiagData.ofWhole (sc (.comp j)).Hd).vᴴ ⊗ₖ (CellDiagData.ofWhole (sc (.comp j)).Hd).vᴴ)) *
      ((CellDiagData.ofWhole (sc (.comp j)).Hd).v ⊗ₖ (CellDiagData.ofWhole (sc (.comp j)).Hd).v) = _
  rw [ofWhole_v, CellDiagData.ofWhole_κ, CellDiagData.ofWhole_Dm, conjTranspose_one, Matrix.one_kronecker_one,
    Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, one_smul]
  rfl

/-- **The scaled relative unit column of a comparison code of the whole bundle** is that of the code on its range. -/
theorem whole_rel (j : Fin 2) :
    Y.sortsRelD hper sc kcW DdW (.comp j) = (show Matrix (sc (.comp j)).K.codeR.H (S.outer.X false × S.outer.X true) ℂ
      from (sc (.comp j)).K.relB) := by
  exact conjTranspose_mul_eq_self_of_eq_one _ _ (Y.ofWhole_v sc j)

/-- **The relative left action at the whole bundle** (Lemma 15.17, `CellWordCode.relLeft` with `P_J = 1`): the left
multiplication by the scaled relative unit column at a pair `p` is, through the embedding, the pin indicator of `p`. -/
theorem whole_relLeft (j : Fin 2) (p : S.outer.X false × S.outer.X true) :
    (DtW (.comp j)).emb * frobeniusLeftAction (DtW (.comp j)).code.m
        (Matrix.of fun h (_ : Unit) => Y.sortsRelD hper sc kcW DdW (.comp j) h p) =
      (diagonal fun x : openedIdx S (DtW (.comp j)).word => if x.1 = p then (1 : ℂ) else 0) * (DtW (.comp j)).emb := by
  rw [wholeEmb, wholeMul, whole_rel]
  have h := (sc (.comp j)).K.relLeft p
  rw [pairLeftMul_outer S p, ofEquiv_pin_diag] at h
  exact h.trans (Matrix.mul_one _)

end Whole

end RNatCell

end SymPlGH.Evaluation.Odd.Record
