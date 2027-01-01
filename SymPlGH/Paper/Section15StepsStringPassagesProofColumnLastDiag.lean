module

public import SymPlGH.Paper.Section15StepsStringPassagesProofLastDiag
public import SymPlGH.Paper.Section15StepsColumnsStringPassages

@[expose] public section

attribute [local simp] Function.swap

/-!
# Section 15.11, Lemma 15.38 (7f) on the other side: the last-letter diagonals at the place

The two sides exchanged (Lemma 15.39): at the place `p = γ_𝔩(e_{rsup})` of the lists `listL k`, every entry of the
passage of `C_L` through a mirror leg `V_(R,∓1)` or through `A'` out of `rsup` has the diagonal `|T|/q`, so the right
action `r(p)` on a mirror string is `|T|/q` times the identity on the diagonal of its last letter.

* `lamRColumn`: the constant `|T|/q = 1/n_L`;
* `R1_leftBlock_out_diagColumn`, `AL_rightBlock_out_diagColumn`: the diagonals of the entries out of `rsup` of the
  passages of `C_L` through `V_(R,-1)` and through `A'`;
* `lastDiag_*Column`, `adjRight_strAppend_diagColumn`, `adjRight_strTransfer_diagColumn`: the strings `S₀ b` and
  `S₀ b A' A'`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Codes SymPlGH.TwoSorted
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

namespace Corner

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite charts)

local notation "OF" => outerCodeFamily _ _ M.hL M.hR

/-- The constant `λ' = |T|/q = 1/n_L`. -/
abbrev lamRColumn (pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)) : ℂ :=
  (pair.leftSupport.card : ℂ) * (q : ℂ)⁻¹

theorem star_lamRColumn : star (lamRColumn pair) = lamRColumn pair := by
  simp [lamRColumn, mul_comm]

/-- **The entries of the passage of `C_L` through `V_(R,-1)` out of `rsup` have the diagonal `|T|/q`.** -/
theorem R1_leftBlock_out_diagColumn (b : (OF).X false) (y : Fin q) :
    passageBlock (M.R1.pass false) charts.left.referenceClass b y y = lamRColumn pair := by
  have pos := C.entryPositive
  have h := passageBlock_mate_of_add pos (pair.outerChargedPassage_dualLaws C finite charts).2.2.2
    (x := 1) (y := (period - 1) * 1) (by rw [Nat.mul_one, Nat.add_sub_cancel' pos, Nat.mod_self])
    charts.left.referenceClass b
  rw [M.R1_false]
  refine (congrFun (congrFun h y) y).trans ?_
  rw [transpose_apply]
  refine (MaskedDoubleHadamardForm.transportedBlock_diag charts.leftForm M.hadamard.transpose
    b charts.left.referenceClass y).trans ?_
  rw [Fintype.card_fin]

/-- **The entries of the passage of `C_L` through `A'` out of `rsup` have the diagonal `|T|/q`**: embed `A'` into
`V_(R,-1) ⊗ V_(R,1)` by the coordinate copy, read at `(x, x)`, use the diagonal of `V_(R,1)` and the column sums of
`V_(R,-1)`. -/
theorem AL_rightBlock_out_diagColumn (b : (OF).X false) (x : Fin q) :
    passageBlock (M.AR.pass false) charts.left.referenceClass b x x = lamRColumn pair := by
  have e := congrArg (fun A : Matrix (Fin q × Fin q) (Fin q) ℂ => A (x, x) x)
    (M.copyR1Rv_hom false charts.left.referenceClass b)
  have hl : ∀ (A : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ),
      (A * coordinateCopy (C := Fin q)) (x, x) x = A (x, x) (x, x) := by
    intro A
    rw [Matrix.mul_apply, Finset.sum_eq_single (x, x)]
    · simp [coordinateCopy]
    · intro p _ hp; simp [coordinateCopy, hp]
    · simp
  have hr : ∀ (B : Matrix (Fin q) (Fin q) ℂ), (coordinateCopy (C := Fin q) * B) (x, x) x = B x x := by
    intro B
    rw [Matrix.mul_apply, Finset.sum_eq_single x]
    · simp [coordinateCopy]
    · intro y _ hy
      have : ¬((x, x) = (y, y)) := fun h' => hy (Prod.mk.inj h').1.symm
      simp [coordinateCopy, this]
    · simp
  simp only [hl, hr] at e
  rw [← e, Carrier.tensor_pass]
  have hs := congrFun (congrFun (passageBlock_successiveCarrierPassage (M.R1.pass false) (M.Rv.pass false)
    charts.left.referenceClass b) (x, x)) (x, x)
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply] at hs
  rw [hs, Finset.sum_congr rfl fun h _ => by rw [Rv_leftBlock_out_diag M h x]]
  rw [← Finset.sum_mul]
  have hc := congrFun (congrFun ((M.R1.magic false).columnSum b) x) x
  simp only [Matrix.sum_apply, Matrix.one_apply, ite_true] at hc
  rw [hc, one_mul]

variable (k : ℕ) (r : Fin k)

theorem lastDiag_ALColumn :
    LastDiag (listL k) r charts.left.referenceClass (lamRColumn pair) M.AR id :=
  lastDiag_of_diag (listL k) r _ _ M.AR fun c x => AL_rightBlock_out_diagColumn M c x

theorem lastDiag_L1Column :
    LastDiag (listL k) r charts.left.referenceClass (lamRColumn pair) M.R1 id :=
  lastDiag_of_diag (listL k) r _ _ M.R1 fun c x => R1_leftBlock_out_diagColumn M c x

theorem lastDiag_LvColumn :
    LastDiag (listL k) r charts.left.referenceClass (lamRColumn pair) M.Rv id :=
  lastDiag_of_diag (listL k) r _ _ M.Rv fun c x => Rv_leftBlock_out_diag M c x

theorem lastDiag_legCarrierColumn (b : Bool) :
    LastDiag (listL k) r charts.left.referenceClass (lamRColumn pair) ((mirrorKindCharts M).legCarrier b) id := by
  cases b
  · exact lastDiag_LvColumn M k r
  · exact lastDiag_L1Column M k r

/-- **The mirror string `S₀ b`** has the diagonal property at its last letter `b`. -/
theorem lastDiag_strAppendColumn (b : Bool) : ∀ S₀ : List Bool,
    LastDiag (listL k) r charts.left.referenceClass (lamRColumn pair) ((mirrorKindCharts M).strCarrier (S₀ ++ [b]))
      (strLast S₀ b)
  | [] => (lastDiag_legCarrierColumn M k r b).tensorUnit (listL k) r _ _
  | a :: S₀ => (lastDiag_strAppendColumn b S₀).tensorLeft (listL k) r _ _ ((mirrorKindCharts M).legCarrier a)

/-- **The mirror string `S₀ b A' A'`** has the diagonal property at its last letter `A'`. -/
theorem lastDiag_strTransferColumn (X : List Bool) :
    LastDiag (listL k) r charts.left.referenceClass (lamRColumn pair)
      (((mirrorKindCharts M).strCarrier X).tensor (M.AR.tensor M.AR)) (fun z => z.2.2) :=
  ((lastDiag_ALColumn M k r).tensorLeft (listL k) r _ _ M.AR).tensorLeft (listL k) r _ _ _

/-- **`d₁ F d₁^* = λ'`** on the other side, in entries: on `𝒩 ⊗ S₀ b`, `r(p)` is `|T|/q` times the identity on the
pairs of coordinates with the same last letter. -/
theorem adjRight_strAppend_diagColumn (S₀ : List Bool) (b : Bool) (t t' : ListTupC M k)
    (z z' : strType q (S₀ ++ [b])) (hz : strLast S₀ b z = strLast S₀ b z') :
    adjRight (OF) (listL k) ((mirrorKindCharts M).strCarrier (S₀ ++ [b])) (placeC M k r) (t, z) (t', z') =
      lamRColumn pair * (if t = t' ∧ z = z' then 1 else 0) :=
  adjRight_lastDiag (listL k) r _ _ (lastDiag_strAppendColumn M k r b S₀) (star_lamRColumn (pair := pair))
    t t' z z' hz

/-- **`d₂ G d₂^* = λ'`** on the other side, in entries: on `𝒩 ⊗ X A' A'`, `r(p)` is `|T|/q` times the identity on
the pairs of coordinates with the same last letter `A'`. -/
theorem adjRight_strTransfer_diagColumn (X : List Bool) (t t' : ListTupC M k)
    (z z' : strType q X × (Fin q × Fin q)) (hz : z.2.2 = z'.2.2) :
    adjRight (OF) (listL k) (((mirrorKindCharts M).strCarrier X).tensor (M.AR.tensor M.AR)) (placeC M k r)
        (t, z) (t', z') =
      lamRColumn pair * (if t = t' ∧ z = z' then 1 else 0) :=
  adjRight_lastDiag (listL k) r _ _ (lastDiag_strTransferColumn M k r X) (star_lamRColumn (pair := pair))
    t t' z z' hz

end Corner

end SymPlGH.Paper.Section15Steps
