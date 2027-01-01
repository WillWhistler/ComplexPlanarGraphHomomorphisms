module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellDiagLiteral
public import SymPlGH.Evaluation.Odd.Record.Cell.CellDiagBlockComm
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The data of the sub-code on the whole range of a code of the cell (Lemma 15.17)

Lemma 15.17 (the opened `J` is read at the matching corner of the whole
lift).

The isometry `rangeIso` onto the whole range of a code of the cell, with the scale `1`, is the data of a sub-code
(`CellDiagData.ofWhole`): its product and unit read through `rangeIso` are those of the code on its range
(`CellWordCode.codeR`), the half-passages of the word through the letters keep the projection of the code, the opened
range is the member `embR embRᴴ` of the code on its range, and it is natural for the outer codes since the isometry
of the code on its range is (`CellLetterData.oldE`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
  SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Spaces
  Word
open scoped Kronecker

namespace RNatCell

open SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.Alpha

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.AlphY

variable {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)
  {Pi : aread (AlphY).obj U ⟶ aread (AlphY).obj U} (Pw : LetterPasses (AlphY) U e.hom Pi mu.hom u.hom)

variable {Y K Pw}

/-- The range of the isometry of the code on its range is the opened range of the projection of the code. -/
theorem embR_mul_adj_eq : K.embR * K.embRᴴ = K.emb * (K.rangeIso * K.rangeIsoᴴ) * K.embᴴ := by
  show K.emb * K.rangeIso * (K.emb * K.rangeIso)ᴴ = _
  rw [conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- **The data of the sub-code on the whole range of a code of the cell** (Lemma 15.17): the isometry
`rangeIso` onto the range of the projection with the scale `1`. -/
def CellDiagData.ofWhole (Hd : CellLetterData Y K Pw) : CellDiagData Y K Pw K.code.P.rank where
  Dm := K.rangeIso
  Dm_iso := K.rangeIso_iso
  Dm_algebraic := K.rangeIso_algebraic
  hPD := (congrArg (fun M => M * K.rangeIso) K.rangeIso_range).symm.trans
    (by rw [Matrix.mul_assoc, K.rangeIso_iso, Matrix.mul_one])
  κ := 1
  κ_field := ⟨1, one_ne_zero, map_one _⟩
  frob := by
    rw [inv_one, one_smul, one_smul]
    exact K.codeR.frob
  passKeep b := by
    rw [K.rangeIso_range]
    exact letterTq_support Y Pw K.he b
  mixKeep o := oldMix_keep_of_blockComm S K.code (keptWord Y U) K.emb K.emb_iso (K.rangeIso * K.rangeIsoᴴ)
    (mul_conjTranspose_self_adj K.rangeIso) o (fun x r => by
      have h := Hd.oldE o x r
      rwa [embR_mul_adj_eq] at h)
  full := by
    have h := K.full_r
    rwa [embR_mul_adj_eq] at h
  oldQ := by
    have h := Hd.oldE
    rwa [embR_mul_adj_eq] at h

/-- The isometry of the data on the whole range is `rangeIso`. -/
theorem CellDiagData.ofWhole_Dm (Hd : CellLetterData Y K Pw) : (CellDiagData.ofWhole Hd).Dm = K.rangeIso := rfl

/-- The scale of the data on the whole range is `1`. -/
theorem CellDiagData.ofWhole_κ (Hd : CellLetterData Y K Pw) : (CellDiagData.ofWhole Hd).κ = 1 := rfl

end RNatCell

end SymPlGH.Evaluation.Odd.Record
