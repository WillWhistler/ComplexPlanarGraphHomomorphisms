module

public import SymPlGH.Paper.Section15GradeZeroKeepsAll
public import SymPlGH.Paper.Section15StepsLiftsJunctionsAtPlace
public import SymPlGH.Paper.Section15StepsBothSidesJunctionRows
public import SymPlGH.Evaluation.Odd.Record.PinCable

@[expose] public section

attribute [local simp] Function.swap

/-!
# Section 15.11, (7g) and (15.keeps) at the strings `T^c`: the cut passages of a string and of an object

For a string `L` of fine classes and an isometry `ι` onto a range that the
cut passage keeps, the compressed cut passage `cutComp` (the passage of an object of grade zero, or of the string
itself for `ι = 1`):

* `cutComp_unitary`: is unitary on `T^c`;
* `cutComp_passes`: passes every map that every letter passes, cut on both sides to the ranges; in particular the
  junctions at the place (Lemma 15.38, (7g), a junction at the place), `cutComp_junction`.

For an object of grade zero `X`, `GradeZeroRange.cutKeepsAt`: its cut passages through every string `T^c` keep it.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.TwoSorted SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Fine MarkedRectangularOperator
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section CutCompress

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T}
  (d : FineCodeData X CR CL) {Xo : Type} [Fintype Xo] [DecidableEq Xo]

/-- **The cut passage of a string compressed to a range**: `(1 ⊗ ι^*) c_L (ι ⊗ 1)(1 ⊗ Q)`. -/
def cutComp {Tw : Type} [Fintype Tw] [DecidableEq Tw] (L : List FineLetter) (ι : Matrix (stringWire d L) Xo ℂ)
    (c : ∀ b : Bool, Matrix (Tw × fineWire d b) (fineWire d b × Tw) ℂ) (Q : Matrix Tw Tw ℂ) :
    Matrix (Tw × Xo) (Xo × Tw) ℂ :=
  ((1 : Matrix Tw Tw ℂ) ⊗ₖ ιᴴ) * stringPass d c L * (ι ⊗ₖ (1 : Matrix Tw Tw ℂ)) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ Q)

/-- The cut passage of a string keeps the range of `ι`. -/
def CutKeeps {Tw : Type} [Fintype Tw] [DecidableEq Tw] (L : List FineLetter) (ι : Matrix (stringWire d L) Xo ℂ)
    (c : ∀ b : Bool, Matrix (Tw × fineWire d b) (fineWire d b × Tw) ℂ) (Q : Matrix Tw Tw ℂ) : Prop :=
  ((1 : Matrix Tw Tw ℂ) ⊗ₖ (ι * ιᴴ)) * (stringPass d c L * ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ Q)) =
    (stringPass d c L * ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ Q)) * ((ι * ιᴴ) ⊗ₖ (1 : Matrix Tw Tw ℂ))

theorem cutComp_block {Tw : Type} [Fintype Tw] [DecidableEq Tw] (L : List FineLetter)
    (ι : Matrix (stringWire d L) Xo ℂ) (c : ∀ b : Bool, Matrix (Tw × fineWire d b) (fineWire d b × Tw) ℂ)
    (Q : Matrix Tw Tw ℂ) (y x : Xo) :
    passageBlock (cutComp d L ι c Q) y x = compressFamily ι (cutBlock d c Q L) y x := by
  unfold cutComp
  rw [passageBlock_compressToRange]
  rfl

theorem cutComp_familyKeeps {Tw : Type} [Fintype Tw] [DecidableEq Tw] {L : List FineLetter}
    {ι : Matrix (stringWire d L) Xo ℂ} {c : ∀ b : Bool, Matrix (Tw × fineWire d b) (fineWire d b × Tw) ℂ}
    {Q : Matrix Tw Tw ℂ} (hk : CutKeeps d L ι c Q) : FamilyKeeps ι (cutBlock d c Q L) := by
  intro a b
  have e := (keeps_iff_blocks _ _).1 hk a b
  simp only [passageBlock_mul_cut] at e
  exact e

/-- **The cut compressed passage is unitary on the range of `Q`**: `c^* c = 1 ⊗ Q`, `c c^* = Q ⊗ 1`. -/
theorem cutComp_unitary {Tw : Type} [Fintype Tw] [DecidableEq Tw] {L : List FineLetter}
    {ι : Matrix (stringWire d L) Xo ℂ} (hι : ιᴴ * ι = 1)
    {c : ∀ b : Bool, Matrix (Tw × fineWire d b) (fineWire d b × Tw) ℂ} {Q : Matrix Tw Tw ℂ}
    (hc : ∀ b, PassageOnRange Q (c b)) (hQ : Qᴴ = Q ∧ Q * Q = Q) (hk : CutKeeps d L ι c Q) :
    (cutComp d L ι c Q)ᴴ * cutComp d L ι c Q = (1 : Matrix Xo Xo ℂ) ⊗ₖ Q ∧
      cutComp d L ι c Q * (cutComp d L ι c Q)ᴴ = Q ⊗ₖ (1 : Matrix Xo Xo ℂ) := by
  constructor
  · rw [hostSupply_adj_mul_iff]
    intro x x'
    simp only [cutComp_block]
    exact compress_adj_blocks hι (cutComp_familyKeeps d hk) (cutBlock_adj d c hc hQ L) x x'
  · rw [hostSupply_mul_adj_iff]
    intro y y'
    simp only [cutComp_block]
    exact compress_mul_adj_blocks hι (cutComp_familyKeeps d hk) (cutBlock_mul_adj d c hc hQ L) y y'

/-- **The cut compressed passage passes every map that every letter passes**, the map cut on both sides to the
ranges. -/
theorem cutComp_passes {T₁ T₂ T₃ : Type} [Fintype T₁] [DecidableEq T₁] [Fintype T₂] [DecidableEq T₂]
    [Fintype T₃] [DecidableEq T₃] {L : List FineLetter} {ι : Matrix (stringWire d L) Xo ℂ} (hι : ιᴴ * ι = 1)
    (c₁ : ∀ b : Bool, Matrix (T₁ × fineWire d b) (fineWire d b × T₁) ℂ)
    (c₂ : ∀ b : Bool, Matrix (T₂ × fineWire d b) (fineWire d b × T₂) ℂ)
    (c₃ : ∀ b : Bool, Matrix (T₃ × fineWire d b) (fineWire d b × T₃) ℂ)
    {Q₁ : Matrix T₁ T₁ ℂ} {Q₂ : Matrix T₂ T₂ ℂ} {Q₃ : Matrix T₃ T₃ ℂ} (f : Matrix T₃ (T₁ × T₂) ℂ)
    (h₁ : ∀ (b : Bool) (a a' : fineWire d b), (passageBlock (c₁ b) a a')ᴴ = passageBlock (c₁ b) a a')
    (h₂ : ∀ (b : Bool) (a a' : fineWire d b), (passageBlock (c₂ b) a a')ᴴ = passageBlock (c₂ b) a a')
    (h₃ : ∀ (b : Bool) (a a' : fineWire d b), (passageBlock (c₃ b) a a')ᴴ = passageBlock (c₃ b) a a')
    (hk : CutKeeps d L ι c₁ Q₁) (hletter : ∀ b : Bool, PassesHostMap (c₁ b) (c₂ b) (c₃ b) f)
    (hbase : Q₃ * f = f * (Q₁ ⊗ₖ Q₂)) :
    PassesHostMap (cutComp d L ι c₁ Q₁) (cutComp d L ι c₂ Q₂) (cutComp d L ι c₃ Q₃) f := by
  rw [passesHostMap_iff_blocks]
  intro y x
  simp only [cutComp_block]
  refine compress_passes hι (cutComp_familyKeeps d hk) ?_ y x
  exact cutBlock_passes d c₁ c₂ c₃ f h₁ h₂ h₃ (fun b => (passesHostMap_iff_blocks _ _ _ f).1 (hletter b)) hbase L

/-- For `ι = 1` the cut compressed passage is the cut passage of the string. -/
theorem cutComp_one {Tw : Type} [Fintype Tw] [DecidableEq Tw] (L : List FineLetter)
    (c : ∀ b : Bool, Matrix (Tw × fineWire d b) (fineWire d b × Tw) ℂ) (Q : Matrix Tw Tw ℂ) :
    cutComp d L (1 : Matrix (stringWire d L) (stringWire d L) ℂ) c Q =
      stringPass d c L * ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ Q) := by
  unfold cutComp
  rw [Matrix.conjTranspose_one, Matrix.one_kronecker_one, Matrix.one_kronecker_one, Matrix.one_mul, Matrix.mul_one]

theorem cutKeeps_one {Tw : Type} [Fintype Tw] [DecidableEq Tw] (L : List FineLetter)
    (c : ∀ b : Bool, Matrix (Tw × fineWire d b) (fineWire d b × Tw) ℂ) (Q : Matrix Tw Tw ℂ) :
    CutKeeps d L (1 : Matrix (stringWire d L) (stringWire d L) ℂ) c Q := by
  unfold CutKeeps
  rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.one_kronecker_one, Matrix.one_kronecker_one, Matrix.one_mul,
    Matrix.mul_one]

/-- A junction law `c₃ (1 ⊗ f) = (f ⊗ 1)(c₁ then c₂)` is a map passed. -/
theorem passesHostMap_of_succ {T₁ T₂ T₃ : Type} [Fintype T₁] [DecidableEq T₁] [Fintype T₂] [DecidableEq T₂]
    [Fintype T₃] [DecidableEq T₃] {c₁ : Matrix (T₁ × Xo) (Xo × T₁) ℂ} {c₂ : Matrix (T₂ × Xo) (Xo × T₂) ℂ}
    {c₃ : Matrix (T₃ × Xo) (Xo × T₃) ℂ} {f : Matrix T₃ (T₁ × T₂) ℂ}
    (h : c₃ * ((1 : Matrix Xo Xo ℂ) ⊗ₖ f) = (f ⊗ₖ (1 : Matrix Xo Xo ℂ)) * successiveCarrierPassage c₁ c₂) :
    PassesHostMap c₁ c₂ c₃ f := by
  unfold PassesHostMap
  rw [h, SymPlGH.Evaluation.Odd.Record.successiveCarrierPassage_eq_mul, Matrix.mul_assoc]

theorem succ_of_passesHostMap {T₁ T₂ T₃ : Type} [Fintype T₁] [DecidableEq T₁] [Fintype T₂] [DecidableEq T₂]
    [Fintype T₃] [DecidableEq T₃] {c₁ : Matrix (T₁ × Xo) (Xo × T₁) ℂ} {c₂ : Matrix (T₂ × Xo) (Xo × T₂) ℂ}
    {c₃ : Matrix (T₃ × Xo) (Xo × T₃) ℂ} {f : Matrix T₃ (T₁ × T₂) ℂ} (h : PassesHostMap c₁ c₂ c₃ f) :
    c₃ * ((1 : Matrix Xo Xo ℂ) ⊗ₖ f) = (f ⊗ₖ (1 : Matrix Xo Xo ℂ)) * successiveCarrierPassage c₁ c₂ := by
  unfold PassesHostMap at h
  rw [h, SymPlGH.Evaluation.Odd.Record.successiveCarrierPassage_eq_mul, Matrix.mul_assoc]

end CutCompress

section Object

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {d : FineCodeData M.X charts.right charts.left}
  {N : ℕ} {sort : Fin N → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort

/-- The passage of an object of grade zero through `T^c`, cut to `T^c`, is the cut compressed passage of its
string. -/
theorem GradeZeroRange.passAt_cut (X : GradeZeroRange M d sort pc FP) {T : List Bool}
    (W : FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T) :
    X.passAt W * ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ returning (shoreKindCharts M) sort pc T) =
      cutComp d X.word X.incl (finePassOf W) (returning (shoreKindCharts M) sort pc T) := rfl

/-- **The cut passages of an object of grade zero through every string `T^c` keep the object.** -/
theorem GradeZeroRange.cutKeepsAt (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
    (X : GradeZeroRange M d sort pc FP) {T : List Bool}
    (W : FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T) :
    CutKeeps d X.word X.incl (finePassOf W) (returning (shoreKindCharts M) sort pc T) := by
  have h' : ((1 : Matrix (G × strType q T) _ ℂ) ⊗ₖ (X.incl * X.inclᴴ)) * stringPass d (finePassOf W) X.word =
      stringPass d (finePassOf W) X.word * ((X.incl * X.inclᴴ) ⊗ₖ (1 : Matrix (G × strType q T) _ ℂ)) := by
    rcases X.admitted with h | h
    · rw [h, X.part.eq]
      exact keeps_gradeZeroProj xfer conj keep W X.word
    · exact KeepsEveryWire.atList h.2.2 W
  unfold CutKeeps
  rw [← Matrix.mul_assoc, h', Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, Matrix.one_mul]

/-- The projection of a string returning to the place is an orthogonal projection. -/
theorem returning_proj_at {T : List Bool} (W : FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T) :
    (returning (shoreKindCharts M) sort pc T)ᴴ = returning (shoreKindCharts M) sort pc T ∧
      returning (shoreKindCharts M) sort pc T * returning (shoreKindCharts M) sort pc T =
        returning (shoreKindCharts M) sort pc T := by
  haveI : Nonempty (fineWire d false) := FineCodeData.nonempty d false
  exact (finePassOf_onRange W false).proj

/-- The cut compressed passage through `T^c` is unitary on `T^c`, for a range that it keeps. -/
theorem cutComp_unitary_at {L : List FineLetter} {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {ι : Matrix (stringWire d L) Xo ℂ} (hι : ιᴴ * ι = 1) {T : List Bool}
    (W : FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T)
    (hk : CutKeeps d L ι (finePassOf W) (returning (shoreKindCharts M) sort pc T)) :
    (cutComp d L ι (finePassOf W) (returning (shoreKindCharts M) sort pc T))ᴴ *
        cutComp d L ι (finePassOf W) (returning (shoreKindCharts M) sort pc T) =
      (1 : Matrix Xo Xo ℂ) ⊗ₖ returning (shoreKindCharts M) sort pc T ∧
    cutComp d L ι (finePassOf W) (returning (shoreKindCharts M) sort pc T) *
        (cutComp d L ι (finePassOf W) (returning (shoreKindCharts M) sort pc T))ᴴ =
      returning (shoreKindCharts M) sort pc T ⊗ₖ (1 : Matrix Xo Xo ℂ) :=
  cutComp_unitary d hι (finePassOf_onRange W) (returning_proj_at W) hk

/-- **The cut compressed passages pass the junctions at the place** (Lemma 15.38, (7g), a junction at the place):
`c_{T T'} (1 ⊗ ε (T^c ⊗ T'^c)) = (ε (T^c ⊗ T'^c) ⊗ 1)(c_T then c_{T'})`, for passages of the fine classes that pass
them and a range that the cut passage through `T^c` keeps. -/
theorem cutComp_junction (hpc : IsPlace M sort pc)
    {FPc : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T}
    (hJ : PassesJunctionsAtPlace M sort pc FPc) {L : List FineLetter} {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {ι : Matrix (stringWire d L) Xo ℂ} (hι : ιᴴ * ι = 1) (T T' : List Bool)
    (hk : CutKeeps d L ι (finePassOf (FPc T)) (returning (shoreKindCharts M) sort pc T)) :
    cutComp d L ι (finePassOf (FPc (T ++ T'))) (returning (shoreKindCharts M) sort pc (T ++ T')) *
        ((1 : Matrix Xo Xo ℂ) ⊗ₖ junctionCut M sort pc T T') =
      (junctionCut M sort pc T T' ⊗ₖ (1 : Matrix Xo Xo ℂ)) *
        successiveCarrierPassage (cutComp d L ι (finePassOf (FPc T)) (returning (shoreKindCharts M) sort pc T))
          (cutComp d L ι (finePassOf (FPc T')) (returning (shoreKindCharts M) sort pc T')) := by
  refine succ_of_passesHostMap ?_
  have hQ := returning_proj_at (FPc T)
  have hQ' := returning_proj_at (FPc T')
  refine cutComp_passes d hι _ _ _ (junctionCut M sort pc T T') (fun b => (finePassOf_onRange (FPc T) b).hostSupply_herm)
    (fun b => (finePassOf_onRange (FPc T') b).hostSupply_herm)
    (fun b => (finePassOf_onRange (FPc (T ++ T')) b).hostSupply_herm) hk
    (fun b => passesHostMap_of_succ (hJ b T T')) ?_
  unfold junctionCut
  rw [Corner.returning_junctionCut_place M sort hpc T T', Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hQ.2, hQ'.2]

/-- **The cut passage of an object of grade zero through `T^c` is unitary on `T^c`**: with
`C = c_T (1 ⊗ Q_T)`, `C^* C = 1 ⊗ Q_T` and `C C^* = Q_T ⊗ 1`. -/
theorem GradeZeroRange.passAt_cut_unitary (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
    (X : GradeZeroRange M d sort pc FP) {T : List Bool}
    (W : FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T) :
    (X.passAt W * ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ returning (shoreKindCharts M) sort pc T))ᴴ *
        (X.passAt W * ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ returning (shoreKindCharts M) sort pc T)) =
      (1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ returning (shoreKindCharts M) sort pc T ∧
    (X.passAt W * ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ returning (shoreKindCharts M) sort pc T)) *
        (X.passAt W * ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ returning (shoreKindCharts M) sort pc T))ᴴ =
      returning (shoreKindCharts M) sort pc T ⊗ₖ (1 : Matrix X.Xo X.Xo ℂ) := by
  rw [X.passAt_cut W]
  exact cutComp_unitary_at X.iso W (X.cutKeepsAt xfer conj keep W)

end Object

end SymPlGH.Paper.Section15Steps
