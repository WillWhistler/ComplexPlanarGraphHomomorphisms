module

public import SymPlGH.Paper.Section15StepsStringPassagesProofInduction
public import SymPlGH.Paper.Section15StepsStringPassagesProofColumnFine
public import SymPlGH.Paper.Section15StepsStringPassagesProofColumnEmpty
public import SymPlGH.Paper.Section15StepsStringPassagesProofColumnLetters
public import SymPlGH.Paper.Section15StepsStringPassagesProofColumnGlueLetters
public import SymPlGH.Paper.Section15StepsStringPassagesProofColumnGlueSlide
public import SymPlGH.Paper.Section15StepsStringPassagesProofColumnGlueTests
public import SymPlGH.Paper.Section15StepsStringPassagesProofColumnGlueActions
public import SymPlGH.Paper.Section15StepsStringPassagesProofColumnGlueData
public import SymPlGH.Paper.Section15StepsColumnsTransferLetters
public import SymPlGH.Paper.Section15StepsColumnsTransferListActions
public import SymPlGH.Paper.Section15StepsColumnsTransferRange

/-!
# Section 15.11, Lemma 15.39 (7g on the other side): the induction over mirror strings

The two sides exchanged: the passage of the fine classes of columns through a mirror string `b T` returning to
`p = γ_𝔩(e_{rsup})` is built by gluing the first letter to the rest: `c_b` is the passage of the corner wire of the
mirror leg, and `c_{b b' T} = λ'^{-2} (Θ ⊗ 1) (c_b c_𝒥' c_{b' T}) (1 ⊗ Θ^*)` with `Θ = Θ_{b, b' T}`, `c_𝒥'` the
passage of the transfer wire `𝒥'`. The passage through the empty string is the exchange of the lists.

* `stringPassAuxColumn b T`, `stringPassColumn T`: the passages.
* `stringPassAux_lawsColumn`: by induction on `T`, every `c_{b T}` is a passage on the range of `l(p) r(p)`,
  commutes with the two actions of `𝒩` and with the action of the fine classes of columns on the first letter.
* `stringPass_lastColumn`: the action on the last letter commutes with the passages.
-/

@[expose] public section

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
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite charts) (k : ℕ) (r : Fin k)

local notation "T'" => pair.leftSupport
local notation "OF" => outerCodeFamily _ _ M.hL M.hR
local notation "pR" => placeOne (outerCodeFamily _ _ M.hL M.hR) (listL k) r charts.left.referenceClass

/-! ### The tests at the letters carried by `Θ` -/

/-- **The gluing map `Θ_{b, b' T}` of the first letter to the rest**, in the coordinates of `b b' T`. -/
def gluingConsColumn (b b' : Bool) (T : List Bool) :
    Matrix (ListTupC M k × strType q (b :: b' :: T))
      (((ListTupC M k × strType q [b]) × (ListTupC M k × (Fin q × Fin q))) × (ListTupC M k × strType q (b' :: T))) ℂ :=
  gluingC M k r [] b b' T

/-- **`Θ_{b, b' T}` carries the fine indicator on the first letter of `b`** to that on the first letter of
`b b' T`. -/
theorem gluing_firstColumn (b b' : Bool) (T : List Bool) (φ : T') :
    gluingConsColumn M k r b b' T *
        ((((1 : Matrix (ListTupC M k) (ListTupC M k) ℂ) ⊗ₖ firstRowIndColumn (charts := charts) b [] φ) ⊗ₖ
          (1 : Matrix (ListTupC M k × (Fin q × Fin q)) (ListTupC M k × (Fin q × Fin q)) ℂ)) ⊗ₖ
          (1 : Matrix (ListTupC M k × strType q (b' :: T)) (ListTupC M k × strType q (b' :: T)) ℂ)) =
      ((1 : Matrix (ListTupC M k) (ListTupC M k) ℂ) ⊗ₖ firstRowIndColumn (charts := charts) b (b' :: T) φ) *
        gluingConsColumn M k r b b' T := by
  have hY1 : (Matrix.diagonal fun _ : strType q (b' :: T) => (1 : ℂ)) = 1 := Matrix.diagonal_one
  have h := gluing_testsColumn M k r [] b b' T (fun v : strType q [b] => if (charts.left.row v.1).2 = φ then 1 else 0)
    (fun _ => 1) (firstRowInd_hermColumn b [] φ) (by rw [Matrix.diagonal_one, conjTranspose_one]) (firstRowInd_blockCommColumn M b [] φ)
    (by rw [Matrix.diagonal_one]; exact BlockCommAll.one _ _) (by
      simp only [mul_one]; exact firstRowInd_hermColumn b (b' :: T) φ) (by
      simp only [mul_one]; exact firstRowInd_blockCommColumn M b (b' :: T) φ)
  simp only [mul_one] at h
  rw [Matrix.diagonal_one, Matrix.one_kronecker_one, Matrix.one_kronecker_one] at h
  exact h

/-- **The gluing map `Θ_{b, b' L c}`**, in the coordinates of `(b b' L) c`. -/
def gluingSnocColumn (b b' : Bool) (L : List Bool) (c : Bool) :
    Matrix (ListTupC M k × strType q ((b :: b' :: L) ++ [c]))
      (((ListTupC M k × strType q [b]) × (ListTupC M k × (Fin q × Fin q))) ×
        (ListTupC M k × strType q ((b' :: L) ++ [c]))) ℂ :=
  gluingC M k r [] b b' (L ++ [c])

/-- **The gluing map `Θ_{b, c}`**, in the coordinates of `b c`. -/
def gluingPairColumn (b c : Bool) :
    Matrix (ListTupC M k × strType q ([b] ++ [c]))
      (((ListTupC M k × strType q [b]) × (ListTupC M k × (Fin q × Fin q))) × (ListTupC M k × strType q [c])) ℂ :=
  gluingC M k r [] b c []

theorem rowBlk_lastAct1Column (c : Bool) (φ : T') :
    rowBlk (lastAct1Column M k c) φ = (1 : Matrix (ListTupC M k) (ListTupC M k) ℂ) ⊗ₖ firstRowIndColumn (charts := charts) c [] φ := by
  change rowBlk (lastLetterActionC M k [] c) φ = _
  rw [rowBlk_lastLetterActionColumn]
  congr 1

/-- **`Θ_{b, b' L c}` carries the fine indicator on the last letter `c`.** -/
theorem gluingSnoc_lastColumn (b b' : Bool) (L : List Bool) (c : Bool) (φ : T') :
    rowBlk (lastLetterActionC M k (b :: b' :: L) c) φ * gluingSnocColumn M k r b b' L c =
      gluingSnocColumn M k r b b' L c *
        rowBlk (lastLift (Z := (ListTupC M k × strType q [b]) × (ListTupC M k × (Fin q × Fin q)))
          (lastLetterActionC M k (b' :: L) c)) φ := by
  have hX1 : (Matrix.diagonal fun _ : strType q [b] => (1 : ℂ)) = 1 := Matrix.diagonal_one
  have h := gluing_testsColumn M k r [] b b' (L ++ [c]) (fun _ => 1)
    (fun v : strType q ((b' :: L) ++ [c]) => if (charts.left.row (strLast (b' :: L) c v)).2 = φ then 1 else 0)
    (by rw [Matrix.diagonal_one, conjTranspose_one]) (lastRowInd_hermColumn (b' :: L) c φ) (by rw [Matrix.diagonal_one]; exact BlockCommAll.one _ _)
    (lastRowInd_blockCommColumn M c φ (b' :: L)) (by
      simp only [one_mul]; exact lastRowInd_hermColumn (b :: b' :: L) c φ) (by
      simp only [one_mul]; exact lastRowInd_blockCommColumn M c φ (b :: b' :: L))
  simp only [one_mul] at h
  rw [Matrix.diagonal_one, Matrix.one_kronecker_one, Matrix.one_kronecker_one, Matrix.one_kronecker_one] at h
  rw [rowBlk_lastLift, rowBlk_lastLetterActionColumn, rowBlk_lastLetterActionColumn]
  exact h.symm

/-- **`Θ_{b, c}` carries the fine indicator on the last letter `c`.** -/
theorem gluingPair_lastColumn (b c : Bool) (φ : T') :
    rowBlk (lastLetterActionC M k [b] c) φ * gluingPairColumn M k r b c =
      gluingPairColumn M k r b c *
        rowBlk (lastLift (Z := (ListTupC M k × strType q [b]) × (ListTupC M k × (Fin q × Fin q))) (lastAct1Column M k c)) φ := by
  have hX1 : (Matrix.diagonal fun _ : strType q [b] => (1 : ℂ)) = 1 := Matrix.diagonal_one
  have h := gluing_testsColumn M k r [] b c [] (fun _ => 1)
    (fun v : strType q [c] => if (charts.left.row v.1).2 = φ then 1 else 0)
    (by rw [Matrix.diagonal_one, conjTranspose_one]) (firstRowInd_hermColumn c [] φ) (by rw [Matrix.diagonal_one]; exact BlockCommAll.one _ _)
    (firstRowInd_blockCommColumn M c [] φ) (by
      simp only [one_mul]; exact lastRowInd_hermColumn [b] c φ) (by
      simp only [one_mul]; exact lastRowInd_blockCommColumn M c φ [b])
  simp only [one_mul] at h
  rw [Matrix.diagonal_one, Matrix.one_kronecker_one, Matrix.one_kronecker_one, Matrix.one_kronecker_one] at h
  rw [rowBlk_lastLift, rowBlk_lastAct1Column, rowBlk_lastLetterActionColumn]
  exact h.symm

/-! ### The passages -/

/-- **The passage of the fine classes of columns through the string `b T` returning to the place**: the corner
wire for one letter, and for `b b' T` the passage through `b ⊗ 𝒥 ⊗ b' T` carried across `Θ_{b, b' T}`. -/
def stringPassAuxColumn : (b : Bool) → (T : List Bool) →
    Matrix ((ListTupC M k × strType q (b :: T)) × T') (T' × (ListTupC M k × strType q (b :: T))) ℂ
  | b, [] => legPassColumn M k r b
  | b, b' :: T => thetaPass (lamRColumn pair ^ 2) (gluingConsColumn M k r b b' T)
      (successiveCarrierPassage (successiveCarrierPassage (legPassColumn M k r b) (transferPassC M k r))
        (stringPassAuxColumn b' T))

/-- **The passage of the fine classes of columns through a string returning to the place.** -/
def stringPassColumn : (T : List Bool) → Matrix ((ListTupC M k × strType q T) × T') (T' × (ListTupC M k × strType q T)) ℂ
  | [] => emptyPassColumn M k r
  | b :: T => stringPassAuxColumn M k r b T

/-- The laws carried by the induction. -/
structure StringPassLawsColumn (b : Bool) (T : List Bool)
    (c : Matrix ((ListTupC M k × strType q (b :: T)) × T') (T' × (ListTupC M k × strType q (b :: T))) ℂ) : Prop where
  onRange : PassageOnRange (returning (mirrorKindCharts M) (listL k) pR (b :: T)) c
  left : ∀ (η : ListTupC M k → ℂ) (a e : T'),
    passageBlock c a e * adjLeft (OF) (listL k) η = adjLeft (OF) (listL k) η * passageBlock c a e
  right : ∀ (η : ListTupC M k → ℂ) (a e : T'),
    passageBlock c a e * adjRight (OF) (listL k) ((mirrorKindCharts M).strCarrier (b :: T)) η =
      adjRight (OF) (listL k) ((mirrorKindCharts M).strCarrier (b :: T)) η * passageBlock c a e
  first : c * ((1 : Matrix T' T' ℂ) ⊗ₖ firstLetterActionC M k b T) =
    (firstLetterActionC M k b T ⊗ₖ (1 : Matrix T' T' ℂ)) * successiveCarrierPassage (fineSelfR M) c

theorem colBlk_firstLetterAction_eqColumn (b : Bool) (T : List Bool) (φ : T') :
    colBlk (firstLetterActionC M k b T) φ =
      (1 : Matrix (ListTupC M k) (ListTupC M k) ℂ) ⊗ₖ firstRowIndColumn (charts := charts) b T φ := by
  have h := colBlk_firstLetterActionColumn M k b T φ
  rw [← conjTranspose_conjTranspose (colBlk (firstLetterActionC M k b T) φ), h, conjTranspose_kronecker,
    conjTranspose_one, firstRowInd_hermColumn]

theorem rowBlk_lastLetterAction_hermColumn (L : List Bool) (c : Bool) (φ : T') :
    (rowBlk (lastLetterActionC M k L c) φ)ᴴ = rowBlk (lastLetterActionC M k L c) φ := by
  rw [rowBlk_lastLetterActionColumn, conjTranspose_kronecker, conjTranspose_one, lastRowInd_hermColumn]

variable (hfin : FinitePowerRays (transportedProjection (transferAmbPassC M k) (transferRangeProjC M k r)))
include hfin

/-- **The induction of Lemma 15.39**: every passage `c_{b T}` is a passage on the range of `l(p) r(p)`,
commutes with the two actions of `𝒩` and with the action of the fine classes on the first letter. -/
theorem stringPassAux_lawsColumn (hk : 0 < k) :
    ∀ (T : List Bool) (b : Bool), StringPassLawsColumn M k r b T (stringPassAuxColumn M k r b T)
  | [], b => ⟨legPass_onRangeColumn M k r b, fun η a e => (legPass_actionsColumn M k r b η a e).1,
      fun η a e => (legPass_actionsColumn M k r b η a e).2, legPass_firstColumn M k r b⟩
  | b' :: T, b => by
    have ih := stringPassAux_lawsColumn hk T b'
    have hD : ThetaData (lamRColumn pair ^ 2) (gluingConsColumn M k r b b' T)
        (returning (mirrorKindCharts M) (listL k) pR (b :: b' :: T))
        (gluingSourceGramColumn M k r [] b b' T) (gluingSourceProjColumn M k r [] b b' T) := gluing_thetaDataColumn M k r [] b b' T hk
    have hJ := transferPassC_onRange M k r hfin
    have hJa := transferPass_actionsC M k r hfin
    have hJt := transferPass_lettersC M k r hfin
    have h1 := legPass_onRangeColumn M k r b
    have hc3 := passageOnRange_successive (passageOnRange_successive h1 hJ) ih.onRange
    have hE := gluingSource_commutesColumn (S₀ := []) h1 hJ ih.onRange (fun η a e => (legPass_actionsColumn M k r b η a e).2)
      (fun η a e => (hJa η a e).1) (fun η a e => (hJa η a e).2) ih.left (legPass_lastColumn M k r b) hJt.1 hJt.2
      ih.first
    refine ⟨hD.onRange hc3 hE, ?_, ?_, ?_⟩
    · intro η a e
      refine thetaPass_blocks_comm _ _ _ (fun η => adjLeft (Y := strType q (b :: b' :: T)) (OF) (listL k) η)
        (fun η => glueSrcLeftColumn M k [] b b' T η) (fun η => gluing_adjLeftColumn M k r [] b b' T η)
        (fun η => glueSrcLeft_starColumn M k [] b b' T η) (fun η a e => ?_) η a e
      refine (commutesPass_iff_block _ _ _).1 ?_ a e
      exact ((commutesPass_of_block fun a e => (legPass_actionsColumn M k r b η a e).1).passKron
        CommutesPass.passOne).passKron CommutesPass.passOne
    · intro η a e
      refine thetaPass_blocks_comm _ _ _
        (fun η => adjRight (OF) (listL k) ((mirrorKindCharts M).strCarrier (b :: b' :: T)) η)
        (fun η => glueSrcRightColumn M k [] b b' T η) (fun η => gluing_adjRightColumn M k r [] b b' T η)
        (fun η => glueSrcRight_starColumn M k [] b b' T η) (fun η a e => ?_) η a e
      refine (commutesPass_iff_block _ _ _).1 ?_ a e
      exact CommutesPass.passOne.passKron (commutesPass_of_block fun a e => ih.right η a e)
    · -- the first letter
      have hc := commutesPass_firstLift (transferPassC M k r) (stringPassAuxColumn M k r b' T) (legPass_firstColumn M k r b)
      have hblk : ∀ φ : T', colBlk (firstLetterActionC M k b (b' :: T)) φ * gluingConsColumn M k r b b' T =
          gluingConsColumn M k r b b' T * colBlk (firstLift (J := ListTupC M k × (Fin q × Fin q))
            (Y := ListTupC M k × strType q (b' :: T)) (firstLetterActionC M k b [])) φ := by
        intro φ
        rw [colBlk_firstLift, colBlk_firstLetterAction_eqColumn, colBlk_firstLetterAction_eqColumn]
        exact (gluing_firstColumn M k r b b' T φ).symm
      have hblk' : ∀ φ : T', (gluingConsColumn M k r b b' T)ᴴ * colBlk (firstLetterActionC M k b (b' :: T)) φ =
          colBlk (firstLift (J := ListTupC M k × (Fin q × Fin q))
            (Y := ListTupC M k × strType q (b' :: T)) (firstLetterActionC M k b [])) φ * (gluingConsColumn M k r b b' T)ᴴ := by
        intro φ
        have e := congrArg conjTranspose (hblk φ)
        rw [conjTranspose_mul, conjTranspose_mul] at e
        rw [colBlk_firstLift, colBlk_firstLetterAction_eqColumn, colBlk_firstLetterAction_eqColumn] at e ⊢
        simpa only [conjTranspose_kronecker, conjTranspose_one, firstRowInd_hermColumn] using e
      have ha := mul_one_kron_colBlk _ _ _ hblk
      have ha' : (gluingConsColumn M k r b b' T)ᴴ * firstLetterActionC M k b (b' :: T) =
          firstLift (J := ListTupC M k × (Fin q × Fin q)) (Y := ListTupC M k × strType q (b' :: T))
            (firstLetterActionC M k b []) * ((1 : Matrix T' T' ℂ) ⊗ₖ (gluingConsColumn M k r b b' T)ᴴ) := by
        exact mul_eq_colBlk_kron hblk'
      exact hD.first_letter (fineSelfR M) ha ha' hc

/-- **The action of the fine classes on the last letter commutes with the passages** (7g (ii)). -/
theorem stringPass_lastColumn (hk : 0 < k) :
    ∀ (L : List Bool) (b c : Bool),
      stringPassColumn M k r ((b :: L) ++ [c]) * ((1 : Matrix T' T' ℂ) ⊗ₖ lastLetterActionC M k (b :: L) c) =
        (lastLetterActionC M k (b :: L) c ⊗ₖ (1 : Matrix T' T' ℂ)) *
          successiveCarrierPassage (stringPassColumn M k r ((b :: L) ++ [c])) (fineSelfR M)
  | [], b, c => by
    have hD : ThetaData (lamRColumn pair ^ 2) (gluingPairColumn M k r b c)
        (returning (mirrorKindCharts M) (listL k) pR ([b] ++ [c]))
        (gluingSourceGramColumn M k r [] b c []) (gluingSourceProjColumn M k r [] b c []) := gluing_thetaDataColumn M k r [] b c [] hk
    have hc := commutesPass_lastLift
      (successiveCarrierPassage (legPassColumn M k r b) (transferPassC M k r)) (legPass_lastColumn M k r c)
    have hblk := gluingPair_lastColumn M k r b c
    have hblk' : ∀ φ : T', (gluingPairColumn M k r b c)ᴴ * rowBlk (lastLetterActionC M k [b] c) φ =
        rowBlk (lastLift (Z := (ListTupC M k × strType q [b]) × (ListTupC M k × (Fin q × Fin q)))
          (lastAct1Column M k c)) φ * (gluingPairColumn M k r b c)ᴴ := by
      intro φ
      refine rowBlk_adj_of_comm (rowBlk_lastLetterAction_hermColumn M k [b] c φ) ?_ (hblk φ)
      rw [rowBlk_lastLift, rowBlk_lastAct1Column, conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one,
        conjTranspose_one, firstRowInd_hermColumn]
    have ha := mul_kron_one_rowBlk _ _ _ hblk
    have ha' : (gluingPairColumn M k r b c)ᴴ * lastLetterActionC M k [b] c =
        lastLift (Z := (ListTupC M k × strType q [b]) × (ListTupC M k × (Fin q × Fin q))) (lastAct1Column M k c) *
          ((gluingPairColumn M k r b c)ᴴ ⊗ₖ (1 : Matrix T' T' ℂ)) := by
      exact mul_eq_rowBlk_kron hblk'
    exact hD.last_letter (fineSelfR M) ha ha' hc
  | b' :: L, b, c => by
    have ih := stringPass_lastColumn hk L b' c
    have hD : ThetaData (lamRColumn pair ^ 2) (gluingSnocColumn M k r b b' L c)
        (returning (mirrorKindCharts M) (listL k) pR ((b :: b' :: L) ++ [c]))
        (gluingSourceGramColumn M k r [] b b' (L ++ [c])) (gluingSourceProjColumn M k r [] b b' (L ++ [c])) :=
      gluing_thetaDataColumn M k r [] b b' (L ++ [c]) hk
    have hc := commutesPass_lastLift
      (successiveCarrierPassage (legPassColumn M k r b) (transferPassC M k r)) ih
    have hblk := gluingSnoc_lastColumn M k r b b' L c
    have hblk' : ∀ φ : T', (gluingSnocColumn M k r b b' L c)ᴴ * rowBlk (lastLetterActionC M k (b :: b' :: L) c) φ =
        rowBlk (lastLift (Z := (ListTupC M k × strType q [b]) × (ListTupC M k × (Fin q × Fin q)))
          (lastLetterActionC M k (b' :: L) c)) φ * (gluingSnocColumn M k r b b' L c)ᴴ := by
      intro φ
      refine rowBlk_adj_of_comm (rowBlk_lastLetterAction_hermColumn M k (b :: b' :: L) c φ) ?_ (hblk φ)
      rw [rowBlk_lastLift, conjTranspose_kronecker, conjTranspose_one, rowBlk_lastLetterAction_hermColumn]
    have ha := mul_kron_one_rowBlk _ _ _ hblk
    have ha' : (gluingSnocColumn M k r b b' L c)ᴴ * lastLetterActionC M k (b :: b' :: L) c =
        lastLift (Z := (ListTupC M k × strType q [b]) × (ListTupC M k × (Fin q × Fin q)))
          (lastLetterActionC M k (b' :: L) c) * ((gluingSnocColumn M k r b b' L c)ᴴ ⊗ₖ (1 : Matrix T' T' ℂ)) := by
      exact mul_eq_rowBlk_kron hblk'
    exact hD.last_letter (fineSelfR M) ha ha' hc

end Corner

end SymPlGH.Paper.Section15Steps
