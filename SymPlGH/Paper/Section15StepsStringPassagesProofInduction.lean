module

public import SymPlGH.Paper.Section15StepsStringPassagesProofGlueLetters
public import SymPlGH.Paper.Section15StepsStringPassagesProofEmpty
public import SymPlGH.Paper.Section15StepsStringPassagesProofTransferRange
public import SymPlGH.Paper.Section15StepsTransferLetters
public import SymPlGH.Paper.Section15StepsTransferListActions

/-!
# Section 15.11, Lemma 15.38 (7g): the induction over strings

The passage through a string `b T` is built by gluing the first letter to the rest:
`c_b` is the passage of the corner wire (7b), and
`c_{b b' T} = λ^{-2} (Θ ⊗ 1) (c_b c_𝒥 c_{b' T}) (1 ⊗ Θ^*)` with `Θ = Θ_{b, b' T}` (15.thetapass),
`c_𝒥` the passage of the transfer wire (Lemma 15.36). The passage through the empty string is the
exchange of the lists (`emptyPass`).

* `stringPassAux b T`, `stringPass T`: the passages.
* `stringPassAux_laws`: by induction on `T`, every `c_{b T}` is a passage on the range of `l(p) r(p)`,
  commutes with the two actions of `𝒩` (7g (i)) and with the action of the fine classes on the first letter
  (7g (ii)).
* `stringPassAux_last`: the action on the last letter commutes with the passages (7g (ii)).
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
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite charts) (k : ℕ) (r : Fin k)

local notation "S" => pair.rightSupport
local notation "OF" => outerCodeFamily _ _ M.hL M.hR
local notation "pR" => placeOne (outerCodeFamily _ _ M.hL M.hR) (listR k) r charts.right.referenceClass

/-! ### The tests at the letters carried by `Θ` -/

/-- **The gluing map `Θ_{b, b' T}` of the first letter to the rest**, in the coordinates of `b b' T`. -/
def gluingCons (b b' : Bool) (T : List Bool) :
    Matrix (ListTup M k × strType q (b :: b' :: T))
      (((ListTup M k × strType q [b]) × (ListTup M k × (Fin q × Fin q))) × (ListTup M k × strType q (b' :: T))) ℂ :=
  gluing M k r [] b b' T

theorem diag_one_eq {Z : Type} [Fintype Z] [DecidableEq Z] :
    (Matrix.diagonal fun _ : Z => (1 : ℂ)) = 1 := Matrix.diagonal_one

/-- **`Θ_{b, b' T}` carries the fine indicator on the first letter of `b`** to that on the first letter of
`b b' T`. -/
theorem gluing_first (b b' : Bool) (T : List Bool) (φ : S) :
    gluingCons M k r b b' T *
        ((((1 : Matrix (ListTup M k) (ListTup M k) ℂ) ⊗ₖ firstRowInd (charts := charts) b [] φ) ⊗ₖ
          (1 : Matrix (ListTup M k × (Fin q × Fin q)) (ListTup M k × (Fin q × Fin q)) ℂ)) ⊗ₖ
          (1 : Matrix (ListTup M k × strType q (b' :: T)) (ListTup M k × strType q (b' :: T)) ℂ)) =
      ((1 : Matrix (ListTup M k) (ListTup M k) ℂ) ⊗ₖ firstRowInd (charts := charts) b (b' :: T) φ) *
        gluingCons M k r b b' T := by
  have hY1 : (Matrix.diagonal fun _ : strType q (b' :: T) => (1 : ℂ)) = 1 := Matrix.diagonal_one
  have h := gluing_tests M k r [] b b' T (fun v : strType q [b] => if (charts.right.row v.1).2 = φ then 1 else 0)
    (fun _ => 1) (firstRowInd_herm b [] φ) (by rw [Matrix.diagonal_one, conjTranspose_one]) (firstRowInd_blockComm M b [] φ)
    (by rw [Matrix.diagonal_one]; exact BlockCommAll.one _ true) (by
      simp only [mul_one]; exact firstRowInd_herm b (b' :: T) φ) (by
      simp only [mul_one]; exact firstRowInd_blockComm M b (b' :: T) φ)
  simp only [mul_one] at h
  rw [Matrix.diagonal_one, Matrix.one_kronecker_one, Matrix.one_kronecker_one] at h
  exact h

/-- **The gluing map `Θ_{b, b' L c}`**, in the coordinates of `(b b' L) c`. -/
def gluingSnoc (b b' : Bool) (L : List Bool) (c : Bool) :
    Matrix (ListTup M k × strType q ((b :: b' :: L) ++ [c]))
      (((ListTup M k × strType q [b]) × (ListTup M k × (Fin q × Fin q))) ×
        (ListTup M k × strType q ((b' :: L) ++ [c]))) ℂ :=
  gluing M k r [] b b' (L ++ [c])

/-- **The gluing map `Θ_{b, c}`**, in the coordinates of `b c`. -/
def gluingPair (b c : Bool) :
    Matrix (ListTup M k × strType q ([b] ++ [c]))
      (((ListTup M k × strType q [b]) × (ListTup M k × (Fin q × Fin q))) × (ListTup M k × strType q [c])) ℂ :=
  gluing M k r [] b c []

theorem rowBlk_lastAct1 (c : Bool) (φ : S) :
    rowBlk (lastAct1 M k c) φ = (1 : Matrix (ListTup M k) (ListTup M k) ℂ) ⊗ₖ firstRowInd (charts := charts) c [] φ := by
  change rowBlk (lastLetterAction M k [] c) φ = _
  rw [rowBlk_lastLetterAction]
  congr 1

/-- **`Θ_{b, b' L c}` carries the fine indicator on the last letter `c`.** -/
theorem gluingSnoc_last (b b' : Bool) (L : List Bool) (c : Bool) (φ : S) :
    rowBlk (lastLetterAction M k (b :: b' :: L) c) φ * gluingSnoc M k r b b' L c =
      gluingSnoc M k r b b' L c *
        rowBlk (lastLift (Z := (ListTup M k × strType q [b]) × (ListTup M k × (Fin q × Fin q)))
          (lastLetterAction M k (b' :: L) c)) φ := by
  have hX1 : (Matrix.diagonal fun _ : strType q [b] => (1 : ℂ)) = 1 := Matrix.diagonal_one
  have h := gluing_tests M k r [] b b' (L ++ [c]) (fun _ => 1)
    (fun v : strType q ((b' :: L) ++ [c]) => if (charts.right.row (strLast (b' :: L) c v)).2 = φ then 1 else 0)
    (by rw [Matrix.diagonal_one, conjTranspose_one]) (lastRowInd_herm (b' :: L) c φ) (by rw [Matrix.diagonal_one]; exact BlockCommAll.one _ true)
    (lastRowInd_blockComm M c φ (b' :: L)) (by
      simp only [one_mul]; exact lastRowInd_herm (b :: b' :: L) c φ) (by
      simp only [one_mul]; exact lastRowInd_blockComm M c φ (b :: b' :: L))
  simp only [one_mul] at h
  rw [Matrix.diagonal_one, Matrix.one_kronecker_one, Matrix.one_kronecker_one, Matrix.one_kronecker_one] at h
  rw [rowBlk_lastLift, rowBlk_lastLetterAction, rowBlk_lastLetterAction]
  exact h.symm

/-- **`Θ_{b, c}` carries the fine indicator on the last letter `c`.** -/
theorem gluingPair_last (b c : Bool) (φ : S) :
    rowBlk (lastLetterAction M k [b] c) φ * gluingPair M k r b c =
      gluingPair M k r b c *
        rowBlk (lastLift (Z := (ListTup M k × strType q [b]) × (ListTup M k × (Fin q × Fin q))) (lastAct1 M k c)) φ := by
  have hX1 : (Matrix.diagonal fun _ : strType q [b] => (1 : ℂ)) = 1 := Matrix.diagonal_one
  have h := gluing_tests M k r [] b c [] (fun _ => 1)
    (fun v : strType q [c] => if (charts.right.row v.1).2 = φ then 1 else 0)
    (by rw [Matrix.diagonal_one, conjTranspose_one]) (firstRowInd_herm c [] φ) (by rw [Matrix.diagonal_one]; exact BlockCommAll.one _ true)
    (firstRowInd_blockComm M c [] φ) (by
      simp only [one_mul]; exact lastRowInd_herm [b] c φ) (by
      simp only [one_mul]; exact lastRowInd_blockComm M c φ [b])
  simp only [one_mul] at h
  rw [Matrix.diagonal_one, Matrix.one_kronecker_one, Matrix.one_kronecker_one, Matrix.one_kronecker_one] at h
  rw [rowBlk_lastLift, rowBlk_lastAct1, rowBlk_lastLetterAction]
  exact h.symm

/-! ### The passages -/

/-- **The passage of the fine classes of rows through the string `b T` returning to the place**: the corner
wire for one letter, and for `b b' T` the passage through `b ⊗ 𝒥 ⊗ b' T` carried across `Θ_{b, b' T}`. -/
def stringPassAux : (b : Bool) → (T : List Bool) →
    Matrix ((ListTup M k × strType q (b :: T)) × S) (S × (ListTup M k × strType q (b :: T))) ℂ
  | b, [] => legPass M k r b
  | b, b' :: T => thetaPass (lamR pair ^ 2) (gluingCons M k r b b' T)
      (successiveCarrierPassage (successiveCarrierPassage (legPass M k r b) (transferPass M k r))
        (stringPassAux b' T))

/-- **The passage of the fine classes of rows through a string returning to the place.** -/
def stringPass : (T : List Bool) → Matrix ((ListTup M k × strType q T) × S) (S × (ListTup M k × strType q T)) ℂ
  | [] => emptyPass M k r
  | b :: T => stringPassAux M k r b T

/-- The laws carried by the induction. -/
structure StringPassLaws (b : Bool) (T : List Bool)
    (c : Matrix ((ListTup M k × strType q (b :: T)) × S) (S × (ListTup M k × strType q (b :: T))) ℂ) : Prop where
  onRange : PassageOnRange (returning (shoreKindCharts M) (listR k) pR (b :: T)) c
  left : ∀ (η : ListTup M k → ℂ) (a e : S),
    passageBlock c a e * adjLeft (OF) (listR k) η = adjLeft (OF) (listR k) η * passageBlock c a e
  right : ∀ (η : ListTup M k → ℂ) (a e : S),
    passageBlock c a e * adjRight (OF) (listR k) ((shoreKindCharts M).strCarrier (b :: T)) η =
      adjRight (OF) (listR k) ((shoreKindCharts M).strCarrier (b :: T)) η * passageBlock c a e
  first : c * ((1 : Matrix S S ℂ) ⊗ₖ firstLetterAction M k b T) =
    (firstLetterAction M k b T ⊗ₖ (1 : Matrix S S ℂ)) * successiveCarrierPassage (fineSelf M) c

theorem colBlk_firstLetterAction_eq (b : Bool) (T : List Bool) (φ : S) :
    colBlk (firstLetterAction M k b T) φ =
      (1 : Matrix (ListTup M k) (ListTup M k) ℂ) ⊗ₖ firstRowInd (charts := charts) b T φ := by
  have h := colBlk_firstLetterAction M k b T φ
  rw [← conjTranspose_conjTranspose (colBlk (firstLetterAction M k b T) φ), h, conjTranspose_kronecker,
    conjTranspose_one, firstRowInd_herm]

theorem rowBlk_adj_of_comm {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {Θ : Matrix Y X ℂ} {A : Matrix Y Y ℂ} {B : Matrix X X ℂ} (hA : Aᴴ = A) (hB : Bᴴ = B) (h : A * Θ = Θ * B) :
    Θᴴ * A = B * Θᴴ := by
  have e := congrArg conjTranspose h
  rw [conjTranspose_mul, conjTranspose_mul, hA, hB] at e
  exact e

theorem rowBlk_lastLetterAction_herm (L : List Bool) (c : Bool) (φ : S) :
    (rowBlk (lastLetterAction M k L c) φ)ᴴ = rowBlk (lastLetterAction M k L c) φ := by
  rw [rowBlk_lastLetterAction, conjTranspose_kronecker, conjTranspose_one, lastRowInd_herm]

variable (hfin : FinitePowerRays (transportedProjection (transferAmbPass M k) (transferRangeProj M k r)))
include hfin

/-- **The induction of Lemma 15.38**: every passage `c_{b T}` is a passage on the range of `l(p) r(p)`,
commutes with the two actions of `𝒩` and with the action of the fine classes on the first letter. -/
theorem stringPassAux_laws (hk : 0 < k) :
    ∀ (T : List Bool) (b : Bool), StringPassLaws M k r b T (stringPassAux M k r b T)
  | [], b => ⟨legPass_onRange M k r b, fun η a e => (legPass_actions M k r b η a e).1,
      fun η a e => (legPass_actions M k r b η a e).2, legPass_first M k r b⟩
  | b' :: T, b => by
    have ih := stringPassAux_laws hk T b'
    have hD : ThetaData (lamR pair ^ 2) (gluingCons M k r b b' T)
        (returning (shoreKindCharts M) (listR k) pR (b :: b' :: T))
        (gluingSourceGram M k r [] b b' T) (gluingSourceProj M k r [] b b' T) := gluing_thetaData M k r [] b b' T hk
    have hJ := transferPass_onRange M k r hfin
    have hJa := transferPass_actions M k r hfin
    have hJt := transferPass_letters M k r hfin
    have h1 := legPass_onRange M k r b
    have hc3 := passageOnRange_successive (passageOnRange_successive h1 hJ) ih.onRange
    have hE := gluingSource_commutes (S₀ := []) h1 hJ ih.onRange (fun η a e => (legPass_actions M k r b η a e).2)
      (fun η a e => (hJa η a e).1) (fun η a e => (hJa η a e).2) ih.left (legPass_last M k r b) hJt.1 hJt.2
      ih.first
    refine ⟨hD.onRange hc3 hE, ?_, ?_, ?_⟩
    · intro η a e
      refine thetaPass_blocks_comm _ _ _ (fun η => adjLeft (Y := strType q (b :: b' :: T)) (OF) (listR k) η)
        (fun η => glueSrcLeft M k [] b b' T η) (fun η => gluing_adjLeft M k r [] b b' T η)
        (fun η => glueSrcLeft_star M k [] b b' T η) (fun η a e => ?_) η a e
      refine (commutesPass_iff_block _ _ _).1 ?_ a e
      exact ((commutesPass_of_block fun a e => (legPass_actions M k r b η a e).1).passKron
        CommutesPass.passOne).passKron CommutesPass.passOne
    · intro η a e
      refine thetaPass_blocks_comm _ _ _
        (fun η => adjRight (OF) (listR k) ((shoreKindCharts M).strCarrier (b :: b' :: T)) η)
        (fun η => glueSrcRight M k [] b b' T η) (fun η => gluing_adjRight M k r [] b b' T η)
        (fun η => glueSrcRight_star M k [] b b' T η) (fun η a e => ?_) η a e
      refine (commutesPass_iff_block _ _ _).1 ?_ a e
      exact CommutesPass.passOne.passKron (commutesPass_of_block fun a e => ih.right η a e)
    · -- the first letter
      have hc := commutesPass_firstLift (transferPass M k r) (stringPassAux M k r b' T) (legPass_first M k r b)
      have hblk : ∀ φ : S, colBlk (firstLetterAction M k b (b' :: T)) φ * gluingCons M k r b b' T =
          gluingCons M k r b b' T * colBlk (firstLift (J := ListTup M k × (Fin q × Fin q))
            (Y := ListTup M k × strType q (b' :: T)) (firstLetterAction M k b [])) φ := by
        intro φ
        rw [colBlk_firstLift, colBlk_firstLetterAction_eq, colBlk_firstLetterAction_eq]
        exact (gluing_first M k r b b' T φ).symm
      have hblk' : ∀ φ : S, (gluingCons M k r b b' T)ᴴ * colBlk (firstLetterAction M k b (b' :: T)) φ =
          colBlk (firstLift (J := ListTup M k × (Fin q × Fin q))
            (Y := ListTup M k × strType q (b' :: T)) (firstLetterAction M k b [])) φ * (gluingCons M k r b b' T)ᴴ := by
        intro φ
        have e := congrArg conjTranspose (hblk φ)
        rw [conjTranspose_mul, conjTranspose_mul] at e
        rw [colBlk_firstLift, colBlk_firstLetterAction_eq, colBlk_firstLetterAction_eq] at e ⊢
        simpa only [conjTranspose_kronecker, conjTranspose_one, firstRowInd_herm] using e
      have ha := mul_one_kron_colBlk _ _ _ hblk
      have ha' : (gluingCons M k r b b' T)ᴴ * firstLetterAction M k b (b' :: T) =
          firstLift (J := ListTup M k × (Fin q × Fin q)) (Y := ListTup M k × strType q (b' :: T))
            (firstLetterAction M k b []) * ((1 : Matrix S S ℂ) ⊗ₖ (gluingCons M k r b b' T)ᴴ) := by
        exact mul_eq_colBlk_kron hblk'
      exact hD.first_letter (fineSelf M) ha ha' hc

/-- **The action of the fine classes on the last letter commutes with the passages** (7g (ii)). -/
theorem stringPass_last (hk : 0 < k) :
    ∀ (L : List Bool) (b c : Bool),
      stringPass M k r ((b :: L) ++ [c]) * ((1 : Matrix S S ℂ) ⊗ₖ lastLetterAction M k (b :: L) c) =
        (lastLetterAction M k (b :: L) c ⊗ₖ (1 : Matrix S S ℂ)) *
          successiveCarrierPassage (stringPass M k r ((b :: L) ++ [c])) (fineSelf M)
  | [], b, c => by
    have hD : ThetaData (lamR pair ^ 2) (gluingPair M k r b c)
        (returning (shoreKindCharts M) (listR k) pR ([b] ++ [c]))
        (gluingSourceGram M k r [] b c []) (gluingSourceProj M k r [] b c []) := gluing_thetaData M k r [] b c [] hk
    have hc := commutesPass_lastLift
      (successiveCarrierPassage (legPass M k r b) (transferPass M k r)) (legPass_last M k r c)
    have hblk := gluingPair_last M k r b c
    have hblk' : ∀ φ : S, (gluingPair M k r b c)ᴴ * rowBlk (lastLetterAction M k [b] c) φ =
        rowBlk (lastLift (Z := (ListTup M k × strType q [b]) × (ListTup M k × (Fin q × Fin q)))
          (lastAct1 M k c)) φ * (gluingPair M k r b c)ᴴ := by
      intro φ
      refine rowBlk_adj_of_comm (rowBlk_lastLetterAction_herm M k [b] c φ) ?_ (hblk φ)
      rw [rowBlk_lastLift, rowBlk_lastAct1, conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one,
        conjTranspose_one, firstRowInd_herm]
    have ha := mul_kron_one_rowBlk _ _ _ hblk
    have ha' : (gluingPair M k r b c)ᴴ * lastLetterAction M k [b] c =
        lastLift (Z := (ListTup M k × strType q [b]) × (ListTup M k × (Fin q × Fin q))) (lastAct1 M k c) *
          ((gluingPair M k r b c)ᴴ ⊗ₖ (1 : Matrix S S ℂ)) := by
      exact mul_eq_rowBlk_kron hblk'
    exact hD.last_letter (fineSelf M) ha ha' hc
  | b' :: L, b, c => by
    have ih := stringPass_last hk L b' c
    have hD : ThetaData (lamR pair ^ 2) (gluingSnoc M k r b b' L c)
        (returning (shoreKindCharts M) (listR k) pR ((b :: b' :: L) ++ [c]))
        (gluingSourceGram M k r [] b b' (L ++ [c])) (gluingSourceProj M k r [] b b' (L ++ [c])) :=
      gluing_thetaData M k r [] b b' (L ++ [c]) hk
    have hc := commutesPass_lastLift
      (successiveCarrierPassage (legPass M k r b) (transferPass M k r)) ih
    have hblk := gluingSnoc_last M k r b b' L c
    have hblk' : ∀ φ : S, (gluingSnoc M k r b b' L c)ᴴ * rowBlk (lastLetterAction M k (b :: b' :: L) c) φ =
        rowBlk (lastLift (Z := (ListTup M k × strType q [b]) × (ListTup M k × (Fin q × Fin q)))
          (lastLetterAction M k (b' :: L) c)) φ * (gluingSnoc M k r b b' L c)ᴴ := by
      intro φ
      refine rowBlk_adj_of_comm (rowBlk_lastLetterAction_herm M k (b :: b' :: L) c φ) ?_ (hblk φ)
      rw [rowBlk_lastLift, conjTranspose_kronecker, conjTranspose_one, rowBlk_lastLetterAction_herm]
    have ha := mul_kron_one_rowBlk _ _ _ hblk
    have ha' : (gluingSnoc M k r b b' L c)ᴴ * lastLetterAction M k (b :: b' :: L) c =
        lastLift (Z := (ListTup M k × strType q [b]) × (ListTup M k × (Fin q × Fin q)))
          (lastLetterAction M k (b' :: L) c) * ((gluingSnoc M k r b b' L c)ᴴ ⊗ₖ (1 : Matrix S S ℂ)) := by
      exact mul_eq_rowBlk_kron hblk'
    exact hD.last_letter (fineSelf M) ha ha' hc

end Corner

end SymPlGH.Paper.Section15Steps
