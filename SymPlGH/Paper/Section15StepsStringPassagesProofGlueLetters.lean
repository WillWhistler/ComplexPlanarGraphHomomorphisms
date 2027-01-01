module

public import SymPlGH.Paper.Section15StepsStringPassagesProofGlueActions

/-!
# Section 15.11, Lemma 15.38 (7g (ii)): the gluing map intertwines the actions of the fine classes

A diagonal test on the letters of `S` and of `S'` that commutes with the entries of the passages of the
codes through them is carried by `Θ_{S,S'} = R_{S S'} d C P` to the product test on `S S'`: the cuts commute
with it (`adjRight_comm_test`), the concatenations slide it (`listConcat_slide`), and the contraction reads
it at the coordinates it picks. With the indicators of a fine class of rows on the first letter of `S`, or on
the last letter of `S'`, this is the intertwining of the actions of the fine classes on the first and the
last letter (7g (ii)).

* `returning_test_comm`: the cut `l(p) r(p)` commutes with such a test.
* `thetaContract_diag`: `θ diag(g) = diag(g ∘ d) θ`.
* `gluing_tests`: `Θ (((1 ⊗ T_S) ⊗ 1) ⊗ (1 ⊗ T_{S'})) = (1 ⊗ T_{S S'}) Θ`.
* `gluing_firstTest`, `gluing_lastTest`: the fine indicators on the first and on the last letter.
* `mul_one_kron_colBlk`, `mul_kron_one_rowBlk`: actions of `D` on a letter, block by block.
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

section Blocks

variable {D X Y : Type} [Fintype D] [DecidableEq D] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

theorem one_kron_colBlk_apply (a : Matrix Y (D × Y) ℂ) (Θ : Matrix Y X ℂ) (z : Y) (φ : D) (w : X) :
    (a * ((1 : Matrix D D ℂ) ⊗ₖ Θ)) z (φ, w) = (colBlk a φ * Θ) z w := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single φ]
  · simp [colBlk, Matrix.mul_apply, Matrix.kroneckerMap_apply]
  · intro ψ _ h; simp [Matrix.kroneckerMap_apply, Matrix.one_apply, h]
  · simp

theorem mul_colBlk_apply (Θ : Matrix Y X ℂ) (aX : Matrix X (D × X) ℂ) (z : Y) (φ : D) (w : X) :
    (Θ * aX) z (φ, w) = (Θ * colBlk aX φ) z w := by
  simp only [Matrix.mul_apply, colBlk, Matrix.of_apply]

/-- **An action on the first letter is intertwined block by block.** -/
theorem mul_one_kron_colBlk (a : Matrix Y (D × Y) ℂ) (Θ : Matrix Y X ℂ) (aX : Matrix X (D × X) ℂ)
    (h : ∀ φ, colBlk a φ * Θ = Θ * colBlk aX φ) : a * ((1 : Matrix D D ℂ) ⊗ₖ Θ) = Θ * aX := by
  ext z ⟨φ, w⟩
  rw [one_kron_colBlk_apply, mul_colBlk_apply, h]

theorem kron_one_rowBlk_apply (a : Matrix Y (Y × D) ℂ) (Θ : Matrix Y X ℂ) (z : Y) (w : X) (φ : D) :
    (a * (Θ ⊗ₖ (1 : Matrix D D ℂ))) z (w, φ) = (rowBlk a φ * Θ) z w := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, rowBlk, Matrix.of_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single φ]
  · simp [Matrix.kroneckerMap_apply]
  · intro ψ _ h; simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, if_neg h, mul_zero]
  · simp

theorem mul_rowBlk_apply (Θ : Matrix Y X ℂ) (aX : Matrix X (X × D) ℂ) (z : Y) (w : X) (φ : D) :
    (Θ * aX) z (w, φ) = (Θ * rowBlk aX φ) z w := by
  simp only [Matrix.mul_apply, rowBlk, Matrix.of_apply]

/-- **An action on the last letter is intertwined block by block.** -/
theorem mul_kron_one_rowBlk (a : Matrix Y (Y × D) ℂ) (Θ : Matrix Y X ℂ) (aX : Matrix X (X × D) ℂ)
    (h : ∀ φ, rowBlk a φ * Θ = Θ * rowBlk aX φ) : a * (Θ ⊗ₖ (1 : Matrix D D ℂ)) = Θ * aX := by
  ext z ⟨w, φ⟩
  rw [kron_one_rowBlk_apply, mul_rowBlk_apply, h]

/-- The adjoint form: `B a = a_X (B ⊗ 1)` from the blocks. -/
theorem mul_eq_rowBlk_kron {B : Matrix X Y ℂ} {a : Matrix Y (Y × D) ℂ} {aX : Matrix X (X × D) ℂ}
    (h : ∀ φ, B * rowBlk a φ = rowBlk aX φ * B) : B * a = aX * (B ⊗ₖ (1 : Matrix D D ℂ)) := by
  ext w ⟨z, φ⟩
  rw [mul_rowBlk_apply, kron_one_rowBlk_apply, h]

/-- The adjoint form: `B a = a_X (1 ⊗ B)` from the blocks. -/
theorem mul_eq_colBlk_kron {B : Matrix X Y ℂ} {a : Matrix Y (D × Y) ℂ} {aX : Matrix X (D × X) ℂ}
    (h : ∀ φ, B * colBlk a φ = colBlk aX φ * B) : B * a = aX * ((1 : Matrix D D ℂ) ⊗ₖ B) := by
  ext w ⟨φ, z⟩
  rw [mul_colBlk_apply, one_kron_colBlk_apply, h]

end Blocks

section Lift

variable {D X J Y Z : Type} [Fintype D] [DecidableEq D] [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J]
  [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

/-- An action on the first letter of `X`, as an action on the first letter of `(X ⊗ J) ⊗ Y`. -/
def firstLift (a : Matrix X (D × X) ℂ) : Matrix ((X × J) × Y) (D × ((X × J) × Y)) ℂ :=
  ((a ⊗ₖ (1 : Matrix J J ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ)) *
    ((Carrier.assocMat D X J ⊗ₖ (1 : Matrix Y Y ℂ)) * Carrier.assocMat D (X × J) Y)

/-- An action on the last letter of `Y`, as an action on the last letter of `Z ⊗ Y`. -/
def lastLift (a : Matrix Y (Y × D) ℂ) : Matrix (Z × Y) ((Z × Y) × D) ℂ :=
  ((1 : Matrix Z Z ℂ) ⊗ₖ a) * (Carrier.assocMat Z Y D)ᴴ

theorem mul_assocMat_kron_apply {V W : Type} [Fintype V] [Fintype W] [DecidableEq W] (B : Matrix V (((D × X) × J) × W) ℂ) (v : V) (d : D)
    (x : X) (j : J) (w : W) :
    (B * (Carrier.assocMat D X J ⊗ₖ (1 : Matrix W W ℂ))) v ((d, (x, j)), w) = B v (((d, x), j), w) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (((d, x), j), w)]
  · simp [Carrier.assocMat, Matrix.kroneckerMap_apply]
  · rintro ⟨⟨⟨d', x'⟩, j'⟩, w'⟩ _ h
    simp only [Matrix.kroneckerMap_apply, Carrier.assocMat, Matrix.of_apply, Matrix.one_apply]
    by_cases e : d' = d ∧ x' = x ∧ j' = j
    · obtain ⟨rfl, rfl, rfl⟩ := e
      have : w' ≠ w := fun hw => h (by rw [hw])
      simp [this]
    · simp [e]
  · simp

theorem colBlk_firstLift (a : Matrix X (D × X) ℂ) (φ : D) :
    colBlk (firstLift (J := J) (Y := Y) a) φ = (colBlk a φ ⊗ₖ (1 : Matrix J J ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ) := by
  ext ⟨⟨x, j⟩, y⟩ ⟨⟨x', j'⟩, y'⟩
  rw [colBlk, Matrix.of_apply, firstLift, ← Matrix.mul_assoc, Carrier.mul_assocMat_apply, mul_assocMat_kron_apply]
  simp [colBlk, Matrix.kroneckerMap_apply]

theorem rowBlk_lastLift (a : Matrix Y (Y × D) ℂ) (φ : D) :
    rowBlk (lastLift (Z := Z) a) φ = (1 : Matrix Z Z ℂ) ⊗ₖ rowBlk a φ := by
  ext ⟨z, y⟩ ⟨z', y'⟩
  rw [rowBlk, Matrix.of_apply, lastLift, Matrix.mul_apply, Finset.sum_eq_single (z', (y', φ))]
  · simp [Carrier.assocMat, rowBlk, Matrix.kroneckerMap_apply]
  · rintro ⟨z'', y'', φ'⟩ _ h
    simp only [Matrix.conjTranspose_apply, Carrier.assocMat, Matrix.of_apply]
    rw [if_neg]
    · simp
    · rintro ⟨e1, e2, e3⟩
      exact h (by simp only [e1, e2, e3])
  · simp

/-- **The first-letter law passes to a passage through `(X ⊗ J) ⊗ Y`.** -/
theorem commutesPass_firstLift {σ : Matrix (D × D) (D × D) ℂ} {c1 : Matrix (X × D) (D × X) ℂ}
    (cJ : Matrix (J × D) (D × J) ℂ) (cY : Matrix (Y × D) (D × Y) ℂ) {a : Matrix X (D × X) ℂ}
    (h : CommutesPass (successiveCarrierPassage σ c1) c1 a) :
    CommutesPass (successiveCarrierPassage σ (successiveCarrierPassage (successiveCarrierPassage c1 cJ) cY))
      (successiveCarrierPassage (successiveCarrierPassage c1 cJ) cY) (firstLift (J := J) (Y := Y) a) := by
  have k1 := (h.passKron (CommutesPass.passOne (cX := cJ))).passKron (CommutesPass.passOne (cX := cY))
  have kA := (commutesPass_assoc σ c1 cJ).passKron (CommutesPass.passOne (cX := cY))
  have kB := commutesPass_assoc σ (successiveCarrierPassage c1 cJ) cY
  exact (kB.passComp kA).passComp k1

/-- **The last-letter law passes to a passage through `Z ⊗ Y`.** -/
theorem commutesPass_lastLift {σ : Matrix (D × D) (D × D) ℂ} (cZ : Matrix (Z × D) (D × Z) ℂ)
    {cY : Matrix (Y × D) (D × Y) ℂ} {a : Matrix Y (Y × D) ℂ}
    (h : CommutesPass (successiveCarrierPassage cY σ) cY a) :
    CommutesPass (successiveCarrierPassage (successiveCarrierPassage cZ cY) σ)
      (successiveCarrierPassage cZ cY) (lastLift (Z := Z) a) := by
  have k1 := (CommutesPass.passOne (cX := cZ)).passKron h
  have kA := (commutesPass_assoc cZ cY σ).adjoint_of_unitary (assocMat_unitary (X := Z) (Y := Y) (Z := D)).1
    (assocMat_unitary (X := Z) (Y := Y) (Z := D)).2
  exact kA.passComp k1

end Lift

namespace Corner

section Diag

variable {q : ℕ} (S₀ : List Bool) (b b' : Bool) (S₁ : List Bool)

/-- **The contraction reads a diagonal test at the coordinates it picks**: `θ diag(g) = diag(g ∘ d) θ`. -/
theorem thetaContract_diag (g : (strType q (S₀ ++ [b]) × (Fin q × Fin q)) × strType q (b' :: S₁) → ℂ) :
    thetaContract (q := q) S₀ b b' S₁ * Matrix.diagonal g =
      Matrix.diagonal (fun y => g (glueEmb S₀ b b' S₁ y)) * thetaContract (q := q) S₀ b b' S₁ := by
  ext y x
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, thetaContract_eq_emb]
  split_ifs with h
  · rw [h]; ring
  · ring

end Diag

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite charts) (k : ℕ) (r : Fin k)

local notation "OF" => outerCodeFamily _ _ M.hL M.hR
local notation "pR" => placeOne (outerCodeFamily _ _ M.hL M.hR) (listR k) r charts.right.referenceClass

/-- **The cut of a string returning to the place commutes with a test commuting with the passages.** -/
theorem returning_test_comm (T : List Bool) (A : Matrix (strType q T) (strType q T) ℂ) (hAh : Aᴴ = A)
    (hA : BlockCommAll ((shoreKindCharts M).strCarrier T) true A) :
    returning (shoreKindCharts M) (listR k) pR T * ((1 : Matrix (ListTup M k) (ListTup M k) ℂ) ⊗ₖ A) =
      ((1 : Matrix (ListTup M k) (ListTup M k) ℂ) ⊗ₖ A) * returning (shoreKindCharts M) (listR k) pR T := by
  have hR := adjRight_comm_test M k ((shoreKindCharts M).strCarrier T) A hAh hA pR
  have hL : adjLeft (Y := strType q T) (OF) (listR k) pR * ((1 : Matrix (ListTup M k) (ListTup M k) ℂ) ⊗ₖ A) =
      ((1 : Matrix (ListTup M k) (ListTup M k) ℂ) ⊗ₖ A) * adjLeft (Y := strType q T) (OF) (listR k) pR := by
    rw [adjLeft, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_one]
  unfold returning returnProj
  rw [Matrix.mul_assoc, ← hR, ← Matrix.mul_assoc, hL, Matrix.mul_assoc]

theorem legRowAction_blockComm (b : Bool) (φ : pair.rightSupport) :
    BlockCommAll ((shoreKindCharts M).legCarrier b) true (legRowAction (charts := charts) φ) := by
  intro a c
  cases b
  · exact legRowAction_comm_Lv M a c φ
  · exact legRowAction_comm_L1 M a c φ

theorem firstRowInd_blockComm (b : Bool) (T : List Bool) (φ : pair.rightSupport) :
    BlockCommAll ((shoreKindCharts M).strCarrier (b :: T)) true (firstRowInd (charts := charts) b T φ) := by
  rw [firstRowInd_eq]
  exact (legRowAction_blockComm M b φ).tensor (BlockCommAll.one _ true)

theorem firstRowInd_herm (b : Bool) (T : List Bool) (φ : pair.rightSupport) :
    (firstRowInd (charts := charts) b T φ)ᴴ = firstRowInd (charts := charts) b T φ :=
  diag_ind_herm _

variable (S₀ : List Bool) (b b' : Bool) (S₁ : List Bool)

local notation "XX" => strType q (S₀ ++ [b])
local notation "YY" => strType q (b' :: S₁)
local notation "JJ" => Fin q × Fin q
local notation "TT" => strType q ((S₀ ++ [b]) ++ (b' :: S₁))

/-- **`Θ` carries the product of two diagonal tests on `S` and `S'` to the product test on `S S'`.** -/
theorem gluing_tests (fX : XX → ℂ) (fY : YY → ℂ)
    (hXh : (Matrix.diagonal fX)ᴴ = Matrix.diagonal fX) (hYh : (Matrix.diagonal fY)ᴴ = Matrix.diagonal fY)
    (hXc : BlockCommAll ((shoreKindCharts M).strCarrier (S₀ ++ [b])) true (Matrix.diagonal fX))
    (hYc : BlockCommAll ((shoreKindCharts M).strCarrier (b' :: S₁)) true (Matrix.diagonal fY))
    (hTh : (Matrix.diagonal fun y : TT => fX (strAppendEquiv (S₀ ++ [b]) (b' :: S₁) y).1 *
        fY (strAppendEquiv (S₀ ++ [b]) (b' :: S₁) y).2)ᴴ =
      Matrix.diagonal fun y : TT => fX (strAppendEquiv (S₀ ++ [b]) (b' :: S₁) y).1 *
        fY (strAppendEquiv (S₀ ++ [b]) (b' :: S₁) y).2)
    (hTc : BlockCommAll ((shoreKindCharts M).strCarrier ((S₀ ++ [b]) ++ (b' :: S₁))) true
      (Matrix.diagonal fun y : TT => fX (strAppendEquiv (S₀ ++ [b]) (b' :: S₁) y).1 *
        fY (strAppendEquiv (S₀ ++ [b]) (b' :: S₁) y).2)) :
    gluing M k r S₀ b b' S₁ *
        ((((1 : Matrix (ListTup M k) (ListTup M k) ℂ) ⊗ₖ Matrix.diagonal fX) ⊗ₖ ((1 : Matrix (ListTup M k) (ListTup M k) ℂ) ⊗ₖ (1 : Matrix JJ JJ ℂ))) ⊗ₖ
          ((1 : Matrix (ListTup M k) (ListTup M k) ℂ) ⊗ₖ Matrix.diagonal fY)) =
      ((1 : Matrix (ListTup M k) (ListTup M k) ℂ) ⊗ₖ Matrix.diagonal fun y : TT => fX (strAppendEquiv (S₀ ++ [b]) (b' :: S₁) y).1 *
        fY (strAppendEquiv (S₀ ++ [b]) (b' :: S₁) y).2) * gluing M k r S₀ b b' S₁ := by
  set TX := Matrix.diagonal fX with hTX
  set TY := Matrix.diagonal fY with hTY
  set Tt := Matrix.diagonal fun y : TT => fX (strAppendEquiv (S₀ ++ [b]) (b' :: S₁) y).1 *
    fY (strAppendEquiv (S₀ ++ [b]) (b' :: S₁) y).2 with hTt
  set Bsrc := (((1 : Matrix (ListTup M k) (ListTup M k) ℂ) ⊗ₖ TX) ⊗ₖ ((1 : Matrix (ListTup M k) (ListTup M k) ℂ) ⊗ₖ (1 : Matrix JJ JJ ℂ))) ⊗ₖ
    ((1 : Matrix (ListTup M k) (ListTup M k) ℂ) ⊗ₖ TY) with hBsrc
  set Bmid := (1 : Matrix (ListTup M k) (ListTup M k) ℂ) ⊗ₖ ((TX ⊗ₖ (1 : Matrix JJ JJ ℂ)) ⊗ₖ TY) with hBmid
  -- the cuts of the source
  have hP : glueSourceCut M k r S₀ b b' S₁ * Bsrc = Bsrc * glueSourceCut M k r S₀ b b' S₁ := by
    rw [glueSourceCut, hBsrc, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
      returning_test_comm M k r _ TX hXh hXc, returning_test_comm M k r _ TY hYh hYc, Matrix.one_kronecker_one,
      Matrix.mul_one, Matrix.one_mul]
  -- the concatenations
  have hXJh : (TX ⊗ₖ (1 : Matrix JJ JJ ℂ))ᴴ = TX ⊗ₖ (1 : Matrix JJ JJ ℂ) := by
    rw [conjTranspose_kronecker, conjTranspose_one, hXh]
  have hXJc : BlockCommAll (glueCarrierXJ M S₀ b) true (TX ⊗ₖ (1 : Matrix JJ JJ ℂ)) :=
    hXc.tensor (BlockCommAll.one _ true)
  have h1 := listConcat_slide M k ((shoreKindCharts M).strCarrier (S₀ ++ [b])) TX (1 : Matrix JJ JJ ℂ) hXh hXc
  have h2 := listConcat_slide M k (glueCarrierXJ M S₀ b) (TX ⊗ₖ (1 : Matrix JJ JJ ℂ)) TY hXJh hXJc
  have hC : Bmid * glueConcat M k S₀ b b' S₁ = glueConcat M k S₀ b b' S₁ * Bsrc := by
    rw [glueConcat, hBmid, ← Matrix.mul_assoc, h2, Matrix.mul_assoc, ← mul_kronecker_mul, h1, Matrix.mul_one,
      Matrix.mul_assoc, hBsrc, ← mul_kronecker_mul, Matrix.one_mul]
  -- the contraction
  have hD : glueD M k S₀ b b' S₁ * Bmid = ((1 : Matrix (ListTup M k) (ListTup M k) ℂ) ⊗ₖ Tt) * glueD M k S₀ b b' S₁ := by
    have e : (TX ⊗ₖ (1 : Matrix JJ JJ ℂ)) ⊗ₖ TY =
        Matrix.diagonal fun x : (XX × JJ) × YY => fX x.1.1 * 1 * fY x.2 := by
      rw [← Matrix.diagonal_one, Matrix.diagonal_kronecker_diagonal, Matrix.diagonal_kronecker_diagonal]
    rw [glueD, hBmid, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, e, thetaContract_diag, hTt]
    simp only [glueEmb, mul_one]
  have hR := returning_test_comm M k r ((S₀ ++ [b]) ++ (b' :: S₁)) Tt hTh hTc
  rw [gluing_eq_pieces]
  calc returning (shoreKindCharts M) (listR k) pR ((S₀ ++ [b]) ++ (b' :: S₁)) * glueD M k S₀ b b' S₁ *
        (glueConcat M k S₀ b b' S₁ * glueSourceCut M k r S₀ b b' S₁) * Bsrc
      = returning (shoreKindCharts M) (listR k) pR ((S₀ ++ [b]) ++ (b' :: S₁)) * (glueD M k S₀ b b' S₁ *
          ((glueConcat M k S₀ b b' S₁ * Bsrc) * glueSourceCut M k r S₀ b b' S₁)) := by
        simp only [Matrix.mul_assoc]; rw [hP]
    _ = returning (shoreKindCharts M) (listR k) pR ((S₀ ++ [b]) ++ (b' :: S₁)) *
          ((glueD M k S₀ b b' S₁ * Bmid) * (glueConcat M k S₀ b b' S₁ * glueSourceCut M k r S₀ b b' S₁)) := by
        rw [← hC]; simp only [Matrix.mul_assoc]
    _ = (returning (shoreKindCharts M) (listR k) pR ((S₀ ++ [b]) ++ (b' :: S₁)) *
          ((1 : Matrix (ListTup M k) (ListTup M k) ℂ) ⊗ₖ Tt)) * glueD M k S₀ b b' S₁ *
          (glueConcat M k S₀ b b' S₁ * glueSourceCut M k r S₀ b b' S₁) := by
        rw [hD]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [hR]; simp only [Matrix.mul_assoc]

end Corner

end SymPlGH.Paper.Section15Steps
