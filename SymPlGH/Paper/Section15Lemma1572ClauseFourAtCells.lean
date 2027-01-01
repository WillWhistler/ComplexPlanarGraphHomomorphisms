module

public import SymPlGH.Paper.Section15Lemma1572ClauseFourPrinted
public import SymPlGH.Paper.Section15Lemma1572ClauseFiveCell
public import SymPlGH.Paper.Section15Lemma1572Printed
public import SymPlGH.Paper.Section15Lemma1570Printed
public import SymPlGH.Paper.Section15PiecesProjRealisable
public import SymPlGH.Paper.Section15PiecesEndRealisable

/-!
# Lemma 15.72(iv) at the cells: the minimal projections

At the family of Lemma 15.67(a), the pieces `G = Θ_x` of the labels of `J` on `𝒩 ⊗ Vᵛ V`, with the left action
`zG = (L_z ⊗ 1) G` and the right action `Gz` through the passage of `𝒩` through the doubled wire.

* `numLeft_doubledRealisable`, `numRight_doubledRealisable`: the two actions of a realisable central projection are
  realisable maps of `𝒩 ⊗ Vᵛ V` (Lemma 13.restriction), so the cut pieces `kGk′` are realisable;
* `pieceLeftWeight`, `pieceRightWeight`: the left weight (the closure from the right, Step 6) and the right weight
  (the closure from the left of the operator carried to `Vᵛ V ⊗ 𝒩`) of an operator on `𝒩 ⊗ Vᵛ V`, read as elements
  of `𝒩`;
* `lemma_15_72_iv_of_ends`: clause (iv) at the family, from (15.leftright) at both ends of every piece;
* `lemma_15_72_iv_printed`: **Lemma 15.72(iv)** at a cell.

Paper: Lemma 15.72(iv), step 15.p.9.min; Lemmas 15.69, 15.70; (PF).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Codes
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Family

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc) (hper : 2 < period)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

local notation "Ls" => KindCharts.legString (shoreKindCharts M)

local notation "trR" => SymPlGH.Evaluation.Odd.Codes.ptrR
local notation "trL" => SymPlGH.Evaluation.Odd.Codes.ptrL

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

local notation "Str" => strType q [false, true]

set_option quotPrecheck false in
set_option hygiene false in
local notation "cP" => Cs.framePass (doubledCarrier M xfer roots conj keep positive d lxfer hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "cN" => R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc)

/-! ### Realisable maps of `𝒩 ⊗ Vᵛ V` from maps of the full lists -/

/-- **A map of `𝒩 ⊗ Vᵛ V` commuting with the two actions of `𝒩` is realisable when it is the restriction of a
realisable map of the full lists beside the doubled wire** (Lemma 13.restriction): the bimodule extension of the list
map restricts to it. -/
theorem doubledNumberingRealisable_of_listMap
    {T : Matrix (Fin k × Str) (Fin k × Str) ℂ} {Ml : Matrix (Cs.frameCode.H × Str) (Cs.frameCode.H × Str) ℂ}
    (hMl : ∃ c : ℂ, c ≠ 0 ∧ ((frameWC M xfer roots conj keep positive d lxfer hpc hper Cs).tensor
      (Ls [false, true])).Realisable ((frameWC M xfer roots conj keep positive d lxfer hpc hper Cs).tensor
        (Ls [false, true])) (c • Ml))
    (hMJ : (R.ιᴴ ⊗ₖ (1 : Matrix Str Str ℂ)) * Ml = T * (R.ιᴴ ⊗ₖ (1 : Matrix Str Str ℂ)))
    (hJL : ∀ a, (basisLeftMul (Cs.compMul R.ι) a ⊗ₖ (1 : Matrix Str Str ℂ)) * T =
      T * (basisLeftMul (Cs.compMul R.ι) a ⊗ₖ (1 : Matrix Str Str ℂ)))
    (hJR : ∀ a, T * basisRightAct (Cs.compMul R.ι) (cN) a = basisRightAct (Cs.compMul R.ι) (cN) a * T) :
    DoubledNumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R T := by
  set V := doubledCarrier M xfer roots conj keep positive d lxfer hpc
  set F := fullRepOp Cs.fullMul cP Ml with hF
  have hassoc := assoc_apply_of_laws Cs.fullMul_laws
  have hfrob := frobenius_apply_of_laws Cs.fullMul_laws
  have cu := (V.cable_unitary Cs.frameWord).1
  have cu' := (V.cable_unitary Cs.frameWord).2
  have pm := framePass_passMul M xfer roots conj keep positive d lxfer hpc (Cs := Cs)
  have hproj : ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Str Str ℂ)) * F = F * ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Str Str ℂ)) :=
    fullRepOp_comm_proj Cs.fullMul R.fullMul_mul_range_kronecker_one _
  have hres : (R.ιᴴ ⊗ₖ (1 : Matrix Str Str ℂ)) * F * (R.ι ⊗ₖ (1 : Matrix Str Str ℂ)) = T :=
    fullRepOp_restrict Cs.fullMul R.iso (fullMul_compress M xfer roots conj keep positive d lxfer hpc R)
      R.toResolvedFrame.special (R.framePass_range V) (R.carrierPass_unitary V).1 (R.carrierPass_unitary V).2
      hMJ hJL hJR
  obtain ⟨c, hc0, hE⟩ := hMl
  refine ⟨F, hproj.symm, ?_, ⟨c, hc0, ?_⟩, ?_, ?_⟩
  · have kP : (R.ι ⊗ₖ (1 : Matrix Str Str ℂ)) * (R.ιᴴ ⊗ₖ (1 : Matrix Str Str ℂ)) =
        (R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Str Str ℂ) := by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
    have kPP : ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Str Str ℂ)) * ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Str Str ℂ)) =
        (R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Str Str ℂ) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, isoProj_idem R.iso]
    rw [← hres, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
    calc ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Str Str ℂ)) * F
        = ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Str Str ℂ)) * (((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Str Str ℂ)) * F) := by
          rw [← Matrix.mul_assoc, kPP]
      _ = ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Str Str ℂ)) * F * ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Str Str ℂ)) := by
          rw [Matrix.mul_assoc ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Str Str ℂ)) F, ← hproj]
      _ = _ := by rw [← kP]; simp only [Matrix.mul_assoc]
  · rw [hF, ← fullRepOp_smul]
    exact fullRepOp_realisable C conj keep (frameWC_wire M xfer roots conj keep positive d lxfer hpc hper Cs)
      (legString_wire (M := M) C positive [false, true])
      (fullMul_realisable M xfer roots conj keep positive d lxfer hpc hper (Cs := Cs))
      (framePass_doubled_realisable M xfer roots conj keep positive d lxfer hpc hper) hE
  · exact comm_leftMulM_of_basis Cs.fullMul fun a => fullRepOp_comm_left Cs.fullMul hassoc hfrob _ a
  · intro z
    exact comm_rightAct_of_basis Cs.fullMul cP
      (fun a => fullRepOp_comm_right Cs.fullMul hassoc hfrob cu cu' (fun y' v x' y'' y => pm y' v x' y'' y) _ a) z

/-- The left multiplication by a basis point of `𝒩` in the coordinates of the resolution. -/
theorem basisLeftMul_eq_leftMulR (a : Fin k) :
    basisLeftMul (Cs.compMul R.ι) a = leftMulR (frobRegAlg R) (Pi.single a 1) := by
  have e : leftMulM R.toSlotFrame.mul (Pi.single a 1) = basisLeftMul (Cs.compMul R.ι) a := by
    ext i b
    simp [leftMulM, basisLeftMul, Pi.single_apply]
    rfl
  rw [← e]
  rfl

/-- The right action of a basis point of `𝒩` on `𝒩 ⊗ Vᵛ V` through the passage. -/
theorem basisRightAct_eq_numRight (a : Fin k) :
    basisRightAct (Cs.compMul R.ι) (cN) a = numRight M xfer roots conj keep positive d lxfer hpc R (Pi.single a 1) := by
  rw [numRight_eq_carrierConj, ← rightMulM_eq_rightMulR, rightMulM_single]
  rfl

/-- The two actions of `𝒩` on `𝒩 ⊗ Vᵛ V` commute. -/
theorem numLeft_comm_numRight_doubled (z w : Fin k → ℂ) :
    numLeft M xfer roots conj keep positive d lxfer hpc R z * numRight M xfer roots conj keep positive d lxfer hpc R w =
      numRight M xfer roots conj keep positive d lxfer hpc R w * numLeft M xfer roots conj keep positive d lxfer hpc R z :=
  leftMul_comm_numberedRightAct M xfer roots conj keep positive d lxfer hpc R
    (doubledCarrier M xfer roots conj keep positive d lxfer hpc) z w

/-- For a realisable map `L_z` of `𝒩`, its list map `F` satisfies `ι^* F = L_z ι^*`. -/
theorem iso_mul_of_restrict {F : Matrix Cs.frameCode.H Cs.frameCode.H ℂ} {A : Matrix (Fin k) (Fin k) ℂ}
    (hF : R.ι * R.ιᴴ * F = R.ι * A * R.ιᴴ) : R.ιᴴ * F = A * R.ιᴴ := by
  calc R.ιᴴ * F = R.ιᴴ * (R.ι * R.ιᴴ * F) := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, R.iso, Matrix.one_mul]
    _ = R.ιᴴ * (R.ι * A * R.ιᴴ) := by rw [hF]
    _ = A * R.ιᴴ := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, R.iso, Matrix.one_mul]

/-- **The left action of a realisable central projection is a realisable map of `𝒩 ⊗ Vᵛ V`**: `L_z ⊗ 1` is the
restriction of `F ⊗ 1`, `F` the list map of `L_z`. -/
theorem numLeft_doubledRealisable {z : Fin k → ℂ}
    (hz : RealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R z) :
    DoubledNumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R
      (numLeft M xfer roots conj keep positive d lxfer hpc R z) := by
  obtain ⟨hzc, -, -, F₀, -, hF, ⟨c, hc0, hFr₀⟩, -, -⟩ := hz
  have hFr : (frameWC M xfer roots conj keep positive d lxfer hpc hper Cs).Realisable
      (frameWC M xfer roots conj keep positive d lxfer hpc hper Cs) (c • F₀) := hFr₀
  have hιF := iso_mul_of_restrict M xfer roots conj keep positive d lxfer hpc R hF
  have hLz : ∀ y, leftMulR (frobRegAlg R) y * leftMulR (frobRegAlg R) z =
      leftMulR (frobRegAlg R) z * leftMulR (frobRegAlg R) y := fun y => by
    have h := StepsBimoduleMaps.leftMulR_mul_rightMulR (frobRegAlg R) (frobRegAlg_assoc R) y z
    have hzc' : leftMulR (frobRegAlg R) z = rightMulR (frobRegAlg R) z := hzc
    rw [hzc']
    exact h
  refine doubledNumberingRealisable_of_listMap M xfer roots conj keep positive d lxfer hpc hper R
    (Ml := F₀ ⊗ₖ (1 : Matrix Str Str ℂ)) ⟨c, hc0, ?_⟩ ?_ (fun a => ?_) (fun a => ?_)
  · have h := hFr.tensor (legString_wire (M := M) C positive [false, true])
    rwa [Matrix.smul_kronecker] at h
  · unfold numLeft
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hιF, Matrix.one_mul]
  · unfold numLeft
    rw [basisLeftMul_eq_leftMulR, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hLz]
  · rw [basisRightAct_eq_numRight]
    exact numLeft_comm_numRight_doubled M xfer roots conj keep positive d lxfer hpc R z _

/-- The passage of `𝒩` through the doubled wire is the compression of the passage of the full lists. -/
theorem framePass_iso_doubled :
    ((1 : Matrix Str Str ℂ) ⊗ₖ R.ι) * cN = cP * (R.ι ⊗ₖ (1 : Matrix Str Str ℂ)) := by
  set V := doubledCarrier M xfer roots conj keep positive d lxfer hpc
  have hnat : cP * ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Str Str ℂ)) = ((1 : Matrix Str Str ℂ) ⊗ₖ (R.ι * R.ιᴴ)) * cP :=
    R.framePass_range V
  show ((1 : Matrix Str Str ℂ) ⊗ₖ R.ι) * SymPlGH.Evaluation.Odd.Codes.passCompress R.ι cP = _
  rw [SymPlGH.Evaluation.Odd.Codes.passCompress, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, ← hnat, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_assoc, R.iso,
    Matrix.mul_one]

/-- The restriction to `𝒩` read after the passage: `(1 ⊗ ι^*) c_F = c (ι^* ⊗ 1)`. -/
theorem framePass_isoAdj_doubled :
    ((1 : Matrix Str Str ℂ) ⊗ₖ R.ιᴴ) * cP = cN * (R.ιᴴ ⊗ₖ (1 : Matrix Str Str ℂ)) := by
  set V := doubledCarrier M xfer roots conj keep positive d lxfer hpc
  have hnat : cP * ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Str Str ℂ)) = ((1 : Matrix Str Str ℂ) ⊗ₖ (R.ι * R.ιᴴ)) * cP :=
    R.framePass_range V
  have hcR := framePass_iso_doubled M xfer roots conj keep positive d lxfer hpc R
  have e1 : ((1 : Matrix Str Str ℂ) ⊗ₖ R.ιᴴ) * ((1 : Matrix Str Str ℂ) ⊗ₖ (R.ι * R.ιᴴ)) =
      (1 : Matrix Str Str ℂ) ⊗ₖ R.ιᴴ := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, ← Matrix.mul_assoc, R.iso, Matrix.one_mul]
  calc ((1 : Matrix Str Str ℂ) ⊗ₖ R.ιᴴ) * cP
      = ((1 : Matrix Str Str ℂ) ⊗ₖ R.ιᴴ) * (((1 : Matrix Str Str ℂ) ⊗ₖ (R.ι * R.ιᴴ)) * cP) := by
        rw [← Matrix.mul_assoc, e1]
    _ = ((1 : Matrix Str Str ℂ) ⊗ₖ R.ιᴴ) * (cP * (R.ι ⊗ₖ (1 : Matrix Str Str ℂ))) *
          (R.ιᴴ ⊗ₖ (1 : Matrix Str Str ℂ)) := by
        rw [← hnat, ← Matrix.mul_one (1 : Matrix Str Str ℂ), Matrix.mul_kronecker_mul, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
    _ = ((1 : Matrix Str Str ℂ) ⊗ₖ R.ιᴴ) * ((1 : Matrix Str Str ℂ) ⊗ₖ R.ι) * cN * (R.ιᴴ ⊗ₖ (1 : Matrix Str Str ℂ)) := by
        rw [← hcR]; simp only [Matrix.mul_assoc]
    _ = cN * (R.ιᴴ ⊗ₖ (1 : Matrix Str Str ℂ)) := by
        rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, R.iso, Matrix.one_kronecker_one, Matrix.one_mul]

/-- **The right action of a realisable central projection is a realisable map of `𝒩 ⊗ Vᵛ V`**: `c^*(1 ⊗ R_z)c` is
the restriction of `c_F^*(1 ⊗ F)c_F`, `F` the list map of `L_z = R_z`. -/
theorem numRight_doubledRealisable {z : Fin k → ℂ}
    (hz : RealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R z) :
    DoubledNumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R
      (numRight M xfer roots conj keep positive d lxfer hpc R z) := by
  obtain ⟨hzc, -, -, F₀, -, hF, ⟨c, hc0, hFr₀⟩, -, -⟩ := hz
  have hFr : (frameWC M xfer roots conj keep positive d lxfer hpc hper Cs).Realisable
      (frameWC M xfer roots conj keep positive d lxfer hpc hper Cs) (c • F₀) := hFr₀
  have hιF := iso_mul_of_restrict M xfer roots conj keep positive d lxfer hpc R hF
  have hzc' : leftMulR (frobRegAlg R) z = rightMulR (frobRegAlg R) z := hzc
  have hc := framePass_doubled_realisable M xfer roots conj keep positive d lxfer hpc hper (Cs := Cs)
  have hcR := framePass_iso_doubled M xfer roots conj keep positive d lxfer hpc R
  have e1 : (R.ιᴴ ⊗ₖ (1 : Matrix Str Str ℂ)) * cPᴴ = (cN)ᴴ * ((1 : Matrix Str Str ℂ) ⊗ₖ R.ιᴴ) := by
    have h := congrArg Matrix.conjTranspose hcR
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one] at h
    exact h.symm
  have e2 := framePass_isoAdj_doubled M xfer roots conj keep positive d lxfer hpc R
  refine doubledNumberingRealisable_of_listMap M xfer roots conj keep positive d lxfer hpc hper R
    (Ml := cPᴴ * ((1 : Matrix Str Str ℂ) ⊗ₖ F₀) * cP) ⟨c, hc0, ?_⟩ ?_ (fun a => ?_) (fun a => ?_)
  · have h2 := (legString_wire (M := M) C positive [false, true]).tensor hFr
    refine ((hc.comp h2).comp (hc.adjoint C conj keep)).of_eq ?_
    rw [Matrix.kronecker_smul]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  · rw [numRight_eq_carrierConj, ← hzc']
    calc (R.ιᴴ ⊗ₖ (1 : Matrix Str Str ℂ)) * (cPᴴ * ((1 : Matrix Str Str ℂ) ⊗ₖ F₀) * cP)
        = (cN)ᴴ * (((1 : Matrix Str Str ℂ) ⊗ₖ R.ιᴴ) * ((1 : Matrix Str Str ℂ) ⊗ₖ F₀)) * cP := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, e1]; simp only [Matrix.mul_assoc]
      _ = (cN)ᴴ * ((1 : Matrix Str Str ℂ) ⊗ₖ leftMulR (frobRegAlg R) z) * (((1 : Matrix Str Str ℂ) ⊗ₖ R.ιᴴ) * cP) := by
          rw [← Matrix.mul_kronecker_mul, hιF, Matrix.one_mul, ← Matrix.mul_one (1 : Matrix Str Str ℂ),
            Matrix.mul_kronecker_mul, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [e2]; simp only [Matrix.mul_assoc]
  · rw [basisLeftMul_eq_leftMulR]
    exact numLeft_comm_numRight_doubled M xfer roots conj keep positive d lxfer hpc R _ z
  · rw [basisRightAct_eq_numRight, ← numRight_prod, ← numRight_prod, regAlgProd_comm_of_central hzc]

/-! ### Cut projections and their two weights -/

set_option quotPrecheck false in
set_option hygiene false in
local notation "nL" => numLeft M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "nR" => numRight M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "AN" => frobRegAlg R

/-- **A cut projection** of `𝒩 ⊗ Vᵛ V`: an orthogonal projection commuting with the two actions of `𝒩` (a piece
and its cuts `kGk′` by central projections). -/
def IsCutProj (X : Matrix (Fin k × Str) (Fin k × Str) ℂ) : Prop :=
  Xᴴ = X ∧ X * X = X ∧ (∀ v, nL v * X = X * nL v) ∧ ∀ v, X * nR v = nR v * X

/-- **The left weight** of an operator on `𝒩 ⊗ Vᵛ V`: its closure from the right, the partial trace over the doubled
wire, read as the element `tr_R(X) 1` of `𝒩`. -/
def pieceLeftWeight (X : Matrix (Fin k × Str) (Fin k × Str) ℂ) : Fin k → ℂ :=
  trR X *ᵥ (AN).unit

/-- **The right weight** of an operator on `𝒩 ⊗ Vᵛ V`: its closure from the left, the partial trace over the doubled
wire of the operator carried to `Vᵛ V ⊗ 𝒩` by the passage, read as an element of `𝒩` through the adjoint. -/
def pieceRightWeight (X : Matrix (Fin k × Str) (Fin k × Str) ℂ) : Fin k → ℂ :=
  regAlgStar (AN) ((trL (cN * X * (cN)ᴴ))ᴴ *ᵥ (AN).unit)

theorem regAlgStar_regAlgStar_frob (x : Fin k → ℂ) : regAlgStar (AN) (regAlgStar (AN) x) = x := by
  show (leftMulR (AN) (regAlgStar (AN) x))ᴴ *ᵥ (AN).unit = x
  rw [← frobRegAlg_leftMulR_adj, Matrix.conjTranspose_conjTranspose, eq_leftMulR_mulVec_unit (frobRegAlg_mul_unit R)]

theorem regAlgStar_regAlgProd_frob (a b : Fin k → ℂ) :
    regAlgStar (AN) (regAlgProd (AN) a b) = regAlgProd (AN) (regAlgStar (AN) b) (regAlgStar (AN) a) := by
  show (leftMulR (AN) (regAlgProd (AN) a b))ᴴ *ᵥ (AN).unit = _
  rw [leftMulR_regAlgProd _ (frobRegAlg_assoc R), Matrix.conjTranspose_mul, frobRegAlg_leftMulR_adj,
    frobRegAlg_leftMulR_adj, ← Matrix.mulVec_mulVec, eq_leftMulR_mulVec_unit (frobRegAlg_mul_unit R),
    ← regAlgProd_eq_leftMulR]

theorem regAlgProd_unit_left_frob (v : Fin k → ℂ) : regAlgProd (AN) (AN).unit v = v := by
  rw [regAlgProd_eq_leftMulR, leftMulR_unit', Matrix.one_mulVec]

theorem trR_zero_doubled : trR (0 : Matrix (Fin k × Str) (Fin k × Str) ℂ) = 0 := by
  ext a b; simp [SymPlGH.Evaluation.Odd.Codes.ptrR]

theorem trL_zero_doubled : trL (0 : Matrix (Str × Fin k) (Str × Fin k) ℂ) = 0 := by
  ext a b; simp [SymPlGH.Evaluation.Odd.Codes.ptrL]

theorem trL_sub_doubled (X Y : Matrix (Str × Fin k) (Str × Fin k) ℂ) : trL (X - Y) = trL X - trL Y := by
  ext a b; simp [SymPlGH.Evaluation.Odd.Codes.ptrL, Finset.sum_sub_distrib]

theorem trR_sub_doubled (X Y : Matrix (Fin k × Str) (Fin k × Str) ℂ) : trR (X - Y) = trR X - trR Y := by
  ext a b; simp [SymPlGH.Evaluation.Odd.Codes.ptrR, Finset.sum_sub_distrib]

/-- The left weight of a left cut: `w_a(zX) = z w_a(X)`. -/
theorem pieceLeftWeight_leftCut (z : Fin k → ℂ) (X : Matrix (Fin k × Str) (Fin k × Str) ℂ) :
    pieceLeftWeight M xfer roots conj keep positive d lxfer hpc R
        (leftCut M xfer roots conj keep positive d lxfer hpc R z X) =
      regAlgProd (AN) z (pieceLeftWeight M xfer roots conj keep positive d lxfer hpc R X) := by
  unfold pieceLeftWeight leftCut numLeft
  rw [codes_ptrR_kron_one_mul, ← Matrix.mulVec_mulVec, ← regAlgProd_eq_leftMulR]

theorem pieceLeftWeight_zero : pieceLeftWeight M xfer roots conj keep positive d lxfer hpc R 0 = 0 := by
  unfold pieceLeftWeight
  rw [trR_zero_doubled, Matrix.zero_mulVec]

/-- The carried operator of a right cut: `c (X r(z)) c^* = (c X c^*)(1 ⊗ R_z)`. -/
theorem carried_rightCut (z : Fin k → ℂ) (X : Matrix (Fin k × Str) (Fin k × Str) ℂ) :
    cN * (X * nR z) * (cN)ᴴ = cN * X * (cN)ᴴ * ((1 : Matrix Str Str ℂ) ⊗ₖ rightMulR (AN) z) := by
  have hc' : cN * (cN)ᴴ = 1 := (R.carrierPass_unitary _).2
  rw [numRight_eq_carrierConj]
  simp only [Matrix.mul_assoc]
  rw [hc', Matrix.mul_one]

/-- The carried operator of a left cut: `c (r(z) X) c^* = (1 ⊗ R_z)(c X c^*)`. -/
theorem carried_numRight_mul (z : Fin k → ℂ) (X : Matrix (Fin k × Str) (Fin k × Str) ℂ) :
    cN * (nR z * X) * (cN)ᴴ = ((1 : Matrix Str Str ℂ) ⊗ₖ rightMulR (AN) z) * (cN * X * (cN)ᴴ) := by
  have hc' : cN * (cN)ᴴ = 1 := (R.carrierPass_unitary _).2
  rw [numRight_eq_carrierConj]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc cN (cN)ᴴ, hc', Matrix.one_mul]

/-- The right weight of a right cut by a central element: `w_b(Xz) = z w_b(X)`. -/
theorem pieceRightWeight_rightCut (z : Fin k → ℂ) (X : Matrix (Fin k × Str) (Fin k × Str) ℂ)
    (hz : RegAlgCentral (AN) z) :
    pieceRightWeight M xfer roots conj keep positive d lxfer hpc R
        (rightCut M xfer roots conj keep positive d lxfer hpc R z X) =
      regAlgProd (AN) z (pieceRightWeight M xfer roots conj keep positive d lxfer hpc R X) := by
  have hz' : leftMulR (AN) z = rightMulR (AN) z := hz
  unfold pieceRightWeight rightCut
  rw [carried_rightCut, codes_ptrL_mul_one_kron, ← hz', Matrix.conjTranspose_mul, frobRegAlg_leftMulR_adj,
    ← Matrix.mulVec_mulVec, ← regAlgProd_eq_leftMulR, regAlgStar_regAlgProd_frob, regAlgStar_regAlgStar_frob]
  exact (regAlgProd_comm_of_central hz).symm

theorem pieceRightWeight_zero : pieceRightWeight M xfer roots conj keep positive d lxfer hpc R 0 = 0 := by
  unfold pieceRightWeight
  rw [Matrix.mul_zero, Matrix.zero_mul, trL_zero_doubled, Matrix.conjTranspose_zero, Matrix.zero_mulVec]
  show (leftMulR (AN) 0)ᴴ *ᵥ (AN).unit = 0
  rw [leftMulR_zero', Matrix.conjTranspose_zero, Matrix.zero_mulVec]

/-! ### Cut projections -/

theorem numLeft_herm_idem {e : Fin k → ℂ} (he : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e) :
    (nL e)ᴴ = nL e ∧ nL e * nL e = nL e := by
  refine ⟨?_, by rw [← numLeft_prod, he.2.1]⟩
  unfold numLeft
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, frobRegAlg_leftMulR_adj, he.2.2]

theorem numRight_herm_idem {e : Fin k → ℂ} (he : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e) :
    (nR e)ᴴ = nR e ∧ nR e * nR e = nR e := by
  refine ⟨?_, by rw [← numRight_prod, he.2.1]⟩
  have he' : leftMulR (AN) e = rightMulR (AN) e := he.1
  rw [numRight_eq_carrierConj, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← he', frobRegAlg_leftMulR_adj, he.2.2,
    Matrix.mul_assoc]

theorem numLeft_comm_central {e : Fin k → ℂ} (he : RegAlgCentral (AN) e) (v : Fin k → ℂ) :
    nL v * nL e = nL e * nL v := by
  rw [← numLeft_prod, ← numLeft_prod, regAlgProd_comm_of_central he]

theorem numRight_comm_central {e : Fin k → ℂ} (he : RegAlgCentral (AN) e) (v : Fin k → ℂ) :
    nR v * nR e = nR e * nR v := by
  rw [← numRight_prod, ← numRight_prod, regAlgProd_comm_of_central he]

/-- **A piece is a cut projection.** -/
theorem isCutProj_piece (x : Cs.X pieceSort) :
    IsCutProj M xfer roots conj keep positive d lxfer hpc R (pieceProj M xfer roots conj keep positive d lxfer hpc R x) := by
  have hLP := pieceLabelProjections M xfer roots conj keep positive d lxfer hpc R
  refine ⟨hLP.1 x, ?_, fun v => hLP.2.2.2.1 x v, fun v =>
    pieceProj_comm_numRight M xfer roots conj keep positive d lxfer hpc R hLP x v⟩
  have h := hLP.2.1 x x
  split_ifs at h with hx
  · exact h
  · exact absurd rfl hx

/-- **The left cut of a cut projection by a central projection is a cut projection.** -/
theorem isCutProj_leftCut {X : Matrix (Fin k × Str) (Fin k × Str) ℂ}
    (hX : IsCutProj M xfer roots conj keep positive d lxfer hpc R X) {e : Fin k → ℂ}
    (he : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e) :
    IsCutProj M xfer roots conj keep positive d lxfer hpc R (leftCut M xfer roots conj keep positive d lxfer hpc R e X) := by
  obtain ⟨hh, hi⟩ := numLeft_herm_idem M xfer roots conj keep positive d lxfer hpc R he
  obtain ⟨hXh, hXi, hXl, hXr⟩ := hX
  unfold leftCut
  refine ⟨?_, ?_, fun v => ?_, fun v => ?_⟩
  · rw [Matrix.conjTranspose_mul, hXh, hh, hXl]
  · calc nL e * X * (nL e * X) = nL e * (X * nL e) * X := by simp only [Matrix.mul_assoc]
      _ = nL e * X := by rw [← hXl, ← Matrix.mul_assoc, hi, Matrix.mul_assoc, hXi]
  · rw [← Matrix.mul_assoc, numLeft_comm_central M xfer roots conj keep positive d lxfer hpc R he.1, Matrix.mul_assoc,
      hXl, Matrix.mul_assoc]
  · rw [Matrix.mul_assoc, hXr, ← Matrix.mul_assoc, numLeft_comm_numRight_doubled, Matrix.mul_assoc]

/-- **The right cut of a cut projection by a central projection is a cut projection.** -/
theorem isCutProj_rightCut {X : Matrix (Fin k × Str) (Fin k × Str) ℂ}
    (hX : IsCutProj M xfer roots conj keep positive d lxfer hpc R X) {e : Fin k → ℂ}
    (he : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e) :
    IsCutProj M xfer roots conj keep positive d lxfer hpc R (rightCut M xfer roots conj keep positive d lxfer hpc R e X) := by
  obtain ⟨hh, hi⟩ := numRight_herm_idem M xfer roots conj keep positive d lxfer hpc R he
  obtain ⟨hXh, hXi, hXl, hXr⟩ := hX
  unfold rightCut
  refine ⟨?_, ?_, fun v => ?_, fun v => ?_⟩
  · rw [Matrix.conjTranspose_mul, hXh, hh, hXr]
  · calc X * nR e * (X * nR e) = X * (nR e * X) * nR e := by simp only [Matrix.mul_assoc]
      _ = X * nR e := by rw [← hXr, ← Matrix.mul_assoc, hXi, Matrix.mul_assoc, hi]
  · rw [← Matrix.mul_assoc, hXl, Matrix.mul_assoc, numLeft_comm_numRight_doubled, ← Matrix.mul_assoc]
  · rw [Matrix.mul_assoc, ← numRight_comm_central M xfer roots conj keep positive d lxfer hpc R he.1,
      ← Matrix.mul_assoc, hXr, Matrix.mul_assoc]

/-- **The difference of nested cut projections is a cut projection.** -/
theorem isCutProj_sub {X Y : Matrix (Fin k × Str) (Fin k × Str) ℂ}
    (hX : IsCutProj M xfer roots conj keep positive d lxfer hpc R X)
    (hY : IsCutProj M xfer roots conj keep positive d lxfer hpc R Y) (hYX : Y * X = Y) (hXY : X * Y = Y) :
    IsCutProj M xfer roots conj keep positive d lxfer hpc R (X - Y) := by
  obtain ⟨hXh, hXi, hXl, hXr⟩ := hX
  obtain ⟨hYh, hYi, hYl, hYr⟩ := hY
  refine ⟨by rw [Matrix.conjTranspose_sub, hXh, hYh], ?_, fun v => ?_, fun v => ?_⟩
  · rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hXi, hXY, hYX, hYi, sub_self, sub_zero]
  · rw [Matrix.mul_sub, Matrix.sub_mul, hXl, hYl]
  · rw [Matrix.mul_sub, Matrix.sub_mul, hXr, hYr]

/-- A cut projection with zero trace is zero. -/
theorem cutProj_eq_zero_of_trace {X : Matrix (Fin k × Str) (Fin k × Str) ℂ}
    (hX : IsCutProj M xfer roots conj keep positive d lxfer hpc R X) (h : X.trace = 0) : X = 0 := by
  rw [← Matrix.trace_conjTranspose_mul_self_eq_zero_iff, hX.1, hX.2.1]
  exact h

theorem trace_carried (X : Matrix (Fin k × Str) (Fin k × Str) ℂ) : (cN * X * (cN)ᴴ).trace = X.trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, (R.carrierPass_unitary _).1, Matrix.one_mul]

/-! ### The two weights of a cut projection -/

theorem frameSwap_doubled_unitary : frameSwap (cN) * (frameSwap (cN))ᴴ = 1 :=
  frameSwap_carrierPass_unitary R _ dwLegSwap (doubledCarrier_mateOf M xfer roots conj keep positive d lxfer hpc)

theorem cutProj_trR_comm_left {X : Matrix (Fin k × Str) (Fin k × Str) ℂ}
    (hX : IsCutProj M xfer roots conj keep positive d lxfer hpc R X) (v : Fin k → ℂ) :
    trR X * leftMulR (AN) v = leftMulR (AN) v * trR X := by
  have h := hX.2.2.1 v
  unfold numLeft at h
  rw [← codes_ptrR_mul_kron_one, ← codes_ptrR_kron_one_mul, h]

theorem cutProj_trR_comm_right {X : Matrix (Fin k × Str) (Fin k × Str) ℂ}
    (hX : IsCutProj M xfer roots conj keep positive d lxfer hpc R X) (w : Fin k → ℂ) :
    trR X * rightMulR (AN) w = rightMulR (AN) w * trR X := by
  set V := doubledCarrier M xfer roots conj keep positive d lxfer hpc
  have hP : ∀ a, X * rightActM (Cs.compMul R.ι) (cN)ᴴ (Pi.single a 1) =
      rightActM (Cs.compMul R.ι) (cN)ᴴ (Pi.single a 1) * X := fun a => by
    rw [rightActM_single (Cs.compMul R.ι) (R.carrierPass_unitary V).1 (R.carrierPass_unitary V).2
      (fun y' v x' y'' y => R.carrierPass_mul V y' v x' y y''), basisRightAct_eq_numRight]
    exact hX.2.2.2 _
  exact ptrOpen_comm_rightMulM (Cs.compMul R.ι) (cN) (R.carrierPass_unitary V).1
    (frameSwap_doubled_unitary M xfer roots conj keep positive d lxfer hpc R) X hP w

theorem cutProj_trL_comm_left {X : Matrix (Fin k × Str) (Fin k × Str) ℂ}
    (hX : IsCutProj M xfer roots conj keep positive d lxfer hpc R X) (v : Fin k → ℂ) :
    trL (cN * X * (cN)ᴴ) * leftMulR (AN) v = leftMulR (AN) v * trL (cN * X * (cN)ᴴ) := by
  set V := doubledCarrier M xfer roots conj keep positive d lxfer hpc
  exact ptrCarried_conj_comm_leftMulM (Cs.compMul R.ι) (cN) (R.carrierPass_unitary V).1 (R.carrierPass_unitary V).2
    (frameSwap_doubled_unitary M xfer roots conj keep positive d lxfer hpc R) (R.carrierPass_natural_mul V) X
    (fun x' => hX.2.2.1 (Pi.single x' 1)) v

theorem cutProj_trL_comm_right {X : Matrix (Fin k × Str) (Fin k × Str) ℂ}
    (hX : IsCutProj M xfer roots conj keep positive d lxfer hpc R X) (v : Fin k → ℂ) :
    trL (cN * X * (cN)ᴴ) * rightMulR (AN) v = rightMulR (AN) v * trL (cN * X * (cN)ᴴ) := by
  rw [← codes_ptrL_mul_one_kron, ← codes_ptrL_one_kron_mul, ← carried_rightCut, ← carried_numRight_mul, hX.2.2.2 v]

theorem cutProj_trR_posSemidef {X : Matrix (Fin k × Str) (Fin k × Str) ℂ}
    (hX : IsCutProj M xfer roots conj keep positive d lxfer hpc R X) : (trR X).PosSemidef := by
  have e : X = X * Xᴴ := by rw [hX.1, hX.2.1]
  rw [e]
  exact ptrOpen_mul_conjTranspose_posSemidef X

theorem cutProj_trL_posSemidef {X : Matrix (Fin k × Str) (Fin k × Str) ℂ}
    (hX : IsCutProj M xfer roots conj keep positive d lxfer hpc R X) : (trL (cN * X * (cN)ᴴ)).PosSemidef := by
  have e : cN * X * (cN)ᴴ = (cN * X * (cN)ᴴ) * (cN * X * (cN)ᴴ)ᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hX.1]
    calc cN * X * (cN)ᴴ = cN * (X * X) * (cN)ᴴ := by rw [hX.2.1]
      _ = cN * X * ((cN)ᴴ * cN) * X * (cN)ᴴ := by rw [(R.carrierPass_unitary _).1]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [e]
  exact ptrCarried_mul_conjTranspose_posSemidef _

/-- The closure of a cut projection from the right is the left multiplication by its left weight. -/
theorem cutProj_trR_eq {X : Matrix (Fin k × Str) (Fin k × Str) ℂ}
    (hX : IsCutProj M xfer roots conj keep positive d lxfer hpc R X) :
    trR X = leftMulR (AN) (pieceLeftWeight M xfer roots conj keep positive d lxfer hpc R X) :=
  eq_leftMulR_of_comm_rightMulR (cutProj_trR_comm_right M xfer roots conj keep positive d lxfer hpc R hX)

/-- The closure of a cut projection from the left is the left multiplication by its right weight. -/
theorem cutProj_trL_eq {X : Matrix (Fin k × Str) (Fin k × Str) ℂ}
    (hX : IsCutProj M xfer roots conj keep positive d lxfer hpc R X) :
    trL (cN * X * (cN)ᴴ) = leftMulR (AN) (pieceRightWeight M xfer roots conj keep positive d lxfer hpc R X) := by
  have h := eq_leftMulR_of_comm_rightMulR (cutProj_trL_comm_right M xfer roots conj keep positive d lxfer hpc R hX)
  have e : pieceRightWeight M xfer roots conj keep positive d lxfer hpc R X = trL (cN * X * (cN)ᴴ) *ᵥ (AN).unit := by
    unfold pieceRightWeight
    conv_lhs => rw [h, frobRegAlg_leftMulR_adj, eq_leftMulR_mulVec_unit (frobRegAlg_mul_unit R),
      regAlgStar_regAlgStar_frob]
  rw [e]
  exact h

theorem cutProj_eq_zero_of_leftWeight {X : Matrix (Fin k × Str) (Fin k × Str) ℂ}
    (hX : IsCutProj M xfer roots conj keep positive d lxfer hpc R X)
    (h0 : pieceLeftWeight M xfer roots conj keep positive d lxfer hpc R X = 0) : X = 0 := by
  have hT := cutProj_trR_eq M xfer roots conj keep positive d lxfer hpc R hX
  rw [h0, leftMulR_zero'] at hT
  refine cutProj_eq_zero_of_trace M xfer roots conj keep positive d lxfer hpc R hX ?_
  rw [← codes_trace_ptrR, hT, Matrix.trace_zero]

theorem cutProj_eq_zero_of_rightWeight {X : Matrix (Fin k × Str) (Fin k × Str) ℂ}
    (hX : IsCutProj M xfer roots conj keep positive d lxfer hpc R X)
    (h0 : pieceRightWeight M xfer roots conj keep positive d lxfer hpc R X = 0) : X = 0 := by
  have hT := cutProj_trL_eq M xfer roots conj keep positive d lxfer hpc R hX
  rw [h0, leftMulR_zero'] at hT
  refine cutProj_eq_zero_of_trace M xfer roots conj keep positive d lxfer hpc R hX ?_
  rw [← trace_carried M xfer roots conj keep positive d lxfer hpc R, ← codes_trace_ptrL, hT, Matrix.trace_zero]

/-- **Nested cut projections with equal left weights are equal.** -/
theorem cutProj_eq_of_leftWeight {X Y : Matrix (Fin k × Str) (Fin k × Str) ℂ}
    (hX : IsCutProj M xfer roots conj keep positive d lxfer hpc R X)
    (hY : IsCutProj M xfer roots conj keep positive d lxfer hpc R Y) (hYX : Y * X = Y) (hXY : X * Y = Y)
    (h : pieceLeftWeight M xfer roots conj keep positive d lxfer hpc R Y =
      pieceLeftWeight M xfer roots conj keep positive d lxfer hpc R X) : Y = X := by
  have hD := isCutProj_sub M xfer roots conj keep positive d lxfer hpc R hX hY hYX hXY
  refine (sub_eq_zero.mp (cutProj_eq_zero_of_trace M xfer roots conj keep positive d lxfer hpc R hD ?_)).symm
  rw [← codes_trace_ptrR, trR_sub_doubled, cutProj_trR_eq M xfer roots conj keep positive d lxfer hpc R hX,
    cutProj_trR_eq M xfer roots conj keep positive d lxfer hpc R hY, h, sub_self, Matrix.trace_zero]

/-- **Nested cut projections with equal right weights are equal.** -/
theorem cutProj_eq_of_rightWeight {X Y : Matrix (Fin k × Str) (Fin k × Str) ℂ}
    (hX : IsCutProj M xfer roots conj keep positive d lxfer hpc R X)
    (hY : IsCutProj M xfer roots conj keep positive d lxfer hpc R Y) (hYX : Y * X = Y) (hXY : X * Y = Y)
    (h : pieceRightWeight M xfer roots conj keep positive d lxfer hpc R Y =
      pieceRightWeight M xfer roots conj keep positive d lxfer hpc R X) : Y = X := by
  have hD := isCutProj_sub M xfer roots conj keep positive d lxfer hpc R hX hY hYX hXY
  refine (sub_eq_zero.mp (cutProj_eq_zero_of_trace M xfer roots conj keep positive d lxfer hpc R hD ?_)).symm
  rw [← trace_carried M xfer roots conj keep positive d lxfer hpc R, ← codes_trace_ptrL, Matrix.mul_sub,
    Matrix.sub_mul, trL_sub_doubled, cutProj_trL_eq M xfer roots conj keep positive d lxfer hpc R hX,
    cutProj_trL_eq M xfer roots conj keep positive d lxfer hpc R hY, h, sub_self, Matrix.trace_zero]

/-! ### (PF) and the scalar law for the weights -/

/-- **(PF) for a weight**: a nonzero positive semidefinite realisable left multiplication `T = L_x` commuting with the
two multiplications of `𝒩` is a nonzero multiple of the left multiplication by a nonzero realisable central
projection. -/
theorem weight_principle {T : Matrix (Fin k) (Fin k) ℂ} {x : Fin k → ℂ} (hTx : T = leftMulR (AN) x) (hT0 : T ≠ 0)
    (hreal : NumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R T) (psd : T.PosSemidef)
    (hL : ∀ v, T * leftMulR (AN) v = leftMulR (AN) v * T) (hR : ∀ v, T * rightMulR (AN) v = rightMulR (AN) v * T) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ q, RealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R q ∧ q ≠ 0 ∧
      x = c • q := by
  obtain ⟨l, E, -, hEE, hEh, hTE⟩ := printedFamily_realisableEndos_principle M xfer roots conj keep positive d lxfer
    hpc hper R T (Or.inr hreal) psd
  have hl0 : (l : ℂ) ≠ 0 := by
    intro h0; apply hT0; rw [hTE, h0, zero_smul]
  have hE : E = (l : ℂ)⁻¹ • T := by rw [hTE, smul_smul, inv_mul_cancel₀ hl0, one_smul]
  obtain ⟨w, hw, hEw⟩ := exists_centralProj_of_comm M xfer roots conj keep positive d lxfer hpc R hEE hEh
    (fun v => by rw [hE, Matrix.smul_mul, Matrix.mul_smul, hL v])
    (fun v => by rw [hE, Matrix.smul_mul, Matrix.mul_smul, hR v])
  refine ⟨l, hl0, w, ⟨hw.1, hw.2.1, hw.2.2, ?_⟩, ?_, ?_⟩
  · rw [← hEw, hE]
    exact numberingRealisable_smul M xfer roots conj keep positive d lxfer hpc hper R hreal (inv_ne_zero hl0)
  · rintro rfl
    apply hT0
    rw [hTE, hEw, leftMulR_zero', smul_zero]
  · have hx : x = T *ᵥ (AN).unit := by rw [hTx, eq_leftMulR_mulVec_unit (frobRegAlg_mul_unit R)]
    rw [hx, hTE, Matrix.smul_mulVec, hEw, eq_leftMulR_mulVec_unit (frobRegAlg_mul_unit R)]

/-- A minimal realisable central projection is minimal realisable for the realisable maps of `𝒩` (Lemma 15.70). -/
theorem minimalRealisable_frob {kk : Fin k → ℂ}
    (hk : MinimalRealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R kk) :
    (frobNumberingAlgebra R).MinimalRealisable
      (printedFamilyRealisable M xfer roots conj keep positive d lxfer hpc hper R) kk := by
  obtain ⟨⟨hc, hi, hs, hE⟩, h0, hmin⟩ := hk
  refine ⟨⟨fun a => ?_, ?_, hs⟩, h0, Or.inr hE, fun k' hk' hre hle => ?_⟩
  · rw [frobNumberingAlgebra_nprod, frobNumberingAlgebra_nprod]
    exact regAlgProd_comm_of_central hc
  · rw [frobNumberingAlgebra_nprod]; exact hi
  · have hle' : regAlgProd (AN) k' kk = k' := by rw [← frobNumberingAlgebra_nprod]; exact hle
    have hi' : regAlgProd (AN) k' k' = k' := by rw [← frobNumberingAlgebra_nprod]; exact hk'.idem
    rcases hre with h0' | hre
    · left
      rw [← eq_leftMulR_mulVec_unit (frobRegAlg_mul_unit R) k']
      rw [show leftMulR (AN) k' = 0 from h0', Matrix.zero_mulVec]
    · have hc' : RegAlgCentral (AN) k' := eq_of_mulVec_all fun u => by
        rw [← regAlgProd_eq_leftMulR, ← regAlgProd_eq_rightMulR, ← frobNumberingAlgebra_nprod,
          ← frobNumberingAlgebra_nprod]
        exact hk'.central u
      exact hmin k' ⟨hc', hi', hk'.adj, hre⟩ hle'

/-- **The scalar law for a weight** (Lemma 15.70): a positive semidefinite realisable left multiplication `T = L_x`
commuting with the two multiplications, with `x k′ = x` for a minimal realisable central projection `k′`, is a
multiple of `k′`. -/
theorem weight_scalar {T : Matrix (Fin k) (Fin k) ℂ} {x : Fin k → ℂ} (hTx : T = leftMulR (AN) x)
    (hreal : NumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R T) (psd : T.PosSemidef)
    (hL : ∀ v, T * leftMulR (AN) v = leftMulR (AN) v * T) (hR : ∀ v, T * rightMulR (AN) v = rightMulR (AN) v * T)
    {kk : Fin k → ℂ} (hk : MinimalRealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R kk)
    (hfix : regAlgProd (AN) x kk = x) : ∃ β : ℂ, x = β • kk := by
  obtain ⟨x', hx', -, -, ω, -, hxk, -⟩ := lemma_15_70_printed_core M xfer roots conj keep positive d hpc lxfer Cs R
    (printedFamily_realisableEndos M xfer roots conj keep positive d lxfer hpc hper R)
    (minimalRealisable_frob M xfer roots conj keep positive d lxfer hpc hper R hk) (Or.inr hreal) psd hL hR
  have e : x' = x := by
    rw [← eq_leftMulR_mulVec_unit (frobRegAlg_mul_unit R) x', ← hx', hTx,
      eq_leftMulR_mulVec_unit (frobRegAlg_mul_unit R)]
  rw [e, hfix] at hxk
  exact ⟨ω, hxk⟩

/-! ### The weights of the cut pieces -/

theorem cutProj_trL_realisable {X : Matrix (Fin k × Str) (Fin k × Str) ℂ}
    (hXr : DoubledNumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R X) :
    NumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R (trL (cN * X * (cN)ᴴ)) :=
  partialTraceLNum_realisable M xfer roots conj keep positive d lxfer hpc hper R
    (doubledNumberingRealisableL_carry M xfer roots conj keep positive d lxfer hpc hper R
      (framePass_doubled_realisable M xfer roots conj keep positive d lxfer hpc hper) hXr)

/-- **(PF) for the left weight of a nonzero realisable cut projection.** -/
theorem cutProj_leftWeight_principle {X : Matrix (Fin k × Str) (Fin k × Str) ℂ}
    (hX : IsCutProj M xfer roots conj keep positive d lxfer hpc R X)
    (hXr : DoubledNumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R X) (hX0 : X ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ q, RealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R q ∧ q ≠ 0 ∧
      pieceLeftWeight M xfer roots conj keep positive d lxfer hpc R X = c • q :=
  weight_principle M xfer roots conj keep positive d lxfer hpc hper R
    (cutProj_trR_eq M xfer roots conj keep positive d lxfer hpc R hX)
    (fun h0 => hX0 (cutProj_eq_zero_of_trace M xfer roots conj keep positive d lxfer hpc R hX
      (by rw [← codes_trace_ptrR, h0, Matrix.trace_zero])))
    (partialTraceNum_realisable M xfer roots conj keep positive d lxfer hpc hper R hXr)
    (cutProj_trR_posSemidef M xfer roots conj keep positive d lxfer hpc R hX)
    (cutProj_trR_comm_left M xfer roots conj keep positive d lxfer hpc R hX)
    (cutProj_trR_comm_right M xfer roots conj keep positive d lxfer hpc R hX)

/-- **(PF) for the right weight of a nonzero realisable cut projection.** -/
theorem cutProj_rightWeight_principle {X : Matrix (Fin k × Str) (Fin k × Str) ℂ}
    (hX : IsCutProj M xfer roots conj keep positive d lxfer hpc R X)
    (hXr : DoubledNumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R X) (hX0 : X ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ q, RealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R q ∧ q ≠ 0 ∧
      pieceRightWeight M xfer roots conj keep positive d lxfer hpc R X = c • q :=
  weight_principle M xfer roots conj keep positive d lxfer hpc hper R
    (cutProj_trL_eq M xfer roots conj keep positive d lxfer hpc R hX)
    (fun h0 => hX0 (cutProj_eq_zero_of_trace M xfer roots conj keep positive d lxfer hpc R hX
      (by rw [← trace_carried M xfer roots conj keep positive d lxfer hpc R, ← codes_trace_ptrL, h0,
        Matrix.trace_zero])))
    (cutProj_trL_realisable M xfer roots conj keep positive d lxfer hpc hper R hXr)
    (cutProj_trL_posSemidef M xfer roots conj keep positive d lxfer hpc R hX)
    (cutProj_trL_comm_left M xfer roots conj keep positive d lxfer hpc R hX)
    (cutProj_trL_comm_right M xfer roots conj keep positive d lxfer hpc R hX)

/-- **The scalar law for the left weight** of a realisable cut projection fixed by a minimal realisable `k′` on the
left. -/
theorem cutProj_leftWeight_scalar {X : Matrix (Fin k × Str) (Fin k × Str) ℂ}
    (hX : IsCutProj M xfer roots conj keep positive d lxfer hpc R X)
    (hXr : DoubledNumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R X) {kk : Fin k → ℂ}
    (hk : MinimalRealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R kk)
    (hfix : leftCut M xfer roots conj keep positive d lxfer hpc R kk X = X) :
    ∃ β : ℂ, pieceLeftWeight M xfer roots conj keep positive d lxfer hpc R X = β • kk := by
  refine weight_scalar M xfer roots conj keep positive d lxfer hpc hper R
    (cutProj_trR_eq M xfer roots conj keep positive d lxfer hpc R hX)
    (partialTraceNum_realisable M xfer roots conj keep positive d lxfer hpc hper R hXr)
    (cutProj_trR_posSemidef M xfer roots conj keep positive d lxfer hpc R hX)
    (cutProj_trR_comm_left M xfer roots conj keep positive d lxfer hpc R hX)
    (cutProj_trR_comm_right M xfer roots conj keep positive d lxfer hpc R hX) hk ?_
  have h := pieceLeftWeight_leftCut M xfer roots conj keep positive d lxfer hpc R kk X
  rw [hfix, regAlgProd_comm_of_central hk.1.1] at h
  exact h.symm

/-- **The scalar law for the right weight** of a realisable cut projection fixed by a minimal realisable `k′` on the
right. -/
theorem cutProj_rightWeight_scalar {X : Matrix (Fin k × Str) (Fin k × Str) ℂ}
    (hX : IsCutProj M xfer roots conj keep positive d lxfer hpc R X)
    (hXr : DoubledNumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R X) {kk : Fin k → ℂ}
    (hk : MinimalRealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R kk)
    (hfix : rightCut M xfer roots conj keep positive d lxfer hpc R kk X = X) :
    ∃ β : ℂ, pieceRightWeight M xfer roots conj keep positive d lxfer hpc R X = β • kk := by
  refine weight_scalar M xfer roots conj keep positive d lxfer hpc hper R
    (cutProj_trL_eq M xfer roots conj keep positive d lxfer hpc R hX)
    (cutProj_trL_realisable M xfer roots conj keep positive d lxfer hpc hper R hXr)
    (cutProj_trL_posSemidef M xfer roots conj keep positive d lxfer hpc R hX)
    (cutProj_trL_comm_left M xfer roots conj keep positive d lxfer hpc R hX)
    (cutProj_trL_comm_right M xfer roots conj keep positive d lxfer hpc R hX) hk ?_
  have h := pieceRightWeight_rightCut M xfer roots conj keep positive d lxfer hpc R kk X hk.1.1
  rw [hfix, regAlgProd_comm_of_central hk.1.1] at h
  exact h.symm

/-! ### The inputs of (15.transport) at the two ends of a piece -/

set_option quotPrecheck false in
set_option hygiene false in
local notation "Gx" => pieceProj M xfer roots conj keep positive d lxfer hpc R x

theorem isNumCentralProj_of_realisable {kk : Fin k → ℂ}
    (hk : RealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R kk) :
    IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R kk :=
  ⟨hk.1, hk.2.1, hk.2.2.1⟩

/-- A left cut of a cut projection lies under it. -/
theorem leftCut_nested {X : Matrix (Fin k × Str) (Fin k × Str) ℂ}
    (hX : IsCutProj M xfer roots conj keep positive d lxfer hpc R X) (e : Fin k → ℂ) :
    leftCut M xfer roots conj keep positive d lxfer hpc R e X * X = leftCut M xfer roots conj keep positive d lxfer hpc R e X ∧
      X * leftCut M xfer roots conj keep positive d lxfer hpc R e X = leftCut M xfer roots conj keep positive d lxfer hpc R e X := by
  unfold leftCut
  refine ⟨by rw [Matrix.mul_assoc, hX.2.1], ?_⟩
  rw [← Matrix.mul_assoc, ← hX.2.2.1 e, Matrix.mul_assoc, hX.2.1]

/-- A right cut of a cut projection lies under it. -/
theorem rightCut_nested {X : Matrix (Fin k × Str) (Fin k × Str) ℂ}
    (hX : IsCutProj M xfer roots conj keep positive d lxfer hpc R X) (e : Fin k → ℂ) :
    rightCut M xfer roots conj keep positive d lxfer hpc R e X * X = rightCut M xfer roots conj keep positive d lxfer hpc R e X ∧
      X * rightCut M xfer roots conj keep positive d lxfer hpc R e X = rightCut M xfer roots conj keep positive d lxfer hpc R e X := by
  unfold rightCut
  refine ⟨?_, by rw [← Matrix.mul_assoc, hX.2.1]⟩
  rw [Matrix.mul_assoc, ← hX.2.2.2 e, ← Matrix.mul_assoc, hX.2.1]

/-- **(15.leftright) at the cuts under a minimal realisable `k ≤ sp′`** (Lemma 15.72(iii), (i)): the cuts under `k` are
finitely many orthogonal central projections with the sum `k`, and each cut `e` has a central projection `ẽ ≤ sp`
with `eG = Gẽ`. -/
theorem cuts_leftRight (O : OuterOpening (shoreFamily M)) (x : Cs.X pieceSort)
    (hleft : LeftRightAt M xfer roots conj keep positive d lxfer hpc R O x) {kk : Fin k → ℂ}
    (hkk : MinimalRealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R kk)
    (hksp : regAlgProd (AN) kk (leftEndProj M xfer roots conj keep positive d lxfer hpc R (Gx)) = kk) :
    ∃ T : Finset (Fin k → ℂ), kk = ∑ e ∈ T, e ∧ (∀ e ∈ T, ∀ e' ∈ T, e ≠ e' → regAlgProd (AN) e e' = 0) ∧
      (∀ e ∈ T, RegAlgCentral (AN) e) ∧
      ∀ e ∈ T, ∃ t, IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R t ∧
        regAlgProd (AN) t (rightEndProj M xfer roots conj keep positive d lxfer hpc R (Gx)) = t ∧
        leftCut M xfer roots conj keep positive d lxfer hpc R e (Gx) =
          rightCut M xfer roots conj keep positive d lxfer hpc R t (Gx) := by
  have hS := printedCuts_laws M xfer roots conj keep positive d lxfer hpc R
  obtain ⟨Sx, hSx, hsum, horth, -⟩ := numbered_cuts_under_minimalRealisable M xfer roots conj keep positive d lxfer
    hpc hper R O hkk
  refine ⟨Sx, hsum, horth, fun e he => ((hSx e).1 he).1.1, fun e he => ?_⟩
  have hc := (hSx e).1 he
  obtain ⟨hC, hs, hidem, hek, -, -⟩ := id hc
  have hle : regAlgProd (AN) e (leftEndProj M xfer roots conj keep positive d lxfer hpc R (Gx)) = e := by
    calc regAlgProd (AN) e (leftEndProj M xfer roots conj keep positive d lxfer hpc R (Gx))
        = regAlgProd (AN) (regAlgProd (AN) e kk) (leftEndProj M xfer roots conj keep positive d lxfer hpc R (Gx)) := by
          rw [hek]
      _ = regAlgProd (AN) e (regAlgProd (AN) kk (leftEndProj M xfer roots conj keep positive d lxfer hpc R (Gx))) :=
          hS.assoc _ _ _
      _ = e := by rw [hksp, hek]
  by_cases h0 : leftCut M xfer roots conj keep positive d lxfer hpc R e (Gx) = 0
  · refine ⟨0, isRegCentralProj_zero, CutAlgebra.p_zero_left hS _, ?_⟩
    rw [h0]
    exact (CutAlgebra.b_zero_left hS _).symm
  · obtain ⟨e', he', hle', heq⟩ := hleft e ⟨hC.1, hidem, hs⟩ hC
      (cut_closedDiagramsScalar M xfer roots conj keep positive d lxfer hpc R O hc) hle h0
    exact ⟨e', he', hle', heq⟩

/-- **(15.leftright) at the cuts under a minimal realisable `k ≤ sp`**, from the right end. -/
theorem cuts_rightLeft (O : OuterOpening (shoreFamily M)) (x : Cs.X pieceSort)
    (hright : RightLeftAt M xfer roots conj keep positive d lxfer hpc R O x) {kk : Fin k → ℂ}
    (hkk : MinimalRealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R kk)
    (hksp : regAlgProd (AN) kk (rightEndProj M xfer roots conj keep positive d lxfer hpc R (Gx)) = kk) :
    ∃ T : Finset (Fin k → ℂ), kk = ∑ e ∈ T, e ∧ (∀ e ∈ T, ∀ e' ∈ T, e ≠ e' → regAlgProd (AN) e e' = 0) ∧
      (∀ e ∈ T, RegAlgCentral (AN) e) ∧
      ∀ e ∈ T, ∃ t, IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R t ∧
        regAlgProd (AN) t (leftEndProj M xfer roots conj keep positive d lxfer hpc R (Gx)) = t ∧
        rightCut M xfer roots conj keep positive d lxfer hpc R e (Gx) =
          leftCut M xfer roots conj keep positive d lxfer hpc R t (Gx) := by
  have hS := printedCuts_laws M xfer roots conj keep positive d lxfer hpc R
  obtain ⟨Sx, hSx, hsum, horth, -⟩ := numbered_cuts_under_minimalRealisable M xfer roots conj keep positive d lxfer
    hpc hper R O hkk
  refine ⟨Sx, hsum, horth, fun e he => ((hSx e).1 he).1.1, fun e he => ?_⟩
  have hc := (hSx e).1 he
  obtain ⟨hC, hs, hidem, hek, -, -⟩ := id hc
  have hle : regAlgProd (AN) e (rightEndProj M xfer roots conj keep positive d lxfer hpc R (Gx)) = e := by
    calc regAlgProd (AN) e (rightEndProj M xfer roots conj keep positive d lxfer hpc R (Gx))
        = regAlgProd (AN) (regAlgProd (AN) e kk) (rightEndProj M xfer roots conj keep positive d lxfer hpc R (Gx)) := by
          rw [hek]
      _ = regAlgProd (AN) e (regAlgProd (AN) kk (rightEndProj M xfer roots conj keep positive d lxfer hpc R (Gx))) :=
          hS.assoc _ _ _
      _ = e := by rw [hksp, hek]
  by_cases h0 : rightCut M xfer roots conj keep positive d lxfer hpc R e (Gx) = 0
  · refine ⟨0, isRegCentralProj_zero, CutAlgebra.p_zero_left hS _, ?_⟩
    rw [h0]
    exact (CutAlgebra.a_zero_left hS _).symm
  · obtain ⟨e', he', hle', heq⟩ := hright e ⟨hC.1, hidem, hs⟩ hC
      (cut_closedDiagramsScalar M xfer roots conj keep positive d lxfer hpc R O hc) hle h0
    exact ⟨e', he', hle', heq⟩

/-- **The inputs of (15.transport) at the right end of a piece**: the left and right weights, (PF) for the left weight
of `Gk′`, the scalar law for the right weights of `Gk′` and `kGk′`, the faithfulness and the trace comparison of the
right weight, and (15.leftright) at the cuts under `k ≤ sp′`. -/
theorem sideInputs_atRight (O : OuterOpening (shoreFamily M)) (x : Cs.X pieceSort)
    (hleft : LeftRightAt M xfer roots conj keep positive d lxfer hpc R O x) :
    CutAlgebra.SideInputs (printedCuts M xfer roots conj keep positive d lxfer hpc R)
      (RealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R)
      (IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R) (Gx)
      (leftEndProj M xfer roots conj keep positive d lxfer hpc R (Gx))
      (rightEndProj M xfer roots conj keep positive d lxfer hpc R (Gx))
      (pieceLeftWeight M xfer roots conj keep positive d lxfer hpc R)
      (pieceRightWeight M xfer roots conj keep positive d lxfer hpc R) := by
  have hG := isCutProj_piece M xfer roots conj keep positive d lxfer hpc R x
  have hGr := pieceProj_realisable M xfer roots conj keep positive d lxfer hpc hper R x
  have hcut1 : ∀ k', RealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R k' →
      IsCutProj M xfer roots conj keep positive d lxfer hpc R (rightCut M xfer roots conj keep positive d lxfer hpc R k' (Gx)) ∧
      DoubledNumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R
        (rightCut M xfer roots conj keep positive d lxfer hpc R k' (Gx)) := fun k' hk' =>
    ⟨isCutProj_rightCut M xfer roots conj keep positive d lxfer hpc R hG
      (isNumCentralProj_of_realisable M xfer roots conj keep positive d lxfer hpc hper R hk'),
      liftNumberingRealisable_mul M xfer roots conj keep positive d lxfer hpc hper R hGr
        (numRight_doubledRealisable M xfer roots conj keep positive d lxfer hpc hper R hk')⟩
  have hcut2 : ∀ k' kk, RealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R k' →
      RealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R kk →
      IsCutProj M xfer roots conj keep positive d lxfer hpc R (leftCut M xfer roots conj keep positive d lxfer hpc R kk
        (rightCut M xfer roots conj keep positive d lxfer hpc R k' (Gx))) ∧
      DoubledNumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R
        (leftCut M xfer roots conj keep positive d lxfer hpc R kk
          (rightCut M xfer roots conj keep positive d lxfer hpc R k' (Gx))) := fun k' kk hk' hkk =>
    ⟨isCutProj_leftCut M xfer roots conj keep positive d lxfer hpc R (hcut1 k' hk').1
      (isNumCentralProj_of_realisable M xfer roots conj keep positive d lxfer hpc hper R hkk),
      liftNumberingRealisable_mul M xfer roots conj keep positive d lxfer hpc hper R
        (numLeft_doubledRealisable M xfer roots conj keep positive d lxfer hpc hper R hkk) (hcut1 k' hk').2⟩
  have hidem : ∀ k', RealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R k' → nR k' * nR k' = nR k' :=
    fun k' hk' => (numRight_herm_idem M xfer roots conj keep positive d lxfer hpc R
      (isNumCentralProj_of_realisable M xfer roots conj keep positive d lxfer hpc hper R hk')).2
  refine
    { wa_cut := fun z X _ => pieceLeftWeight_leftCut M xfer roots conj keep positive d lxfer hpc R z X
      wa_zero := pieceLeftWeight_zero M xfer roots conj keep positive d lxfer hpc R
      wb_cut := fun z X hz => pieceRightWeight_rightCut M xfer roots conj keep positive d lxfer hpc R z X hz
      pf := fun k' hk' hne => cutProj_leftWeight_principle M xfer roots conj keep positive d lxfer hpc hper R
        (hcut1 k' hk'.1).1 (hcut1 k' hk'.1).2 hne
      scal := fun k' kk hk' hkk => ⟨cutProj_rightWeight_scalar M xfer roots conj keep positive d lxfer hpc hper R
          (hcut1 k' hk'.1).1 (hcut1 k' hk'.1).2 hk' ?_,
        cutProj_rightWeight_scalar M xfer roots conj keep positive d lxfer hpc hper R
          (hcut2 k' kk hk'.1 hkk.1).1 (hcut2 k' kk hk'.1 hkk.1).2 hk' ?_⟩
      faith := fun k' kk hk' hkk h0 => cutProj_eq_zero_of_rightWeight M xfer roots conj keep positive d lxfer hpc R
        (hcut2 k' kk hk'.1 hkk.1).1 h0
      trace := fun k' kk hk' hkk h => cutProj_eq_of_rightWeight M xfer roots conj keep positive d lxfer hpc R
        (hcut1 k' hk'.1).1 (hcut2 k' kk hk'.1 hkk.1).1
        (leftCut_nested M xfer roots conj keep positive d lxfer hpc R (hcut1 k' hk'.1).1 kk).1
        (leftCut_nested M xfer roots conj keep positive d lxfer hpc R (hcut1 k' hk'.1).1 kk).2 h
      cuts := fun kk hkk hksp => cuts_leftRight M xfer roots conj keep positive d lxfer hpc hper R O x hleft hkk hksp }
  · unfold rightCut
    rw [Matrix.mul_assoc, hidem k' hk'.1]
  · unfold rightCut leftCut
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hidem k' hk'.1]

/-- **The inputs of (15.transport) at the left end of a piece**: the same for the algebra of cuts with the two ends
exchanged, with (15.leftright) from the right end. -/
theorem sideInputs_atLeft (O : OuterOpening (shoreFamily M)) (x : Cs.X pieceSort)
    (hright : RightLeftAt M xfer roots conj keep positive d lxfer hpc R O x) :
    CutAlgebra.SideInputs (printedCuts M xfer roots conj keep positive d lxfer hpc R).swap
      (RealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R)
      (IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R) (Gx)
      (rightEndProj M xfer roots conj keep positive d lxfer hpc R (Gx))
      (leftEndProj M xfer roots conj keep positive d lxfer hpc R (Gx))
      (pieceRightWeight M xfer roots conj keep positive d lxfer hpc R)
      (pieceLeftWeight M xfer roots conj keep positive d lxfer hpc R) := by
  have hG := isCutProj_piece M xfer roots conj keep positive d lxfer hpc R x
  have hGr := pieceProj_realisable M xfer roots conj keep positive d lxfer hpc hper R x
  have hcut1 : ∀ k', RealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R k' →
      IsCutProj M xfer roots conj keep positive d lxfer hpc R (leftCut M xfer roots conj keep positive d lxfer hpc R k' (Gx)) ∧
      DoubledNumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R
        (leftCut M xfer roots conj keep positive d lxfer hpc R k' (Gx)) := fun k' hk' =>
    ⟨isCutProj_leftCut M xfer roots conj keep positive d lxfer hpc R hG
      (isNumCentralProj_of_realisable M xfer roots conj keep positive d lxfer hpc hper R hk'),
      liftNumberingRealisable_mul M xfer roots conj keep positive d lxfer hpc hper R
        (numLeft_doubledRealisable M xfer roots conj keep positive d lxfer hpc hper R hk') hGr⟩
  have hcut2 : ∀ k' kk, RealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R k' →
      RealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R kk →
      IsCutProj M xfer roots conj keep positive d lxfer hpc R (rightCut M xfer roots conj keep positive d lxfer hpc R kk
        (leftCut M xfer roots conj keep positive d lxfer hpc R k' (Gx))) ∧
      DoubledNumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R
        (rightCut M xfer roots conj keep positive d lxfer hpc R kk
          (leftCut M xfer roots conj keep positive d lxfer hpc R k' (Gx))) := fun k' kk hk' hkk =>
    ⟨isCutProj_rightCut M xfer roots conj keep positive d lxfer hpc R (hcut1 k' hk').1
      (isNumCentralProj_of_realisable M xfer roots conj keep positive d lxfer hpc hper R hkk),
      liftNumberingRealisable_mul M xfer roots conj keep positive d lxfer hpc hper R (hcut1 k' hk').2
        (numRight_doubledRealisable M xfer roots conj keep positive d lxfer hpc hper R hkk)⟩
  have hidem : ∀ k', RealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R k' → nL k' * nL k' = nL k' :=
    fun k' hk' => (numLeft_herm_idem M xfer roots conj keep positive d lxfer hpc R
      (isNumCentralProj_of_realisable M xfer roots conj keep positive d lxfer hpc hper R hk')).2
  refine
    { wa_cut := fun z X hz => pieceRightWeight_rightCut M xfer roots conj keep positive d lxfer hpc R z X hz
      wa_zero := pieceRightWeight_zero M xfer roots conj keep positive d lxfer hpc R
      wb_cut := fun z X _ => pieceLeftWeight_leftCut M xfer roots conj keep positive d lxfer hpc R z X
      pf := fun k' hk' hne => cutProj_rightWeight_principle M xfer roots conj keep positive d lxfer hpc hper R
        (hcut1 k' hk'.1).1 (hcut1 k' hk'.1).2 hne
      scal := fun k' kk hk' hkk => ⟨cutProj_leftWeight_scalar M xfer roots conj keep positive d lxfer hpc hper R
          (hcut1 k' hk'.1).1 (hcut1 k' hk'.1).2 hk' ?_,
        cutProj_leftWeight_scalar M xfer roots conj keep positive d lxfer hpc hper R
          (hcut2 k' kk hk'.1 hkk.1).1 (hcut2 k' kk hk'.1 hkk.1).2 hk' ?_⟩
      faith := fun k' kk hk' hkk h0 => cutProj_eq_zero_of_leftWeight M xfer roots conj keep positive d lxfer hpc R
        (hcut2 k' kk hk'.1 hkk.1).1 h0
      trace := fun k' kk hk' hkk h => cutProj_eq_of_leftWeight M xfer roots conj keep positive d lxfer hpc R
        (hcut1 k' hk'.1).1 (hcut2 k' kk hk'.1 hkk.1).1
        (rightCut_nested M xfer roots conj keep positive d lxfer hpc R (hcut1 k' hk'.1).1 kk).1
        (rightCut_nested M xfer roots conj keep positive d lxfer hpc R (hcut1 k' hk'.1).1 kk).2 h
      cuts := fun kk hkk hksp => cuts_rightLeft M xfer roots conj keep positive d lxfer hpc hper R O x hright hkk hksp }
  · unfold leftCut
    rw [← Matrix.mul_assoc, hidem k' hk'.1]
  · unfold rightCut leftCut
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hidem k' hk'.1]

/-- **Lemma 15.72(iv) at the family of Lemma 15.67(a), from (15.leftright) at both ends of every piece**: for the
pieces `G_x = Θ_x` of the labels of `J`, for minimal realisable central projections `k ≤ sp′` and `k′ ≤ sp` either
`kG = Gk′ ≠ 0` or `kGk′ = 0`; for every such `k` exactly one such `k′` has `kG = Gk′`, and for every `k′` exactly one
`k`; and the classes generated by these equations over all pieces give central projections, sums of minimal
realisable central projections, that pass every piece. The weights are the two closures of the cut pieces; (PF) and
the scalar law (Lemma 15.70) apply to them, the cut pieces being realisable. -/
theorem lemma_15_72_iv_of_ends (O : OuterOpening (shoreFamily M))
    (hleft : ∀ x, LeftRightAt M xfer roots conj keep positive d lxfer hpc R O x)
    (hright : ∀ x, RightLeftAt M xfer roots conj keep positive d lxfer hpc R O x) :
    (printedCuts M xfer roots conj keep positive d lxfer hpc R).ClauseFour
      (RealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R)
      (pieceProj M xfer roots conj keep positive d lxfer hpc R)
      (fun x => leftEndProj M xfer roots conj keep positive d lxfer hpc R (Gx))
      (fun x => rightEndProj M xfer roots conj keep positive d lxfer hpc R (Gx)) :=
  lemma_15_72_iv_of_sideInputs M xfer roots conj keep positive d lxfer hpc hper R
    (fun _ => pieceLeftWeight M xfer roots conj keep positive d lxfer hpc R)
    (fun _ => pieceRightWeight M xfer roots conj keep positive d lxfer hpc R)
    (fun x => sideInputs_atRight M xfer roots conj keep positive d lxfer hpc hper R O x (hleft x))
    (fun x => sideInputs_atLeft M xfer roots conj keep positive d lxfer hpc hper R O x (hright x))

end Family

section Cell

open SymPlGH.Paper.Section15 SymPlGH.Evaluation.Odd.Record.RNatCell

variable {q₀ : ℕ} {P : Presentation q₀ q₀} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S₀ : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Yc : RNatCell S₀ C finite)
  (hper : 2 < period) (Hg : CellLetterData Yc Yc.gradeWordCode Yc.gradeLetterPasses)
  (Hz : CellLetterData Yc (zWordCode Yc) (centreLetterPasses Yc)) (comp : Fin 2 → CellSortCode Yc) (kc : Fin 2 → ℕ)
  (Dd : ∀ j, CellDiagData Yc (Yc.cellSorts Hg Hz comp (.comp j)).K (Yc.cellSorts Hg Hz comp (.comp j)).Pw (kc j))

/-- **Lemma 15.72(iv)**, the minimal projections, at a cell: at every piece `G` with the end projections `sp′`, `sp`,
for minimal realisable central projections `k ≤ sp′` and `k′ ≤ sp` either `kG = Gk′ ≠ 0` or `kGk′ = 0`; for every
such `k` exactly one such `k′` has `kG = Gk′`, and for every `k′` exactly one `k`; and the classes generated by these
equations over all pieces give central projections, sums of minimal realisable central projections, that pass every
piece. -/
theorem lemma_15_72_iv_printed (L : CrossLaws (cellCodes Yc (Yc.sortsLeftD hper (Yc.cellSorts Hg Hz comp) kc Dd)))
    (a : Fin (centreCutBlocks (FineCut.centreCutCopiesAt Yc.jFineCut)).r)
    {pc : CodeFamily.Tup (shoreFamily Yc.M) bundleSort → ℂ} (hpc : IsPlace Yc.M bundleSort pc)
    {Cs : (jointFamily Yc.lxfer (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror
      hpc)).Coords} {k : ℕ} (Rs : Cs.FrameResolution k) (O : OuterOpening (shoreFamily Yc.M)) :
    (printedCuts Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs).ClauseFour
      (RealisableCentralProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs)
      (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs)
      (fun x => leftEndProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs
        (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs x))
      (fun x => rightEndProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs
        (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs x)) :=
  lemma_15_72_iv_of_ends Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs O
    (leftRightAt_cell Yc hper Hg Hz comp kc Dd L a hpc Rs O) (rightLeftAt_cell Yc hper Hg Hz comp kc Dd L a hpc Rs O)

end Cell

end SymPlGH.Paper.Section15Steps
