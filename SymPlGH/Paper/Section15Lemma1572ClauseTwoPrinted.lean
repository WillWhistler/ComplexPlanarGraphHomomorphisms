module

public import SymPlGH.Paper.Section15PiecesPrintedFamily
public import SymPlGH.Paper.Section15PiecesNumberedCount

/-!
# Lemma 15.72(ii) at the family of Lemma 15.67(a): the algebra of a cut piece

At the family of the label wires of the grades, the centre, `J` and `J′` with the coarse label wires, with one
numbering `𝒩` of the whole family adjoined, over `ℂ`: let `G` be the projection of a piece on `𝒩 ⊗ Vᵛ V` and `e` a
central projection of `𝒩` below its left end projection, `V = eG`.

* `cutPieceAlgebra_mul_mem`, `cutPieceAlgebra_conjTranspose_mem`, `leftCut_mem_cutPieceAlgebra`: the algebra of the
  cut piece is closed under products and adjoints, with the unit `eG`;
* `numRight_conjTranspose_star`: the right action respects adjoints, `ρ(z)^* = ρ(z^♯)`;
* `cutPiece_chart_onto`: **the chart is onto the algebra of the cut piece** and `eG = Gẽ` for a central projection
  `ẽ` (from the two closures of `G`, Step 6, and an injective chart from a space of dimension `d² tr L_e`, Step 8).

Paper: Lemma 15.72(i), (ii) ((15.leftright), (15.chartonto)); Lemma 15.71 ((15.chartgram)).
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
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)


variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "NL" => numLeft M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "NR" => numRight M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "cP" => R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "DW" => strType q [false, true]

set_option quotPrecheck false in
set_option hygiene false in
local notation "CA" => cutPieceAlgebra M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "LC" => leftCut M xfer roots conj keep positive d lxfer hpc R

/-! ### The algebra of a cut piece -/

theorem mem_cutPieceAlgebra_iff {e : Fin k → ℂ} {G T : Matrix (Fin k × DW) (Fin k × DW) ℂ} :
    T ∈ CA e G ↔ LC e G * T = T ∧ T * LC e G = T ∧ ∀ z, T * NR z = NR z * T := Iff.rfl

/-- **The algebra of the cut piece is closed under products.** -/
theorem cutPieceAlgebra_mul_mem {e : Fin k → ℂ} {G T T' : Matrix (Fin k × DW) (Fin k × DW) ℂ}
    (hT : T ∈ CA e G) (hT' : T' ∈ CA e G) : T * T' ∈ CA e G := by
  obtain ⟨h1, h2, h3⟩ := hT
  obtain ⟨h1', h2', h3'⟩ := hT'
  refine ⟨by rw [← Matrix.mul_assoc, h1], by rw [Matrix.mul_assoc, h2'], fun z => ?_⟩
  rw [Matrix.mul_assoc, h3' z, ← Matrix.mul_assoc, h3 z, Matrix.mul_assoc]

/-- **The unit of the algebra of the cut piece** is `eG`, for a central projection `e` and a projection `G`
commuting with the two actions. -/
theorem leftCut_mem_cutPieceAlgebra {e : Fin k → ℂ} (he : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    {G : Matrix (Fin k × DW) (Fin k × DW) ℂ} (hG : G * G = G) (hGl : NL e * G = G * NL e)
    (hGr : ∀ z, G * NR z = NR z * G) : LC e G ∈ CA e G := by
  have hNN : NL e * NL e = NL e := by rw [← numLeft_prod, he.2.1]
  have hE : LC e G * LC e G = LC e G := by
    simp only [leftCut]
    calc NL e * G * (NL e * G) = NL e * (G * NL e) * G := by simp only [Matrix.mul_assoc]
      _ = NL e * G := by rw [← hGl, ← Matrix.mul_assoc, hNN, Matrix.mul_assoc, hG]
  refine ⟨hE, hE, fun z => ?_⟩
  have hNR : NL e * NR z = NR z * NL e := by
    have hP := frobRefPass_productLaw R (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
    have hU := frobRefPass_unit R (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
    have hLp := passLeft_of_passMul (frobRegAlg R) _ hP
    have e' := SymPlGH.Paper.passRightAct_eq_numbered (frobRegAlg R) (frobRegAlg_assoc R) (frobRegAlg_mul_unit R)
      _ hLp hU z
    unfold numLeft numRight
    rw [← e']
    exact leftMul_comm_rightAct (frobRegAlg R) (frobRegAlg_assoc R) _ hLp e z
  simp only [leftCut]
  rw [Matrix.mul_assoc, hGr z, ← Matrix.mul_assoc, hNR, Matrix.mul_assoc]

private theorem numRight_pass (w : Fin k → ℂ) :
    NR w = (cP)ᴴ * ((1 : Matrix DW DW ℂ) ⊗ₖ rightMulR (frobRegAlg R) w) * cP := by
  have hP := frobRefPass_productLaw R (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
  have hU := frobRefPass_unit R (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
  have hLp := passLeft_of_passMul (frobRegAlg R) _ hP
  rw [numRight, ← SymPlGH.Paper.passRightAct_eq_numbered (frobRegAlg R) (frobRegAlg_assoc R)
    (frobRegAlg_mul_unit R) _ hLp hU w]
  rfl

private theorem numRight_conj_of (z w : Fin k → ℂ)
    (h : (rightMulR (frobRegAlg R) z)ᴴ = rightMulR (frobRegAlg R) w) : (NR z)ᴴ = NR w := by
  rw [numRight_pass, numRight_pass, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, h]
  exact (Matrix.mul_assoc _ _ _).symm

/-- **The right action respects adjoints**: `ρ(z)^* = ρ(z^♯)` with `z^♯ = R_z^* 1`, and `ρ(z^♯)^* = ρ(z)`. -/
theorem numRight_conjTranspose_star (z : Fin k → ℂ) :
    (NR z)ᴴ = NR ((rightMulR (frobRegAlg R) z)ᴴ *ᵥ (frobRegAlg R).unit) ∧
      (NR ((rightMulR (frobRegAlg R) z)ᴴ *ᵥ (frobRegAlg R).unit))ᴴ = NR z := by
  have hF : ∀ a b c d, ∑ t, star ((frobRegAlg R).mul t (a, b)) * (frobRegAlg R).mul t (c, d) =
      ∑ q, (frobRegAlg R).mul a (c, q) * star ((frobRegAlg R).mul d (q, b)) :=
    frobMatrix_entry (Cs.compMul R.ι) R.frobenius.frobenius
  have hR := rightMulR_conjTranspose_star (frobRegAlg R) hF (frobRegAlg_mul_unit R) z
  refine ⟨numRight_conj_of M xfer roots conj keep positive d lxfer hpc R _ _ hR,
    numRight_conj_of M xfer roots conj keep positive d lxfer hpc R _ _ ?_⟩
  rw [← hR, Matrix.conjTranspose_conjTranspose]

/-- **The algebra of the cut piece is closed under adjoints**, for a central projection `e` and a self-adjoint `G`
commuting with the left action. -/
theorem cutPieceAlgebra_conjTranspose_mem {e : Fin k → ℂ}
    (he : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    {G T : Matrix (Fin k × DW) (Fin k × DW) ℂ} (hGh : Gᴴ = G) (hGl : NL e * G = G * NL e)
    (hT : T ∈ CA e G) : Tᴴ ∈ CA e G := by
  have hNe : (NL e)ᴴ = NL e := by
    unfold numLeft
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, frobRegAlg_leftMulR_adj, he.2.2]
  have hEh : (LC e G)ᴴ = LC e G := by
    simp only [leftCut]
    rw [Matrix.conjTranspose_mul, hGh, hNe, hGl]
  obtain ⟨h1, h2, h3⟩ := hT
  refine ⟨?_, ?_, fun z => ?_⟩
  · conv_lhs => rw [← hEh]
    rw [← Matrix.conjTranspose_mul, h2]
  · conv_lhs => rw [← hEh]
    rw [← Matrix.conjTranspose_mul, h1]
  · have e1 := congrArg Matrix.conjTranspose
      (h3 ((rightMulR (frobRegAlg R) z)ᴴ *ᵥ (frobRegAlg R).unit))
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      (numRight_conjTranspose_star M xfer roots conj keep positive d lxfer hpc R z).2] at e1
    exact e1.symm

/-! ### The chart is onto -/

/-- **The chart of a cut piece is onto** (Lemma 15.72(ii), (15.chartonto); with (i), (15.leftright)): for a
projection `G` on `𝒩 ⊗ Vᵛ V` commuting with the two actions, with the closures `d L_{sp′}` from the right and
`d L_{sp}` from the left (through the passage), `sp` fixing `G` on the right, a central projection `e ≤ sp′` and an
injective linear map `ch` into the algebra of the cut piece from a space of dimension `d² tr L_e`, every operator of
the algebra of the cut piece is `ch a`, and `eG = Gẽ` for a central projection `ẽ`. -/
theorem cutPiece_chart_onto
    {G : Matrix (Fin k × DW) (Fin k × DW) ℂ} (hG : G * G = G) (hGh : Gᴴ = G)
    (hGl : ∀ z, NL z * G = G * NL z) (hGr : ∀ z, G * NR z = NR z * G)
    {sp' sp : Fin k → ℂ} (hs : G * NR sp = G) {r₀ : ℂ}
    (hL : SymPlGH.Evaluation.Odd.Codes.ptrR G = r₀ • leftMulR (frobRegAlg R) sp')
    (hRw : SymPlGH.Evaluation.Odd.Codes.ptrL (cP * G * (cP)ᴴ) = r₀ • leftMulR (frobRegAlg R) sp)
    {e : Fin k → ℂ} (he : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (hle : regAlgProd (frobRegAlg R) e sp' = e)
    {D : Type} [AddCommGroup D] [Module ℂ D] [FiniteDimensional ℂ D]
    (ch : D →ₗ[ℂ] Matrix (Fin k × DW) (Fin k × DW) ℂ) (hinj : Function.Injective ch)
    (hd : (Module.finrank ℂ D : ℂ) = r₀ ^ 2 * Matrix.trace (leftMulR (frobRegAlg R) e))
    (hval : ∀ a, ch a ∈ CA e G) :
    (∃ r, IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R r ∧
      rightCut M xfer roots conj keep positive d lxfer hpc R r G = LC e G) ∧
    ∀ T ∈ CA e G, ∃ a, ch a = T := by
  obtain ⟨⟨r, hr1, hr2, hr3, hr⟩, hon⟩ := numbered_cut_and_onto R
    (doubledCarrier M xfer roots conj keep positive d lxfer hpc) G e hG hGh hGr he.2.1 he.2.2 (hGl e) sp' sp hle hs
    r₀ hL hRw ch hinj (fun a => hval a) hd
  exact ⟨⟨r, ⟨hr1, hr2, hr3⟩, hr⟩, fun T hT => (hon T).mpr hT⟩

end SymPlGH.Paper.Section15Steps
