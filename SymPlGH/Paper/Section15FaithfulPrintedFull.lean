module

public import SymPlGH.Paper.Section15Lemma1572ClauseFive

/-!
# Tensoring with a cut piece is faithful (Lemma 15.73, clause (T0b)), as printed

At the family of Lemma 15.67(a) with one numbering `𝒩` adjoined, for the piece `Y` of a numbered label of `J` (the
range of its projection `G`), with its left end projection `sp′` and its right end projection `sp`:

* `pieceTensor_faithful_left_cut`: for a central projection `z ≤ sp′` and a map `f` of bimodules on a numbered carrier
  cut by `z` (`f z = f`), `f ⊗_𝒩 zY = 0` forces `f = 0`;
* `piece_tensor_faithful_printed`: **(T0b)**: tensoring with a piece cut by a central projection below one of its end
  projections is faithful on the maps of bimodules cut by that projection, at both ends: `Yz ⊗_𝒩 f = 0` with `z ≤ sp`
  and `zf = f` forces `f = 0`, and `f ⊗_𝒩 zY = 0` with `z ≤ sp′` and `fz = f` forces `f = 0`.

Paper: Lemma 15.73 (T0), the clause (T0b).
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
local notation "DW" => strType q [false, true]

set_option quotPrecheck false in
set_option hygiene false in
local notation "GG" => pieceProj M xfer roots conj keep positive d lxfer hpc R

/-- The left action of `𝒩` on the piece, placed after a carrier, is the left multiplication in the middle factor. -/
theorem one_kron_numLeft_assoc {U : Type} [Fintype U] [DecidableEq U] (z : Fin k → ℂ) :
    ((1 : Matrix U U ℂ) ⊗ₖ numLeft M xfer roots conj keep positive d lxfer hpc R z).submatrix
        (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) =
      ((1 : Matrix U U ℂ) ⊗ₖ leftMulR (frobRegAlg R) z) ⊗ₖ (1 : Matrix DW DW ℂ) := by
  ext ⟨⟨u, i⟩, t⟩ ⟨⟨v, j⟩, t'⟩
  simp only [numLeft, Matrix.submatrix_apply, Equiv.prodAssoc_apply, Matrix.kroneckerMap_apply]
  ring

variable {M xfer roots conj keep positive d lxfer hpc} in
/-- **Tensoring with a piece cut at its left end is faithful** (Lemma 15.73, T0b): for a central projection `z ≤ sp′`
of `𝒩`, a numbered carrier `V` and a map `f` of bimodules on `𝒩 ⊗ U` cut by `z` (`f ρ(z) = f`), `f ⊗_𝒩 zY = 0`
(the cut piece placed after the carrier) forces `f = 0`. -/
theorem pieceTensor_faithful_left_cut (x : Cs.X pieceSort) {U : Type} [Fintype U] [DecidableEq U]
    (V : (Fp).Carrier U) {z : Fin k → ℂ} (hz : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R z)
    (hzsp : regAlgProd (frobRegAlg R) z (leftEndProj M xfer roots conj keep positive d lxfer hpc R (GG x)) = z)
    (f : Matrix (Fin k × U) (Fin k × U) ℂ)
    (hfl : ∀ a, f * (leftMulR (frobRegAlg R) a ⊗ₖ (1 : Matrix U U ℂ)) =
      (leftMulR (frobRegAlg R) a ⊗ₖ (1 : Matrix U U ℂ)) * f)
    (hfr : ∀ a, f * SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R V) a =
      SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R V) a * f)
    (hfz : f * SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R V) z = f)
    (h0 : (((R.carrierPass V)ᴴ ⊗ₖ (1 : Matrix DW DW ℂ)) *
        ((1 : Matrix U U ℂ) ⊗ₖ leftCut M xfer roots conj keep positive d lxfer hpc R z (GG x)).submatrix
          (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) *
        (R.carrierPass V ⊗ₖ (1 : Matrix DW DW ℂ))) * (f ⊗ₖ (1 : Matrix DW DW ℂ)) = 0) : f = 0 := by
  set c := R.carrierPass V with hcdef
  set ρ := SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R V) with hρ
  have hu2 : c * cᴴ = 1 := (R.carrierPass_unitary V).2
  have hsp := leftEndProj_spec M xfer roots conj keep positive d lxfer hpc R (GG x)
  -- `ρ(z) = c^* (1 ⊗ L_z) c`, `z` being central
  have hρz : ρ z = cᴴ * ((1 : Matrix U U ℂ) ⊗ₖ leftMulR (frobRegAlg R) z) * c := by
    rw [hρ, numberedRightAct_eq_passConj, hz.1]
  have hmove : (((1 : Matrix U U ℂ) ⊗ₖ leftMulR (frobRegAlg R) z) ⊗ₖ (1 : Matrix DW DW ℂ)) *
      (c ⊗ₖ (1 : Matrix DW DW ℂ)) = (c ⊗ₖ (1 : Matrix DW DW ℂ)) * (ρ z ⊗ₖ (1 : Matrix DW DW ℂ)) := by
    rw [← kron_one_mul_gen, ← kron_one_mul_gen, hρz, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hu2, Matrix.one_mul]
  have hsplit : ((1 : Matrix U U ℂ) ⊗ₖ leftCut M xfer roots conj keep positive d lxfer hpc R z (GG x)).submatrix
      (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) =
      ((1 : Matrix U U ℂ) ⊗ₖ GG x).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) *
        (((1 : Matrix U U ℂ) ⊗ₖ leftMulR (frobRegAlg R) z) ⊗ₖ (1 : Matrix DW DW ℂ)) := by
    rw [← one_kron_numLeft_assoc, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.mul_one, leftCut,
      numLeft_pieceProj_comm]
  have hf' : (ρ z ⊗ₖ (1 : Matrix DW DW ℂ)) * (f ⊗ₖ (1 : Matrix DW DW ℂ)) = f ⊗ₖ (1 : Matrix DW DW ℂ) := by
    rw [← kron_one_mul_gen, ← hfr z, hfz]
  have h0' : (((R.carrierPass V)ᴴ ⊗ₖ (1 : Matrix DW DW ℂ)) *
        ((1 : Matrix U U ℂ) ⊗ₖ GG x).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) *
        (R.carrierPass V ⊗ₖ (1 : Matrix DW DW ℂ))) * (f ⊗ₖ (1 : Matrix DW DW ℂ)) = 0 := by
    rw [hsplit] at h0
    rw [← hf', ← h0]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (((1 : Matrix U U ℂ) ⊗ₖ leftMulR (frobRegAlg R) z) ⊗ₖ (1 : Matrix DW DW ℂ)), hmove]
    simp only [Matrix.mul_assoc]
    rfl
  have hfsp : f * ρ (leftEndProj M xfer roots conj keep positive d lxfer hpc R (GG x)) = f := by
    have hspz : regAlgProd (frobRegAlg R) (leftEndProj M xfer roots conj keep positive d lxfer hpc R (GG x)) z = z := by
      rw [regAlgProd_comm_of_central hsp.1.1, hzsp]
    rw [← hfz, Matrix.mul_assoc, hρ, numberedRightAct_mul' M xfer roots conj keep positive d lxfer hpc R V, hspz]
  exact pieceTensor_faithful_left R x V hsp f hfl hfr hfsp h0'

variable {M xfer roots conj keep positive d lxfer hpc} in
/-- **(T0b), as printed** (Lemma 15.73): tensoring with a piece cut by a central projection below one of its end
projections is faithful on the maps of bimodules cut by that projection. For the piece `Y` of a numbered label `x` of
`J`, with the projection `G`, the left end projection `sp′` and the right end projection `sp`: for every central
projection `z ≤ sp` of `𝒩`, every numbered carrier `V` and every map `f` of bimodules on `𝒩 ⊗ U` with `zf = f`,
`Yz ⊗_𝒩 f = 0` forces `f = 0`; and for every central projection `z ≤ sp′`, every numbered carrier `V` and every map
`f` of bimodules with `fz = f`, `f ⊗_𝒩 zY = 0` forces `f = 0`. -/
theorem piece_tensor_faithful_printed (x : Cs.X pieceSort) :
    (∀ {z : Fin k → ℂ}, IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R z →
      regAlgProd (frobRegAlg R) z (rightEndProj M xfer roots conj keep positive d lxfer hpc R (GG x)) = z →
      ∀ {U : Type} [Fintype U] [DecidableEq U] (V : (Fp).Carrier U) (f : Matrix (Fin k × U) (Fin k × U) ℂ),
        (∀ a, f * (leftMulR (frobRegAlg R) a ⊗ₖ (1 : Matrix U U ℂ)) =
          (leftMulR (frobRegAlg R) a ⊗ₖ (1 : Matrix U U ℂ)) * f) →
        (∀ a, f * SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R V) a =
          SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R V) a * f) →
        (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix U U ℂ)) * f = f →
        (rightCut M xfer roots conj keep positive d lxfer hpc R z (GG x) ⊗ₖ (1 : Matrix U U ℂ)) *
          afterDoubled M xfer roots conj keep positive d lxfer hpc R f = 0 → f = 0) ∧
    (∀ {z : Fin k → ℂ}, IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R z →
      regAlgProd (frobRegAlg R) z (leftEndProj M xfer roots conj keep positive d lxfer hpc R (GG x)) = z →
      ∀ {U : Type} [Fintype U] [DecidableEq U] (V : (Fp).Carrier U) (f : Matrix (Fin k × U) (Fin k × U) ℂ),
        (∀ a, f * (leftMulR (frobRegAlg R) a ⊗ₖ (1 : Matrix U U ℂ)) =
          (leftMulR (frobRegAlg R) a ⊗ₖ (1 : Matrix U U ℂ)) * f) →
        (∀ a, f * SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R V) a =
          SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R V) a * f) →
        f * SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R V) z = f →
        (((R.carrierPass V)ᴴ ⊗ₖ (1 : Matrix DW DW ℂ)) *
          ((1 : Matrix U U ℂ) ⊗ₖ leftCut M xfer roots conj keep positive d lxfer hpc R z (GG x)).submatrix
            (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) *
          (R.carrierPass V ⊗ₖ (1 : Matrix DW DW ℂ))) * (f ⊗ₖ (1 : Matrix DW DW ℂ)) = 0 → f = 0) := by
  refine ⟨fun {z} hz hzsp {U} _ _ V f hfl hfr hfz h0 => ?_, fun {z} hz hzsp {U} _ _ V f hfl hfr hfz h0 =>
    pieceTensor_faithful_left_cut R x V hz hzsp f hfl hfr hfz h0⟩
  exact pieceTensor_faithful_cut_of R (GG x)
    (pieceProj_comm_numRight M xfer roots conj keep positive d lxfer hpc R
      (pieceLabelProjections M xfer roots conj keep positive d lxfer hpc R) x)
    (rightEndProj_spec M xfer roots conj keep positive d lxfer hpc R (GG x)) hz hzsp f hfl hfz h0

end SymPlGH.Paper.Section15Steps
