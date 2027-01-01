module

public import SymPlGH.Paper.Section15PiecesT2_1572StringChartDefs
public import SymPlGH.Paper.Section15PiecesT2_1572StringChartStep
public import SymPlGH.Paper.Section15PiecesStringRight1572

/-!
# Lemma 15.75 (T2e): the chart of a string through the uncut action

* `stringNumPass_succ_c`: the passage of `𝒩` through `Vᵛ V ⊗ (Vᵛ V)^n` is the successive passage;
* `stringChartU_unitVecW`: the uncut action of `1 ⊗ e_w` is the passed slice of `ρ(w)`;
* `passedSlice_stringSlices_succ`: **the passed action of a coordinate `(l, w)` of the word, letter by letter**: the
  passed slice of the first letter followed by the rest of the word passed through the first doubled wire;
* `stringChartU_expand`: the uncut action expanded on the coordinates.

Paper: Lemma 15.75 (T2e); the proof, *the algebra of a string*.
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

set_option quotPrecheck false in
set_option hygiene false in
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Wd" => fun n => wordL M xfer roots conj keep positive d hpc (zeroWord M xfer roots conj keep positive d hpc n)


set_option quotPrecheck false in
set_option hygiene false in
local notation "B₀" => chartSlices M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "V₀" => doubledCarrier M xfer roots conj keep positive d lxfer hpc

/-- Reindexing the slices and the passage of the numbering together reindexes the passed slice. -/
theorem reindex_conj {Λ A B : Type} [Fintype Λ] [DecidableEq Λ] [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] (e : B ≃ A) (c : Matrix (A × Λ) (Λ × A) ℂ) (N : Matrix A A ℂ) :
    (reindexCarrierPassage e c)ᴴ * ((N.submatrix e e) ⊗ₖ (1 : Matrix Λ Λ ℂ)) * reindexCarrierPassage e c =
      (cᴴ * (N ⊗ₖ (1 : Matrix Λ Λ ℂ)) * c).submatrix ((Equiv.refl Λ).prodCongr e) ((Equiv.refl Λ).prodCongr e) := by
  have hk : (N.submatrix e e) ⊗ₖ (1 : Matrix Λ Λ ℂ) =
      (N ⊗ₖ (1 : Matrix Λ Λ ℂ)).submatrix (e.prodCongr (Equiv.refl Λ)) (e.prodCongr (Equiv.refl Λ)) := by
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp [Matrix.kroneckerMap_apply]
  unfold reindexCarrierPassage
  rw [hk, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]

theorem kron_one_succ {k : ℕ} (n : ℕ) (Lz : Matrix (Fin k) (Fin k) ℂ) :
    Lz ⊗ₖ (1 : Matrix ((fun n => strType q (doubledWord n)) (n + 1)) ((fun n => strType q (doubledWord n)) (n + 1)) ℂ) =
      ((Lz ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) ⊗ₖ
        (1 : Matrix ((fun n => strType q (doubledWord n)) n) ((fun n => strType q (doubledWord n)) n) ℂ)).submatrix (doubledSplit n) (doubledSplit n) := by
  ext ⟨a, y₁, y₂, t⟩ ⟨b, y₁', y₂', t'⟩
  show Lz a b * (1 : Matrix (strType q (doubledWord (n + 1))) (strType q (doubledWord (n + 1))) ℂ) (y₁, y₂, t)
      (y₁', y₂', t') = Lz a b * (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ) (y₁, y₂, ())
      (y₁', y₂', ()) * (1 : Matrix (strType q (doubledWord n)) (strType q (doubledWord n)) ℂ) t t'
  have hp : ∀ (u u' : Fin q) (s s' : strType q (doubledWord n)),
      ((u, s) : strType q (true :: doubledWord n)) = (u', s') ↔ u = u' ∧ s = s' := fun _ _ _ _ => Prod.ext_iff
  have hp' : ∀ (u u' : Fin q) (s s' : strType q (true :: doubledWord n)),
      ((u, s) : strType q (doubledWord (n + 1))) = (u', s') ↔ u = u' ∧ s = s' := fun _ _ _ _ => Prod.ext_iff
  have hp'' : ∀ (u u' : Fin q), ((u, ()) : strType q [true]) = (u', ()) ↔ u = u' := fun u u' =>
    Prod.ext_iff.trans (and_iff_left rfl)
  simp only [Matrix.one_apply, Prod.mk.injEq, hp, hp', hp'']
  by_cases h1 : y₁ = y₁' <;> by_cases h2 : y₂ = y₂' <;> by_cases h3 : t = t' <;> simp_all

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

theorem stringNumPass_succ_c (n : ℕ) :
    (stringNumPass M xfer roots conj keep positive d lxfer hpc R (n + 1)).c =
      reindexCarrierPassage (strAppendEquiv [false, true] (doubledWord n))
        (successiveCarrierPassage (R.carrierPass (V₀))
          (R.carrierPass (stringCarrier M xfer roots conj keep positive d lxfer hpc n))) := by
  show R.carrierPass (stringCarrier M xfer roots conj keep positive d lxfer hpc (n + 1)) = _
  rw [stringCarrier, R.carrierPass_ofEquiv, carrierPass_tensor]

/-- The uncut action of a coordinate `1 ⊗ e_w` of the word is the passed slice of `ρ(w)`. -/
theorem stringChartU_unitVecW (n : ℕ) (w : (Wd) n) :
    stringChartU M xfer roots conj keep positive d lxfer hpc R n
        (unitVecW M xfer roots conj keep positive d lxfer hpc R (zeroWord M xfer roots conj keep positive d hpc n) w) =
      passedSlice (stringNumPass M xfer roots conj keep positive d lxfer hpc R n)
        (stringSlices M xfer roots conj keep positive d hpc n w) := by
  have hv : unitVecW M xfer roots conj keep positive d lxfer hpc R (zeroWord M xfer roots conj keep positive d hpc n) w =
      chartPure (frobRegAlg R).unit (Pi.single w 1) := by
    funext ⟨i, w'⟩
    by_cases h : w' = w <;> simp [unitVecW, chartPure, h]
  rw [stringChartU, hv, liftChart_pure (frobRegAlg R) (frobRegAlg_assoc R) (frobRegAlg_mul_unit R) _
    (passLeft_of_passMul _ _ (frobRefPass_productLaw R _)) (frobRefPass_unit R _)]
  simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    leftMulR_unit', Matrix.one_kronecker_one, Matrix.one_mul]

set_option quotPrecheck false in
set_option hygiene false in
local notation "Tn" => fun n => strType q (doubledWord n)

/-- **The passed action of a coordinate of the word, letter by letter.** -/
theorem passedSlice_stringSlices_succ (n : ℕ) (l : (Z₀).L) (w : (Wd) n) :
    passedSlice (stringNumPass M xfer roots conj keep positive d lxfer hpc R (n + 1))
        (stringSlices M xfer roots conj keep positive d hpc (n + 1) (l, w)) =
      ((passedSlice (frobRefPass R (V₀)) (B₀ l) ⊗ₖ (1 : Matrix ((Tn) n) ((Tn) n) ℂ)) *
        afterP (R.carrierPass (V₀)) (liftWordPassDW M xfer roots conj keep positive d hpc
          (zeroWord M xfer roots conj keep positive d hpc n)) w
          (fun w' => passedSlice (stringNumPass M xfer roots conj keep positive d lxfer hpc R n)
            (stringSlices M xfer roots conj keep positive d hpc n w'))).submatrix (doubledSplit n) (doubledSplit n) := by
  have h1 : passedSlice (stringNumPass M xfer roots conj keep positive d lxfer hpc R (n + 1))
      (stringSlices M xfer roots conj keep positive d hpc (n + 1) (l, w)) =
      ((successiveCarrierPassage (R.carrierPass (V₀))
          (R.carrierPass (stringCarrier M xfer roots conj keep positive d lxfer hpc n)))ᴴ *
        (wordSlice B₀ (liftWordPassDW M xfer roots conj keep positive d hpc
          (zeroWord M xfer roots conj keep positive d hpc n)) (stringSlices M xfer roots conj keep positive d hpc n)
          (l, w) ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) *
        successiveCarrierPassage (R.carrierPass (V₀))
          (R.carrierPass (stringCarrier M xfer roots conj keep positive d lxfer hpc n))).submatrix
        ((Equiv.refl (Fin k)).prodCongr (strAppendEquiv [false, true] (doubledWord n)))
        ((Equiv.refl (Fin k)).prodCongr (strAppendEquiv [false, true] (doubledWord n))) := by
    rw [passedSlice_apply, show (stringNumPass M xfer roots conj keep positive d lxfer hpc R (n + 1)).cinv =
        ((stringNumPass M xfer roots conj keep positive d lxfer hpc R (n + 1)).c)ᴴ from rfl,
      show stringSlices M xfer roots conj keep positive d hpc (n + 1) (l, w) =
        (wordSlice B₀ (liftWordPassDW M xfer roots conj keep positive d hpc
          (zeroWord M xfer roots conj keep positive d hpc n)) (stringSlices M xfer roots conj keep positive d hpc n)
          (l, w)).submatrix (strAppendEquiv [false, true] (doubledWord n)) (strAppendEquiv [false, true] (doubledWord n))
        from rfl, stringNumPass_succ_c, reindex_conj]
  have h2 : (passedSlice (frobRefPass R (V₀)) (B₀ l) ⊗ₖ (1 : Matrix ((Tn) n) ((Tn) n) ℂ)) *
        afterP (R.carrierPass (V₀)) (liftWordPassDW M xfer roots conj keep positive d hpc
          (zeroWord M xfer roots conj keep positive d hpc n)) w
          (fun w' => passedSlice (stringNumPass M xfer roots conj keep positive d lxfer hpc R n)
            (stringSlices M xfer roots conj keep positive d hpc n w')) =
      ((successiveCarrierPassage (R.carrierPass (V₀))
          (R.carrierPass (stringCarrier M xfer roots conj keep positive d lxfer hpc n)))ᴴ *
        (wordSlice B₀ (liftWordPassDW M xfer roots conj keep positive d hpc
          (zeroWord M xfer roots conj keep positive d hpc n)) (stringSlices M xfer roots conj keep positive d hpc n)
          (l, w) ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) *
        successiveCarrierPassage (R.carrierPass (V₀))
          (R.carrierPass (stringCarrier M xfer roots conj keep positive d lxfer hpc n))).submatrix
        (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) :=
    passed_wordSlice _ (R.carrierPass_unitary _).2 _ B₀ _ _ (l, w)
  rw [h1, h2]
  ext x y
  simp only [Matrix.submatrix_apply, doubledSplit, Equiv.trans_apply, Equiv.prodAssoc_symm_apply,
    Equiv.prodAssoc_apply]
  rfl

/-- The uncut action on the string, expanded on the coordinates. -/
theorem stringChartU_expand (n : ℕ)
    (v : liftL M xfer roots conj keep positive d hpc k (zeroWord M xfer roots conj keep positive d hpc n) → ℂ) :
    stringChartU M xfer roots conj keep positive d lxfer hpc R n v =
      ∑ i, ∑ h, v (i, h) • ((leftMulR (frobRegAlg R) (Pi.single i 1) ⊗ₖ (1 : Matrix ((Tn) n) ((Tn) n) ℂ)) *
        passedSlice (stringNumPass M xfer roots conj keep positive d lxfer hpc R n)
          (stringSlices M xfer roots conj keep positive d hpc n h)) :=
  balancedCore_chartSliceSum (frobRegAlg R) (frobRegAlg_assoc R) (frobRegAlg_mul_unit R) _
    (passLeft_of_passMul _ _ (frobRefPass_productLaw R _)) (frobRefPass_unit R _) _ v

end SymPlGH.Paper.Section15Steps
