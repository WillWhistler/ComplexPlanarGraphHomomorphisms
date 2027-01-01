module

public import SymPlGH.Paper.Section14StepsSquareClassWire
public import SymPlGH.Paper.Section14StepsSquareClassPassages

/-!
# The passages of the wire of the square classes through the left colour (Lemma 14.25(ii))

`IsClassPassage V W c` is membership in the set `𝒱` of Section 14.5: `c : 𝔻 ⊗ 𝕃 → 𝕃 ⊗ 𝔻` is a realisable unitary,
for the left colour wire `𝕃 = W`, that respects the copying tensors of `𝔻` and of the left colour (its blocks over
the square classes and over the left colours are arrays of orthogonal projections with sum `1` in every row and
column) and carries `∑_J e_J` and `𝟙` across unchanged.

* `cuMat_realisable`: `c_u` is a realisable passage of `𝔻` through the left colour wire.
* `labelWire_left` (**Lemma 14.25(ii)**): for every exponent `u` prime to the period the projections
  `P^{(u)}_{zx}` commute with the projection onto `𝔻`, and `c_u ∈ 𝒱`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option quotPrecheck false

namespace SymPlGH.Paper.StepsSquareClassWire

open Matrix SymPlGH.CopyPartition SymPlGH.Paper.StepsRuns SymPlGH.Paper.StepsFiveWire SymPlGH.Paper.StepsSquareRange
  SymPlGH.TwoSorted MarkedRectangularOperator SymPlGH.TwoSorted.FieldReaderCycle
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} (D : FramedProductData P R)

local notation "emb" => D.presentation.field.complexEmbedding
local notation "site[" s "]" => (fun _ : Fin 1 => s)
local notation "Hr" => physicalPinChart (singleHostNumbering (rightCarryColour q q))

/-- **The set `𝒱`** (Section 14.5): the realisable unitaries `c` from `𝔻 ⊗ 𝕃` to `𝕃 ⊗ 𝔻` that respect the copying
tensors of `𝔻` and of the colour wire `𝕃` and carry `∑_J e_J` and `𝟙` across unchanged. -/
structure IsClassPassage {Cl ι : Type} [Fintype Cl] [DecidableEq Cl] [Fintype ι] [DecidableEq ι]
    (V : FramedWire D Cl) (W : FramedWire D ι) (c : Matrix (ι × Cl) (Cl × ι) ℂ) : Prop where
  realisable : RealisablePassage V W c
  unitary : c * cᴴ = 1 ∧ cᴴ * c = 1
  copyLabels : CheckerboardBlockProjections c
  copyColours : CheckerboardBlockProjections (secondProbeExchange c)
  unitLabels : ∀ x : ι, c *ᵥ (fun p : Cl × ι => if p.2 = x then (1 : ℂ) else 0) =
    fun p : ι × Cl => if p.1 = x then 1 else 0
  unitColours : ∀ J : Cl, c *ᵥ (fun p : Cl × ι => if p.1 = J then (1 : ℂ) else 0) =
    fun p : ι × Cl => if p.2 = J then 1 else 0

variable {Cl : Type} [Fintype Cl] [DecidableEq Cl] {period phasePeriod : ℕ}
  (wide : 2 ≤ period) (leftDivides : D.residuePalette.leftOrder ∣ period)
  (rightDivides : D.residuePalette.rightOrder ∣ period) (positive : 0 < q)
  (torsion : ∀ i j, D.presentation.block i j ^ period = 1) (had : (blockMatrix D).IsHadamard)
  (Q : SquareClasses (blockMatrix D) Cl)

include wide leftDivides rightDivides in
/-- **`c_u` is a realisable passage** of the wire of the square classes through the left colour wire. -/
theorem cuMat_realisable (phasePositive : 0 < phasePeriod) (dvd : phasePeriod ∣ period)
    (phaseTorsion : ∀ i j, D.presentation.block i j ^ phasePeriod = 1)
    (lc : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩ emb)
    (rc : CheckerboardEncoderControl D.residuePalette true (rightCarryColour q q) emb) {u : ℤ}
    (cop : u.natAbs.Coprime period) :
    RealisablePassage (classWire D wide leftDivides rightDivides positive torsion had Q) (controlWire D lc)
      (Q.cuMat u) := by
  have periodPositive : 0 < period := by omega
  have hf := realisablePassage_crossing' D positive lc rc periodPositive phasePositive dvd leftDivides rightDivides
    torsion phaseTorsion had (Nat.Coprime.coprime_dvd_right dvd cop)
  have hP := projD_bank D wide leftDivides rightDivides positive torsion had Q
  have pIn := D.neutralCodeMapBank_parallel hP (controlWire D lc).unit
  have pOut := D.neutralCodeMapBank_parallel (controlWire D lc).unit hP
  have s1 := D.neutralCodeMapBank_series
    (cIso (orderedProductChart_isometry _ _ (physicalPinChart_isometry _) (controlWire D lc).iso) _) pIn hf
  have s2 := D.neutralCodeMapBank_series
    (cIso (orderedProductChart_isometry _ _ (controlWire D lc).iso (physicalPinChart_isometry _)) _) s1 pOut
  have r := bank_rechart D s2 (Q.eD ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ Q.eD)
    (M := Q.cuMat u) (by
      rw [SquareClasses.cuMat]
      rw [show ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ Q.eD) * (((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ Q.eD)ᴴ *
          crossing (blockMatrix D) u * (Q.eD ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ))) *
          (Q.eD ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ))ᴴ =
          (((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ Q.eD) * ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ Q.eD)ᴴ) *
          crossing (blockMatrix D) u *
          ((Q.eD ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) * (Q.eD ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ))ᴴ) by
        simp only [Matrix.mul_assoc]]
      rw [kron_proj_left, kron_proj_right, Matrix.mul_assoc])
  rw [orderedProductChart_mul_kronecker, orderedProductChart_mul_kronecker] at r
  simp only [Matrix.mul_one] at r
  exact r

include wide leftDivides rightDivides in
/-- **Lemma 14.25(ii).** For every exponent `u` prime to the period, the projections `P^{(u)}_{zx}` commute with
the projection onto the wire `𝔻` of the square classes, and `c_u ∈ 𝒱`. -/
theorem labelWire_left (phasePositive : 0 < phasePeriod) (dvd : phasePeriod ∣ period)
    (phaseTorsion : ∀ i j, D.presentation.block i j ^ phasePeriod = 1)
    (lc : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩ emb)
    (rc : CheckerboardEncoderControl D.residuePalette true (rightCarryColour q q) emb)
    (chord : ChordRows (blockMatrix D) Q.clR) {u : ℤ} (cop : u.natAbs.Coprime period) :
    (∀ z x, Q.eD * Q.eDᴴ * Pab (blockMatrix D) u u z x = Pab (blockMatrix D) u u z x * (Q.eD * Q.eDᴴ)) ∧
    IsClassPassage D (classWire D wide leftDivides rightDivides positive torsion had Q) (controlWire D lc)
      (Q.cuMat u) := by
  have periodPositive : 0 < period := by omega
  have : Nonempty (Fin q) := ⟨⟨0, positive⟩⟩
  have roots : ∀ x y, blockMatrix D x y ^ period = 1 := fun x y => by
    simp only [blockMatrix, Matrix.of_apply]; rw [← map_pow, torsion, map_one]
  have hu := pw_isHadamard had periodPositive roots u cop
  exact ⟨fun z x => Q.Pu_commute_D had periodPositive roots chord u cop z x,
    ⟨cuMat_realisable D wide leftDivides rightDivides positive torsion had Q phasePositive dvd phaseTorsion lc rc cop,
      Q.cuMat_unitary periodPositive roots had chord u cop,
      Q.cuMat_labelBlocks periodPositive roots had chord u cop,
      Q.cuMat_colourBlocks periodPositive roots had chord u cop,
      Q.cuMat_unitLabels had u hu,
      Q.cuMat_unitColours periodPositive roots had chord u cop⟩⟩

end SymPlGH.Paper.StepsSquareClassWire
