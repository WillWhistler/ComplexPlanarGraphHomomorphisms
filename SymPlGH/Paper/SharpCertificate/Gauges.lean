module

public import SymPlGH.Decision.Even.Exist.SeedColumnData
public import SymPlGH.Even.Direct.RowLeftCarry

/-!
# The phases of the fine classes at half the period

The fine phases of both shores are ratios of squares of entries of the block. When the entries are roots of unity of
order dividing `2h`, their squares are roots of order dividing `h`, so the fine phases are `h`-th roots of unity
(`rightFinePhase_pow_half`, `leftFinePhase_pow_half`), and so is the gauge of the right shore
(`columnGauge_pow_half`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace SymPlGH.TwoSorted.FramedProductData

open SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.Envelope

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} (D : FramedProductData P R)
  {conjugate : D.presentation.field.K →+* D.presentation.field.K}

/-- **The fine phase of the right shore is an `h`-th root of unity** when the entries of the block are roots of unity
of order dividing `2h`. -/
theorem rightFinePhase_pow_half
    (fine : FieldReaderClassChart conjugate (rightPowerConjugateRows (P := D.presentation) conjugate 2) q)
    (positive : 0 < q) (h : ℕ) (torsion : ∀ i j, D.presentation.block i j ^ (2 * h) = 1) (x : Fin q) :
    fieldReaderPhase conjugate (rightPowerConjugateRows (P := D.presentation) conjugate 2) q x ^ h = 1 := by
  let anchor : Fin q := ⟨0, positive⟩
  have rowRoot (y : Fin q) : rightPowerConjugateRows (P := D.presentation) conjugate 2 y anchor ^ h = 1 := by
    unfold rightPowerConjugateRows
    rw [← map_pow, ← pow_mul, torsion, map_one]
  have phase := congrArg (fun u : D.presentation.field.K => u ^ h) (fine.row x anchor)
  rw [rowRoot, mul_pow, rowRoot, mul_one] at phase
  exact phase.symm

/-- **The fine phase of the left shore is an `h`-th root of unity** when the entries of the block are roots of unity
of order dividing `2h`. -/
theorem leftFinePhase_pow_half
    (fine : FieldReaderClassChart conjugate (leftPowerRows D.presentation 2) q)
    (positive : 0 < q) (h : ℕ) (torsion : ∀ i j, D.presentation.block i j ^ (2 * h) = 1) (x : Fin q) :
    fieldReaderPhase conjugate (leftPowerRows D.presentation 2) q x ^ h = 1 := by
  let anchor : Fin q := ⟨0, positive⟩
  have rowRoot (y : Fin q) : leftPowerRows D.presentation 2 y anchor ^ h = 1 := by
    unfold leftPowerRows
    rw [← pow_mul, torsion]
  have phase := congrArg (fun u : D.presentation.field.K => u ^ h) (fine.row x anchor)
  rw [rowRoot, mul_pow, rowRoot, mul_one] at phase
  exact phase.symm

end SymPlGH.TwoSorted.FramedProductData

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Record.Direct SymPlGH.TwoSorted

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (E : EvenTableLetters D DL DR C)

/-- **The gauge of the right shore is an `h`-th root of unity** when the phase period is `2h`. -/
theorem columnGauge_pow_half {h : ℕ} (hph : phasePeriod = 2 * h) (a : ℕ) : columnGauge E a ^ h = 1 := by
  unfold columnGauge
  split_ifs with ha
  · rw [inv_pow, ← map_pow, D.rightFinePhase_pow_half C.fine C.positive h (fun i j => hph ▸ C.phaseTorsion i j),
      map_one, inv_one]
  · exact one_pow _

end SymPlGH.Decision.Even.Exist
