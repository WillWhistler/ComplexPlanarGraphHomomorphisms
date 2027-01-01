module

public import SymPlGH.Paper.Section14StepsClassThroughSquares
public import SymPlGH.Paper.Section14StepsSquareClassRight

/-!
# The square classes pass a range of the squares (Lemma 14.24 (C), Step C, for `W^{(a)}`)

At a datum with Hadamard block `C` and square classes `Q`, for an exponent `a` with `a` and `a - 2` prime to
the period: the passage `R^{(a)}` of the right colour through the range of the squares `W^{(a)}`
commutes with the projection onto the wire `𝔻` of the square classes (Lemma 13.3, at finite type at
the right colour leg), and its compression `τ^{(a)} = (1 ⊗ e^*) R^{(a)} (e ⊗ 1)` (`squareTau`) is a
realisable unitary from `𝔻 ⊗ W` to `W ⊗ 𝔻` with `τ^{(a)}(e_J ⊗ e^{(-1)}_J) = e^{(-1)}_J ⊗ e_J`
((14.taumatched)); it does not depend on the passage `c ∈ 𝒱` under which `𝔻` is read (`squareTau_spec`).
Its blocks are orthogonal projections with sum `1` in every row and column, so `τ^{(a)}` respects the
copying tensor of `𝔻` (`squareTau_blocks`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option quotPrecheck false

namespace SymPlGH.Paper.StepsSquareClassWire

open Matrix SymPlGH.CopyPartition SymPlGH.Paper.StepsRuns SymPlGH.Paper.StepsFiveWire SymPlGH.Paper.StepsSquareRange
  SymPlGH.TwoSorted MarkedRectangularOperator SymPlGH.TwoSorted.FieldReaderCycle
  SymPlGH.Paper.StepsSquareClassRight SymPlGH.Paper.StepsClassThroughSquares SymPlGH.Evaluation.Frames
open scoped Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} (D : FramedProductData P R)

local notation "emb" => D.presentation.field.complexEmbedding
local notation "site[" s "]" => (fun _ : Fin 1 => s)
local notation "Hr" => physicalPinChart (singleHostNumbering (rightCarryColour q q))
local notation "Cur" => D.residuePalette.PortCurrent

variable {Cl : Type} [Fintype Cl] [DecidableEq Cl]

/-- **Recharting back**: a member at the charts `A E` and `B F` gives `F M E^*` at the charts `A`, `B`. -/
theorem cbank_unrechart {a b : ℕ} {I J I' J' : Type} [Fintype I] [Fintype J] [Fintype I'] [Fintype J']
    {u : Fin a → Bool} {v : Fin b → Bool} {p : Fin a → Cur} {p' : Fin b → Cur} {A : Matrix (Fin a → Fin q ⊕ Fin q) I ℂ}
    {B : Matrix (Fin b → Fin q ⊕ Fin q) J ℂ} (E : Matrix I I' ℂ) (F : Matrix J J' ℂ) {M : Matrix J' I' ℂ}
    (h : M ∈ D.residuePalette.currentCodeMapBank u v p p' (A * E) (B * F)) :
    F * M * Eᴴ ∈ D.residuePalette.currentCodeMapBank u v p p' A B := by
  obtain ⟨G, s, hs, tab⟩ := h
  refine ⟨G, s, hs, ?_⟩
  rw [tab, conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem eD_support (Q : SquareClasses (blockMatrix D) Cl) (y : Fin q) (J : Cl) (h : Q.eD y J ≠ 0) :
    Q.clR y = J := by
  by_contra hc
  exact h (by simp [SquareClasses.eD, hc])

theorem eD_ones (Q : SquareClasses (blockMatrix D) Cl) : (Q.eD * Q.eDᴴ) *ᵥ onesι = onesι := by
  have st_real : star Q.st = Q.st := by simp [SquareClasses.st, Complex.conj_ofReal]
  have col : Q.eDᴴ *ᵥ (onesι : Fin q → ℂ) = fun _ => Q.st := by
    funext J
    simp only [mulVec, dotProduct, conjTranspose_apply, SquareClasses.eD, Matrix.of_apply, onesι, mul_one,
      apply_ite star, star_inv₀, st_real, star_zero]
    rw [← Finset.sum_filter, Finset.sum_const, Q.fibR J, nsmul_eq_mul]
    rw [← Q.st_sq, pow_two, mul_assoc, mul_inv_cancel₀ Q.st_ne_zero, mul_one]
  rw [← mulVec_mulVec, col]
  funext y
  simp only [mulVec, dotProduct, SquareClasses.eD, Matrix.of_apply, onesι, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _), inv_mul_cancel₀ Q.st_ne_zero]

theorem Rsq_matched_single (Q : SquareClasses (blockMatrix D) Cl) [Nonempty (Fin q)] (a : ℤ)
    (matched : ∀ y, Matched (Q.Rsq a) (Q.qv y) y) (y yh : Fin q) :
    Q.Rsq a yh y *ᵥ Pi.single (Q.clR y) 1 = if yh = y then Pi.single (Q.clR y) 1 else 0 := by
  have h := matched y yh
  rw [Q.qv_eq, mulVec_smul] at h
  have hb : Q.β y ≠ 0 := by
    intro h0
    have := Q.β_unit y
    rw [h0, mul_zero] at this
    exact zero_ne_one this
  split_ifs at h ⊢ with hy
  · exact smul_right_injective _ hb h
  · exact smul_right_injective _ hb (show Q.β y • _ = Q.β y • (0 : Cl → ℂ) by rw [smul_zero]; exact h)

variable {period : ℕ} (wide : 2 ≤ period) (leftDivides : D.residuePalette.leftOrder ∣ period)
  (rightDivides : D.residuePalette.rightOrder ∣ period) (positive : 0 < q)
  (torsion : ∀ i j, D.presentation.block i j ^ period = 1) (had : (blockMatrix D).IsHadamard)
  (Q : SquareClasses (blockMatrix D) Cl)

/-- **The passage `τ^{(a)}` of the square classes through the range of the squares**:
`(1 ⊗ e^*) R^{(a)} (e ⊗ 1)`. -/
def squareTau (Q : SquareClasses (blockMatrix D) Cl) (a : ℤ) : Matrix (Cl × Cl) (Cl × Cl) ℂ :=
  tauOf (Q.Rsq a) Q.eD

include wide leftDivides rightDivides torsion had in
/-- **Step C for the range of the squares** (Lemma 14.24 (C)): at finite type at the right colour
leg, in and out, and for `a`, `a - 2` prime to the period, `R^{(a)}` commutes with the projection onto `𝔻`,
and `τ^{(a)}` is a realisable unitary passage of `𝔻` through `W^{(a)}` with
`τ^{(a)}(e_J ⊗ e^{(-1)}_J) = e^{(-1)}_J ⊗ e_J` (14.taumatched). -/
theorem squareTau_spec
    (lctrl : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩ emb)
    (rctrl : CheckerboardEncoderControl D.residuePalette true (rightCarryColour q q) emb)
    (chordR : ChordRows (blockMatrix D) Q.clR) (chordC : ChordCols (blockMatrix D) Q.clL) (a : ℤ)
    (cop : a.natAbs.Coprime period) (cop' : (a - 2).natAbs.Coprime period)
    (finite : (ResidueBoundaryGadget.rays D.residuePalette (operatorContour site[true] site[true])).Finite) :
    ((1 : Matrix Cl Cl ℂ) ⊗ₖ (Q.eD * Q.eDᴴ)) * blockPass (Q.Rsq a) =
        blockPass (Q.Rsq a) * ((Q.eD * Q.eDᴴ) ⊗ₖ (1 : Matrix Cl Cl ℂ)) ∧
      ((squareTau D Q a)ᴴ * squareTau D Q a = 1 ∧ squareTau D Q a * (squareTau D Q a)ᴴ = 1) ∧
      (∀ J, squareTau D Q a *ᵥ tensorVec (Pi.single J 1) (Pi.single J 1) = tensorVec (Pi.single J 1) (Pi.single J 1)) ∧
      RealisablePassageC (classWireC D wide leftDivides rightDivides positive torsion had Q)
        (squareWire D positive lctrl Q) (squareTau D Q a) := by
  have periodPositive : 0 < period := by omega
  have : Nonempty (Fin q) := ⟨⟨0, positive⟩⟩
  have : Nonempty Cl := ⟨Q.clR ⟨0, positive⟩⟩
  have : CharZero D.presentation.field.K := charZeroK D
  have roots : ∀ x y, blockMatrix D x y ^ period = 1 := fun x y => by
    simp only [blockMatrix, Matrix.of_apply]; rw [← map_pow, torsion, map_one]
  obtain ⟨-, -, -, hR, -, -, -, -, -, matched, -⟩ := Q.squareRange had periodPositive roots chordR chordC a cop cop'
  have mR := Rsq_matched_single D Q a matched
  have eR : passR D periodPositive Q a = blockPass (Q.Rsq a) := by
    ext ⟨w, yh⟩ ⟨y, w'⟩
    have := congrFun (congrFun (passR_block D positive periodPositive torsion Q a yh y) w) w'
    simpa [passageBlock, blockPass] using this
  have hP := passR_realisable D positive periodPositive leftDivides rightDivides torsion had lctrl rctrl Q a
  rw [eR] at hP
  have hPa := D.residuePalette.currentCodeMapBank_adjoint lctrl.mirror lctrl.edge lctrl.left lctrl.right
    lctrl.conjugate lctrl.compatible hP
  have hD := cbank_unrechart D Q.eD Q.eD (classWireC D wide leftDivides rightDivides positive torsion had Q).unit
  simp only [Matrix.mul_one] at hD
  let Mi : BankAdjointData D.residuePalette := ⟨lctrl.mirror, lctrl.edge, lctrl.left, lctrl.right, lctrl.conjugate,
    lctrl.compatible⟩
  have fin : FinitePowerRays (transportedProjection (blockPass (Q.Rsq a))ᴴ (Q.eD * Q.eDᴴ)) :=
    SymPlGH.Paper.Section15Steps.finitePowerRays_transportedProjection_of_passage Mi
      (squareWire D positive lctrl Q).iso (controlCWire D rctrl).iso (controlCWire D rctrl).iso finite hPa
      (squareWire D positive lctrl Q).unit hD
  have comm := pass_comm_classes hR Q.eD_iso (eD_ones D Q) Q.clR mR (eD_support D Q) fin
  refine ⟨comm, tauOf_unitary hR Q.eD_iso (eD_ones D Q) Q.clR mR (eD_support D Q) fin,
    tauOf_matched hR Q.clR mR (eD_support D Q) Q.eD_iso, ?_⟩
  -- realisability: `τ` is the recharting of `R^{(a)} (e e^* ⊗ 1)`
  have hPD := D.residuePalette.currentCodeMapBank_parallel hD (squareWire D positive lctrl Q).unit
  have hM := D.residuePalette.currentCodeMapBank_series
    (cIso (orderedProductChart_isometry _ _ (controlCWire D rctrl).iso (squareWire D positive lctrl Q).iso) _) hPD hP
  have key : ((1 : Matrix Cl Cl ℂ) ⊗ₖ Q.eD) * squareTau D Q a * (Q.eD ⊗ₖ (1 : Matrix Cl Cl ℂ))ᴴ =
      blockPass (Q.Rsq a) * ((Q.eD * Q.eDᴴ) ⊗ₖ (1 : Matrix Cl Cl ℂ)) := by
    unfold squareTau tauOf
    rw [conjTranspose_kronecker, conjTranspose_one]
    rw [show ((1 : Matrix Cl Cl ℂ) ⊗ₖ Q.eD) * (((1 : Matrix Cl Cl ℂ) ⊗ₖ Q.eDᴴ) * blockPass (Q.Rsq a) *
        (Q.eD ⊗ₖ (1 : Matrix Cl Cl ℂ))) * (Q.eDᴴ ⊗ₖ (1 : Matrix Cl Cl ℂ)) =
        (((1 : Matrix Cl Cl ℂ) ⊗ₖ Q.eD) * ((1 : Matrix Cl Cl ℂ) ⊗ₖ Q.eDᴴ)) * blockPass (Q.Rsq a) *
          ((Q.eD ⊗ₖ (1 : Matrix Cl Cl ℂ)) * (Q.eDᴴ ⊗ₖ (1 : Matrix Cl Cl ℂ))) by simp only [Matrix.mul_assoc],
      ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, comm, Matrix.mul_assoc,
      ← mul_kronecker_mul, (projE Q.eD_iso).idempotent, Matrix.mul_one]
  have hT := cbank_rechart D (by rw [← key] at hM; exact hM) (Q.eD ⊗ₖ (1 : Matrix Cl Cl ℂ))
    ((1 : Matrix Cl Cl ℂ) ⊗ₖ Q.eD) (M := squareTau D Q a) rfl
  simp only [orderedProductChart_mul_kronecker, Matrix.mul_one] at hT
  have c1 : orderedProductChart (controlCWire D rctrl).chart (squareWire D positive lctrl Q).chart *
      (Q.eD ⊗ₖ (1 : Matrix Cl Cl ℂ)) =
      orderedProductChart (classWireC D wide leftDivides rightDivides positive torsion had Q).chart
        (squareWire D positive lctrl Q).chart := by
    rw [orderedProductChart_mul_kronecker, Matrix.mul_one]
    rfl
  unfold RealisablePassageC
  rw [← c1]
  exact hT

include wide leftDivides rightDivides positive torsion had in
/-- **`τ^{(a)}` respects the copying tensor of `𝔻`** (Lemma 14.24 (C)): under the hypotheses of
`squareTau_spec`, the blocks `τ^{(a)}_{J'J}` are orthogonal projections with sum `1` in every row and
column. -/
theorem squareTau_blocks
    (lctrl : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩ emb)
    (rctrl : CheckerboardEncoderControl D.residuePalette true (rightCarryColour q q) emb)
    (chordR : ChordRows (blockMatrix D) Q.clR) (chordC : ChordCols (blockMatrix D) Q.clL) (a : ℤ)
    (cop : a.natAbs.Coprime period) (cop' : (a - 2).natAbs.Coprime period)
    (finite : (ResidueBoundaryGadget.rays D.residuePalette (operatorContour site[true] site[true])).Finite) :
    CheckerboardBlockProjections (squareTau D Q a) := by
  have periodPositive : 0 < period := by omega
  have : Nonempty (Fin q) := ⟨⟨0, positive⟩⟩
  have roots : ∀ x y, blockMatrix D x y ^ period = 1 := fun x y => by
    simp only [blockMatrix, Matrix.of_apply]; rw [← map_pow, torsion, map_one]
  obtain ⟨-, -, -, hR, -⟩ := Q.squareRange had periodPositive roots chordR chordC a cop cop'
  have comm := (squareTau_spec D wide leftDivides rightDivides positive torsion had Q lctrl rctrl chordR chordC a
    cop cop' finite).1
  have hE : ∀ y J, Q.eD y J = if Q.clR y = J then Q.st⁻¹ else 0 := fun _ _ => rfl
  have κreal : star Q.st⁻¹ = Q.st⁻¹ := by rw [star_inv₀, Q.star_st]
  have ht : Q.st⁻¹ * Q.st⁻¹ * (Q.t : ℂ) = 1 := by
    rw [← Q.st_sq]; field_simp [Q.st_ne_zero]
  exact tauOf_blocks hR Q.clR hE κreal Q.fibR ht comm

end SymPlGH.Paper.StepsSquareClassWire
