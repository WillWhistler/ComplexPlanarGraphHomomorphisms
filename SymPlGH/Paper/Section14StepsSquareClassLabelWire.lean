module

public import SymPlGH.Paper.Section14StepsSquareClassRight
public import SymPlGH.Paper.Section14StepsSquareRangeChord

/-!
# The wire of the square classes is a label wire which both colours pass (Lemma 14.25)

Lemma 14.25 (Step A) at finite type alone: finitely many lines at two neutral terminals of either side, and at the
boundary of the matrices of `𝕎`. The chord tests on the rows and on the columns that the clauses (ii) and (iii) use
follow from the finiteness at the terminals (`chordRows_of_finite`, `chordCols_of_finite`).

* `labelWire_left_of_finite`: **(ii)** at finite type;
* `labelWire_right_of_finite`: **(iii)** at finite type;
* `labelWire_squareClasses`: **Lemma 14.25**, the clauses (i), (ii) and (iii) together.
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

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} (D : FramedProductData P R)

local notation "emb" => D.presentation.field.complexEmbedding
local notation "site[" s "]" => (fun _ : Fin 1 => s)
local notation "Hr" => physicalPinChart (singleHostNumbering (rightCarryColour q q))

variable {Cl : Type} [Fintype Cl] [DecidableEq Cl] {period : ℕ}
  (wide : 2 ≤ period) (leftDivides : D.residuePalette.leftOrder ∣ period)
  (rightDivides : D.residuePalette.rightOrder ∣ period) (positive : 0 < q)
  (torsion : ∀ i j, D.presentation.block i j ^ period = 1) (had : (blockMatrix D).IsHadamard)
  (Q : SquareClasses (blockMatrix D) Cl)

include torsion in
theorem blockMatrix_roots_of_torsion : ∀ x y, blockMatrix D x y ^ period = 1 := fun x y => by
  simp only [blockMatrix, Matrix.of_apply]; rw [← map_pow, torsion, map_one]

include wide leftDivides rightDivides in
/-- **Lemma 14.25(ii) at finite type**: at finitely many lines at two neutral terminals of the left side, for every
exponent `u` prime to the period the projections `P^{(u)}_{zx}` commute with the projection onto `𝔻`, and
`c_u ∈ 𝒱`. -/
theorem labelWire_left_of_finite
    (lc : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩ emb)
    (rc : CheckerboardEncoderControl D.residuePalette true (rightCarryColour q q) emb)
    (finiteRows : (ResidueBoundaryGadget.rays D.residuePalette (fun _ : Fin 2 => false)).Finite)
    {u : ℤ} (cop : u.natAbs.Coprime period) :
    (∀ z x, Q.eD * Q.eDᴴ * Pab (blockMatrix D) u u z x = Pab (blockMatrix D) u u z x * (Q.eD * Q.eDᴴ)) ∧
    IsClassPassage D (classWire D wide leftDivides rightDivides positive torsion had Q) (controlWire D lc)
      (Q.cuMat u) :=
  labelWire_left D wide leftDivides rightDivides positive torsion had Q (by omega) dvd_rfl torsion lc rc
    (chordRows_of_finite D Q had (by omega) (blockMatrix_roots_of_torsion D torsion) leftDivides rightDivides finiteRows) cop

include wide leftDivides rightDivides torsion had in
/-- **Lemma 14.25(iii) at finite type**: at finitely many lines at two neutral terminals of the right side and at
the boundary of the matrices of `𝕎`, the `R^𝔻_{ŷy}` are the blocks of a realisable passage `R^𝔻` of the right
colour through `𝔻`, an array of orthogonal projections with sum `1` in every row and column, with (14.gmatched),
`R^𝔻_{ŷy} ∑_J e_J = [ŷ = y] ∑_J e_J` and (14.gprod), and the inverse `c'` of `R^𝔻` is in `𝒱`. -/
theorem labelWire_right_of_finite
    (lctrl : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩ emb)
    (rctrl : CheckerboardEncoderControl D.residuePalette true (rightCarryColour q q) emb)
    (finiteCols : (ResidueBoundaryGadget.rays D.residuePalette (fun _ : Fin 2 => true)).Finite)
    (finite : (ResidueBoundaryGadget.rays D.residuePalette
      (operatorContour (squareWire D positive lctrl Q).matrices.word (squareWire D positive lctrl Q).matrices.word)).Finite) :
    (∀ yh y, passageBlock (RDmat D Q) yh y = SymPlGH.Paper.StepsSquareClassRight.RD (Q.Rsq 1) yh y) ∧
    RealisablePassageC (controlCWire D rctrl) (classWireC D wide leftDivides rightDivides positive torsion had Q)
      (RDmat D Q) ∧
    PassageArray (SymPlGH.Paper.StepsSquareClassRight.RD (Q.Rsq 1)) ∧
    (∀ yh y, SymPlGH.Paper.StepsSquareClassRight.RD (Q.Rsq 1) yh y *ᵥ Pi.single (Q.clR y) 1 =
      if yh = y then Pi.single (Q.clR y) 1 else 0) ∧
    (∀ yh y, SymPlGH.Paper.StepsSquareClassRight.RD (Q.Rsq 1) yh y *ᵥ (fun _ => (1 : ℂ)) =
      if yh = y then (fun _ : Cl => (1 : ℂ)) else fun _ => 0) ∧
    (∀ yh y (ψ χ : Cl → ℂ), SymPlGH.Paper.StepsSquareClassRight.RD (Q.Rsq 1) yh y *ᵥ (ψ * χ) =
      ∑ y', (SymPlGH.Paper.StepsSquareClassRight.RD (Q.Rsq 1) y' y *ᵥ ψ) *
        (SymPlGH.Paper.StepsSquareClassRight.RD (Q.Rsq 1) yh y' *ᵥ χ)) ∧
    IsClassPassage D (classWire D wide leftDivides rightDivides positive torsion had Q) (controlWire D rctrl)
      (RDmat D Q)ᴴ :=
  labelWire_right D wide leftDivides rightDivides positive torsion had Q lctrl rctrl
    (chordCols_of_finite D Q had (by omega) (blockMatrix_roots_of_torsion D torsion) leftDivides rightDivides finiteCols) finite

include wide leftDivides rightDivides torsion had in
/-- **Lemma 14.25 (Step A): the wire of the square classes is a label wire which both colours pass.** Let the
datum have finite type: finitely many lines at two neutral terminals of either side and at the boundary of the
matrices of `𝕎`.
(i) The wire `𝔻` of the square classes, with the basis `e_J`, is a label wire: the projection onto it, its
copying tensor `e_J ↦ e_J ⊗ e_J` and the vector `∑_J e_J` are realisable.
(ii) For every exponent `u` prime to the period the projections `P^{(u)}_{zx}` commute with the projection onto
`𝔻`, and `c_u ∈ 𝒱`.
(iii) The operators `R^𝔻_{ŷy} = θ^* R̂_{ŷy} θ` are the blocks of a realisable passage of the right colour
through `𝔻`, a realisable array of orthogonal projections of `𝔻` with sum `I` in every row and column, with
`R^𝔻_{ŷy} e_{j(y)} = [ŷ = y] e_{j(y)}` and `R^𝔻_{ŷy} ∑_J e_J = [ŷ = y] ∑_J e_J`, which respects the entrywise
product; the inverse `c'` of the unitary with these entries is a passage of `𝔻` through the right colour wire
between label wires, `c' ∈ 𝒱`. -/
theorem labelWire_squareClasses
    (lc : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩ emb)
    (rc : CheckerboardEncoderControl D.residuePalette true (rightCarryColour q q) emb)
    (finiteRays : ∀ side : Bool, (ResidueBoundaryGadget.rays D.residuePalette (fun _ : Fin 2 => side)).Finite)
    (finite : (ResidueBoundaryGadget.rays D.residuePalette
      (operatorContour (squareWire D positive lc Q).matrices.word (squareWire D positive lc Q).matrices.word)).Finite) :
    -- (i)
    (Q.eD * Q.eDᴴ ∈ D.neutralCodeMapBank site[true] site[true] Hr Hr ∧
      Realisable (classWire D wide leftDivides rightDivides positive torsion had Q)
        ((classWire D wide leftDivides rightDivides positive torsion had Q).prodWire
          (classWire D wide leftDivides rightDivides positive torsion had Q)) (coordinateCopy (C := Cl)) ∧
      (Matrix.of fun (_ : Cl) (_ : Unit) => (1 : ℂ)) ∈ D.neutralCodeMapBank (Fin.elim0 : Fin 0 → Bool) site[true]
        emptyPacketChart (classWire D wide leftDivides rightDivides positive torsion had Q).chart) ∧
    -- (ii)
    (∀ u : ℤ, u.natAbs.Coprime period →
      (∀ z x, Q.eD * Q.eDᴴ * Pab (blockMatrix D) u u z x = Pab (blockMatrix D) u u z x * (Q.eD * Q.eDᴴ)) ∧
      IsClassPassage D (classWire D wide leftDivides rightDivides positive torsion had Q) (controlWire D lc)
        (Q.cuMat u)) ∧
    -- (iii)
    ((∀ yh y, passageBlock (RDmat D Q) yh y = SymPlGH.Paper.StepsSquareClassRight.RD (Q.Rsq 1) yh y) ∧
      RealisablePassageC (controlCWire D rc) (classWireC D wide leftDivides rightDivides positive torsion had Q)
        (RDmat D Q) ∧
      PassageArray (SymPlGH.Paper.StepsSquareClassRight.RD (Q.Rsq 1)) ∧
      (∀ yh y, SymPlGH.Paper.StepsSquareClassRight.RD (Q.Rsq 1) yh y *ᵥ Pi.single (Q.clR y) 1 =
        if yh = y then Pi.single (Q.clR y) 1 else 0) ∧
      (∀ yh y, SymPlGH.Paper.StepsSquareClassRight.RD (Q.Rsq 1) yh y *ᵥ (fun _ => (1 : ℂ)) =
        if yh = y then (fun _ : Cl => (1 : ℂ)) else fun _ => 0) ∧
      (∀ yh y (ψ χ : Cl → ℂ), SymPlGH.Paper.StepsSquareClassRight.RD (Q.Rsq 1) yh y *ᵥ (ψ * χ) =
        ∑ y', (SymPlGH.Paper.StepsSquareClassRight.RD (Q.Rsq 1) y' y *ᵥ ψ) *
          (SymPlGH.Paper.StepsSquareClassRight.RD (Q.Rsq 1) yh y' *ᵥ χ)) ∧
      IsClassPassage D (classWire D wide leftDivides rightDivides positive torsion had Q) (controlWire D rc)
        (RDmat D Q)ᴴ) :=
  ⟨⟨projD_bank D wide leftDivides rightDivides positive torsion had Q,
      classWire_copy D wide leftDivides rightDivides positive torsion had Q rc,
      classWire_unit D wide leftDivides rightDivides positive torsion had Q rc⟩,
    fun _ cop => labelWire_left_of_finite D wide leftDivides rightDivides positive torsion had Q lc rc
      (finiteRays false) cop,
    labelWire_right_of_finite D wide leftDivides rightDivides positive torsion had Q lc rc (finiteRays true) finite⟩


end SymPlGH.Paper.StepsSquareClassWire
