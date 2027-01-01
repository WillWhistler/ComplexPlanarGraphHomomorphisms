module

public import SymPlGH.Paper.Section13LabelsPassPrinted
public import SymPlGH.Paper.Section13LabelsPassSideAlgebra

@[expose] public section

/-!
# Corollary 13.8(a) as printed, for the colour wire of a side

Corollary 13.8 is stated for the colour wire of a side and for a label wire as in Theorem 13.6.
The colour wire of a side (`controlWire`, from an encoder control of the side) meets the
hypotheses of Theorem 13.6 on its chart: it is an isometric chart closed under conjugation (the
conjugation of the exact field is part of the control), its identity, its copying map and the
vector `𝟙` are realisable, and conjugation preserves the realisable maps of its matrices. So
Corollary 13.8(a) for a label wire applies to it, with the finitely many lines at four legs of
the colour wire as the only hypothesis beyond the setting.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.CopyPartition Matrix SymPlGH.TwoSorted.MarkedRectangularOperator
  SymPlGH.Evaluation.Structural SymPlGH.Paper.LabelWireLabels SymPlGH.Paper.LabelsPassMatrices
  SymPlGH.Paper.StepsFiveWire
open scoped Matrix Kronecker

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} (D : FramedProductData P R)
variable {side : Bool} {colour : Fin q ↪ Fin q ⊕ Fin q}
  (c : CheckerboardEncoderControl D.residuePalette side colour D.presentation.field.complexEmbedding)

local notation "word" => neutralChannelWord side

variable {X : Type} [Fintype X] [DecidableEq X] {b' : ℕ} {u' : Fin b' → Bool}
  {p' : Fin b' → D.residuePalette.PortCurrent}
  {A₀ : NativePacketCut D.residuePalette P.field.complexEmbedding u' p' X}

/-- **Corollary 13.8(a), as printed, for the colour wire of a side.** Let the colour wire `V` of a
side (from an encoder control `c` of the side), with finitely many lines at four legs, pass a
packet `X` by a realisable passage `h = W.operator`, in the setting of framed product tables
whose entries have a common period. Then `T = (h ⊗ 1)(1 ⊗ h)`:
* carries the identity matrix and the matrix `𝟙𝟙^*` across unchanged;
* respects the product of matrices, in the sense of the second condition of (13.passage);
* respects adjoints: `S_{ζξ}(Y)^* = S_{ξζ}(Y^*)` for `S_{ζξ}(Y) = (ζ^* ⊗ 1) T (Y ⊗ ξ)`;
* satisfies `(1 ⊗ ev) T (Y ⊗ ξ) = h (Y 𝟙 ⊗ ξ)`, `ev` applying a matrix to `𝟙` (13.applied);
and, for the least realisable expectation `E` of Theorem 13.6 with its split model `D` and the
atom `root` whose projection fixes `1`, `T` restricts through the atom chart to a realisable
passage `f` of the label wire of `V` through `X` (its entries form a magic unitary), and the basis
vector `e_root` passes unchanged. -/
theorem corollary_13_8_printed_colourWire [Nonempty (Fin q)] [Nonempty X] (entryPeriod : ℕ)
    (positive : 0 < entryPeriod) (periodic : ∀ x y, D.presentation.block x y ^ entryPeriod = 1)
    (finite : FiniteAt D word)
    (W : LabelPacketPassage A₀ side (controlWire D c).chart) :
    -- the identity matrix passes unchanged
    (∀ ξ : X → ℂ, successiveCablePassage W.operator W.operator *ᵥ
        matIn (1 : Matrix (Fin q) (Fin q) ℂ) ξ = matOut ξ 1) ∧
    -- the matrix `𝟙𝟙^*` passes unchanged
    (∀ ξ : X → ℂ, successiveCablePassage W.operator W.operator *ᵥ
        matIn (Matrix.of fun (_ _ : Fin q) => (1 : ℂ)) ξ = matOut ξ (Matrix.of fun _ _ => 1)) ∧
    -- the product of matrices is respected (second condition of (13.passage))
    (∀ (Y Z : Matrix (Fin q) (Fin q) ℂ) (ξ : X → ℂ) (w : X) (x' z' : Fin q),
      (successiveCablePassage W.operator W.operator *ᵥ matIn (Y * Z) ξ) (w, (x', z')) =
        ∑ u, ∑ y'', (successiveCablePassage W.operator W.operator *ᵥ
            matIn Y (Pi.single u 1)) (w, (x', y'')) *
          (successiveCablePassage W.operator W.operator *ᵥ matIn Z ξ) (u, (y'', z'))) ∧
    -- adjoints are respected
    (∀ (ζ ξ : X → ℂ) (Y : Matrix (Fin q) (Fin q) ℂ),
      (matrixSlice W.operator ζ ξ Y)ᴴ = matrixSlice W.operator ξ ζ Yᴴ) ∧
    -- (13.applied)
    (∀ (Y : Matrix (Fin q) (Fin q) ℂ) (ξ : X → ℂ) (w : X) (x' : Fin q),
      ∑ z', (successiveCablePassage W.operator W.operator *ᵥ matIn Y ξ) (w, (x', z')) =
        (W.operator *ᵥ fun p : Fin q × X => (Y *ᵥ fun _ => (1 : ℂ)) p.1 * ξ p.2) (w, x')) ∧
    -- the restriction to a passage of the label wire, through which `e_root` passes unchanged
    ∃ E, SupportedAnchoredExpectation (I := Fin q) D.residuePalette word 0
        (orderedProductChart (controlWire D c).chart (controlWire D c).chart) E ∧
      (∀ A', SupportedAnchoredExpectation (I := Fin q) D.residuePalette word 0
          (orderedProductChart (controlWire D c).chart (controlWire D c).chart) A' →
        E * A' = E ∧ A' * E = E) ∧
      ∃ Dm : SplitExpectationModel (Fin q) E, (∀ a, Dm.multiplicity a = 1) ∧
        (∀ a b, Dm.size a = Dm.size b) ∧
        Dm.commutantChannel ∈ D.residuePalette.currentCodeMapBank word word 0 0
          (orderedProductChart (controlWire D c).chart (controlWire D c).chart)
          (orderedProductChart (controlWire D c).chart (controlWire D c).chart) ∧
        ∃ root : Fin Dm.blockCount,
          (∀ a, Dm.codeAtom a *ᵥ (1 : Fin q → ℂ) = if a = root then 1 else 0) ∧
          let T := successiveCablePassage W.operator W.operator
          let f := SymPlGH.Paper.LabelWirePasses.restrictToAtoms Dm root T
          T * (Dm.uniformAtomChart root ⊗ₖ (1 : Matrix X X ℂ)) =
              ((1 : Matrix X X ℂ) ⊗ₖ Dm.uniformAtomChart root) * f ∧
            CheckerboardBlockProjections f ∧
            (∀ k, passageBlock f k root = if k = root then 1 else 0) ∧
            f ∈ D.residuePalette.currentCodeMapBank (Fin.append word u') (Fin.append u' word)
              (Fin.append 0 p') (Fin.append p' 0)
              (orderedProductChart
                ((orderedProductChart (controlWire D c).chart (controlWire D c).chart) * Dm.uniformAtomChart root) A₀.chart)
              (orderedProductChart A₀.chart
                ((orderedProductChart (controlWire D c).chart (controlWire D c).chart) * Dm.uniformAtomChart root)) :=
  corollary_13_8_printed (controlWire D c).chart D entryPeriod positive periodic ⟨c.conjugate, c.compatible⟩
    (controlWire D c).iso inferInstance (controlWire_wire_current D c) (controlWire_copy_current D c)
    (controlWire_ones_current D c) (controlWire_conjugate_current D c) finite W

end SymPlGH.TwoSorted
