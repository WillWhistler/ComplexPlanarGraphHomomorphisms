module

public import SymPlGH.Paper.Section13PrintedBLabelsPassCurrents

/-!
# Corollary 13.8(b): the restriction is a passage between label wires

`FramedProductData.labelWire_labelsPass_betweenLabelWires`: when the wire `X` passed is a label
wire and the passage of the colours is a passage between label wires, the restricted passage of the
label wire of `V` through `X` is a passage between label wires, with no finiteness hypothesis at four
legs of the label wire; that finiteness is asked only for the uniqueness.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.CopyPartition Matrix SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Evaluation.Structural
  SymPlGH.Paper.LabelWireLabels SymPlGH.Paper.LabelWirePasses SymPlGH.TwoSorted.LabelWireRigidity
open SymPlGH.ChannelProjection (entries)
open scoped Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I : Type} [Fintype I] [DecidableEq I] {side : Bool}
  (J : Matrix (Fin 1 → Fin l ⊕ Fin r) I ℂ)

local notation "pair" => orderedProductChart J J
local notation "word" => neutralChannelWord side
local notation "site" => (fun _ : Fin 1 => side)

section Framed

variable {X : Type} [Fintype X] [DecidableEq X] {b' : ℕ} {u' : Fin b' → Bool}
variable {P₀ : Presentation l r} {R₀ : ResiduePalette P₀} (D₀ : FramedProductData P₀ R₀)
  {p' : Fin b' → D₀.residuePalette.PortCurrent}
  {A₀ : NativePacketCut D₀.residuePalette P₀.field.complexEmbedding u' p' X}

/-- **Corollary 13.8(b) as printed**, for a label wire closed under conjugation (setting of
`FramedProductData.labelWire_labelsPass_unique_currents`). Let `X` be a label wire on a word at any
currents, and let the passage `W.operator` be a passage between label wires (each of its blocks fixes
the vector `1` of `X`). Then the restriction `f` of the passage of both factors is a passage between
label wires: each block of `f` fixes the vector `1` of `X`, and `f` carries both vectors `1` across;
this needs no finiteness at four legs of the label wire of `V`. If moreover the label wire of `V`
has its equality structure realisable and finitely many lines at four legs, `f` is the only
realisable unitary that carries both vectors `1` across and has `f (e_root ⊗ x) = x ⊗ e_root`, and
in particular the only realisable passage between label wires for which `e_root` passes
unchanged. -/
theorem FramedProductData.labelWire_labelsPass_betweenLabelWires [Nonempty X] (entryPeriod : ℕ)
    (positive : 0 < entryPeriod) (periodic : ∀ x y, D₀.presentation.block x y ^ entryPeriod = 1)
    (conjugation : ∃ conj : P₀.field.K →+* P₀.field.K,
      ∀ z, P₀.field.complexEmbedding (conj z) = star (P₀.field.complexEmbedding z))
    (iso : Jᴴ * J = 1) (inhabited : Nonempty I)
    (wire : (1 : Matrix I I ℂ) ∈ D₀.residuePalette.currentCodeMapBank site site 0 0 J J)
    (copy : copyingTensor I ∈ D₀.residuePalette.currentCodeMapBank site word 0 0 J pair)
    (ones : (Matrix.of fun (_ : I) (_ : Unit) => (1 : ℂ)) ∈
      D₀.residuePalette.currentCodeMapBank Fin.elim0 site 0 0 emptyPacketChart J)
    (conjugate : ∀ Y, Y ∈ D₀.residuePalette.currentCodeMapBank word word 0 0 pair pair →
      Y.map (starRingEnd ℂ) ∈ D₀.residuePalette.currentCodeMapBank word word 0 0 pair pair)
    (finite : (ResidueBoundaryGadget.rays D₀.residuePalette (operatorContour word word)).Finite)
    (W : LabelPacketPassage A₀ side J)
    (wOnes : ∀ k i, passageBlock W.operator k i *ᵥ (1 : X → ℂ) = if k = i then 1 else 0) :
    ∃ E, SupportedAnchoredExpectation (I := I) D₀.residuePalette word 0 pair E ∧
      (∀ A', SupportedAnchoredExpectation (I := I) D₀.residuePalette word 0 pair A' →
        E * A' = E ∧ A' * E = E) ∧
      ∃ D : SplitExpectationModel I E, (∀ a, D.multiplicity a = 1) ∧
        (∀ a b, D.size a = D.size b) ∧
        D.commutantChannel ∈ D₀.residuePalette.currentCodeMapBank word word 0 0 pair pair ∧
        ∃ root : Fin D.blockCount, (∀ a, D.codeAtom a *ᵥ (1 : I → ℂ) = if a = root then 1 else 0) ∧
          let T := successiveCablePassage W.operator W.operator
          let f := SymPlGH.Paper.LabelWirePasses.restrictToAtoms D root T
          T * (D.uniformAtomChart root ⊗ₖ (1 : Matrix X X ℂ)) =
              ((1 : Matrix X X ℂ) ⊗ₖ D.uniformAtomChart root) * f ∧
            CheckerboardBlockProjections f ∧
            (∀ k, passageBlock f k root = if k = root then 1 else 0) ∧
            f ∈ D₀.residuePalette.currentCodeMapBank (Fin.append word u') (Fin.append u' word)
              (Fin.append 0 p') (Fin.append p' 0)
              (orderedProductChart (pair * D.uniformAtomChart root) A₀.chart)
              (orderedProductChart A₀.chart (pair * D.uniformAtomChart root)) ∧
            -- the restriction is a passage between label wires: each block fixes the vector `1` of
            -- `X`, and it carries both vectors `1` across
            (∀ k i, passageBlock f k i *ᵥ (1 : X → ℂ) = if k = i then 1 else 0) ∧
            ProbeExchangeUnits f ∧
            -- uniqueness: with the equality structures of the label wire and of `X`, and finitely
            -- many lines at four legs of the label wire
            (coordinateCopy (C := Fin D.blockCount) ∈ D₀.residuePalette.currentCodeMapBank word
                (Fin.append word word) 0 0 (pair * D.uniformAtomChart root)
                (orderedProductChart (pair * D.uniformAtomChart root) (pair * D.uniformAtomChart root)) →
              onesColumn (Fin D.blockCount) ∈ D₀.residuePalette.currentCodeMapBank Fin.elim0 word 0 0
                emptyPacketChart (pair * D.uniformAtomChart root) →
              coordinateCopy (C := X) ∈ D₀.residuePalette.currentCodeMapBank u' (Fin.append u' u') p'
                (Fin.append p' p') A₀.chart (orderedProductChart A₀.chart A₀.chart) →
              onesColumn X ∈ D₀.residuePalette.currentCodeMapBank Fin.elim0 u' 0 p' emptyPacketChart
                A₀.chart →
              (ResidueBoundaryGadget.rays D₀.residuePalette
                (operatorContour (Fin.append word word) (Fin.append word word))).Finite →
              -- the only realisable unitary carrying both vectors `1` across and `e_root` past `X`
              (∀ g : Matrix (X × Fin D.blockCount) (Fin D.blockCount × X) ℂ,
                gᴴ * g = 1 → g * gᴴ = 1 → ProbeExchangeUnits g →
                g ∈ D₀.residuePalette.currentCodeMapBank (Fin.append word u') (Fin.append u' word)
                  (Fin.append 0 p') (Fin.append p' 0)
                  (orderedProductChart (pair * D.uniformAtomChart root) A₀.chart)
                  (orderedProductChart A₀.chart (pair * D.uniformAtomChart root)) →
                (∀ x, g *ᵥ Pi.single (root, x) 1 = Pi.single (x, root) 1) → g = f) ∧
              -- in particular the only realisable passage between label wires with `e_root`
              -- passing unchanged
              (∀ g : Matrix (X × Fin D.blockCount) (Fin D.blockCount × X) ℂ,
                CheckerboardBlockProjections g →
                (∀ k i, passageBlock g k i *ᵥ (1 : X → ℂ) = if k = i then 1 else 0) →
                g ∈ D₀.residuePalette.currentCodeMapBank (Fin.append word u') (Fin.append u' word)
                  (Fin.append 0 p') (Fin.append p' 0)
                  (orderedProductChart (pair * D.uniformAtomChart root) A₀.chart)
                  (orderedProductChart A₀.chart (pair * D.uniformAtomChart root)) →
                (∀ k, passageBlock g k root = if k = root then 1 else 0) → g = f)) := by
  obtain ⟨E, actual, least, D, one, size, placedQ, root, line, rest⟩ :=
    D₀.labelWire_labelsPass_unique_currents J entryPeriod positive periodic conjugation iso inhabited
      wire copy ones conjugate finite W wOnes
  refine ⟨E, actual, least, D, one, size, placedQ, root, line, ?_⟩
  intro T f
  obtain ⟨h1, h2, h3, h4, h5⟩ := rest
  have bIso := D.uniformAtomChart_isometry root one (fun a => size a root)
  have fOnes := restrictToAtoms_ones D root bIso W.operator wOnes
  exact ⟨h1, h2, h3, h4, fOnes, probeUnits_of_blocks h2 fOnes, h5⟩

end Framed

end SymPlGH.TwoSorted
