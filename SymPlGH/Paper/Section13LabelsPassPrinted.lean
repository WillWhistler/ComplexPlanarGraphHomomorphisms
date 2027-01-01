module

public import SymPlGH.Paper.Section13LabelWireLabels
public import SymPlGH.Paper.Section13LabelsPassMatrices

@[expose] public section

/-!
# Corollary 13.8(a) as printed

For a label wire `V` closed under conjugation that passes a packet by a realisable passage `h`
(`W.operator`), the map `T = (h ⊗ 1)(1 ⊗ h)` carries the identity matrix and the matrix `𝟙𝟙^*`
across unchanged, respects the product of matrices (the second condition of (13.passage)) and
their adjoints, and satisfies (13.applied) `(1 ⊗ ev) T (Y ⊗ ξ) = h (Y 𝟙 ⊗ ξ)`; it restricts to a
realisable passage of the label wire of `V` through the packet, and `e_0` passes unchanged.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.CopyPartition Matrix SymPlGH.TwoSorted.MarkedRectangularOperator
  SymPlGH.Evaluation.Structural SymPlGH.Paper.LabelWireLabels SymPlGH.Paper.LabelsPassMatrices
open scoped Matrix Kronecker

variable {l r : ℕ} {I : Type} [Fintype I] [DecidableEq I] {side : Bool}
  (J : Matrix (Fin 1 → Fin l ⊕ Fin r) I ℂ)

local notation "pair" => orderedProductChart J J
local notation "word" => neutralChannelWord side
local notation "site" => (fun _ : Fin 1 => side)

variable {X : Type} [Fintype X] [DecidableEq X] {b' : ℕ} {u' : Fin b' → Bool}
variable {P₀ : Presentation l r} {R₀ : ResiduePalette P₀} (D₀ : FramedProductData P₀ R₀)
  {p' : Fin b' → D₀.residuePalette.PortCurrent}
  {A₀ : NativePacketCut D₀.residuePalette P₀.field.complexEmbedding u' p' X}

/-- **Corollary 13.8(a), as printed.** Let the label wire `V` (on one leg, chart `J`, with its
equality structure), closed under conjugation and with finitely many lines at four legs, pass a
packet `X` by a realisable passage `h = W.operator`, in the setting of framed product tables whose
entries have a common period. Then `T = (h ⊗ 1)(1 ⊗ h)`:
* carries the identity matrix and the matrix `𝟙𝟙^*` across unchanged;
* respects the product of matrices, in the sense of the second condition of (13.passage);
* respects adjoints: `S_{ζξ}(Y)^* = S_{ξζ}(Y^*)` for `S_{ζξ}(Y) = (ζ^* ⊗ 1) T (Y ⊗ ξ)`;
* satisfies `(1 ⊗ ev) T (Y ⊗ ξ) = h (Y 𝟙 ⊗ ξ)`, `ev` applying a matrix to `𝟙` (13.applied);
and, for the least realisable expectation `E` of Theorem 13.6 with its split model `D` and the
atom `root` whose projection fixes `1`, `T` restricts through the atom chart to a realisable
passage `f` of the label wire of `V` through `X` (its entries form a magic unitary), and the basis
vector `e_root` passes unchanged. -/
theorem corollary_13_8_printed [Nonempty X] (entryPeriod : ℕ)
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
    (W : LabelPacketPassage A₀ side J) :
    -- the identity matrix passes unchanged
    (∀ ξ : X → ℂ, successiveCablePassage W.operator W.operator *ᵥ matIn (1 : Matrix I I ℂ) ξ =
      matOut ξ 1) ∧
    -- the matrix `𝟙𝟙^*` passes unchanged
    (∀ ξ : X → ℂ, successiveCablePassage W.operator W.operator *ᵥ
        matIn (Matrix.of fun (_ _ : I) => (1 : ℂ)) ξ = matOut ξ (Matrix.of fun _ _ => 1)) ∧
    -- the product of matrices is respected (second condition of (13.passage))
    (∀ (Y Z : Matrix I I ℂ) (ξ : X → ℂ) (w : X) (x' z' : I),
      (successiveCablePassage W.operator W.operator *ᵥ matIn (Y * Z) ξ) (w, (x', z')) =
        ∑ u, ∑ y'', (successiveCablePassage W.operator W.operator *ᵥ
            matIn Y (Pi.single u 1)) (w, (x', y'')) *
          (successiveCablePassage W.operator W.operator *ᵥ matIn Z ξ) (u, (y'', z'))) ∧
    -- adjoints are respected
    (∀ (ζ ξ : X → ℂ) (Y : Matrix I I ℂ),
      (matrixSlice W.operator ζ ξ Y)ᴴ = matrixSlice W.operator ξ ζ Yᴴ) ∧
    -- (13.applied)
    (∀ (Y : Matrix I I ℂ) (ξ : X → ℂ) (w : X) (x' : I),
      ∑ z', (successiveCablePassage W.operator W.operator *ᵥ matIn Y ξ) (w, (x', z')) =
        (W.operator *ᵥ fun p : I × X => (Y *ᵥ fun _ => (1 : ℂ)) p.1 * ξ p.2) (w, x')) ∧
    -- the restriction to a passage of the label wire, through which `e_root` passes unchanged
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
              (orderedProductChart A₀.chart (pair * D.uniformAtomChart root)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := matrices_pass W.blocks
  exact ⟨h1, h2, h3, h4, h5, D₀.labelWire_labelsPass J entryPeriod positive periodic conjugation
    iso inhabited wire copy ones conjugate finite W⟩

end SymPlGH.TwoSorted
