module

public import SymPlGH.Paper.Section13PrintedBLabelsPass
public import SymPlGH.Paper.Section13PrintedBRigidityCurrents

/-!
# Corollary 13.8 with its uniqueness clause, for a wire at any currents

`FramedProductData.labelWire_labelsPass_unique_currents`: Corollary 13.8 with the uniqueness
clause, for a wire `X` on a word with an arbitrary current vector. The copying tensor and the
vector `1` of `X` are realisable at those currents, and the passages of the label wire through `X`
are placed at the currents `(0, κ)` in and `(κ, 0)` out (Lemma 13.12 with the wire `B` at any
currents).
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

/-- **Corollary 13.8**, for a label wire closed under conjugation, in the setting of framed product
tables whose entries have a common period, with a coefficient field closed under complex
conjugation. Let the label wire `V` (on one leg, chart `J`, with its equality structure) be closed
under conjugation, with finitely many lines at four legs, and let it pass a wire `X` (on a word at
any currents `p'`) by a realisable passage `W.operator` that carries the vector `1` of `X` across.
Then for the least realisable expectation `E` of Theorem 13.6, with its split model `D` and the atom
`root` whose projection fixes `1`, the passage applied to both factors of `V ⊗ V` restricts, through
the atom chart, to a realisable passage `f` of the label wire of `V` through `X`, and the basis
vector of the label `root` passes unchanged. If `X` is a label wire (its copying tensor and vector
`1` realisable at its currents), the copying tensor and the vector `1` of the label wire of `V` are
realisable, and there are finitely many lines at four legs of the label wire, then `f` is the only
realisable unitary from the label wire of `V` tensor `X` to the tensor product in the other order
that carries the vector `1` of each of the two wires past every vector of the other and the basis
vector `e_root` past every vector of `X`; in particular it is the only realisable passage between
label wires (block projections, each block fixing the vector `1` of `X`) of the label wire of `V`
through `X` for which that vector passes unchanged. -/
theorem FramedProductData.labelWire_labelsPass_unique_currents [Nonempty X] (entryPeriod : ℕ)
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
    D₀.labelWire_labelsPass J entryPeriod positive periodic conjugation iso inhabited wire copy ones
      conjugate finite W
  refine ⟨E, actual, least, D, one, size, placedQ, root, line, ?_⟩
  intro T f
  obtain ⟨h1, h2, h3, h4⟩ := rest
  refine ⟨h1, h2, h3, h4, ?_⟩
  intro copyL onesL copyX onesX finiteL
  obtain ⟨Mi⟩ := D₀.exists_bankAdjointData entryPeriod positive periodic conjugation
  have bIso := D.uniformAtomChart_isometry root one (fun a => size a root)
  have jIso : (pair * D.uniformAtomChart root)ᴴ * (pair * D.uniformAtomChart root) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc pairᴴ,
      orderedProductChart_isometry J J iso iso, Matrix.one_mul, bIso]
  have fUnits := probeUnits_of_blocks h2 (restrictToAtoms_ones D root bIso W.operator wOnes)
  obtain ⟨Gf, sf, lf, rf⟩ := h4
  obtain ⟨Gc, sc, lc, rc⟩ := copyL
  obtain ⟨Go, so, lo, ro⟩ := onesL
  obtain ⟨Gx, sx, lx, rx⟩ := copyX
  obtain ⟨Gy, sy, ly, ry⟩ := onesX
  have : Nonempty (Fin D.blockCount) := ⟨root⟩
  let Uf : LabelWireRigidityCurrents.CurrentUnitaryPlacement D₀.residuePalette
      P₀.field.complexEmbedding word u' p' (pair * D.uniformAtomChart root) A₀.chart :=
    ⟨f, h2.unitary.1, h2.unitary.2, fUnits, Gf, sf, lf, rf⟩
  have unitaryUnique : ∀ g : Matrix (X × Fin D.blockCount) (Fin D.blockCount × X) ℂ,
      gᴴ * g = 1 → g * gᴴ = 1 → ProbeExchangeUnits g →
      g ∈ D₀.residuePalette.currentCodeMapBank (Fin.append word u') (Fin.append u' word)
        (Fin.append 0 p') (Fin.append p' 0)
        (orderedProductChart (pair * D.uniformAtomChart root) A₀.chart)
        (orderedProductChart A₀.chart (pair * D.uniformAtomChart root)) →
      (∀ x, g *ᵥ Pi.single (root, x) 1 = Pi.single (x, root) 1) → g = f := by
    intro g gIso gCoiso gUnits gMem gRoot
    obtain ⟨Gg, sg, lg, rg⟩ := gMem
    let Ug : LabelWireRigidityCurrents.CurrentUnitaryPlacement D₀.residuePalette
        P₀.field.complexEmbedding word u' p' (pair * D.uniformAtomChart root) A₀.chart :=
      ⟨g, gIso, gCoiso, gUnits, Gg, sg, lg, rg⟩
    exact ((Uf.eq_of_root_passes Ug jIso A₀.isometry Gc sc lc rc Go so lo ro Gx sx lx rx Gy sy ly ry
      Mi.mirror Mi.conj Mi.compatible Mi.edge Mi.left Mi.right finiteL root
      (mulVec_single_of_rootBlock root h3) gRoot).1).symm
  refine ⟨unitaryUnique, fun g gBlocks gOnes gMem gRoot => ?_⟩
  exact unitaryUnique g gBlocks.unitary.1 gBlocks.unitary.2 (probeUnits_of_blocks gBlocks gOnes) gMem
    (mulVec_single_of_rootBlock root gRoot)

end Framed

end SymPlGH.TwoSorted

