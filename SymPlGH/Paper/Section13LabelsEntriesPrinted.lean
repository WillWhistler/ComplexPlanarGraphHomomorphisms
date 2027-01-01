module

public import SymPlGH.Paper.Section13LabelsEntries
public import SymPlGH.Paper.Section13LabelWireLabels

/-!
# Lemma 13.13 as printed: the passage of the labels by its entries on the other wire

Let `V` (labels `I`, chart `J`) be a label wire as in Corollary 13.8, and let `h = W.operator` be a
realisable passage of `V` through `X` between label wires: the entries of `h` on `X` and those of
`h^{-1} = h^*` on `V` are magic unitaries. Then the map of both legs `T = (h ⊗ 1)(1 ⊗ h)`, on all
matrices of `V` tensor `X`, is the inverse of the passage `f̃` that `h^{-1}` induces, and the
restriction of `T` to the algebra `𝒜` of Theorem 13.6 is the passage of the label wire of `V`
through `X` that Corollary 13.8(a) provides; it is the restriction of `f̃^{-1}`.

* `FramedProductData.labelWire_labelsEntries`: both assertions together, in the setting of
  `FramedProductData.labelWire_labelsPass`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.CopyPartition Matrix SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Evaluation.Structural
  SymPlGH.Paper.LabelWireLabels SymPlGH.Paper.LabelsEntries
open scoped Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I : Type} [Fintype I] [DecidableEq I] {side : Bool}
  (J : Matrix (Fin 1 → Fin l ⊕ Fin r) I ℂ)

section Framed

variable {X : Type} [Fintype X] [DecidableEq X] {b' : ℕ} {u' : Fin b' → Bool}
variable {P₀ : Presentation l r} {R₀ : ResiduePalette P₀} (D₀ : FramedProductData P₀ R₀)
  {p' : Fin b' → D₀.residuePalette.PortCurrent}
  {A₀ : NativePacketCut D₀.residuePalette P₀.field.complexEmbedding u' p' X}

/-- **Lemma 13.13 (the passage of the labels by its entries on the other wire).** Let the label wire
`V` (chart `J`) be as in Corollary 13.8, closed under conjugation with finitely many lines at four
legs, and let `h = W.operator` be a realisable passage of `V` through `X` between label wires, so
that the entries of `h^{-1} = h^*` on `V` are a magic unitary as well. Then:
* the map `T = (h ⊗ 1)(1 ⊗ h)`, on all matrices of `V` tensor `X`, is the inverse of the passage
  `f̃` that `h^{-1}` induces, of `X` through the matrices of `V`: `T = f̃^*`, `T f̃ = 1`, `f̃ T = 1`;
* for the least realisable expectation `E` of Theorem 13.6, its split model `D` and the atom `root`
  whose projection fixes `1`, the restriction `f` of `T` to the atoms is the passage of the label
  wire of `V` through `X` of Corollary 13.8(a) (with `T (B ⊗ 1) = (1 ⊗ B) f`, block projections,
  `e_root` passing unchanged, realisable), and `f` is the restriction of `f̃^{-1}`. -/
theorem FramedProductData.labelWire_labelsEntries [Nonempty X] (entryPeriod : ℕ)
    (positive : 0 < entryPeriod) (periodic : ∀ x y, D₀.presentation.block x y ^ entryPeriod = 1)
    (conjugation : ∃ conj : P₀.field.K →+* P₀.field.K,
      ∀ z, P₀.field.complexEmbedding (conj z) = star (P₀.field.complexEmbedding z))
    (iso : Jᴴ * J = 1) (inhabited : Nonempty I)
    (wire : (1 : Matrix I I ℂ) ∈
      D₀.residuePalette.currentCodeMapBank (fun _ : Fin 1 => side) (fun _ : Fin 1 => side) 0 0 J J)
    (copy : copyingTensor I ∈ D₀.residuePalette.currentCodeMapBank (fun _ : Fin 1 => side)
      (neutralChannelWord side) 0 0 J (orderedProductChart J J))
    (ones : (Matrix.of fun (_ : I) (_ : Unit) => (1 : ℂ)) ∈
      D₀.residuePalette.currentCodeMapBank Fin.elim0 (fun _ : Fin 1 => side) 0 0
        emptyPacketChart J)
    (conjugate : ∀ Y, Y ∈ D₀.residuePalette.currentCodeMapBank (neutralChannelWord side)
        (neutralChannelWord side) 0 0 (orderedProductChart J J) (orderedProductChart J J) →
      Y.map (starRingEnd ℂ) ∈ D₀.residuePalette.currentCodeMapBank (neutralChannelWord side)
        (neutralChannelWord side) 0 0 (orderedProductChart J J) (orderedProductChart J J))
    (finite : (ResidueBoundaryGadget.rays D₀.residuePalette
      (operatorContour (neutralChannelWord side) (neutralChannelWord side))).Finite)
    (W : LabelPacketPassage A₀ side J)
    (between : CheckerboardBlockProjections W.operatorᴴ) :
    (successiveCablePassage W.operator W.operator = (inducedPassage W.operatorᴴ)ᴴ ∧
      successiveCablePassage W.operator W.operator * inducedPassage W.operatorᴴ = 1 ∧
      inducedPassage W.operatorᴴ * successiveCablePassage W.operator W.operator = 1) ∧
    ∃ E, SupportedAnchoredExpectation (I := I) D₀.residuePalette (neutralChannelWord side) 0
        (orderedProductChart J J) E ∧
      (∀ A', SupportedAnchoredExpectation (I := I) D₀.residuePalette (neutralChannelWord side) 0
          (orderedProductChart J J) A' → E * A' = E ∧ A' * E = E) ∧
      ∃ D : SplitExpectationModel I E, (∀ a, D.multiplicity a = 1) ∧
        (∀ a b, D.size a = D.size b) ∧
        D.commutantChannel ∈ D₀.residuePalette.currentCodeMapBank (neutralChannelWord side)
          (neutralChannelWord side) 0 0 (orderedProductChart J J) (orderedProductChart J J) ∧
        ∃ root : Fin D.blockCount, (∀ a, D.codeAtom a *ᵥ (1 : I → ℂ) = if a = root then 1 else 0) ∧
          let T := successiveCablePassage W.operator W.operator
          let f := SymPlGH.Paper.LabelWirePasses.restrictToAtoms D root T
          (T * (D.uniformAtomChart root ⊗ₖ (1 : Matrix X X ℂ)) =
              ((1 : Matrix X X ℂ) ⊗ₖ D.uniformAtomChart root) * f ∧
            CheckerboardBlockProjections f ∧
            (∀ k, passageBlock f k root = if k = root then 1 else 0) ∧
            f ∈ D₀.residuePalette.currentCodeMapBank (Fin.append (neutralChannelWord side) u')
              (Fin.append u' (neutralChannelWord side)) (Fin.append 0 p') (Fin.append p' 0)
              (orderedProductChart (orderedProductChart J J * D.uniformAtomChart root) A₀.chart)
              (orderedProductChart A₀.chart (orderedProductChart J J * D.uniformAtomChart root))) ∧
            f = SymPlGH.Paper.LabelWirePasses.restrictToAtoms D root
              (inducedPassage W.operatorᴴ)ᴴ := by
  refine ⟨bothLegs_eq_inducedPassage_inverse W.blocks between, ?_⟩
  obtain ⟨E, hE, hmin, D, h1, h2, h3, root, hroot, hrest⟩ :=
    D₀.labelWire_labelsPass J entryPeriod positive periodic conjugation iso inhabited wire copy
      ones conjugate finite W
  exact ⟨E, hE, hmin, D, h1, h2, h3, root, hroot, hrest,
    restrict_inducedPassage_inverse W.blocks between D root⟩

end Framed

end SymPlGH.TwoSorted
