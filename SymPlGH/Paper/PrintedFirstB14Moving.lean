module

public import SymPlGH.Paper.Section14MovingNamesPhi

/-!
# Lemma 14.54 as printed, as one theorem

* `lemma_14_54_printed`: Lemma 14.54 (moving names, (ML1) to (ML5)), the conjunction of the
  operation with its laws and the polynomial-time program for the witness set of (ML1).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.PrintedFirstB

/-! ### Lemma 14.54 -/

section MovingNames

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
open SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation
open SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute
open SymPlGH.Paper.MovingNames

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

/-- **Lemma 14.54 (Step 13: moving a name commutes with `φ`)**, as printed, at finite type (a cyclic presentation `Cp₀` of
finite raw type) and at every closed record of the run: there is a Mal'tsev operation `φ`
preserving the supports of the family, at which (ML2) to (ML5) hold, and at every closed record
(ML1) `Inv` is preserved with its witness set, and (ML3) holds for the lists named in it; and the
witness set of `Inv` is computed in polynomial time from the input by one program. -/
theorem lemma_14_54_printed (S : Section14Concrete X Cp) (Cp₀ : FramedCyclicPresentation D period)
    (finite : Cp₀.HasFiniteRawType) :
    (∃ φ, IsMalTsev φ ∧ PlusFamilyOp X (routeTyping X) (concExtra X) (le_refl _) φ ∧
      PlusListsAt X (routeTyping X) (concExtra X) φ ∧
      ∀ {x : Input D} {r : Record} {root : ℕ}, (S.pieces.run x).outcome = some (r, root) →
        Lemma1454AtOp X Cp r φ ∧ Lemma1454At X Cp r ∧ Lemma1454WordsAt X Cp r) ∧
    (∀ {q' : ℕ} (hq : (plusTDatum X (routeTyping X) (concExtra X)).slotWidth ≤ q')
      (op : Fin q' → Fin q' → Fin q' → Fin q'), type_of% (lemma_14_54_frameProgram X S hq op)) :=
  ⟨lemma_14_54_phi X S Cp₀ finite, fun hq op => lemma_14_54_frameProgram X S hq op⟩

end MovingNames

end SymPlGH.Paper.PrintedFirstB
