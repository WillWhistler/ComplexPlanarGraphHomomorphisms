module

public import SymPlGH.Paper.Section14PlusSideChainMoves
public import SymPlGH.Paper.Section14PlusTextDiscClose

/-!
# The reader laws at the data of the summed terms of the expansion (Lemma 13.19, Lemma 13.25)

At the data of the summed terms with lifts of the expansion (`plusPTData`) the passages of the letters at their lifts
satisfy the product law, and the lifted readers are right-linear for the passage of their letter and commute with the
left action (`plusPTData_readerLaws`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Paper.MovingNames SymPlGH.Evaluation.Summation

/-- **A map twisted by the identity commutes with the left action.** -/
theorem denLeftComm_of_twistedBy_one {L' : PlanarCounting.Statement.ExactFieldPresentation} {R' : RecordDatum L'}
    (laws : R'.Laws) {V : Type} [Fintype V] [DecidableEq V] {M : Matrix (R'.Reg × V) (R'.Reg × V) L'.K}
    (h : R'.TwistedBy laws 1 M) : DenLeftComm laws M := by
  intro x
  have h' := h x
  rw [Matrix.one_mulVec] at h'
  exact h'.symm

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)

attribute [local instance] PTData.grp

/-- **The reader laws at the data of the summed terms of the expansion**: the passages of the lifted letters satisfy
the product law, and the lifted readers are right-linear for the passage of their letter at its lift and commute with
the left action. -/
theorem plusPTData_readerLaws : (plusPTData X R ex).ReaderLaws where
  passLeft l a := LiftedLetters.passLeft_passage _ (plusTD_laws X R ex) l a
  read_rightLin l a i := LiftedLetters.rightLin_liftedReader _ (plusTD_laws X R ex) _
    (fun l a => plusTD_readerCount_lifted X R ex (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (routePerm X) l a) l a i
  read_leftComm l a i := denLeftComm_of_twistedBy_one (plusTD_laws X R ex)
    (LiftedLetters.twistedBy_liftedReader _ (plusTD_laws X R ex) _
      (fun l a => plusTD_readerCount_lifted X R ex (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K) (routePerm X) l a) l a i)

end SymPlGH.Paper.Section14Record
