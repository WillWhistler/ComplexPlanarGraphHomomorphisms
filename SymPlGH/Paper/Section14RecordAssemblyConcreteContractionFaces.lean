module

public import SymPlGH.Paper.Section14RecordAssemblyConcreteContraction
public import SymPlGH.Paper.Section14RecordMoveM2DenotesFaces

/-!
# The contraction at the matrix of the datum (Lemma 14.8, Lemma 14.23)

At the matrix of the datum the contraction is a move of the run (`concrete_contraction_move`): the record after the
move keeps the invariants of the run and its forms are sound (`concrete_contraction_run`), and it describes the cleaned
state after the move (`m2_denotes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked
open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {r : ℕ}

/-- **The contraction at the matrix of the datum** (Lemma 14.8 with Lemma 14.23). -/
theorem concrete_contraction_move (W : RouteWireSystem X) :
    MoveSpec D (recordKit X r) (concreteKt X) (routeBlocks X).letters (routeBlocks X).decs (concretePM X)
      .contraction (m2Op (concreteFormOps X r)) :=
  m2_moveSpec_of (D := D) (K := recordKit X r) (Kt := concreteKt X) (letters := (routeBlocks X).letters)
    (decs := (routeBlocks X).decs) (PM := concretePM X) (concreteFormOps X r) (kitLaws W (routeBlocks X))
    (concrete_contraction_run W)
    (m2_denotes (concreteFormOps X r) (concreteFormOps_rotInv X r) (kitLaws W (routeBlocks X))
      (recordKit_detachedLocal X r) (recordKit_dim X r)
      ⟨(kitLaws W (routeBlocks X)).magic, (kitLaws W (routeBlocks X)).mate⟩ (recordKit_mapClosure X r)
      (recordKit_bank_letters X r))

end Route

end SymPlGH.Paper.Section14Record
