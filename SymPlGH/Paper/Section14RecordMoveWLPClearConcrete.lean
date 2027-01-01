module

public import SymPlGH.Paper.Section14RecordMoveWLPClearProof
public import SymPlGH.Paper.Section14RecordAssemblyConcrete
public import SymPlGH.Paper.Section14RecordKitGenClosure
public import SymPlGH.Paper.Section14RecordKitValues

/-!
# The clearing before the unshaded doubled leaf at the matrix of the datum (Lemma 14.11, Lemma 14.23)

The kit at the matrix of the datum reads its maps below their trees and its generated maps are closed, so the record
clearing before the unshaded doubled leaf has the properties the move needs (`concrete_wlpClearSpec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.Decision.Even.Exist SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute
open SymPlGH.Paper.Section14OpenUnmarked

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (rk : ℕ)

/-- **The clearing before the unshaded doubled leaf at the matrix of the datum** (Lemma 14.11, Lemma 14.23). -/
theorem concrete_wlpClearSpec :
    WLPClearSpec (concreteKt X) (recordKit X rk) (routeBlocks X).letters (routeBlocks X).decs (concretePM X)
      (fun s => (s.strip).clean₃ (concreteKt X)) :=
  wlpClearSpec_of (concreteKt X) (recordKit X rk) (routeBlocks X).letters (routeBlocks X).decs (concretePM X)
    (recordKit_detachedLocal X rk) (by rw [recordKit_dim X rk]; exact routeGen_mapClosure X (routeBlocks X).letters)

end Route

end SymPlGH.Paper.Section14Record
