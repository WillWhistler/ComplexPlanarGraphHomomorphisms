module

public import SymPlGH.Paper.Section14CompositeDiscsWBMove
public import SymPlGH.Paper.Section14CompositeDiscsRotConcrete
public import SymPlGH.Paper.Section14RecordAssemblyConcreteMoves

/-!
# The discs at the unshaded bigon at the matrix of the datum (Theorem 14.10; Section 14.10, Lemma 14.43)

At the matrix of the datum the sides of the rotations are read from the first four nodes of each rotation
(`concreteCat_rotReadW`), and the kit has its laws, its white laws and its operations on forms that rotate inverses; so
the unshaded bigon checks the discs (`concrete_ub_moveSpecDisc`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute
open SymPlGH.Decision.Even.Open (OpenKit)

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (rk : ℕ) (leg : ℕ → ℕ → ℕ → Letter → CExpr (plusDataKit X (routeBlocks X) (routeBanks X)).R.signature)
  (dimE : ℕ → ℕ) (wk : ℕ → Word) (m : ℕ)

/-- **The unshaded bigon checks the discs** (Theorem 14.10 with Lemma 14.43), at the matrix of the datum. -/
theorem concrete_ub_moveSpecDisc (W : RouteWireSystem X) :
    MoveSpecDisc D (recordKit X rk) (concreteKt X) (routeBlocks X).letters (routeBlocks X).decs (concretePM X)
      (concreteCat X) dimE wk m leg (fun s b => (recordKit X rk).bank s ((recordKit X rk).wire b)) .unshadedBigon
      (ubOp (Record.wbClearRec (concreteFormOps X rk))
        (fun r₀ i => let v := Record.vacRec (concreteFormOps X rk) r₀ i;
          (Record.visitRec (concreteFormOps X rk) v i).mergeCloseRoot (concreteFormOps X rk) i (v.hasQ i))
        normRec) :=
  ubOp_moveSpecDisc_stages D (routeBanks X).vac (recordKit_detachedLocal X rk) (recordKit_bank_letters X rk)
    (concreteFormOps X rk) (concreteCat_rotReadW X rk dimE wk m leg) (kitLaws W (routeBlocks X))
    (kit_letters_dim_pos (routeBlocks X)) (whiteLaws (routeBanks X)) (concreteFormOps_rotInv X rk)
    ⟨(kitLaws W (routeBlocks X)).magic, (kitLaws W (routeBlocks X)).mate⟩ (recordKit_mapClosure X rk)
    (fun N _ => recordKit_base_vac X rk N)

end Route

end SymPlGH.Paper.Section14Composite
