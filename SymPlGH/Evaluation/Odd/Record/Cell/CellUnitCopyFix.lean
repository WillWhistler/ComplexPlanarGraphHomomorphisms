module

public import SymPlGH.Evaluation.Odd.Record.UnitCopyOnePoints
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyMaps
public import SymPlGH.Evaluation.Odd.Record.Cell.CellRealize
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The transport of the identity of a word of the cell at a position pair fixes the unit copy there (Lemma 15.17)

Lemma 15.17 (the base change: the realization `F_B(U X)` at the last pair of slots), Lemma 13.27.

* `slotPerm_cellExch_pairSlots`: the slot exchange `cellExch x` moves the slots of the pair of the cell to the slots
  of `x`; `pairSlots_cellPair₀`: the pair of the cell is the pair of the last two slots;
* `cellTransport_unitCopyOne`: **for an actual endomorphism `g` of a word of the cell, the `α_x`-conjugate of its
  transport fixes the unit copy of a code at `x`** when the reading of `g` at the cell fixes the reading there of the
  isometry of the code (`kronConj_cmp_unitCopyOne`, with the member of `exists_cellTransport_whole`);
* `cellTransport_id_unitCopyOne`: in particular for the identity of the word.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open SymPlGH.OrderedCoordinateMatrix (ofEquiv)
open scoped Kronecker

namespace RNatCell

open SymPlGH.Evaluation.Odd.Codes

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.LObjY Notation.EActY Notation.CTY Notation.CBaseY Notation.CRY

/-- **The pair of the cell is the pair of the last two slots.** -/
theorem pairSlots_cellPair₀ :
    pairSlots S.outer Y.O (cellPair₀ Y) = (Fin.castSucc (Fin.last Y.O.n), Fin.last (Y.O.n + 1)) :=
  Prod.ext Y.lastSlotL_spec Y.lastSlotR_spec

/-- **The slot exchange of a position pair moves the slots of the pair of the cell to the slots of the pair.** -/
theorem slotPerm_cellExch_pairSlots (x : PositionPair S.outer Y.O) :
    slotPerm Y.O.sort (cellExch Y x) (pairSlots S.outer Y.O (cellPair₀ Y)).1 = (pairSlots S.outer Y.O x).1 ∧
      slotPerm Y.O.sort (cellExch Y x) (pairSlots S.outer Y.O (cellPair₀ Y)).2 = (pairSlots S.outer Y.O x).2 := by
  refine ⟨?_, ?_⟩
  · change slotPerm Y.O.sort (cellExch Y x) (S.outer.slotAt Y.O.sort false Y.lastSlotL) =
      S.outer.slotAt Y.O.sort false x.1
    rw [CodeFamily.slotPerm_slotAt]
    exact congrArg (S.outer.slotAt Y.O.sort false) (Equiv.swap_apply_left _ _)
  · change slotPerm Y.O.sort (cellExch Y x) (S.outer.slotAt Y.O.sort true Y.lastSlotR) =
      S.outer.slotAt Y.O.sort true x.2
    rw [CodeFamily.slotPerm_slotAt]
    exact congrArg (S.outer.slotAt Y.O.sort true) (Equiv.swap_apply_left _ _)

variable {τ : Type} [Fintype τ] [DecidableEq τ] (G : FrobCodeFamily τ) (Mx : FrobMixedCrossing S.outer.toFrob G)
  {I : τ → Type} [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)] (emb : ∀ t, Matrix (I t) (G.code t).H ℂ)
  (Sw : τ → FreeMonoidalCategory (Bool ⊕ (Bool ⊕ Bool)))
  (eI : ∀ t, I t ≃ (S.outer.X false × S.outer.X true) × Fine.wordTy (YB) ((CBaseY) (Sw t)))

include Mx in
/-- **The `α_x`-conjugate of the transport of an actual endomorphism of a word of the cell fixes the unit copy of a
code at `x`** (Lemma 15.17): when the reading of the endomorphism at the cell fixes the reading there of the isometry
of the code. -/
theorem cellTransport_unitCopyOne (t : τ) (x : PositionPair S.outer Y.O)
    {g : @Quiver.Hom (Detectors.Alpha.AWords (LObjY)) _ (Sw t) (Sw t)} (hg : g.hom ∈ (EActY).actual)
    (hf : (CRY) g * FrameChain.cellPairRead S.outer Y.O (ofEquiv (eI t) * emb t) =
      FrameChain.cellPairRead S.outer Y.O (ofEquiv (eI t) * emb t)) :
    kronConj (Y.O.res.α (cellExch Y x)) ((CTY) g) *
        FrameChain.unitCopyOne S.outer G Y.O emb (fun t => (CBaseY) (Sw t)) eI t x =
      FrameChain.unitCopyOne S.outer G Y.O emb (fun t => (CBaseY) (Sw t)) eI t x := by
  obtain ⟨Mb, -, hreg, hop, -, e⟩ := exists_cellTransport_whole Y hg
  have hs := slotPerm_cellExch_pairSlots Y x
  rw [e]
  exact FrameChain.kronConj_cmp_unitCopyOne S.outer G Mx Y.O emb (fun t => (CBaseY) (Sw t)) eI t x (cellPair₀ Y)
    (pairSlots_cellPair₀ Y) (cellExch Y x) hs.1 hs.2 Mb ((CRY) g) hreg hop hf

include Mx in
/-- **The transport of the identity of a word of the cell at a position pair fixes the unit copy of a code there**
(Lemma 15.17): when the reading of the identity at the cell fixes the reading there of the isometry of the code. -/
theorem cellTransport_id_unitCopyOne (t : τ) (x : PositionPair S.outer Y.O)
    (hf : (CRY) (@CategoryStruct.id (Detectors.Alpha.AWords (LObjY)) _ (Sw t)) *
        FrameChain.cellPairRead S.outer Y.O (ofEquiv (eI t) * emb t) =
      FrameChain.cellPairRead S.outer Y.O (ofEquiv (eI t) * emb t)) :
    kronConj (Y.O.res.α (cellExch Y x)) ((CTY) (@CategoryStruct.id (Detectors.Alpha.AWords (LObjY)) _ (Sw t))) *
        FrameChain.unitCopyOne S.outer G Y.O emb (fun t => (CBaseY) (Sw t)) eI t x =
      FrameChain.unitCopyOne S.outer G Y.O emb (fun t => (CBaseY) (Sw t)) eI t x :=
  cellTransport_unitCopyOne Y G Mx emb Sw eI t x ((EActY).id_mem _) hf

end RNatCell

end SymPlGH.Evaluation.Odd.Record
