module

public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyIdsPair
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamLiftTwistL
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamLiftTwistR
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamExchSite
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamExchSiteR
public import SymPlGH.Evaluation.Odd.Fine.BaseWordTwistTransport
public import SymPlGH.Evaluation.Odd.Record.ExchangeTwistChase
public import SymPlGH.Evaluation.Frames.FrameBims
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCopy.Notation

/-!
# The identities of the probes carried along a slot exchange (Lemma 13.27 and Section 15)

Section 15 (the realized units of the probes), Lemma 13.27.

For a slot permutation `g` carrying the slot of a shore to that of a shore of the same sort, the transport of the
identity of the probe letter of the second shore is the `α_g`-conjugate of that of the first:

* `cellExch_slotR`, `cellExch_slotL`: the slot exchange of a position pair carries the slots of the cell to those of
  the pair;
* `bim_rangeProj_comp`: the range projection of an isometry followed by an isometry;
* `copyTransport_probe_twistL`, `copyTransport_probe_twistR`: **the slot action on the transports of the identities of
  the probes of the left and of the mirror shores** (`famRealTwistL`, `famRealTwistR`, `famCellWord_twist`,
  `rangeProj_conj`, `Fine.twist_wordTransport`);
* `copyBase_probe`, `probeBaseEquiv`, `copyTransport_probe_twistL'`, `copyTransport_probe_twistR'`: the same read on
  the coordinates of the base word of a probe of the cell;
* `copyTransport_id_obj`: the transport of the identity of a word read through an equality of words;
* `cellLiftSide_false`, `cellLiftSide_true`: the shores of a position pair.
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
open scoped Kronecker




namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.FExtY Notation.FSidesY Notation.FUnitY Notation.FVacY Notation.FRngY
  Notation.FAlphY Notation.FObjY Notation.FFixY Notation.FHutY Notation.FLawY Notation.AlphY Notation.ExtCY_2
  Notation.RngY Notation.CBaseY Notation.LObjY Notation.CTY Notation.FBWY Notation.BWY Notation.FWAY Notation.WAY
  Notation.UcY
/-- The slot exchange of a position pair carries the slot of the cell of sort `true` to that of the pair. -/
theorem cellExch_slotR (c : Fin (Y.M.outerFamily.slotCount Y.O.sort false) ×
    Fin (Y.M.outerFamily.slotCount Y.O.sort true)) :
    slotPerm Y.O.sort (cellExch Y c) (Y.M.outerFamily.slotAt Y.O.sort true Y.lastSlotR) =
      Y.M.outerFamily.slotAt Y.O.sort true c.2 := by
  rw [CodeFamily.slotPerm_slotAt]
  exact congrArg _ (Equiv.swap_apply_left _ _)

/-- The range projection of an isometry followed by a second isometry, from the realization of an identity. -/
theorem bim_rangeProj_comp {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {A B Z : BimCat F}
    (ι : A ⟶ B) (J : B ⟶ Z) :
    BimCat.bimMonoidalDagger.adjoint J ≫ (BimCat.bimMonoidalDagger.adjoint ι ≫ 𝟙 A ≫ ι) ≫ J =
      BimCat.bimMonoidalDagger.adjoint (ι ≫ J) ≫ (ι ≫ J) := by
  rw [BimCat.bimMonoidalDagger.adjoint_comp, Category.id_comp]
  simp only [Category.assoc]

/-- The slot exchange of a position pair carries the slot of the cell of sort `false` to that of the pair. -/
theorem cellExch_slotL (c : Fin (Y.M.outerFamily.slotCount Y.O.sort false) ×
    Fin (Y.M.outerFamily.slotCount Y.O.sort true)) :
    slotPerm Y.O.sort (cellExch Y c) (Y.M.outerFamily.slotAt Y.O.sort false Y.lastSlotL) =
      Y.M.outerFamily.slotAt Y.O.sort false c.1 := by
  rw [CodeFamily.slotPerm_slotAt]
  exact congrArg _ (Equiv.swap_apply_left _ _)

/-- **The base word of a probe of all the shores is that of a probe of the cell.** -/
theorem copyBase_probe
    (k : Fin (Y.M.outerFamily.slotCount Y.O.sort true) ⊕ Fin (Y.M.outerFamily.slotCount Y.O.sort false))
    (b : Bool) :
    copyBase Y (FreeMonoidalCategory.of (Sum.inr (Sum.inl k))) =
      (CBaseY) (FreeMonoidalCategory.of (Sum.inr (Sum.inl b))) :=
  (congrArg (fun T => (FBWY) ((FExtY).wordObj T)) (copyAlph_word_probe Y k)).trans
    ((copy_wordObj_base Y _).trans
      (congrArg (fun T => (BWY) ((ExtCY).wordObj T)) (cellAlph_word_probe Y b)).symm)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
