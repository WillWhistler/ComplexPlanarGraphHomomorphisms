module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLiftFamBoth
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyTransport
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyBase
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.LiftPairRealizedTr
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.LiftPairRangeTr
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCopy.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The transport of a map of words of the cell realized by a map of the joint family, in the chart of all the shores

Lemma 15.17 (the transported `X^c`, the base change), Lemma 15.16
(the realized passages of the words of two lifts, at named probes and lifts).

At the cell of a support pair (`RNatCell`):

* `extJ_famTr`: the isometries of the words in the wire of the joint family and of the cell into their base words
  agree along the equal readings and the equal base words;
* `cellTransport_of_famTr`: **a map of words of the cell whose realization agrees with a map of the words in the wire
  of the joint family has as cell transport the transport of that map in the chart of all the shores**, read on the
  coordinates of the cell (`copyWireEquiv`); `cellTransport_of_famTr_tensor` from crossing form;
* `famBoth_vac_pairRealPass_tr`, `famBoth_vac_pairRange_tr`: **the realized passages and ranges of the words of two
  vacuum lifts in the joint family of the lifts of the codes and the vacuum lifts are those in the family of the vacuum
  lifts**.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.Alpha SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker

section Generic

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  {L₁ L₂ : Type} {read₁ : L₁ → BimCat F} {read₂ : L₂ → BimCat F}
  {act₁ : ActualClass (ReadWords.dagger read₁ (BimCat.bimMonoidalDagger (F := F)))}
  {act₂ : ActualClass (ReadWords.dagger read₂ (BimCat.bimMonoidalDagger (F := F)))}
  (D₁ : ChainData (ReadWords.dagger read₁ (BimCat.bimMonoidalDagger (F := F))) act₁)
  (D₂ : ChainData (ReadWords.dagger read₂ (BimCat.bimMonoidalDagger (F := F))) act₂)
  (hL : ∀ b, SymPlGH.Decision.Spaces.Words.real read₁ (D₁.letter b) =
    SymPlGH.Decision.Spaces.Words.real read₂ (D₂.letter b))

/-- **A map of products of words of one chain datum agreeing with a map of the words of a second, read through the
comparisons of the words**, gives agreement of the map read on the concatenated words. -/
theorem append_conj_homTr (T T' S S' : List Bool)
    {l : D₁.wordObj T ⊗ D₁.wordObj T' ⟶ D₁.wordObj S ⊗ D₁.wordObj S'} {φ : D₂.wordObj (T ++ T') ⟶ D₂.wordObj (S ++ S')}
    (h : HomTr (congrArg₂ (· ⊗ ·) (wordReal_eq D₁ D₂ hL T) (wordReal_eq D₁ D₂ hL T'))
      (congrArg₂ (· ⊗ ·) (wordReal_eq D₁ D₂ hL S) (wordReal_eq D₁ D₂ hL S')) l.hom
      ((D₂.appendIso T T').inv ≫ φ ≫ (D₂.appendIso S S').hom).hom) :
    HomTr (wordReal_eq D₁ D₂ hL (T ++ T')) (wordReal_eq D₁ D₂ hL (S ++ S'))
      ((D₁.appendIso T T').hom ≫ l ≫ (D₁.appendIso S S').inv).hom φ.hom := by
  have h₂ := (appendHom_hom_tr D₁ D₂ hL T T').comp (h.comp (appendInv_hom_tr D₁ D₂ hL S S'))
  have e : (D₂.appendIso T T').hom ≫ ((D₂.appendIso T T').inv ≫ φ ≫ (D₂.appendIso S S').hom) ≫
      (D₂.appendIso S S').inv = φ := by
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]
  rw [← e]
  exact h₂

end Generic

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.ExtCY_2 Notation.EDagY Notation.AlphY Notation.RngY Notation.LObjY Notation.YB Notation.PcY
  Notation.FmY Notation.ActF Notation.c0Y Notation.ExtF Notation.SidesF Notation.FRealF Notation.LiftF_3 Notation.VacF
  Notation.BothF_3 Notation.FixB Notation.HutB Notation.LawB Notation.FB_3 Notation.hLY Notation.hWY Notation.FExtY
  Notation.FSidesY Notation.FUnitY Notation.FVacY Notation.FRngY Notation.FAlphY Notation.FObjY Notation.FFixY
  Notation.FHutY Notation.FLawY Notation.CBaseY Notation.CTY Notation.FBWY Notation.BWY Notation.FVF Notation.passcY

set_option hygiene false in
local notation "rdY" => (Words.real (Fine.letterRead Y.O.res (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (PcY)
  (passcY)))

open scoped Notation.TrWY

/-! ### The isometries of the words in the wire into their base words -/

/-- The isometries of a letter of the wire of the joint family and of the cell into their base words agree along
the equal readings and base words. -/
theorem extJ_famTr_letter (b : Bool) :
    HomTr ((hLY) b) (congrArg (rdY) (copy_letter_base Y b))
      (ReadWords.extJ (fun a => ((FRngY) a).j) ((ExtF).letter b))
      (ReadWords.extJ (fun a => ((RngY) a).j) ((ExtCY).letter b)) :=
  HomTr.of_heq _ _ (by cases b <;> exact HEq.rfl)

/-- **The isometries of a word in the wire of the joint family and of the cell into their base words agree** along
the equal readings (`wordReal_eq`) and the equal base words (`copy_wordObj_base`). -/
theorem extJ_famTr (T : List Bool) :
    HomTr ((hWY) T) (congrArg (rdY) (copy_wordObj_base Y T))
      (ReadWords.extJ (fun a => ((FRngY) a).j) ((ExtF).wordObj T))
      (ReadWords.extJ (fun a => ((RngY) a).j) ((ExtCY).wordObj T)) := by
  induction T with
  | nil => exact HomTr.of_heq _ _ HEq.rfl
  | cons b T ih => exact HomTr.tensor (Y.extJ_famTr_letter b) ih

/-- The transports to the base words of two maps of the words in the wire of the joint family and of the cell that
agree along the equal readings agree along the equal base words. -/
theorem extHom_famTr {T₁ T₂ : List Bool} (f : (ExtF).wordObj T₁ ⟶ (ExtF).wordObj T₂)
    (φ : (ExtCY).wordObj T₁ ⟶ (ExtCY).wordObj T₂) (h : HomTr ((hWY) T₁) ((hWY) T₂) f.hom φ.hom) :
    HomTr (congrArg (rdY) (copy_wordObj_base Y T₁)) (congrArg (rdY) (copy_wordObj_base Y T₂))
      (ReadWords.extHom (fun a => ((FRngY) a).j) f).hom (ReadWords.extHom (fun a => ((RngY) a).j) φ).hom :=
  (HomTr.adj (Y.extJ_famTr T₁)).comp (h.comp (Y.extJ_famTr T₂))

/-- The matrices of the transports between the openings of two maps of base words that agree along equalities of
the base words, read through the casts of the coordinates. -/
theorem mat_wordTransport_famTr {w₁ w₂ v₁ v₂ : Word (ShoreCharged ⊕ Bool)} (hw : w₁ = w₂) (hv : v₁ = v₂)
    {f₁ : rdY w₁ ⟶ rdY v₁} {f₂ : rdY w₂ ⟶ rdY v₂} (h : HomTr (congrArg (rdY) hw) (congrArg (rdY) hv) f₁ f₂) :
    (BimCat.mat (TrWY f₂) : Matrix (Fin Y.O.k × Fine.wordTy (YB) v₂) (Fin Y.O.k × Fine.wordTy (YB) w₂) ℂ) =
      (BimCat.mat (TrWY f₁) : Matrix (Fin Y.O.k × Fine.wordTy (YB) v₁) (Fin Y.O.k × Fine.wordTy (YB) w₁) ℂ).submatrix
        ((Equiv.refl (Fin Y.O.k)).prodCongr (Equiv.cast (congrArg (Fine.wordTy (YB)) hv)).symm)
        ((Equiv.refl (Fin Y.O.k)).prodCongr (Equiv.cast (congrArg (Fine.wordTy (YB)) hw)).symm) := by
  subst hw hv
  rw [HomTr.eq h]
  rfl

/-! ### The cell transport in the chart of all the shores -/

/-- **The coordinates of the base word of a word in the wire of the cell as those of the joint family.** -/
def copyWireEquiv (T : List Bool) :
    Fine.wordTy (YB) ((BWY) ((ExtCY).wordObj T)) ≃ Fine.wordTy (YB) ((FBWY) ((FExtY).wordObj T)) :=
  Equiv.cast (congrArg (Fine.wordTy (YB)) (copy_wordObj_base Y T).symm)

/-- **A map of words of the cell whose realization agrees with a map of the words in the wire of the joint family
has as cell transport the transport of that map in the chart of all the shores**, read on the coordinates of the
cell (Lemma 15.17 at the pair of the cell). -/
theorem cellTransport_of_famTr {U V : Detectors.Alpha.AWords (LObjY)} (g : U ⟶ V)
    (f : (ExtF).wordObj ((AlphY).rword U) ⟶ (ExtF).wordObj ((AlphY).rword V))
    (h : HomTr ((hWY) ((AlphY).rword U)) ((hWY) ((AlphY).rword V)) f.hom ((AlphY).realize g.hom).hom) :
    (CTY) g = (copyTransportE Y f).submatrix
      ((Equiv.refl (Fin Y.O.k)).prodCongr (Y.copyWireEquiv ((AlphY).rword V)))
      ((Equiv.refl (Fin Y.O.k)).prodCongr (Y.copyWireEquiv ((AlphY).rword U))) :=
  Y.mat_wordTransport_famTr (copy_wordObj_base Y ((AlphY).rword U)) (copy_wordObj_base Y ((AlphY).rword V))
    (Y.extHom_famTr f ((AlphY).realize g.hom) h)

/-- **The cell transport of a crossing of two words of the cell whose realization agrees with a crossing of the
words in the wire of the joint family** (the form of `slotConj_of_fam_list`): the transport, in the chart of all the
shores, of the crossing read through the comparisons of the words. -/
theorem cellTransport_of_famTr_tensor {U V : Detectors.Alpha.AWords (LObjY)}
    (g : @Quiver.Hom (Detectors.Alpha.AWords (LObjY)) _ (FreeMonoidalCategory.tensor U V)
      (FreeMonoidalCategory.tensor V U))
    (l : (ExtF).wordObj ((AlphY).rword U) ⊗ (ExtF).wordObj ((AlphY).rword V) ⟶
      (ExtF).wordObj ((AlphY).rword V) ⊗ (ExtF).wordObj ((AlphY).rword U))
    (h : HomTr (congrArg₂ (· ⊗ ·) ((hWY) ((AlphY).rword U)) ((hWY) ((AlphY).rword V)))
      (congrArg₂ (· ⊗ ·) ((hWY) ((AlphY).rword V)) ((hWY) ((AlphY).rword U))) l.hom
      (((ExtCY).appendIso ((AlphY).rword U) ((AlphY).rword V)).inv ≫
        (AlphY).realize (U := FreeMonoidalCategory.tensor U V) (V := FreeMonoidalCategory.tensor V U) g.hom ≫
        ((ExtCY).appendIso ((AlphY).rword V) ((AlphY).rword U)).hom).hom) :
    (CTY) g = (copyTransportE Y (((ExtF).appendIso ((AlphY).rword U) ((AlphY).rword V)).hom ≫ l ≫
        ((ExtF).appendIso ((AlphY).rword V) ((AlphY).rword U)).inv)).submatrix
      ((Equiv.refl (Fin Y.O.k)).prodCongr (Y.copyWireEquiv ((AlphY).rword V ++ (AlphY).rword U)))
      ((Equiv.refl (Fin Y.O.k)).prodCongr (Y.copyWireEquiv ((AlphY).rword U ++ (AlphY).rword V))) := by
  have a := append_conj_homTr (ExtF) (ExtCY) (hLY) ((AlphY).rword U) ((AlphY).rword V) ((AlphY).rword V)
    ((AlphY).rword U) h
  exact Y.cellTransport_of_famTr g _ a

open scoped Notation.FEWY

/-! ### The words of two vacuum lifts in the two families -/

set_option maxHeartbeats 400000 in
/-- The realization words of two vacuum lifts in the joint family and in the family of the vacuum lifts agree. -/
theorem famBoth_vac_rword_eq (ka kb : Fin (FmY).hR ⊕ Fin (FmY).hL) :
    type_of% ((liftPair_rword_eq (D := ExtF) (S := SidesF) (side := Sum.elim id id) (fun k => ((FRealF) k).toReal)
          (fun k => ((FRealF) k).retract) (BothF) (fun k => ((FRealF) k).unit_retract) (FixB) (HutB) (LawB)
          (a := .inr ka) (b := .inr kb) (Xa := (VacF) ka) (Xb := (VacF) kb) rfl rfl HEq.rfl HEq.rfl).trans
        (liftPair_rword_eq (D := FExtY) (S := FSidesY) (side := id) (fun k => ((FUnitY) k).toReal)
          (fun k => ((FUnitY) k).retract) (FVacY) (fun k => ((FUnitY) k).unit_retract) (FFixY) (FHutY) (FLawY)
          (a := ka) (b := kb) (Xa := (FVacY) ka) (Xb := (FVacY) kb) rfl rfl HEq.rfl HEq.rfl).symm) :=
  (liftPair_rword_eq (D := ExtF) (S := SidesF) (side := Sum.elim id id) (fun k => ((FRealF) k).toReal)
          (fun k => ((FRealF) k).retract) (BothF) (fun k => ((FRealF) k).unit_retract) (FixB) (HutB) (LawB)
          (a := .inr ka) (b := .inr kb) (Xa := (VacF) ka) (Xb := (VacF) kb) rfl rfl HEq.rfl HEq.rfl).trans
        (liftPair_rword_eq (D := FExtY) (S := FSidesY) (side := id) (fun k => ((FUnitY) k).toReal)
          (fun k => ((FUnitY) k).retract) (FVacY) (fun k => ((FUnitY) k).unit_retract) (FFixY) (FHutY) (FLawY)
          (a := ka) (b := kb) (Xa := (FVacY) ka) (Xb := (FVacY) kb) rfl rfl HEq.rfl HEq.rfl).symm

set_option maxHeartbeats 400000 in
/-- **The realized passage of the word of two vacuum lifts in the joint family of the lifts of the codes and the
vacuum lifts is that in the family of the vacuum lifts** (Section 15), along the equal realization words:
both are the cable of the passages of the powers of the probes cut by the projections of the lifts
(`liftPair_realPass_tr`). -/
theorem famBoth_vac_pairRealPass_tr (ka kb : Fin (FmY).hR ⊕ Fin (FmY).hL) (T : List Bool) :
    HomTr (congrArg (fun l => (ExtF).wordObj l ⊗ (ExtF).wordObj T)
        (Y.famBoth_vac_rword_eq ka kb))
      (congrArg (fun l => (ExtF).wordObj T ⊗ (ExtF).wordObj l)
        (Y.famBoth_vac_rword_eq ka kb))
      ((FB).pairRealPass (.inr ka) (.inr kb) T) ((FVF).pairRealPass ka kb T) :=
  (liftPair_realPass_tr (D := ExtF) (S := SidesF) (side := Sum.elim id id) (fun k => ((FRealF) k).toReal)
    (fun k => ((FRealF) k).retract) (BothF) (fun k => ((FRealF) k).unit_retract) (FixB) (HutB) (LawB)
    (.inr ka) (.inr kb) T (Xa := (VacF) ka) (Xb := (VacF) kb) rfl rfl HEq.rfl HEq.rfl).trans'
  (liftPair_realPass_tr (D := FExtY) (S := FSidesY) (side := id) (fun k => ((FUnitY) k).toReal)
    (fun k => ((FUnitY) k).retract) (FVacY) (fun k => ((FUnitY) k).unit_retract) (FFixY) (FHutY) (FLawY)
    ka kb T (Xa := (FVacY) ka) (Xb := (FVacY) kb) rfl rfl HEq.rfl HEq.rfl).symm

set_option maxHeartbeats 400000 in
/-- **The range of the realized word of two vacuum lifts in the joint family is that in the family of the vacuum
lifts** (`liftPair_range_tr`). -/
theorem famBoth_vac_pairRange_tr (ka kb : Fin (FmY).hR ⊕ Fin (FmY).hL) :
    HomTr (congrArg (ExtF).wordObj
        (Y.famBoth_vac_rword_eq ka kb))
      (congrArg (ExtF).wordObj
        (Y.famBoth_vac_rword_eq ka kb))
      ((FB).pairRange (.inr ka) (.inr kb)) ((FVF).pairRange ka kb) :=
  (liftPair_range_tr (D := ExtF) (S := SidesF) (side := Sum.elim id id) (fun k => ((FRealF) k).toReal)
    (fun k => ((FRealF) k).retract) (BothF) (fun k => ((FRealF) k).unit_retract) (FixB) (HutB) (LawB)
    (.inr ka) (.inr kb) (Xa := (VacF) ka) (Xb := (VacF) kb) rfl rfl HEq.rfl HEq.rfl).trans'
  (liftPair_range_tr (D := FExtY) (S := FSidesY) (side := id) (fun k => ((FUnitY) k).toReal)
    (fun k => ((FUnitY) k).retract) (FVacY) (fun k => ((FUnitY) k).unit_retract) (FFixY) (FHutY) (FLawY)
    ka kb (Xa := (FVacY) ka) (Xb := (FVacY) kb) rfl rfl HEq.rfl HEq.rfl).symm

end RNatCell

end SymPlGH.Evaluation.Odd.Record
