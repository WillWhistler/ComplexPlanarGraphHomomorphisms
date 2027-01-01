module

public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostWholeFam
public import SymPlGH.Evaluation.Odd.Record.FamBothPairTwist
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamVacTwistL
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamVacTwistR
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellHost.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The double crossing of the uncut host with its slot conjugates (Lemmas 15.17 and 15.16)

Lemmas 15.17, 15.16 and 13.27.

For a slot permutation the vacuum lifts of the family at the image slots of the cell give maps of the reading at the
pair carried by the twisted unitaries to the projection and the crossing of the uncut host (`hostWholeRange_twist`,
`hostWholePass_twist`, `twCarried_of_fam`), which are its slot conjugates (`eq_of_openedTr`); the double crossing
holds in the family (`pairRealPass_symm`, `famBothLifts_symm`), hence for the uncut host (`hostWhole_double`). This is
`HostLiftCore` for the uncut host (`wholeHostLiftCore`, at every cell `rnatHostLiftCore`), and the two-pair symmetry of
its carried projection and crossing (`wholeHost_twoPairSymm`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker

namespace RNatCell

without_info_trees
variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

without_info_trees
open scoped Notation.ExtCY

without_info_trees
open scoped Notation.AlphY_2

without_info_trees
open scoped Notation.RY_2

without_info_trees
open scoped Notation.HostY_3

without_info_trees
open scoped Notation.FmY_2

without_info_trees
open scoped Notation.ActF_2

without_info_trees
open scoped Notation.c0Y_2

without_info_trees
open scoped Notation.ExtF_2

without_info_trees
open scoped Notation.SidesF_2

without_info_trees
open scoped Notation.FRealF_2

without_info_trees
open scoped Notation.LiftF_4

without_info_trees
open scoped Notation.VacF_2

without_info_trees
open scoped Notation.BothF_4

without_info_trees
open scoped Notation.FixB_2

without_info_trees
open scoped Notation.HutB_2

without_info_trees
open scoped Notation.LawB_2

without_info_trees
open scoped Notation.FB_4

without_info_trees
open scoped Notation.hLY_2

without_info_trees
open scoped Notation.hWY_2

without_info_trees
open scoped Notation.EDagF

without_info_trees
set_option hygiene false in
local macro "RWF" T:term:max : term =>
  `(SymPlGH.Decision.Spaces.Words.real (ReadWords.extRead (ActF) (FmY).toShores.read)
    ((ExtF).wordObj $T))

without_info_trees
open scoped Notation.WR

without_info_trees
open scoped Notation.rH_2

without_info_trees
open scoped Notation.PH

without_info_trees
open scoped Notation.XH

without_info_trees
open scoped Notation.xa

without_info_trees
open scoped Notation.xb

/-! ### The slot conjugates and the double crossing -/

without_info_trees
/-- The double crossing in tensor form gives it in the form of whiskerings. -/
theorem _root_.SymPlGH.Evaluation.Odd.Record.doubleCross_whisker {Cc : Type*} [Category Cc] [MonoidalCategory Cc]
    {X Y : Cc} (p : X ⟶ X) (q : Y ⟶ Y) (u : X ⊗ Y ⟶ Y ⊗ X) (l : Y ⊗ X ⟶ X ⊗ Y)
    (h : (p ⊗ₘ q) ≫ u ≫ (q ⊗ₘ p) ≫ l ≫ (p ⊗ₘ q) = p ⊗ₘ q) :
    ((X ◁ q) ≫ (p ▷ Y)) ≫ u ≫ ((Y ◁ p) ≫ (q ▷ X)) ≫ l ≫ ((X ◁ q) ≫ (p ▷ Y)) = (X ◁ q) ≫ (p ▷ Y) := by
  simpa only [MonoidalCategory.tensorHom_def'] using h

without_info_trees
/-- A map conjugated by a map intertwined by unitaries, and by its adjoint, is intertwined when the map is. -/
theorem _root_.SymPlGH.Evaluation.Odd.Record.mat_conj_intertwine {m n : Type*} [Fintype m] [Fintype n]
    {U₂ : Matrix m m ℂ} {Uₜ : Matrix n n ℂ} {A : Matrix m n ℂ} {Ad : Matrix n m ℂ} {Q Q' : Matrix n n ℂ}
    (hA : U₂ * A = A * Uₜ) (hAd : Uₜ * Ad = Ad * U₂) (hQ : Uₜ * Q = Q' * Uₜ) :
    U₂ * ((A * Q) * Ad) = ((A * Q') * Ad) * U₂ := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hA, Matrix.mul_assoc A Uₜ Q, hQ, ← Matrix.mul_assoc A Q' Uₜ,
    Matrix.mul_assoc (A * Q') Uₜ Ad, hAd, ← Matrix.mul_assoc]

section Twist

without_info_trees
variable (g : SlotPerm (S.outer.slotCount Y.O.sort))

without_info_trees
open scoped Notation.uLY_2

without_info_trees
/-- The image under a slot permutation of a slot of a sort is a slot of that sort. -/
theorem exists_imSlot (b : Bool) (j : Fin (Y.M.outerFamily.slotCount Y.O.sort b)) :
    ∃ j' : Fin (Y.M.outerFamily.slotCount Y.O.sort b),
      slotPerm Y.O.sort g (Y.M.outerFamily.slotAt Y.O.sort b j) = Y.M.outerFamily.slotAt Y.O.sort b j' :=
  (exists_slotAt_eq Y.M.outerFamily Y.O.sort _ ((sort_slotPerm Y.O.sort g _).trans
    (Y.M.outerFamily.sort_slotAt (sort := Y.O.sort) b j))).elim fun j' h => ⟨j', h.symm⟩

without_info_trees
variable (l' : Fin (Y.M.outerFamily.slotCount Y.O.sort false)) (r' : Fin (Y.M.outerFamily.slotCount Y.O.sort true))
  (hl' : slotPerm Y.O.sort g (Y.M.outerFamily.slotAt Y.O.sort false Y.lastSlotL) =
    Y.M.outerFamily.slotAt Y.O.sort false l')
  (hr' : slotPerm Y.O.sort g (Y.M.outerFamily.slotAt Y.O.sort true Y.lastSlotR) =
    Y.M.outerFamily.slotAt Y.O.sort true r')

without_info_trees
set_option hygiene false in
local macro "xa'" : term => `((Sum.inr (Sum.inr l') : (Fin (FmY).hR ⊕ Fin (FmY).hL) ⊕ (Fin (FmY).hR ⊕ Fin (FmY).hL)))

without_info_trees
set_option hygiene false in
local macro "xb'" : term => `((Sum.inr (Sum.inl r') : (Fin (FmY).hR ⊕ Fin (FmY).hL) ⊕ (Fin (FmY).hR ⊕ Fin (FmY).hL)))

without_info_trees
set_option hygiene false in
local macro "TR" : term =>
  `(famVacLiftTwistR Y.M Y.xfer Y.d Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole
    Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole
    Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive
    Y.conj Y.keep Y.roots Y.hw Y.h_vv (c0Y) g Y.lastSlotL l' hl' (.inr Y.lastSlotL) (.inr l') rfl rfl)

without_info_trees
set_option hygiene false in
local macro "TL" : term =>
  `(famVacLiftTwistL Y.M Y.xfer Y.d Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole
    Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole
    Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive
    Y.conj Y.keep Y.roots Y.hw Y.h_vv (c0Y) g Y.lastSlotR r' hr' (.inl Y.lastSlotR) (.inl r') rfl rfl)

without_info_trees
set_option maxHeartbeats 2000000 in
include hl' hr' in
/-- **The range of the realized word of the vacuum lifts at the slots of the cell is carried by the slot action** to
that of the vacuum lifts at the image slots. -/
theorem hostWholeRange_twist :
    (BimCat.wordTwist (ExtF) (ExtF) (uLY) (rH)).U *
        BimCat.mat (M := RWF (rH)) (N := RWF (rH)) ((FB).pairRange (xa) (xb) : (ExtF).wordObj (rH) ⟶ (ExtF).wordObj
          (rH)).hom =
      BimCat.mat (M := RWF (rH)) (N := RWF (rH)) ((FB).pairRange (xa') (xb') : (ExtF).wordObj (rH) ⟶ (ExtF).wordObj
          (rH)).hom *
        (BimCat.wordTwist (ExtF) (ExtF) (uLY) (rH)).U := by
  kernel_exact famBothRange_twistV Y.M Y.xfer Y.d Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL)
      (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res
      Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj
      Y.keep Y.roots Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv (c0Y) Y.lxfer g Y.lastSlotL l'
      Y.lastSlotR r' (TR) (TL)

without_info_trees
set_option maxHeartbeats 3000000 in
include hl' hr' in
/-- **The realized passage of the word of the vacuum lifts at the slots of the cell through the realization word of
the uncut host, read on the realization word of the product, is carried by the slot action** to that of the vacuum
lifts at the image slots. -/
theorem hostWholePass_twist :
    (BimCat.wordTwist (ExtF) (ExtF) (uLY) (rH ++ rH)).U *
        BimCat.mat (M := RWF (rH ++ rH)) (N := RWF (rH ++ rH)) ((EDagF).adjoint ((ExtF).appendIso (rH) (rH)).inv ≫
          ((FB).pairRealPass (xa) (xb) (rH) :
          (ExtF).wordObj (rH) ⊗ (ExtF).wordObj (rH) ⟶ (ExtF).wordObj (rH) ⊗ (ExtF).wordObj (rH)) ≫
          ((ExtF).appendIso (rH) (rH)).inv).hom =
      BimCat.mat (M := RWF (rH ++ rH)) (N := RWF (rH ++ rH)) ((EDagF).adjoint ((ExtF).appendIso (rH) (rH)).inv ≫
          ((FB).pairRealPass (xa') (xb') (rH) :
          (ExtF).wordObj (rH) ⊗ (ExtF).wordObj (rH) ⟶ (ExtF).wordObj (rH) ⊗ (ExtF).wordObj (rH)) ≫
          ((ExtF).appendIso (rH) (rH)).inv).hom *
        (BimCat.wordTwist (ExtF) (ExtF) (uLY) (rH ++ rH)).U := by
  have hp := famBothPass_twistV Y.M Y.xfer Y.d Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res
      Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole
      Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive
      Y.conj Y.keep Y.roots Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv (c0Y) Y.lxfer g
      Y.lastSlotL l' Y.lastSlotR r' (TR) (TL) (rH)
  have hA := (BimCat.twApp (ExtF) (uLY) (rH) (rH)).comm
  have hAd := (BimCat.Twisted.Hom.adj (BimCat.twApp (ExtF) (uLY) (rH) (rH))).comm
  have hc := mat_conj_intertwine hA hAd hp
  kernel_exact hc

end Twist

without_info_trees
/-- The carried projection of the uncut host is actual. -/
theorem hostWholeProj_act : (RY).act (PH) := hostWireProj_act Y (Y.wholeHostCode)

without_info_trees
/-- The carried crossing of the uncut host is actual. -/
theorem hostWholeCross_act : (RY).act (XH) := hostWireCross_act Y (Y.wholeHostCode) (hostLetterPassesWhole Y)

section Core

without_info_trees
variable (l' : Fin (Y.M.outerFamily.slotCount Y.O.sort false)) (r' : Fin (Y.M.outerFamily.slotCount Y.O.sort true))

without_info_trees
set_option hygiene false in
local macro "xa'" : term => `((Sum.inr (Sum.inr l') : (Fin (FmY).hR ⊕ Fin (FmY).hL) ⊕ (Fin (FmY).hR ⊕ Fin (FmY).hL)))

without_info_trees
set_option hygiene false in
local macro "xb'" : term => `((Sum.inr (Sum.inl r') : (Fin (FmY).hR ⊕ Fin (FmY).hL) ⊕ (Fin (FmY).hR ⊕ Fin (FmY).hL)))

without_info_trees
set_option maxHeartbeats 5000000 in
/-- **The double crossing of the uncut host with maps agreeing with the vacuum lifts of the family at two other
slots**: for maps `P'`, `x'` of the reading at the pair whose realizations agree with the range and the realized
passage of the word of the vacuum lifts of the family at the slots `l'`, `r'`,
`(P ⊗ P') x (P' ⊗ P) x' (P ⊗ P') = P ⊗ P'`, by the symmetry of the crossings of the lifts of the family
(`famBothLifts_symm`, `pairRealPass_symm`). -/
theorem hostWhole_double (Pg₀ : (WR) ⟶ (WR)) (xg₀ : (WR) ⊗ (WR) ⟶ (WR) ⊗ (WR))
    (hPg₀ : HomTr ((hWY) (rH)) ((hWY) (rH))
      ((FB).pairRange (xa') (xb') : (ExtF).wordObj (rH) ⟶ (ExtF).wordObj (rH)).hom
      ((AlphY).realize Pg₀.hom.hom).hom)
    (hxg₀ : HomTr ((hWY) (rH ++ rH)) ((hWY) (rH ++ rH))
      ((EDagF).adjoint ((ExtF).appendIso (rH) (rH)).inv ≫ ((FB).pairRealPass (xa') (xb') (rH) :
        (ExtF).wordObj (rH) ⊗ (ExtF).wordObj (rH) ⟶ (ExtF).wordObj (rH) ⊗ (ExtF).wordObj (rH)) ≫
        ((ExtF).appendIso (rH) (rH)).inv).hom
      ((AlphY).realize (U := FreeMonoidalCategory.tensor (WR).obj (WR).obj)
        (V := FreeMonoidalCategory.tensor (WR).obj (WR).obj) xg₀.hom.hom).hom) :
    (((WR) ◁ Pg₀) ≫ ((PH) ▷ (WR))) ≫ (XH) ≫ (((WR) ◁ (PH)) ≫ (Pg₀ ▷ (WR))) ≫ xg₀ ≫
        (((WR) ◁ Pg₀) ≫ ((PH) ▷ (WR))) = ((WR) ◁ Pg₀) ≫ ((PH) ▷ (WR)) := by
  have hlg := HomTr.trans' (HomTr.of_eq ((congrArg (fun t => ((ExtF).appendIso (rH) (rH)).inv.hom ≫
      (t ≫ ((FB).pairRealPass (xa') (xb') (rH) : (ExtF).wordObj (rH) ⊗ (ExtF).wordObj (rH) ⟶
        (ExtF).wordObj (rH) ⊗ (ExtF).wordObj (rH)) ≫ ((ExtF).appendIso (rH) (rH)).inv).hom ≫
      ((ExtF).appendIso (rH) (rH)).hom.hom) (Y.hostWholeApp_adj)).trans (iso_conj_hom ((ExtF).appendIso (rH) (rH)).symm
      ((FB).pairRealPass (xa') (xb') (rH) :
        (ExtF).wordObj (rH) ⊗ (ExtF).wordObj (rH) ⟶ (ExtF).wordObj (rH) ⊗ (ExtF).wordObj (rH))))).symm
    ((appendInv_hom_tr (ExtF) (ExtCY) (hLY) (rH) (rH)).comp (hxg₀.comp (appendHom_hom_tr (ExtF) (ExtCY) (hLY) (rH)
        (rH))))
  have hsym := famBothLifts_symm Y.M Y.xfer Y.d Y.O (corner_one Y.O.res)
      (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res
      Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR
      Y.lastSlotR_spec Y.hw Y.h_vv (c0Y) Y.lxfer
  have hfam := (FB).pairRealPass_symm (by kernel_exact hsym) (xa) (xb) (xa') (xb')
  have hd := Detectors.Alpha.doubleCross_of_homTr (ExtF) (ExtCY) (hLY) (AlphY) (PH).hom.hom Pg₀.hom.hom
    (XH).hom.hom xg₀.hom.hom (by kernel_exact (FB).pairRange (xa) (xb)) (by kernel_exact (FB).pairRange (xa') (xb'))
    (by kernel_exact (FB).pairRealPass (xa) (xb) (rH)) (by kernel_exact (FB).pairRealPass (xa') (xb') (rH))
    (by kernel_exact Y.hostWholeProj_fam) (by kernel_exact hPg₀) (by kernel_exact Y.hostWholeCross_fam)
    (by kernel_exact hlg) (by kernel_exact hfam)
  have h₂ := Y.homW_ext (f := ((PH) ⊗ₘ Pg₀) ≫ (XH) ≫ (Pg₀ ⊗ₘ (PH)) ≫ xg₀ ≫ ((PH) ⊗ₘ Pg₀)) (g := (PH) ⊗ₘ Pg₀) hd
  exact doubleCross_whisker _ _ _ _ h₂

end Core

without_info_trees
set_option maxHeartbeats 5000000 in
/-- **The double crossing of the uncut host with a slot conjugate, at given image slots and given maps agreeing with
the vacuum lifts of the family there**: the conjugates are the carried maps (`eq_of_openedTr`), and
`hostWhole_double` applies. -/
theorem hostWhole_slot (g : SlotPerm (S.outer.slotCount Y.O.sort)) (Pg : (WR) ⟶ (WR))
    (xg : (WR) ⊗ (WR) ⟶ (WR) ⊗ (WR))
    (tP : OpenedTr Y Pg.hom (kronConj (Y.O.res.α g) (cmpFM Y (PH))))
    (tx : OpenedTr Y xg.hom (kronConj (Y.O.res.α g) (cmpFM Y (XH))))
    (l' : Fin (Y.M.outerFamily.slotCount Y.O.sort false)) (r' : Fin (Y.M.outerFamily.slotCount Y.O.sort true))
    (hl' : slotPerm Y.O.sort g (Y.M.outerFamily.slotAt Y.O.sort false Y.lastSlotL) =
      Y.M.outerFamily.slotAt Y.O.sort false l')
    (hr' : slotPerm Y.O.sort g (Y.M.outerFamily.slotAt Y.O.sort true Y.lastSlotR) =
      Y.M.outerFamily.slotAt Y.O.sort true r')
    (Pg₀ : (WR) ⟶ (WR))
    (hPg₀ : HomTr ((hWY) (rH)) ((hWY) (rH))
      ((FB).pairRange (Sum.inr (Sum.inr l')) (Sum.inr (Sum.inl r')) : (ExtF).wordObj (rH) ⟶ (ExtF).wordObj (rH)).hom
      ((AlphY).realize Pg₀.hom.hom).hom)
    (xg₀ : (WR) ⊗ (WR) ⟶ (WR) ⊗ (WR))
    (hxg₀ : HomTr ((hWY) (rH ++ rH)) ((hWY) (rH ++ rH))
      ((EDagF).adjoint ((ExtF).appendIso (rH) (rH)).inv ≫ ((FB).pairRealPass (Sum.inr (Sum.inr l'))
        (Sum.inr (Sum.inl r')) (rH) :
        (ExtF).wordObj (rH) ⊗ (ExtF).wordObj (rH) ⟶ (ExtF).wordObj (rH) ⊗ (ExtF).wordObj (rH)) ≫
        ((ExtF).appendIso (rH) (rH)).inv).hom
      ((AlphY).realize (U := FreeMonoidalCategory.tensor (WR).obj (WR).obj)
        (V := FreeMonoidalCategory.tensor (WR).obj (WR).obj) xg₀.hom.hom).hom) :
    (((WR) ◁ Pg) ≫ ((PH) ▷ (WR))) ≫ (XH) ≫ (((WR) ◁ (PH)) ≫ (Pg ▷ (WR))) ≫ xg ≫
        (((WR) ◁ Pg) ≫ ((PH) ▷ (WR))) = ((WR) ◁ Pg) ≫ ((PH) ▷ (WR)) := by
  have cP := Y.twCarried_of_fam g (Y.hostWholeProj_fam) hPg₀ (Y.hostWholeRange_twist g l' r' hl' hr')
  have cx := Y.twCarried_of_fam g (Y.hostWholeCross_famA) hxg₀ (Y.hostWholePass_twist g l' r' hl' hr')
  have eP : Pg = Pg₀ := ObjectProperty.hom_ext _ (eq_of_openedTr Y tP (Y.openedTr_twist_words g
    (openedTr_of_act Y (Y.hostWholeProj_act)).1 cP))
  have ex : xg = xg₀ := ObjectProperty.hom_ext _ (eq_of_openedTr Y tx (Y.openedTr_twist_words g
    (openedTr_of_act Y (Y.hostWholeCross_act)).1 cx))
  subst eP ex
  kernel_exact Y.hostWhole_double l' r' Pg xg hPg₀ hxg₀

without_info_trees
set_option maxHeartbeats 2000000 in
/-- **The double crossing of the uncut host with its slot conjugates** (Lemmas 15.17 and 15.16): the host
lifts of the two vacua carried to the word of the realization list cross their slot conjugates and back trivially on
the ranges, by the symmetry of the crossings of the vacuum lifts of the family (`famBothLifts_symm`). -/
theorem wholeHostLiftCore : HostLiftCore Y (hostLetterPassesWhole Y) := fun g Pg xg tP tx =>
  (Y.exists_imSlot g false Y.lastSlotL).elim fun l' hl' => (Y.exists_imSlot g true Y.lastSlotR).elim fun r' hr' =>
    (Y.exists_wire_of_fam (Y.rincl_hostWhole_unitary) (Y.rincl_hostWhole_unitary)
      ((FB).pairRange (Sum.inr (Sum.inr l')) (Sum.inr (Sum.inl r')) :
        (ExtF).wordObj (rH) ⟶ (ExtF).wordObj (rH))).elim fun Pg₀ hPg₀ =>
    (Y.exists_wire_of_fam (V := (WR) ⊗ (WR)) (V' := (WR) ⊗ (WR))
      (Y.rincl_hostWhole_tensor_unitary) (Y.rincl_hostWhole_tensor_unitary)
      ((EDagF).adjoint ((ExtF).appendIso (rH) (rH)).inv ≫ ((FB).pairRealPass (Sum.inr (Sum.inr l'))
        (Sum.inr (Sum.inl r')) (rH) :
        (ExtF).wordObj (rH) ⊗ (ExtF).wordObj (rH) ⟶ (ExtF).wordObj (rH) ⊗ (ExtF).wordObj (rH)) ≫
        ((ExtF).appendIso (rH) (rH)).inv)).elim fun xg₀ hxg₀ =>
    Y.hostWhole_slot g Pg xg tP tx l' r' hl' hr' Pg₀ hPg₀ xg₀ hxg₀

without_info_trees

section Wire

open SymPlGH.Even.Record

without_info_trees
variable (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)

without_info_trees
open scoped SymPlGH.Evaluation.Odd.Record.Notation.CTY

without_info_trees
open scoped Notation.TPk_2

without_info_trees
set_option hygiene false in
local macro "W0H" : term => `(wireListWord Y ((AlphY).rword (HostY).obj))

without_info_trees
set_option hygiene false in
local macro "PW0" : term => `(wireProj Y (U := (HostY).obj) (e := 𝟙 (HostY).obj))

without_info_trees
set_option hygiene false in
local macro "XW0" : term => `(wireCross Y (hostLetterPassesWhole Y))

without_info_trees

end Wire
end RNatCell

without_info_trees
/-- **The double crossing of the uncut host with its slot conjugates at every cell** (Lemma 15.17): the
input of the two-pair symmetry of the uncut host (`RNatCell.host_twoPairSymm`). -/
theorem rnatHostLiftCore :
    ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
    (C : FramedCyclicPresentation D (2 ^ s)), 1 < s → ∀ finite : C.HasFiniteRawType, D.ConjugationRoots →
    ∀ (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
    [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite),
    RNatCell.HostLiftCore cell (RNatCell.hostLetterPassesWhole cell) :=
  fun _ _ _ _ _ _ _ _ cell => cell.wholeHostLiftCore

end SymPlGH.Evaluation.Odd.Record
