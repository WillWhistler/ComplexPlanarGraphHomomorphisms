module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodeReadings
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The frame readings of a square for a map between two words of the cell (Lemmas 15.17 and 15.16)

Lemma 15.17, Lemma 15.16 (the crossings are natural
for the products, units and passages of the realised probes, carrying the anchor states), Section 15 (the regular
reading with the exchanges inserted and the reading with them erased).

For a crossing natural for every map in the slot-conjugate class of an actual map `h : T ⟶ T'` between two words in
the wire, the square of `h` has its four frame readings (`frameReadings_of_conj`):

* every member of the compressed whole bank between two words in the wire is the opened transport of a map
  supported over the whole bank (`exists_openedTr_of_mem₂`);
* the slot conjugates of the compression of an actual map are members (`cmpFM_conj_mem`, `cmpFM_conj₂_mem`), and a
  crossing natural for the maps with these transports satisfies the conjugated equations of the compressions
  (`slotConj_square_hom`, `slotConj_square₁_hom`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker

open SymPlGH.Evaluation.Odd.Detectors.Alpha

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.passcY Notation.BBY Notation.LObjY Notation.AlphY Notation.RngY
  Notation.ExtCY_2 Notation.CBaseY Notation.FullCY Notation.EActY Notation.CRY Notation.cellLiftOfExtY
  Notation.cellExtOfCompressY Notation.cellTransport_cellLiftOfExt_smulY Notation.realize_cellLiftOfExtY
  Notation.cellExtOfCompress_actualY Notation.cellExtOfCompress_smul_idemY Notation.cell_wordObj_coisoY
  Notation.cellExt_whiskerLeft_transportY Notation.cellExt_whiskerRight_transportY Notation.jCY Notation.DWY
  Notation.TrWY Notation.CompY


set_option maxHeartbeats 320000 in
/-- **Every member of the compressed whole bank between two words in the wire is the opened transport of a map
supported over the whole bank.** -/
theorem exists_openedTr_of_mem₂ {U V : (onePairRead Y).𝒜}
    {x : Matrix (Fin Y.O.k × Fine.wordTy (YB) ((CBaseY) V.obj)) (Fin Y.O.k × Fine.wordTy (YB) ((CBaseY) U.obj)) ℂ}
    (hx : x ∈ (CompY).mem ((CBaseY) U.obj) ((CBaseY) V.obj)) :
    ∃ ψ : U ⟶ V, OpenedTr Y ψ.hom x ∧ (AlphY).realize ψ.hom.hom ∈ (FullCY).actual := by
  have hU := rproj_wire Y U.property
  have hV := rproj_wire Y V.property
  have hJU := (cell_wordObj_coisoY) ((AlphY).rword U.obj)
  have hJV := (cell_wordObj_coisoY) ((AlphY).rword V.obj)
  refine ⟨ObjectProperty.homMk ((cellLiftOfExtY) ((cellExtOfCompressY) hx)), ⟨hx.1, ?_⟩, ?_⟩
  · apply BimCat.mat_injective
    have h := (cellTransport_cellLiftOfExt_smulY) hx 1 hU hV hJU hJV
    simp only [one_smul] at h
    exact h
  · change (AlphY).realize ((cellLiftOfExtY) _).hom ∈ _
    rw [(realize_cellLiftOfExtY) _ hU hV]
    exact (cellExtOfCompress_actualY) hx

/-- The slot conjugate of the compression of an actual map by one slot permutation is a member. -/
theorem cmpFM_conj_mem {U V : (onePairRead Y).𝒜} {h : U ⟶ V} (hh : (onePairRead Y).act h)
    (g₁ : SlotPerm (S.outer.slotCount Y.O.sort)) :
    kronConj (Y.O.res.α g₁) (cmpFM Y h) ∈ (CompY).mem ((CBaseY) U.obj) ((CBaseY) V.obj) :=
  Fine.compress_mem_kronConj (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (PcY) (passcY) (BBY)
    g₁ (bank_slotExchange_cell Y g₁) (openedTr_of_act Y hh).2

/-- The slot conjugate of the compression of an actual map by two slot permutations is a member. -/
theorem cmpFM_conj₂_mem {U V : (onePairRead Y).𝒜} {h : U ⟶ V} (hh : (onePairRead Y).act h)
    (g₀ g₁ : SlotPerm (S.outer.slotCount Y.O.sort)) :
    kronConj (Y.O.res.α g₀) (kronConj (Y.O.res.α g₁) (cmpFM Y h)) ∈
      (CompY).mem ((CBaseY) U.obj) ((CBaseY) V.obj) :=
  Fine.compress_mem_kronConj (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (PcY) (passcY) (BBY)
    g₀ (bank_slotExchange_cell Y g₀) (cmpFM_conj_mem Y hh g₁)

set_option maxHeartbeats 660000 in
/-- **The crossing satisfies the doubly slot-conjugated square of a map between two words** when it is natural for
every map with the conjugated transport (Lemma 15.17; the regular reading with two exchanges). -/
theorem slotConj_square_hom {Z U V : (onePairRead Y).𝒜} {h : U ⟶ V} (hh : (onePairRead Y).act h)
    {x : Z ⊗ U ⟶ U ⊗ Z} {x' : Z ⊗ V ⟶ V ⊗ Z} (hx : (onePairRead Y).act x) (hx' : (onePairRead Y).act x')
    (g₀ g₁ : SlotPerm (S.outer.slotCount Y.O.sort))
    (hnat : ∀ ψ : U ⟶ V, OpenedTr Y ψ.hom (kronConj (Y.O.res.α g₀) (kronConj (Y.O.res.α g₁) (cmpFM Y h))) →
      (AlphY).realize ψ.hom.hom ∈ (FullCY).actual → (Z ◁ ψ) ≫ x' = x ≫ (ψ ▷ Z)) :
    cmpFM Y x' * kronConj (Y.O.res.α g₀) (kronConj (Y.O.res.α g₁) (cmpFM Y (Z ◁ h))) =
      kronConj (Y.O.res.α g₀) (kronConj (Y.O.res.α g₁) (cmpFM Y (h ▷ Z))) * cmpFM Y x := by
  obtain ⟨th, -⟩ := openedTr_of_act Y hh
  obtain ⟨ψ, tψ, fψ⟩ := exists_openedTr_of_mem₂ Y (cmpFM_conj₂_mem Y hh g₀ g₁)
  have tl := OpenedTr.whiskerLeft Y Z.property tψ
  have tr := OpenedTr.whiskerRight Y Z.property tψ
  have sq' : (Z.obj ◁ ψ.hom) ≫ x'.hom = x.hom ≫ (ψ.hom ▷ Z.obj) :=
    congrArg (fun φ : Z ⊗ U ⟶ V ⊗ Z => φ.hom) (hnat ψ tψ fψ)
  have e1 := OpenedTr.unique Y (OpenedTr.congr Y sq' (OpenedTr.comp Y tl (openedTr_of_act Y hx').1))
    (OpenedTr.comp Y (openedTr_of_act Y hx).1 tr)
  have l1 := OpenedTr.unique Y (openedTr_of_act Y ((onePairRead Y).act_whiskerLeft Z hh)).1
    (OpenedTr.whiskerLeft Y Z.property th)
  have r1 := OpenedTr.unique Y (openedTr_of_act Y ((onePairRead Y).act_whiskerRight hh Z)).1
    (OpenedTr.whiskerRight Y Z.property th)
  have hl : kronConj (Y.O.res.α g₀) (kronConj (Y.O.res.α g₁) (cmpFM Y (Z ◁ h))) =
      whiskerLeftTr Y Z.obj (kronConj (Y.O.res.α g₀) (kronConj (Y.O.res.α g₁) (cmpFM Y h))) :=
    (congrArg (fun M => kronConj (Y.O.res.α g₀) (kronConj (Y.O.res.α g₁) M)) l1).trans
      ((congrArg (kronConj (Y.O.res.α g₀)) (kronConj_whiskerLeftTr Y g₁ Z.obj (cmpFM Y h))).trans
        (kronConj_whiskerLeftTr Y g₀ Z.obj _))
  have hr : kronConj (Y.O.res.α g₀) (kronConj (Y.O.res.α g₁) (cmpFM Y (h ▷ Z))) =
      whiskerRightTr Y Z.obj (kronConj (Y.O.res.α g₀) (kronConj (Y.O.res.α g₁) (cmpFM Y h))) :=
    (congrArg (fun M => kronConj (Y.O.res.α g₀) (kronConj (Y.O.res.α g₁) M)) r1).trans
      ((congrArg (kronConj (Y.O.res.α g₀)) (kronConj_whiskerRightTr Y g₁ Z.obj (cmpFM Y h))).trans
        (kronConj_whiskerRightTr Y g₀ Z.obj _))
  exact (congrArg (cmpFM Y x' * ·) hl).trans (e1.trans (congrArg (· * cmpFM Y x) hr.symm))

set_option maxHeartbeats 470000 in
/-- **The crossing satisfies the slot-conjugated square of a map between two words** (one exchange). -/
theorem slotConj_square₁_hom {Z U V : (onePairRead Y).𝒜} {h : U ⟶ V} (hh : (onePairRead Y).act h)
    {x : Z ⊗ U ⟶ U ⊗ Z} {x' : Z ⊗ V ⟶ V ⊗ Z} (hx : (onePairRead Y).act x) (hx' : (onePairRead Y).act x')
    (g₁ : SlotPerm (S.outer.slotCount Y.O.sort))
    (hnat : ∀ ψ : U ⟶ V, OpenedTr Y ψ.hom (kronConj (Y.O.res.α g₁) (cmpFM Y h)) →
      (AlphY).realize ψ.hom.hom ∈ (FullCY).actual → (Z ◁ ψ) ≫ x' = x ≫ (ψ ▷ Z)) :
    cmpFM Y x' * kronConj (Y.O.res.α g₁) (cmpFM Y (Z ◁ h)) =
      kronConj (Y.O.res.α g₁) (cmpFM Y (h ▷ Z)) * cmpFM Y x := by
  obtain ⟨th, -⟩ := openedTr_of_act Y hh
  obtain ⟨ψ, tψ, fψ⟩ := exists_openedTr_of_mem₂ Y (cmpFM_conj_mem Y hh g₁)
  have tl := OpenedTr.whiskerLeft Y Z.property tψ
  have tr := OpenedTr.whiskerRight Y Z.property tψ
  have sq' : (Z.obj ◁ ψ.hom) ≫ x'.hom = x.hom ≫ (ψ.hom ▷ Z.obj) :=
    congrArg (fun φ : Z ⊗ U ⟶ V ⊗ Z => φ.hom) (hnat ψ tψ fψ)
  have e1 := OpenedTr.unique Y (OpenedTr.congr Y sq' (OpenedTr.comp Y tl (openedTr_of_act Y hx').1))
    (OpenedTr.comp Y (openedTr_of_act Y hx).1 tr)
  have l1 := OpenedTr.unique Y (openedTr_of_act Y ((onePairRead Y).act_whiskerLeft Z hh)).1
    (OpenedTr.whiskerLeft Y Z.property th)
  have r1 := OpenedTr.unique Y (openedTr_of_act Y ((onePairRead Y).act_whiskerRight hh Z)).1
    (OpenedTr.whiskerRight Y Z.property th)
  have hl : kronConj (Y.O.res.α g₁) (cmpFM Y (Z ◁ h)) =
      whiskerLeftTr Y Z.obj (kronConj (Y.O.res.α g₁) (cmpFM Y h)) :=
    (congrArg (kronConj (Y.O.res.α g₁)) l1).trans (kronConj_whiskerLeftTr Y g₁ Z.obj (cmpFM Y h))
  have hr : kronConj (Y.O.res.α g₁) (cmpFM Y (h ▷ Z)) =
      whiskerRightTr Y Z.obj (kronConj (Y.O.res.α g₁) (cmpFM Y h)) :=
    (congrArg (kronConj (Y.O.res.α g₁)) r1).trans (kronConj_whiskerRightTr Y g₁ Z.obj (cmpFM Y h))
  exact (congrArg (cmpFM Y x' * ·) hl).trans (e1.trans (congrArg (· * cmpFM Y x) hr.symm))

/-- **The frame readings of a square of a map between two words from the naturality for its slot-conjugate class**
(Lemmas 15.17 and 15.16): for an actual map `h : T ⟶ T'` of words in the wire and crossings `x`, `x'` of a word `U`
with `T`, `T'` natural for `h` and for every map supported over the whole bank whose opened transport is a slot
conjugate of that of `h`, by one or two slot permutations, the square `(U ◁ h) ≫ x' = x ≫ (h ▷ U)` has its frame
readings at every second slot pair. -/
theorem frameReadings_of_conj (Dp : Fine.SecondPair (F := S.outer) Y.O.sort) {U T T' : (onePairRead Y).𝒜}
    {h : T ⟶ T'} (hh : (onePairRead Y).act h) {x : U ⊗ T ⟶ T ⊗ U} {x' : U ⊗ T' ⟶ T' ⊗ U}
    (hx : (onePairRead Y).act x) (hx' : (onePairRead Y).act x') (sq : (U ◁ h) ≫ x' = x ≫ (h ▷ U))
    (hnat₂ : ∀ g₀ g₁ : SlotPerm (S.outer.slotCount Y.O.sort), ∀ ψ : T ⟶ T',
      OpenedTr Y ψ.hom (kronConj (Y.O.res.α g₀) (kronConj (Y.O.res.α g₁) (cmpFM Y h))) →
        (AlphY).realize ψ.hom.hom ∈ (FullCY).actual → (U ◁ ψ) ≫ x' = x ≫ (ψ ▷ U))
    (hnat₁ : ∀ g₁ : SlotPerm (S.outer.slotCount Y.O.sort), ∀ ψ : T ⟶ T',
      OpenedTr Y ψ.hom (kronConj (Y.O.res.α g₁) (cmpFM Y h)) →
        (AlphY).realize ψ.hom.hom ∈ (FullCY).actual → (U ◁ ψ) ≫ x' = x ≫ (ψ ▷ U)) :
    FrameReadings Y Dp U h x x' := by
  obtain ⟨g₀, e₀⟩ := Fine.exists_slotExchange_eq_swapExchange (F := S.outer) (sort := Y.O.sort)
    (b := Dp.P₀) (a := Fin.natAdd _ 0) (Dp.hP₀.trans Dp.hC₀.symm)
  obtain ⟨g₁, e₁⟩ := Fine.exists_slotExchange_eq_swapExchange (F := S.outer) (sort := Y.O.sort)
    (b := Dp.P₁) (a := Fin.natAdd _ 1) (Dp.hP₁.trans Dp.hC₁.symm)
  have rA := (regularMat_iff_regular Y.O.res).1 (wireFM_regular Y hx')
  have rD := (regularMat_iff_regular Y.O.res).1 (wireFM_regular Y hx)
  have rB := (regularMat_iff_regular Y.O.res).1 (wireFM_regular Y ((onePairRead Y).act_whiskerLeft U hh))
  have rC := (regularMat_iff_regular Y.O.res).1 (wireFM_regular Y ((onePairRead Y).act_whiskerRight hh U))
  refine ⟨?_, ?_, ?_, ?_⟩
  · have s := slotConj_square_hom Y hh hx hx' g₀ g₁ (hnat₂ g₀ g₁)
    have z := Fine.exchReading₂_eq_zero rA rB rC rD g₀ g₁ s
    rw [e₀, e₁] at z
    exact z
  · have s := slotConj_square₁_hom Y hh hx hx' g₁ (hnat₁ g₁)
    have z := Fine.exchReading_eq_zero rA rB rC rD g₁ s
    rw [e₁] at z
    exact z
  · have s := slotConj_square₁_hom Y hh hx hx' g₀ (hnat₁ g₀)
    have z := Fine.exchReading_eq_zero rA rB rC rD g₀ s
    rw [e₀] at z
    exact z
  · exact cellWire_erasedReading_eq_zero Y ((onePairRead Y).act_whiskerLeft U hh) hx' hx
      ((onePairRead Y).act_whiskerRight hh U) sq

end RNatCell

end SymPlGH.Evaluation.Odd.Record
