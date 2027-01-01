module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellCompJMidB2
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCompJ
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPairLiftCore
public import SymPlGH.Evaluation.Odd.Structure.DoubleCrossTransport
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The double crossing of the lift words at the comparison code from the grade code (Section 15)

Lemma 15.17 (the crossings of the codes on their ranges are the crossings of the lifts),
Lemmas 15.16 and 15.17 (`J` is included in the pair of host letters by the
inverse of the middle crossing), Lemma 13.27.

The lift data of the comparison code is that of the grade code carried along the realization `W` of the inverse middle
crossing: `K_J = K_grade W`. The slot conjugates of maps of words of the cell (`SlotConj`: the opened transport is the
conjugate) compose, take adjoints and whiskers, and are unique. The passages of a lift word read in the word of a code
are natural for every map of words natural for the lifts (`CellLiftData.U_natural`); the slot conjugates of `W` are
(`conjLift_jSquaresCross`). Hence the double crossing of the lift words of two codes is carried along `W` in either
code (`pairLiftCore_transport_left`, `pairLiftCore_transport_right`), and at the comparison code it follows from that at
the grade code (`pairLiftCore_j_left`, `pairLiftCore_j_right`, `pairLiftCore_j_j`).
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
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.Alpha SymPlGH.Evaluation.Odd.Codes
  SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker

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
  Notation.TrWY Notation.CompY Notation.CTY Notation.EDagY Notation.AWY Notation.CTinjY Notation.CTcompY Notation.CTadjY
  Notation.RY Notation.WC

/-! ### Slot conjugates of maps of words of the cell -/

/-- **`ψ` is the slot conjugate of `φ` under `g`**: its opened transport is the conjugate of that of `φ`. -/
def SlotConj (g : SlotPerm (S.outer.slotCount Y.O.sort)) {U V : Detectors.Alpha.AWords (LObjY)} (φ ψ : U ⟶ V) :
    Prop :=
  (CTY) ψ = kronConj (Y.O.res.α g) ((CTY) φ)

variable {Y} {g : SlotPerm (S.outer.slotCount Y.O.sort)}

/-- Slot conjugates are compatible with composition. -/
theorem SlotConj.comp {U V W : Detectors.Alpha.AWords (LObjY)} {φ ψ : U ⟶ V} {φ' ψ' : V ⟶ W}
    (h : Y.SlotConj g φ ψ) (h' : Y.SlotConj g φ' ψ') : Y.SlotConj g (φ ≫ φ') (ψ ≫ ψ') := by
  unfold SlotConj at *
  rw [(CTcompY) ψ ψ', (CTcompY) φ φ', h, h', ← Fine.kronConj_mul (Fine.slotAct_adj_mul Y.O.res g)]

/-- Slot conjugates are compatible with left whiskering by a wire word. -/
theorem SlotConj.whiskerLeft {Z U V : Detectors.Alpha.AWords (LObjY)} (hZ : cellWireWords Y Z) {φ ψ : U ⟶ V}
    (h : Y.SlotConj g φ ψ) : Y.SlotConj g (Z ◁ φ) (Z ◁ ψ) :=
  (cellTransport_of_openedTr Y (OpenedTr.whiskerLeft Y hZ (openedTr_self Y ψ))).trans
    ((congrArg (whiskerLeftTr Y Z) h).trans ((kronConj_whiskerLeftTr Y g Z _).symm.trans
      (congrArg (kronConj (Y.O.res.α g))
        (cellTransport_of_openedTr Y (OpenedTr.whiskerLeft Y hZ (openedTr_self Y φ))).symm)))

/-- Slot conjugates are compatible with right whiskering by a wire word. -/
theorem SlotConj.whiskerRight {Z U V : Detectors.Alpha.AWords (LObjY)} (hZ : cellWireWords Y Z) {φ ψ : U ⟶ V}
    (h : Y.SlotConj g φ ψ) : Y.SlotConj g (φ ▷ Z) (ψ ▷ Z) :=
  (cellTransport_of_openedTr Y (OpenedTr.whiskerRight Y hZ (openedTr_self Y ψ))).trans
    ((congrArg (whiskerRightTr Y Z) h).trans ((kronConj_whiskerRightTr Y g Z _).symm.trans
      (congrArg (kronConj (Y.O.res.α g))
        (cellTransport_of_openedTr Y (OpenedTr.whiskerRight Y hZ (openedTr_self Y φ))).symm)))

/-- The slot conjugate of a map is unique. -/
theorem SlotConj.unique {U V : Detectors.Alpha.AWords (LObjY)} {φ ψ ψ' : U ⟶ V} (h : Y.SlotConj g φ ψ)
    (h' : Y.SlotConj g φ ψ') : ψ = ψ' :=
  (CTinjY) (h.trans h'.symm)

/-- Slot conjugation by `g⁻¹` inverts slot conjugation by `g`. -/
theorem SlotConj.inv {U V : Detectors.Alpha.AWords (LObjY)} {φ ψ : U ⟶ V} (h : Y.SlotConj g⁻¹ φ ψ) :
    Y.SlotConj g ψ φ := by
  unfold SlotConj at *
  rw [h, kronConj_kronConj, ← Y.O.res.α_mul, mul_inv_cancel, Y.O.res.α_one, kronConj_by_one]

/-- A slot conjugate of an actual map of words in the wire has the conjugated compression as opened transport. -/
theorem SlotConj.opened_tr {U V : (RY).𝒜} {h : U ⟶ V} (hh : (RY).act h) {ψ : U ⟶ V}
    (s : Y.SlotConj g h.hom ψ.hom) : OpenedTr Y ψ.hom (kronConj (Y.O.res.α g) (cmpFM Y h)) := by
  rw [← cellTransport_of_openedTr Y (openedTr_of_act Y hh).1, ← s]
  exact openedTr_self Y ψ.hom

/-- If the opened transport of `ψ` is the Kronecker conjugate by `α g` of the comparison matrix of
    an actual map `h`, then `ψ` is a slot conjugate of `h` under `g`. -/
theorem SlotConj.of_openedTr {U V : (RY).𝒜} {h : U ⟶ V} (hh : (RY).act h) {ψ : U ⟶ V}
    (t : OpenedTr Y ψ.hom (kronConj (Y.O.res.α g) (cmpFM Y h))) : Y.SlotConj g h.hom ψ.hom := by
  unfold SlotConj
  rw [cellTransport_of_openedTr Y t, cellTransport_of_openedTr Y (openedTr_of_act Y hh).1]

variable (g) in
/-- **Every actual map of words in the wire has a slot conjugate**, supported over the whole bank. -/
theorem SlotConj.exists_act {U V : (RY).𝒜} {h : U ⟶ V} (hh : (RY).act h) :
    ∃ ψ : U ⟶ V, Y.SlotConj g h.hom ψ.hom ∧ (AlphY).realize ψ.hom.hom ∈ (FullCY).actual :=
  (Y.exists_openedTr_of_mem₂ (cmpFM_conj_mem Y hh g)).elim fun ψ hψ => ⟨ψ, SlotConj.of_openedTr hh hψ.1, hψ.2⟩

/-! ### The passages of a lift word read in the word of a code are natural -/

set_option maxRecDepth 8000 in
/-- **The passages of the lift word read in the word of a code are natural for every map of trees of letters natural
for the lifts** (Lemma 15.16). -/
theorem CellLiftData.U_natural {c : Y.CellSortCode} (L : Y.CellLiftData c) {x x' : WireTree}
    (ψ : (RY).evalTree x ⟶ (RY).evalTree x')
    (hψ : ∀ y : Bool ⊕ Bool, WordNatural (Y.codeLifts y).wordPassage ((AlphY).realize ψ.hom.hom)) :
    ((WC c) ◁ ψ) ≫ L.U x' = L.U x ≫ (ψ ▷ (WC c)) := by
  apply Y.homW_ext
  simp only [rcomp_hom, rwhiskerLeft_hom, rwhiskerRight_hom, CellLiftData.U_hom]
  exact compressed_passage_natural (Y.liftPairCab_natural L.a L.b x x' ψ (fun y _ => hψ y))

/-! ### The double crossing carried along a map of words -/

/-- **The double crossing of the lift words carried along a map of the words of the first code** (Section 15). -/
theorem pairLiftCore_transport_left {cg cc cs : Y.CellSortCode} (Lg : Y.CellLiftData cg) (Lc : Y.CellLiftData cc)
    (Ls : Y.CellLiftData cs) (W : (WC cg) ⟶ (WC cc)) (Wa : (WC cc) ⟶ (WC cg)) (hWact : (RY).act W)
    (hQ : Lc.Q = Wa ≫ Lg.Q ≫ W)
    (hU : Lc.U (WireTree.ofList (Y.sortList cs)) =
      (Wa ▷ (WC cs)) ≫ Lg.U (WireTree.ofList (Y.sortList cs)) ≫ ((WC cs) ◁ W))
    (h1 : Lg.Q ≫ W ≫ Wa = Lg.Q) (h2 : W ≫ Wa ≫ Lg.Q = Lg.Q)
    (hnat : ∀ (g : SlotPerm (S.outer.slotCount Y.O.sort)) (ψ : (WC cg) ⟶ (WC cc)), Y.SlotConj g W.hom ψ.hom →
      (AlphY).realize ψ.hom.hom ∈ (FullCY).actual →
        ∀ y : Bool ⊕ Bool, WordNatural (Y.codeLifts y).wordPassage ((AlphY).realize ψ.hom.hom))
    (H : Y.PairLiftCore Lg Ls) : Y.PairLiftCore Lc Ls := by
  intro g Qg lg tQ tl
  obtain ⟨Wm, sWm, fWm⟩ := SlotConj.exists_act g⁻¹ hWact
  have N := Ls.U_natural (x := WireTree.ofList (Y.sortList cg)) (x' := WireTree.ofList (Y.sortList cc)) Wm
    (hnat g⁻¹ Wm sWm fWm)
  obtain ⟨l, sl, -⟩ := SlotConj.exists_act g (Ls.U_act (WireTree.ofList (Y.sortList cg)))
  have slg := SlotConj.of_openedTr (Ls.U_act (WireTree.ofList (Y.sortList cc))) tl
  have sW : Y.SlotConj g Wm.hom W.hom := sWm.inv
  have s1 := (SlotConj.whiskerLeft (WC cs).property sW).comp slg
  have s2 := sl.comp (SlotConj.whiskerRight (WC cs).property sW)
  have R : ((WC cs) ◁ W) ≫ lg = l ≫ (W ▷ (WC cs)) := by
    apply ObjectProperty.hom_ext
    refine SlotConj.unique (φ := (((WC cs) ◁ Wm) ≫ Ls.U (WireTree.ofList (Y.sortList cc))).hom) s1 ?_
    rw [N]
    exact s2
  have core := H g Qg l tQ (SlotConj.opened_tr (Ls.U_act _) sl)
  rw [hQ, hU]
  exact doubleCross_transport_left W Wa Lg.Q Qg (Lg.U _) l lg h1 h2 R core

set_option maxHeartbeats 440000 in
/-- **The double crossing of the lift words carried along a map of the words of the second code** (Section 15). -/
theorem pairLiftCore_transport_right {ct cg cc : Y.CellSortCode} (Lt : Y.CellLiftData ct) (Lg : Y.CellLiftData cg)
    (Lc : Y.CellLiftData cc) (W : (WC cg) ⟶ (WC cc)) (Wa : (WC cc) ⟶ (WC cg)) (hWact : (RY).act W)
    (hWaact : (RY).act Wa) (hQ : Lc.Q = Wa ≫ Lg.Q ≫ W)
    (hU : Lc.U (WireTree.ofList (Y.sortList ct)) =
      (Wa ▷ (WC ct)) ≫ Lg.U (WireTree.ofList (Y.sortList ct)) ≫ ((WC ct) ◁ W))
    (h1 : Lg.Q ≫ W ≫ Wa = Lg.Q) (h2 : W ≫ Wa ≫ Lg.Q = Lg.Q)
    (hnat : ∀ (g : SlotPerm (S.outer.slotCount Y.O.sort)) (ψ : (WC cg) ⟶ (WC cc)), Y.SlotConj g W.hom ψ.hom →
      (AlphY).realize ψ.hom.hom ∈ (FullCY).actual →
        ∀ y : Bool ⊕ Bool, WordNatural (Y.codeLifts y).wordPassage ((AlphY).realize ψ.hom.hom))
    (H : Y.PairLiftCore Lt Lg) : Y.PairLiftCore Lt Lc := by
  intro g Qg lg tQ tl
  obtain ⟨Wg, sWg, fWg⟩ := SlotConj.exists_act g hWact
  obtain ⟨Wga, sWga, -⟩ := SlotConj.exists_act g hWaact
  obtain ⟨Q', sQ', -⟩ := SlotConj.exists_act g Lg.Q_act
  obtain ⟨lg', slg', -⟩ := SlotConj.exists_act g (Lg.U_act (WireTree.ofList (Y.sortList ct)))
  have sQg := SlotConj.of_openedTr Lc.Q_act tQ
  have slg := SlotConj.of_openedTr (Lc.U_act _) tl
  have eQ : Qg = Wga ≫ Q' ≫ Wg := by
    apply ObjectProperty.hom_ext
    refine SlotConj.unique sQg ?_
    rw [hQ]
    exact sWga.comp (sQ'.comp sWg)
  have el : lg = (Wga ▷ (WC ct)) ≫ lg' ≫ ((WC ct) ◁ Wg) := by
    apply ObjectProperty.hom_ext
    refine SlotConj.unique slg ?_
    rw [hU]
    exact (SlotConj.whiskerRight (WC ct).property sWga).comp (slg'.comp (SlotConj.whiskerLeft (WC ct).property sWg))
  have h1' : Q' ≫ Wg ≫ Wga = Q' := by
    apply ObjectProperty.hom_ext
    refine SlotConj.unique (φ := Lg.Q.hom) ?_ sQ'
    have s := sQ'.comp (sWg.comp sWga)
    rw [show Lg.Q.hom ≫ W.hom ≫ Wa.hom = Lg.Q.hom from congrArg (fun φ => φ.hom) h1] at s
    exact s
  have h2' : Wg ≫ Wga ≫ Q' = Q' := by
    apply ObjectProperty.hom_ext
    refine SlotConj.unique (φ := Lg.Q.hom) ?_ sQ'
    have s := sWg.comp (sWga.comp sQ')
    rw [show W.hom ≫ Wa.hom ≫ Lg.Q.hom = Lg.Q.hom from congrArg (fun φ => φ.hom) h2] at s
    exact s
  have N := Lt.U_natural (x := WireTree.ofList (Y.sortList cg)) (x' := WireTree.ofList (Y.sortList cc)) Wg
    (hnat g Wg sWg fWg)
  have core := H g Q' lg' (SlotConj.opened_tr Lg.Q_act sQ') (SlotConj.opened_tr (Lg.U_act _) slg')
  rw [eQ, el]
  exact doubleCross_transport_right Wg Wga Lt.Q Q' (Lt.U _) (Lt.U _) lg' h1' h2' N core

end RNatCell

end SymPlGH.Evaluation.Odd.Record
