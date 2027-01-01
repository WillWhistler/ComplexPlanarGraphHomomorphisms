module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJCopyChart
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPieceConjZero
public import SymPlGH.Evaluation.Odd.Record.Piece.PieceChartCut
public import SymPlGH.Evaluation.Odd.Record.ExtendedReadersOpened
public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedFusedWhole
public import SymPlGH.Evaluation.Odd.Record.LegsX.LegReaderAction
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.Bent.Notation

/-!
# The slot factors read at the bent datum and at the cell (Lemma 15.17)

Lemma 15.17.

The pinned comparison-code factor of a live slot piece is stated at the bent datum, with the images of the points at
the places of the head cut, the conjugate by the matrix of the piece on the pair word of its side, and the slices of
the leg actions of the readers. Its commutation with the whole turned actions is proved at the cell, with the twisted
pins, the images of the copy of the comparison code at the moved slot, a selector renumbering and the slices of the
action of the comparison code by the legs of a chart. The facts that carry one statement to the other do not depend on
the side of the action:
* a commutation at the side `true` is the commutation at a side equal to `true`, the matrix of the piece renumbered
  (`RecordDatum.RecordVacua.chartCommL_wholeFusedLact_side`), and every chart commutes with the zero factor
  (`RecordDatum.chartCommL_zero`);
* the leg action of the readers of the action of the comparison codes is the adjoint slice of the action
  (`ResolvedChargedData.extendedReadersOfOpened_legAct`);
* the image of a point of the comparison code at a place of another sort is zero, and at a place of its sort it is the
  image of the copy at the moved slot (`RNatCell.yJ_twisted_or_zero`);
* at the first fused letter the matrix of the piece, renumbered to the side `true`, is the selector of the matching of
  coordinates, and the coordinates of the slot piece undo it (`RNatCell.pieceSel_zero`);
* the word of the comparison code is the word `H H` of the legs (`RNatCell.cellWord_comp_eq_of_kept`);
* a pinned factor with the lifted place images is the factor with the twisted pins (`sum_pins_congr`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

section Zero

variable {Y V HV : Type} [Fintype Y] [DecidableEq Y] [Fintype V] [DecidableEq V] [Fintype HV] [DecidableEq HV]

/-- The loop of the zero chart is zero. -/
theorem loopC_zero (P : RefPassage R.Reg Y ℂ) :
    loopC P (0 : Matrix (R.Reg × V) (R.Reg × V) ℂ) = 0 := by
  have h : onSecond Y (0 : Matrix (R.Reg × V) (R.Reg × V) ℂ) = 0 := by
    ext p p'
    simp [onSecond]
  unfold loopC
  rw [h, Matrix.mul_zero, Matrix.zero_mul]

/-- **Every chart commutes with the zero factor.** -/
theorem chartCommL_zero (Wc : Matrix (R.Reg × V) (R.Reg × HV) ℂ) (P : RefPassage R.Reg Y ℂ) (e : HV ≃ Y × V) :
    ChartCommL Wc P e (0 : Matrix (R.Reg × V) (R.Reg × V) ℂ) := by
  unfold ChartCommL chartLoopW
  rw [loopC_zero]
  simp

/-- The conjugate of the zero factor is zero. -/
theorem pieceConj_zero {V' W' : Type} [Fintype V'] [DecidableEq V'] [Fintype W'] [DecidableEq W']
    (U : Matrix V' W' ℂ) : pieceConj (R := R) U 0 = 0 := by
  unfold pieceConj
  rw [Matrix.mul_zero, Matrix.zero_mul]

/-- **The image of the zero element read in `ℂ` is zero**: `R(u · 0) = 0`. -/
theorem rightMul_prod_zero_map (u : R.Reg → L.K) :
    (R.rightMul (R.prod u 0)).map L.complexEmbedding = 0 := by
  have h0 : R.prod u 0 = 0 := by
    funext i
    simp [RecordDatum.prod]
  have h1 : R.rightMul 0 = 0 := by
    ext i a
    simp [RecordDatum.rightMul]
  rw [h0, h1]
  exact Matrix.map_zero _ (map_zero _)

end Zero

/-- **The commutation with the whole turned left action at a side equal to `true`** (Lemma 15.17): a pair word of a
side `s = true` is the pair word of `true`, and the commutation of a conjugate by `U` with the chart of the whole
turned left action at `s` is the one at `true`, `U` renumbered along the words. -/
theorem RecordVacua.chartCommL_wholeFusedLact_side (V : RecordVacua laws) {d : Fin R.letters}
    (B : V.BlockLetterActs d) (ξ : L.K) (v : V.V)
    (hH : V.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]) {s : Bool} (hs : s = true)
    {Wp : Type} [Fintype Wp] [DecidableEq Wp] (U : Matrix (WordIdx R.letterDim [fusedX R d s, fusedY R d s]) Wp ℂ)
    (M : Matrix (R.Reg × Wp) (R.Reg × Wp) ℂ)
    (h : ChartCommL (wordMatChart laws (V.wholeFusedLact B ξ v hH true)) (R.wordPassC laws (V.host v))
      (appendEquiv R.letterDim (V.host v) [fusedX R d true, fusedY R d true])
      (pieceConj (R := R) (U.submatrix (Equiv.cast (congrArg (fun b => WordIdx R.letterDim [fusedX R d b, fusedY R d b])
        hs)).symm id) M)) :
    ChartCommL (wordMatChart laws (V.wholeFusedLact B ξ v hH s)) (R.wordPassC laws (V.host v))
      (appendEquiv R.letterDim (V.host v) [fusedX R d s, fusedY R d s]) (pieceConj (R := R) U M) := by
  subst hs
  exact h

end RecordDatum

/-- **A pinned factor with its pins written as products is the factor with the products replaced** (Lemma 15.17):
`Σ_t (A_(t₁) Y_(t₂)) ⊗ M_t′ = Σ_t (F_(t₁) Y_(t₂)) ⊗ M′_t′` when `A = F` and `M = M′` pointwise. -/
theorem sum_pins_congr {T Λ G W V : Type} [Fintype T] [Fintype Λ] [Fintype G] [DecidableEq G] [Fintype W]
    [DecidableEq W] (A F : T → Matrix G G ℂ) (hAF : ∀ t, A t = F t) (Yf : Λ → Matrix G G ℂ)
    (M M' : T × Λ → Matrix W W ℂ) (hM : ∀ t, M t = M' t) (e : V → W) :
    ∑ t : T × Λ, (A t.1 * Yf t.2) ⊗ₖ (M t).submatrix e e = ∑ t : T × Λ, (F t.1 * Yf t.2) ⊗ₖ (M' t).submatrix e e :=
  Finset.sum_congr rfl fun t _ => by rw [hAF, hM]

/-- **A matrix with unitary rows and columns stays so when its rows are renumbered.** -/
theorem submatrix_rows_unitary {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C]
    [DecidableEq C] (M : Matrix B C ℂ) (σ : A ≃ B) (h1 : M * Mᴴ = 1) (h2 : Mᴴ * M = 1) :
    M.submatrix σ id * (M.submatrix σ id)ᴴ = 1 ∧ (M.submatrix σ id)ᴴ * M.submatrix σ id = 1 := by
  rw [Matrix.conjTranspose_submatrix]
  refine ⟨?_, ?_⟩
  · rw [show (id : C → C) = ⇑(Equiv.refl C) from rfl, Matrix.submatrix_mul_equiv, h1]
    exact Matrix.submatrix_one_equiv σ
  · rw [Matrix.submatrix_mul_equiv, h2]
    rfl

namespace ResolvedChargedData

section Legs

variable {qP : ℕ} {Pr : Presentation qP qP} {R₀ : ResiduePalette Pr} {D : FramedProductData Pr R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}
  {Dt : RNatSort → OpenedCode S} {L : CrossLaws Dt} {Cd : (openedNewCodes Dt L).family.Coords} {k : ℕ}
  {R' : Cd.FrameResolution k} {Lt : ResolvedLetters R'.toSlotFrame (2 * period) (fun _ => qP)}
  {letterSort : Fin (2 * period) → Bool ⊕ (openedNewCodes Dt L).τ}
  {lrd : (a : Fin (2 * period)) → Fin (Fintype.card (Cd.X (letterSort a))) →
    Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  (X : ResolvedChargedData D period R'.toSlotFrame Lt letterSort lrd) (J : OpenedCompReaders Dt L R')

/-- **The leg action of the readers of the action of the comparison codes is the adjoint slice of the action**
(Lemma 15.17): for an action `ρ′` equal to the action of the readers, the action of a coordinate `h` on the pair word
of the fused letter `j` is `ρ′_hᴴ`. -/
theorem extendedReadersOfOpened_legAct (hmem hright) (j : Fin 2)
    {ρ' : ∀ j, Matrix (WordIdx (fun _ : Fin (Charged.dLetters period) => qP) (chargedPair period j))
      ((Dt (RNatSort.comp j)).code.H × WordIdx (fun _ : Fin (Charged.dLetters period) => qP) (chargedPair period j))
        ℂ}
    (hρ : J.ρ = ρ') (h : ((openedNewCodes Dt L).family.code ((srtJ (L := L)) j)).H) :
    (X.extendedReadersOfOpened J hmem hright).legAct j h = (placeSlice (ρ' j) h)ᴴ := by
  subst hρ
  rfl

end Legs

end ResolvedChargedData

namespace RNatCell

open SymPlGH.Even.Record

section Cell

open scoped Notation.NN Notation.DtD Notation.Rb_3 Notation.LObjY Notation.cw

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  {hper : 2 < period} {sc : RNatSort → CellSortCode Y} {kc : Fin 2 → ℕ}
  {Dd : ∀ j, CellDiagData Y (sc (.comp j)).K (sc (.comp j)).Pw (kc j)}
  (L : CrossLaws (DtD)) {Cd : (NN).family.Coords} {k' : ℕ}
  (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame ((NN).letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (NN).charged) (NN).letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)

/-- **The image of a point of the comparison code at a place** (Lemmas 15.17 and 13.19): at a place of another
sort the image is zero; at a place of its sort it is the image of the copy of the comparison code at the slot moved
back by the slot twist `g`, moved by `g`. -/
theorem yJ_twisted_or_zero (j : Fin 2)
    (hF : SortCopyField Y (NN) R' (diagRho sc Dd j) (RNatSort.comp j) (sortsLeftD_G_comp Y L j) X)
    (g : (Rb).Perms) (jJ : Cd.PlaceQ)
    (yJ : ((NN).family.code (Sum.inr (RNatSort.comp j))).H → (Rb).Reg → X.L.K)
    (hyJ : ∀ h t, X.L.complexEmbedding (yJ h t) = R'.image ⟨Sum.inr (RNatSort.comp j), h⟩ jJ t ()) :
    (jJ.1 ≠ Sum.inr (RNatSort.comp j) ∧ yJ = 0) ∨
      ∃ i : Fin (Fintype.card (Cd.X (Sum.inr (RNatSort.comp j)))),
        ∀ h, yJ h = (Rb).slotAction g *ᵥ (fun t => (hF.image i h t).choose : (Rb).Reg → X.L.K) := by
  obtain ⟨s', x⟩ := jJ
  by_cases hs : s' = Sum.inr (RNatSort.comp j)
  · subst hs
    refine Or.inr ⟨(g (Sum.inr (RNatSort.comp j))).symm (Fintype.equivFin _ x),
      fun h => funext fun t => X.L.complexEmbedding.injective ?_⟩
    refine (hyJ h t).trans (Eq.trans ?_ (twist_sortImage Y L R' X E j hF _ g h t).symm)
    refine congrArg (fun y => R'.image ⟨Sum.inr (RNatSort.comp j), h⟩ ⟨Sum.inr (RNatSort.comp j), y⟩ t ()) ?_
    have key : ∀ (T : Type) (iT : Fintype T) (π : Equiv.Perm (Fin (Fintype.card T))) (y : T),
        y = (Fintype.equivFin T).symm (π (π.symm (Fintype.equivFin T y))) := by
      intro T iT π y
      simp
    exact key _ _ _ x
  · refine Or.inl ⟨hs, funext fun h => funext fun t => X.L.complexEmbedding.injective ?_⟩
    rw [hyJ, R'.image_ne _ _ (Ne.symm hs)]
    simp only [Pi.zero_apply, map_zero]
    rfl

/-- **The word of a comparison code is the word `H H` of the legs** (Lemma 15.17): when the opened word of the
comparison code at `comp j` is the opened word of `H H`, its realization word is that of `H H`. -/
theorem cellWord_comp_eq_of_kept {H : Detectors.Alpha.AWords (LObjY)} (j : Fin 2)
    (hw : keptWord Y (sc (.comp j)).U = keptWord Y (H ⊗ H)) :
    cellWord Y (NN) R' X E (sc (.comp j)).U = cellWord Y (NN) R' X E H ++ cellWord Y (NN) R' X E H :=
  (congrArg (List.map (cw)) (rword_eq_of_keptWord Y hw)).trans (cellWord_tensor Y (NN) R' X E H H).symm

end Cell

section Piece

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]
  {N : FrobNewCodes S} {Cd : N.family.Coords} {k' : ℕ} {R' : Cd.FrameResolution k'}
  {X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R'))}
  {E : X.ExtendedReaders}

open scoped SymPlGH.Evaluation.Odd.Record.Notation.Ib SymPlGH.Evaluation.Odd.Record.Notation.Wb
  SymPlGH.Evaluation.Odd.Record.Notation.Rb

set_option hygiene false in
local notation "wW" => (RecordDatum.wire (R := X.fusedDatum E) : Fin (Rb).letters)

set_option hygiene false in
local notation "dW" => ((Rb).dual wW : Fin (Rb).letters)

set_option hygiene false in
local notation "PWs" b:max => WordIdx (Rb).letterDim [RecordDatum.fusedX (Rb) dW b, RecordDatum.fusedY (Rb) dW b]

set_option hygiene false in
local notation "csd" => Equiv.cast (congrArg (fun b => WordIdx (Rb).letterDim
  [RecordDatum.fusedX (Rb) dW b, RecordDatum.fusedY (Rb) dW b]) hs)

set_option hygiene false in
local notation "hpT" => (congrArg (fun b => [RecordDatum.fusedX (Rb) dW b, RecordDatum.fusedY (Rb) dW b]) hs).symm.trans
  hpw

set_option hygiene false in
local notation "fWE" => ((Equiv.cast (congrArg (fun b => WordIdx (Rb).letterDim [RecordDatum.wemb b])
  (RecordDatum.smBase_eq_of_slot hp))).trans (X.fusedWireEquiv E))

/-- **The matrix of a piece at the first fused letter is a selector** (Lemma 15.17): if
the matrix `P` of a slot piece of the first fused letter on the pair word of a side `s = true` is the coordinate matrix
of the reading of the fused letter on the wire word, then, renumbered to the side `true`, it is the selector of the map
`f` (the matching of coordinates read back), it is unitary when `P` is, and the coordinates of the slot piece undo `f`:
`e (f x)` is `x` read on the pair word. -/
theorem pieceSel_zero (UL : Matrix (Fin q) (Fin q) X.L.K) (a : Fin (Ib).datum.slotMatePieces)
    (i : Fin (max 1 ((Ib).datum.readerCount (show Fin (Ib).datum.letters from (0 : Fin 2)))))
    (hp : (Ib).datum.slotMateEquiv.symm a = Sum.inl ⟨show Fin (Ib).datum.letters from (0 : Fin 2), i⟩)
    {s : Bool} (hs : s = true)
    (hpw : [RecordDatum.fusedX (Rb) dW s, RecordDatum.fusedY (Rb) dW s] = [RecordDatum.wireDual, RecordDatum.wire])
    (Pm : Matrix (PWs s) (WordIdx (Rb).letterDim [RecordDatum.wemb ((Ib).datum.smBase a)]) ℂ)
    (hP : Pm = (X.wirePieceU R' E UL ((Ib).datum.smBase a)).submatrix
      (Equiv.cast (congrArg (WordIdx (Rb).letterDim) hpw)) id)
    (hPU : Pm * Pmᴴ = 1) (hPI : Pmᴴ * Pm = 1) :
    (∀ (x : PWs true) u, Pm.submatrix (csd).symm id x u =
      if u = (fWE).symm (Equiv.cast (congrArg (WordIdx (Rb).letterDim) (hpT)) x) then 1 else 0) ∧
    Pm.submatrix (csd).symm id * (Pm.submatrix (csd).symm id)ᴴ = 1 ∧
    (Pm.submatrix (csd).symm id)ᴴ * Pm.submatrix (csd).symm id = 1 ∧
    ∀ x : PWs true, RecordDatum.slotWordEquiv (Wb) hp (ResolvedChargedData.ExtendedReaders.cd (X := X) 0)
        ((fWE).symm (Equiv.cast (congrArg (WordIdx (Rb).letterDim) (hpT)) x)) =
      (show WordIdx X.base.letterDim (X.pairOf 0) from Equiv.cast (congrArg (WordIdx (Rb).letterDim) (hpT)) x) := by
  have hU2 := submatrix_rows_unitary Pm (csd).symm hPU hPI
  refine ⟨fun x u => ?_, hU2.1, hU2.2, fun x => slotWordEquiv_fusedWire_zero a i hp _⟩
  subst hP
  have hb := RecordDatum.smBase_eq_of_slot hp
  refine (wirePieceU_zero_apply UL _ hb _ u).trans ?_
  have hx : Equiv.cast (congrArg (WordIdx (Rb).letterDim) hpw) ((csd).symm x) =
      Equiv.cast (congrArg (WordIdx (Rb).letterDim) (hpT)) x := by
    exact cast_cast _ _ x
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (((fWE).symm_apply_eq.mpr (hx.symm.trans h1)).symm) h2
  · subst h2
    exact absurd (hx.trans ((fWE).apply_symm_apply _).symm) h1
  · rfl

end Piece

end RNatCell

end SymPlGH.Evaluation.Odd.Record
