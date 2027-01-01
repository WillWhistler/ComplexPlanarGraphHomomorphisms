module

public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinLegSquare
public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinActCode
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The pinned reading of a right action on `Wᵛ` is natural for a new code (Lemma 15.17)

Lemma 15.17 (the passage of a new code through an opened word: the inverse passages of the outer
codes at the pins, then the letters), Lemmas 15.17 and 13.19.

For an actual right action `r : Wᵛ X₁ → Wᵛ` at the cell, whose realization satisfies the square with the cut crossing
of a new code realized at the pair of slots, the pinned reading of `r` on the coordinate `Fin q` of the letter `Wᵛ`
and the coordinates of `X₁` (`cellWvPinRead`) is natural for the code passing the pin and `Wᵛ` on the output, and the
pin, `Wᵛ` and the coordinates of `X₁` on the input (`cellWvPinRead_newNatural`): the reading at the opened words is
natural for the cut passages (`rhat_cutNatural`), compressed by the isometry of the code, and the passage through the
opened word of `Wᵛ X₁` is the successive passage through the two words. With the braid relation of the pins, `Wᵛ`
and the code and the literal crossing of the copied pin pair this gives the half square of the action with the pin
moved (`cellPinAct_halfSquare_new`).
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
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Decision.Spaces.Pair
open scoped Kronecker

section Generic

variable {P H A A' B B' : Type} [Fintype P] [DecidableEq P] [Fintype H] [DecidableEq H] [Fintype A] [DecidableEq A]
  [Fintype A'] [DecidableEq A'] [Fintype B] [DecidableEq B] [Fintype B'] [DecidableEq B']

/-- A passage through the pins and a word read on new coordinates of the word. -/
theorem reindex_pin_succ (T : Matrix (P × H) (H × P) ℂ) (L : Matrix (A × H) (H × A) ℂ) (e : A' ≃ A) :
    reindexCarrierPassage ((Equiv.refl P).prodCongr e) (successiveCarrierPassage T L) =
      successiveCarrierPassage T (reindexCarrierPassage e L) := by
  ext ⟨⟨x, y⟩, u⟩ ⟨u', ⟨x', y'⟩⟩
  simp only [reindexCarrierPassage, Matrix.submatrix_apply, Equiv.prodCongr_apply, Prod.map,
    successiveCarrierPassage_apply, Equiv.coe_refl, id]

/-- A passage through the pins and two words read on new coordinates of the words. -/
theorem reindex_pin_succ_succ (T : Matrix (P × H) (H × P) ℂ) (L : Matrix (A × H) (H × A) ℂ)
    (M : Matrix (B × H) (H × B) ℂ) (e : A' ≃ A) (e' : B' ≃ B) :
    reindexCarrierPassage ((Equiv.refl P).prodCongr (e.prodCongr e'))
        (successiveCarrierPassage T (successiveCarrierPassage L M)) =
      successiveCarrierPassage T (successiveCarrierPassage (reindexCarrierPassage e L)
        (reindexCarrierPassage e' M)) := by
  rw [reindex_pin_succ, Fine.successiveCarrierPassage_reindexCarrier]

/-- Naturality along equal matrices. -/
theorem OnePassHom.of_mat_eq {X Y U : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype U]
    [DecidableEq U] {P : Matrix (X × U) (U × X) ℂ} {Q : Matrix (Y × U) (U × Y) ℂ} {M M' : Matrix Y X ℂ}
    (hM : M = M') (h : OnePassHom P Q M) : OnePassHom P Q M' := hM ▸ h

end Generic

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.LObjY Notation.EActY Notation.CBaseY Notation.AlphY Notation.PosEY Notation.PBY
  Notation.ExtCY_2 Notation.RngY



/-- The coordinate `Fin q` of the letter `Wᵛ` as the coordinate of its opened word. -/
abbrev cellWvKept : Fin q ≃ WordIdx (fun _ : Fin (Charged.dLetters period) => q) (keptWord Y (cellWv Y)) :=
  (cellWireLetterEquiv Y true).symm.trans (cellKeptEquiv Y (cellWv Y)).symm

/-- The coordinates of `Wᵛ X₁` as those of its opened word. -/
abbrev cellWvXKept (X₁ : Detectors.Alpha.AWords (LObjY)) :
    Fin q × Fine.wordTy (YB) ((CBaseY) X₁) ≃
      WordIdx (fun _ : Fin (Charged.dLetters period) => q) (keptWord Y (cellWv Y ⊗ X₁)) :=
  ((cellWvKept Y).prodCongr (cellKeptEquiv Y X₁).symm).trans
    (keptCoord2 q period ((AlphY).rword (cellWv Y)) ((AlphY).rword X₁)).symm

/-- **The passage of a new code through the letter `Wᵛ`**, on `Fin q`. -/
abbrev cellWvCodePass (Os : OpenedCode S) : Matrix (Fin q × Os.code.H) (Os.code.H × Fin q) ℂ :=
  reindexCarrierPassage (cellWvKept Y) (Os.wordCable (keptWord Y (cellWv Y)))

/-- **The passage of a new code through the coordinates of a word** of the cell. -/
abbrev cellWordCodePass (Os : OpenedCode S) (X₁ : Detectors.Alpha.AWords (LObjY)) :
    Matrix (Fine.wordTy (YB) ((CBaseY) X₁) × Os.code.H) (Os.code.H × Fine.wordTy (YB) ((CBaseY) X₁)) ℂ :=
  reindexCarrierPassage (cellKeptEquiv Y X₁).symm (Os.wordCable (keptWord Y X₁))

/-- The pinned reading of a right action as its reading at the opened words. -/
theorem cellWvPinRead_eq_rhat₀ {X₁ : Detectors.Alpha.AWords (LObjY)} (r : cellWv Y ⊗ X₁ ⟶ cellWv Y) :
    cellWvPinRead Y r = (rhat Y r).submatrix ((Equiv.refl (oneSlotPt S)).prodCongr (cellWvKept Y))
      ((Equiv.refl (oneSlotPt S)).prodCongr (cellWvXKept Y X₁)) := by
  ext ⟨s, z⟩ ⟨s', y, a⟩
  rw [rhat_eq_pairReadAll]
  change _ = pairReadAll Y r (s, cellKeptEquiv Y (cellWv Y) (cellWvKept Y z))
    (s', cellKeptEquiv Y (cellWv Y ⊗ X₁) ((keptCoord2 q period ((AlphY).rword (cellWv Y)) ((AlphY).rword X₁)).symm
      (cellWvKept Y y, (cellKeptEquiv Y X₁).symm a)))
  rw [cellKeptEquiv_tensor]
  simp only [cellWvKept, Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

/-- **The pinned reading of a right action as its reading at the opened words**, in the coordinates of the
two words. -/
theorem cellWvPinRead_eq_rhat {X₁ : Detectors.Alpha.AWords (LObjY)} (r : cellWv Y ⊗ X₁ ⟶ cellWv Y) :
    cellWvPinRead Y r = ((rhat Y r).submatrix ((Equiv.refl (oneSlotPt S)).prodCongr (Equiv.refl _))
      ((Equiv.refl (oneSlotPt S)).prodCongr
        (keptCoord2 q period ((AlphY).rword (cellWv Y)) ((AlphY).rword X₁)).symm)).submatrix
      ((Equiv.refl (oneSlotPt S)).prodCongr (cellWvKept Y))
      ((Equiv.refl (oneSlotPt S)).prodCongr ((cellWvKept Y).prodCongr (cellKeptEquiv Y X₁).symm)) :=
  cellWvPinRead_eq_rhat₀ Y r

/-- **The reading of an actual map at the opened words is natural for a new code** (Lemma 15.17): the reading is
natural for the cut passages, compressed by the isometry of the code. -/
theorem rhat_newNatural {U W : Detectors.Alpha.AWords (LObjY)} {g : U ⟶ W} (hg : g.hom ∈ (EActY).actual)
    {Os : OpenedCode S} (Xs : RealizedCode (onePairRead Y) Os)
    (sq : (kPairRead Y).beside ((onePairRead Y).wire Xs.l) (Y.realizeWire g) ≫
        (kPairRead Y).place (Xs.cutCab (WireTree.ofList ((AlphY).rword W))) =
      (kPairRead Y).place (Xs.cutCab (WireTree.ofList ((AlphY).rword U))) ≫
        (kPairRead Y).beside' ((onePairRead Y).wire Xs.l) (Y.realizeWire g)) :
    OnePassHom (Os.cable (keptWord Y U)) (Os.cable (keptWord Y W)) (rhat Y g) := by
  have h0 := rhat_cutNatural hg Xs sq
  rw [successiveCarrierPassage_cut_out (pins_keep Os), successiveCarrierPassage_cut_out (pins_keep Os)] at h0
  have h := h0.compress Os.emb Os.embIso
  rw [← openedCable_eq_pins, ← openedCable_eq_pins, ← Os.cable_eq_compress _ (wireKept_kept _),
    ← Os.cable_eq_compress _ (wireKept_kept _)] at h
  exact h

/-- **The pinned reading of a right action on `Wᵛ` is natural for a new code** (Lemma 15.17): the code
passes the pin and `Wᵛ` on the output, and the pin, `Wᵛ` and the coordinates of `X₁` on the input. -/
theorem cellWvPinRead_newNatural {X₁ : Detectors.Alpha.AWords (LObjY)} {r : cellWv Y ⊗ X₁ ⟶ cellWv Y}
    (hr : r.hom ∈ (EActY).actual) {Os : OpenedCode S} (Xs : RealizedCode (onePairRead Y) Os)
    (sq : (kPairRead Y).beside ((onePairRead Y).wire Xs.l) (Y.realizeWire r) ≫
        (kPairRead Y).place (Xs.cutCab (WireTree.ofList ((AlphY).rword (cellWv Y)))) =
      (kPairRead Y).place (Xs.cutCab (WireTree.ofList ((AlphY).rword (cellWv Y ⊗ X₁)))) ≫
        (kPairRead Y).beside' ((onePairRead Y).wire Xs.l) (Y.realizeWire r)) :
    OnePassHom (successiveCarrierPassage (successiveCarrierPassage (oldMix S Os.code Os.word Os.emb false)ᴴ
        (oldMix S Os.code Os.word Os.emb true)ᴴ)
          (successiveCarrierPassage (cellWvCodePass Y Os) (cellWordCodePass Y Os X₁)))
      (successiveCarrierPassage (successiveCarrierPassage (oldMix S Os.code Os.word Os.emb false)ᴴ
        (oldMix S Os.code Os.word Os.emb true)ᴴ) (cellWvCodePass Y Os)) (cellWvPinRead Y r) := by
  have h : OnePassHom (successiveCarrierPassage (successiveCarrierPassage (oldMix S Os.code Os.word Os.emb false)ᴴ
        (oldMix S Os.code Os.word Os.emb true)ᴴ) (Os.wordCable (keptWord Y (cellWv Y ⊗ X₁))))
      (successiveCarrierPassage (successiveCarrierPassage (oldMix S Os.code Os.word Os.emb false)ᴴ
        (oldMix S Os.code Os.word Os.emb true)ᴴ) (Os.wordCable (keptWord Y (cellWv Y)))) (rhat Y r) :=
    rhat_newNatural Y hr Xs sq
  have h2 := h.split (keptCoord2 q period ((AlphY).rword (cellWv Y)) ((AlphY).rword X₁)).symm (Equiv.refl _)
    (wordCable_two Os.letterPass ((AlphY).rword (cellWv Y)) ((AlphY).rword X₁)) (reindexCarrierPassage_refl_left _)
  have h3 := h2.reindex ((Equiv.refl (oneSlotPt S)).prodCongr ((cellWvKept Y).prodCongr (cellKeptEquiv Y X₁).symm))
    ((Equiv.refl (oneSlotPt S)).prodCongr (cellWvKept Y))
  have e₁ := reindex_pin_succ_succ (successiveCarrierPassage (oldMix S Os.code Os.word Os.emb false)ᴴ
    (oldMix S Os.code Os.word Os.emb true)ᴴ) (listCable Os.letterPass (wireKept period ((AlphY).rword (cellWv Y))))
    (listCable Os.letterPass (wireKept period ((AlphY).rword X₁))) (cellWvKept Y) (cellKeptEquiv Y X₁).symm
  have e₂ := reindex_pin_succ (successiveCarrierPassage (oldMix S Os.code Os.word Os.emb false)ᴴ
    (oldMix S Os.code Os.word Os.emb true)ᴴ) (Os.wordCable (keptWord Y (cellWv Y))) (cellWvKept Y)
  have e₃ := (cellWvPinRead_eq_rhat Y r).symm
  exact OnePassHom.of_mat_eq e₃ (h3.congr e₁ e₂)

/-- **The half square of the action with the pin moved past `Wᵛ` for a new code** (Lemma 15.17):
for a new code realized at the pair of slots whose cut crossing squares the realization of the right action, the
half-passage of the code through `Wᵛ` carries the action through the passage of the code through the pin and the
coordinates of `X₁`, when the passage of the pins through `Wᵛ` is natural for the code (`hB`) and the code crosses
the copied pin pair literally (`hL`). -/
theorem cellPinAct_halfSquare_new {X₁ X₂ : Detectors.Alpha.AWords (LObjY)} (h₁ : cellWireWords Y X₁)
    (h₂ : cellWireWords Y X₂) {r : cellWv Y ⊗ X₁ ⟶ cellWv Y} {l : X₂ ⊗ cellW Y ⟶ cellW Y}
    (hr : r.hom ∈ (EActY).actual) (hl : l.hom ∈ (EActY).actual)
    (hz : (AlphY).realize l.hom ≫ lact (PosEY) _ = (AlphY).realize l.hom)
    {Os : OpenedCode S} (Xs : RealizedCode (onePairRead Y) Os)
    (sq : (kPairRead Y).beside ((onePairRead Y).wire Xs.l) (Y.realizeWire r) ≫
        (kPairRead Y).place (Xs.cutCab (WireTree.ofList ((AlphY).rword (cellWv Y)))) =
      (kPairRead Y).place (Xs.cutCab (WireTree.ofList ((AlphY).rword (cellWv Y ⊗ X₁)))) ≫
        (kPairRead Y).beside' ((onePairRead Y).wire Xs.l) (Y.realizeWire r))
    (hB : ∀ a b, passageBlock (successiveCarrierPassage (cellWvCodePass Y Os)
        (successiveCarrierPassage (oldMix S Os.code Os.word Os.emb false)ᴴ (oldMix S Os.code Os.word Os.emb true)ᴴ))
          a b * cellWvPassQ (S := S) =
      cellWvPassQ (S := S) * passageBlock (successiveCarrierPassage (successiveCarrierPassage
        (oldMix S Os.code Os.word Os.emb false)ᴴ (oldMix S Os.code Os.word Os.emb true)ᴴ) (cellWvCodePass Y Os)) a b)
    (hL : ∀ k h u, successiveCarrierPassage (oldMix S Os.code Os.word Os.emb false)ᴴ
        (oldMix S Os.code Os.word Os.emb true)ᴴ (cellPairPt S, k) (h, u) =
      if k = h ∧ u = cellPairPt S then 1 else 0)
    (y h : Os.code.H) (w : openedIdx S (keptWord Y (X₁ ⊗ X₂))) :
    (passageBlock (cellWvCodePass Y Os) y h ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ)) * cellPinAct Y r l w =
      ∑ y₂, ∑ w₁, Codes.liftLegPass (cellMidE Y X₁ X₂) (successiveCarrierPassage (successiveCarrierPassage
          (oldMix S Os.code Os.word Os.emb false)ᴴ (oldMix S Os.code Os.word Os.emb true)ᴴ)
            (cellWordCodePass Y Os X₁)) (w₁, y) (y₂, w) •
        (cellPinAct Y r l w₁ * (passageBlock (cellWvCodePass Y Os) y₂ h ⊗ₖ
          (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ))) :=
  cellPinAct_halfSquare Y h₁ h₂ hr hl hz (cellWvCodePass Y Os) _ (cellWordCodePass Y Os X₁) hB hL
    (cellWvPinRead_newNatural Y hr Xs sq) y h w

end RNatCell

end SymPlGH.Evaluation.Odd.Record
