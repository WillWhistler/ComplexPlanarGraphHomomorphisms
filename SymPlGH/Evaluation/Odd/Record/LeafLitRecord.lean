module

public import SymPlGH.Evaluation.Odd.Record.LeafLitRows
public import SymPlGH.Evaluation.Odd.Record.RealizedPalette
public import SymPlGH.Evaluation.Odd.Record.RealizedStates
public import SymPlGH.Evaluation.Odd.Record.LineRealized
public import SymPlGH.Evaluation.Odd.Record.ChargedCouponBank
public import SymPlGH.Evaluation.Odd.Typed.PaletteBank

/-!
# Palette states of typed list words as realized states of a record placement (Theorem 15.22 and Lemma 13.19)

Theorem 15.22 (an actual tensor is a member up to a nonzero scalar), Lemma 13.19 (crossings extend to words by
cabling), Theorem 13.30 (one physical boundary at the palette).

At the record placement of a palette frame data (`Fine.PaletteFrameData.toPlacement`), let the record letters of the
letters of a chain word be placed as single typed letters `tl b` of the palette, the charts of their letters agreeing
with the pin charts of these letters. Then:

* `CutAgree.trans`: agreement of placements is transitive;
* `recLetters_agree`, `recTyped_agree`: the placement of the record word of a chain word agrees with the pin chart of
  the typed list word of its letters, along an equivalence of coordinates (`recTypedEquiv`);
* `shapeMem_of_isPaletteMap`: a palette state on the typed list word is, read through that equivalence, a member of
  the record from the empty word;
* `stateMem_of_rowState`: **a palette state of a literal function on the typed list word is a realized state of the
  record**, the function read at the colours of the coordinates of the record word.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Decision.Spaces
  SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Fine
open SymPlGH.Decision.Compile.Bal.OddCol (litC)
open SymPlGH.Decision.Branch (CycCode)
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

section Agree

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr}

/-- **Agreement of placements is transitive.** -/
theorem CutAgree.trans {a a' a'' : ℕ} {I I' I'' : Type} {u : Fin a → Bool} {p : Fin a → Rp.PortCurrent}
    {A : Matrix (Fin a → Fin qP ⊕ Fin qP) I ℂ} {u' : Fin a' → Bool} {p' : Fin a' → Rp.PortCurrent}
    {A' : Matrix (Fin a' → Fin qP ⊕ Fin qP) I' ℂ} {u'' : Fin a'' → Bool} {p'' : Fin a'' → Rp.PortCurrent}
    {A'' : Matrix (Fin a'' → Fin qP ⊕ Fin qP) I'' ℂ} {e : I' ≃ I} {e' : I'' ≃ I'}
    (h : CutAgree u p A u' p' A' e) (h' : CutAgree u' p' A' u'' p'' A'' e') :
    CutAgree u p A u'' p'' A'' (e'.trans e) := by
  obtain ⟨len, hu, hp, hA⟩ := h
  obtain ⟨len', hu', hp', hA'⟩ := h'
  subst len len' hu hp hA hu' hp' hA'
  exact ⟨rfl, rfl, rfl, rfl⟩

end Agree

section Words

variable {L : ExactFieldPresentation} {D : RecordDatum L} {F : CodeFamily D.sorts} {qP : ℕ}
  {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {Lt : Type} {Y : Lt → Type} [∀ a, Fintype (Y a)]
  [∀ a, DecidableEq (Y a)] (Dp : PaletteFrameData Rp F Y) (ℓ : Fin D.letters → Lt)
  (recLetter : Bool → Fin D.letters) (tl : Bool → Letter Rp)
  (ε : ∀ b, Index (fun _ : Letter Rp => qP) (.letter (tl b)) ≃ Y (ℓ (recLetter b)))

/-- The coordinates of the typed list word of a chain word are those of its word of letters. -/
def recLettersEquiv : ∀ w : List Bool,
    Index (fun _ : Letter Rp => qP) (lstWord (w.map tl)) ≃ wordTy Y (lettersWord ℓ (recWord recLetter w))
  | [] => Equiv.refl Unit
  | b :: w => (ε b).prodCongr (recLettersEquiv w)

variable (hagree : ∀ b, CutAgree (shores (Dp.letterWord (ℓ (recLetter b))))
  (currents (Dp.letterWord (ℓ (recLetter b)))) (Dp.letterChart (ℓ (recLetter b)))
  (shores (.letter (tl b) : Word (Letter Rp))) (currents (.letter (tl b) : Word (Letter Rp)))
  (wordPinChart (.letter (tl b))) (ε b))

include hagree in
/-- **The word of letters of a chain word agrees with its typed list word**, letter by letter. -/
theorem recLetters_agree : ∀ w : List Bool,
    CutAgree (Dp.palShores (lettersWord ℓ (recWord recLetter w)))
      (Dp.palCurrents (lettersWord ℓ (recWord recLetter w))) (Dp.palChart (lettersWord ℓ (recWord recLetter w)))
      (shores (lstWord (w.map tl))) (currents (lstWord (w.map tl))) (wordPinChart (lstWord (w.map tl)))
      (recLettersEquiv ℓ recLetter tl ε w)
  | [] => CutAgree.refl' _ _ _
  | b :: w => (CutAgree.ofTensor (CutAgree.append (hagree b) (recLetters_agree w)).symm).symm

variable (e : ∀ a, Fin (D.letterDim a) ≃ Y (ℓ a))
  (codeTyped : ∀ s z, ¬ (∀ j, shoreSide (z j) = shores (Dp.codeWord s) j) → ∀ x, Dp.codeChart s z x = 0)
  (letterTyped : ∀ a z, ¬ (∀ j, shoreSide (z j) = shores (Dp.letterWord (ℓ a)) j) →
    ∀ y, Dp.letterChart (ℓ a) z y = 0)

/-- **The coordinates of the record word of a chain word as those of its typed list word.** -/
def recTypedEquiv (w : List Bool) :
    WordIdx D.letterDim (recWord recLetter w) ≃ Index (fun _ : Letter Rp => qP) (lstWord (w.map tl)) :=
  ((recLettersEquiv ℓ recLetter tl ε w).trans (lettersEquiv ℓ e (recWord recLetter w)).symm).symm

include hagree in
/-- **The typed list word of a chain word agrees with the placement of its record word.** -/
theorem recTyped_agree (w : List Bool) :
    CutAgree (shores (lstWord (w.map tl))) (currents (lstWord (w.map tl))) (wordPinChart (lstWord (w.map tl)))
      (shores ((Dp.toPlacement ℓ e codeTyped letterTyped).wordW (recWord recLetter w)))
      (currents ((Dp.toPlacement ℓ e codeTyped letterTyped).wordW (recWord recLetter w)))
      ((Dp.toPlacement ℓ e codeTyped letterTyped).wordCh (recWord recLetter w))
      (recTypedEquiv ℓ recLetter tl ε e w) :=
  ((Dp.toPlacement_wordAgree ℓ e codeTyped letterTyped (recWord recLetter w)).trans
    (recLetters_agree Dp ℓ recLetter tl ε hagree w)).symm

variable (T : ThetaData Rp Pr.field.complexEmbedding) (Mi : ComplexMirror Rp Pr.field.complexEmbedding)
  {n : ℕ} (sort : Fin (n + 2) → D.sorts)

include hagree T Mi in
/-- **A palette state on the typed list word of a chain word is a member of the record** from the empty word to the
record word, read through the coordinates of the typed list word (Theorem 15.22). -/
theorem shapeMem_of_isPaletteMap (w : List Bool)
    {M : Matrix (Index (fun _ : Letter Rp => qP) (lstWord (w.map tl))) Unit ℂ}
    (hM : IsPaletteMap Pr.field.complexEmbedding (X := .empty) (Y := lstWord (w.map tl)) M) :
    (Dp.toPlacement ℓ e codeTyped letterTyped).ShapeMem sort (.word []) (.word (recWord recLetter w))
      (M.submatrix (recTypedEquiv ℓ recLetter tl ε e w) (Equiv.refl Unit)) := by
  rcases mem_bank_of_isPaletteMap T Mi (typedChart_wordPinChart .empty)
      (typedChart_wordPinChart (lstWord (w.map tl))) (wordPinChart_typed .empty)
      (wordPinChart_typed (lstWord (w.map tl))) hM with h0 | ⟨c, hc, hmem⟩
  · left
    rw [h0]
    rfl
  · right
    have cu : CutAgree (shores (.empty : Word (Letter Rp))) (currents (.empty : Word (Letter Rp)))
        (wordPinChart (.empty : Word (Letter Rp)))
        (shores ((Dp.toPlacement ℓ e codeTyped letterTyped).wordW []))
        (currents ((Dp.toPlacement ℓ e codeTyped letterTyped).wordW []))
        ((Dp.toPlacement ℓ e codeTyped letterTyped).wordCh []) (Equiv.refl Unit) :=
      CutAgree.refl' _ _ _
    have cv := recTyped_agree Dp ℓ recLetter tl ε hagree e codeTyped letterTyped w
    exact ⟨c, hc, Rp.currentCodeMapBank_recastCuts hmem cu.lenEq cv.lenEq cu.shoresEq cv.shoresEq cu.currentsEq
      cv.currentsEq _ _ cu.chartEq cv.chartEq⟩

variable (R : F.SlotResolution sort D.rdim)

include hagree T Mi in
/-- **A palette state of a literal function on the typed list word of a chain word is a realized state of the
record** (Theorem 15.22): the function read at the colours of the coordinates of the record word, numbered by `φ`. -/
theorem stateMem_of_rowState {cc : CycCode} (φ : litC cc ≃ Fin qP) (w : List Bool) {Fn : List (litC cc) → ℂ}
    (h : RowState Pr.field.complexEmbedding φ (w.map tl) Fn) :
    (Dp.toPlacement ℓ e codeTyped letterTyped).StateMem sort R (.word (recWord recLetter w))
      (Matrix.of fun y (_ : WordIdx D.letterDim []) =>
        Fn ((lstColours (w.map tl) (recTypedEquiv ℓ recLetter tl ε e w y)).map φ.symm)) := by
  obtain ⟨M, κ, hκ, hM, hv⟩ := h
  refine ⟨κ⁻¹ • M.submatrix (recTypedEquiv ℓ recLetter tl ε e w) (Equiv.refl Unit),
    (Dp.toPlacement ℓ e codeTyped letterTyped).shapeMem_smul sort
      (shapeMem_of_isPaletteMap Dp ℓ recLetter tl ε hagree e codeTyped letterTyped T Mi sort w hM) κ⁻¹, ?_⟩
  refine (Matrix.one_mul _).trans ?_
  ext y j
  obtain ⟨⟩ := j
  show κ⁻¹ * M (recTypedEquiv ℓ recLetter tl ε e w y) () = _
  rw [hv, ← mul_assoc, inv_mul_cancel₀ hκ, one_mul]
  rfl

end Words

end SymPlGH.Evaluation.Odd.Record
