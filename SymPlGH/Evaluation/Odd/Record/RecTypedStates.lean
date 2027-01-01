module

public import SymPlGH.Evaluation.Odd.Record.LeafLitRecord

/-!
# Members of the record from the empty word as generated typed states (Theorem 15.22)

See Section 44.

At the record placement of a palette frame data whose record letters of the letters of a chain word are placed as
single typed letters of the palette, with the charts of their letters agreeing with their pin charts (the setting of
`shapeMem_of_isPaletteMap`), the converse of that statement holds:

* `mem_homSpan_of_shapeMem`: a member of the record from the empty word to the record word of a chain word, read
  through the coordinates of its typed list word, is a generated typed state of the typed list word (a bank member at
  the pin charts is a multiple of the matrix of a marked operator, `bank_eq_compression`);
* `mem_homSpan_of_stateMem`, `mem_homSpan_of_span`: so is every realized state of the record word, and every vector
  of the span of the realized states.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Decision.Spaces
  SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Fine
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {D : RecordDatum L} {F : CodeFamily D.sorts} {qP : ℕ}
  {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {Lt : Type} {Y : Lt → Type} [∀ a, Fintype (Y a)]
  [∀ a, DecidableEq (Y a)] (Dp : PaletteFrameData Rp F Y) (ℓ : Fin D.letters → Lt)
  (recLetter : Bool → Fin D.letters) (tl : Bool → Letter Rp)
  (ε : ∀ b, Index (fun _ : Letter Rp => qP) (.letter (tl b)) ≃ Y (ℓ (recLetter b)))
  (hagree : ∀ b, CutAgree (shores (Dp.letterWord (ℓ (recLetter b))))
    (currents (Dp.letterWord (ℓ (recLetter b)))) (Dp.letterChart (ℓ (recLetter b)))
    (shores (.letter (tl b) : Word (Letter Rp))) (currents (.letter (tl b) : Word (Letter Rp)))
    (wordPinChart (.letter (tl b))) (ε b))
  (e : ∀ a, Fin (D.letterDim a) ≃ Y (ℓ a))
  (codeTyped : ∀ s z, ¬ (∀ j, shoreSide (z j) = shores (Dp.codeWord s) j) → ∀ x, Dp.codeChart s z x = 0)
  (letterTyped : ∀ a z, ¬ (∀ j, shoreSide (z j) = shores (Dp.letterWord (ℓ a)) j) →
    ∀ y, Dp.letterChart (ℓ a) z y = 0)
  {n : ℕ} (sort : Fin (n + 2) → D.sorts)

include hagree in
/-- **A member of the record from the empty word to the record word of a chain word is a generated typed state** of
its typed list word, read through the coordinates of the typed list word (Theorem 15.22; the converse of
`shapeMem_of_isPaletteMap`). -/
theorem mem_homSpan_of_shapeMem (w : List Bool)
    {z : Matrix (WordIdx D.letterDim (recWord recLetter w)) (WordIdx D.letterDim []) ℂ}
    (hz : (Dp.toPlacement ℓ e codeTyped letterTyped).ShapeMem sort (.word []) (.word (recWord recLetter w)) z) :
    (z.submatrix (recTypedEquiv ℓ recLetter tl ε e w).symm (Equiv.refl Unit) :
        Word.Mat (typedAlphabet Rp Pr.field.complexEmbedding).dim .empty (lstWord (w.map tl))) ∈
      (typedAlphabet Rp Pr.field.complexEmbedding).homSpan .empty (lstWord (w.map tl)) := by
  rcases hz with h0 | ⟨c, hc, hmem⟩
  · rw [h0, Matrix.submatrix_zero]
    exact Submodule.zero_mem _
  · have cu : CutAgree (shores ((Dp.toPlacement ℓ e codeTyped letterTyped).wordW []))
        (currents ((Dp.toPlacement ℓ e codeTyped letterTyped).wordW []))
        ((Dp.toPlacement ℓ e codeTyped letterTyped).wordCh [])
        (shores (.empty : Word (Letter Rp))) (currents (.empty : Word (Letter Rp)))
        (wordPinChart (.empty : Word (Letter Rp))) (Equiv.refl Unit) :=
      CutAgree.refl' _ _ _
    have cv := (recTyped_agree Dp ℓ recLetter tl ε hagree e codeTyped letterTyped w).symm
    have hpin := Rp.currentCodeMapBank_recastCuts hmem cu.lenEq cv.lenEq cu.shoresEq cv.shoresEq cu.currentsEq
      cv.currentsEq _ _ cu.chartEq cv.chartEq
    obtain ⟨G, c', hG⟩ := bank_eq_compression
      (by rw [typedChart_wordPinChart, conjTranspose_one, Matrix.one_mul])
      (by rw [typedChart_wordPinChart, conjTranspose_one, Matrix.one_mul]) hpin
    rw [typedChart_wordPinChart, typedChart_wordPinChart, conjTranspose_one, Matrix.one_mul, Matrix.mul_one] at hG
    have e1 : z.submatrix (recTypedEquiv ℓ recLetter tl ε e w).symm (Equiv.refl Unit) =
        (c⁻¹ * c') • readTable Pr.field.complexEmbedding G := by
      ext i j
      have hij := congrFun (congrFun hG i) j
      simp only [Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul] at hij ⊢
      rw [mul_assoc, ← hij, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
    rw [e1]
    exact Submodule.smul_mem _ _ ((typedAlphabet Rp Pr.field.complexEmbedding).read_mem (.gen G))

variable (R : F.SlotResolution sort D.rdim)

include hagree in
/-- **A realized state of the record word of a chain word is a generated typed state** of its typed list word: the
opening of a word of letters is the identity. -/
theorem mem_homSpan_of_stateMem (w : List Bool)
    {d : Matrix (RIdx (.word (recWord recLetter w) : Shape D.letters)) (WordIdx D.letterDim []) ℂ}
    (hd : (Dp.toPlacement ℓ e codeTyped letterTyped).StateMem sort R (.word (recWord recLetter w)) d) :
    (d.submatrix (recTypedEquiv ℓ recLetter tl ε e w).symm (Equiv.refl Unit) :
        Word.Mat (typedAlphabet Rp Pr.field.complexEmbedding).dim .empty (lstWord (w.map tl))) ∈
      (typedAlphabet Rp Pr.field.complexEmbedding).homSpan .empty (lstWord (w.map tl)) := by
  obtain ⟨z, hz, hzd⟩ := hd
  have h1 : d = z := hzd.symm.trans (Matrix.one_mul z)
  rw [h1]
  exact mem_homSpan_of_shapeMem Dp ℓ recLetter tl ε hagree e codeTyped letterTyped sort w hz

include hagree in
/-- **Every vector of the span of the realized states of the record word of a chain word is a generated typed
state** of its typed list word. -/
theorem mem_homSpan_of_span (w : List Bool)
    {d : Matrix (RIdx (.word (recWord recLetter w) : Shape D.letters)) (WordIdx D.letterDim []) ℂ}
    (hd : d ∈ Submodule.span ℂ
      {d | (Dp.toPlacement ℓ e codeTyped letterTyped).StateMem sort R (.word (recWord recLetter w)) d}) :
    (d.submatrix (recTypedEquiv ℓ recLetter tl ε e w).symm (Equiv.refl Unit) :
        Word.Mat (typedAlphabet Rp Pr.field.complexEmbedding).dim .empty (lstWord (w.map tl))) ∈
      (typedAlphabet Rp Pr.field.complexEmbedding).homSpan .empty (lstWord (w.map tl)) := by
  induction hd using Submodule.span_induction with
  | mem x hx => exact mem_homSpan_of_stateMem Dp ℓ recLetter tl ε hagree e codeTyped letterTyped sort R w hx
  | zero =>
    rw [Matrix.submatrix_zero]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    rw [Matrix.submatrix_add]
    exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    rw [Matrix.submatrix_smul]
    exact Submodule.smul_mem _ a hx

end SymPlGH.Evaluation.Odd.Record
