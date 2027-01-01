module

public import SymPlGH.Evaluation.Odd.Record.Member.MemberRootReal
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotPassageField
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedInvariants
public import SymPlGH.Evaluation.Odd.Record.RealizedActual

@[expose] public section

attribute [local simp] Function.swap

/-!
# The passages of the reference through a word, realized with no leg

Lemma 13.19 (a word is passed by successive passages, which are unitary; the cable
transports the regular pattern).

At a line placement with a frame: the passage of a carrier through a word, built from passages through the letters by
successive passage, is a member at the chart of the word (`LinesPlacement.wordChPass_mem`); a passage `FP` of the frame
through a word that is a member between the reference beside the word and the word beside the reference
(`LinePlacement.shapeMem_framePassage`) and commutes with the range projection of an isometric opening `ι` realizes its
compression `(1 ⊗ ιᴴ) FP (ι ⊗ 1)` (`LinePlacement.realized_passage`).

At the placement of a code family the passage `c_w` of the reference through a word `w` of the datum, read in `ℂ`, is
the compression of the passage of the frame through the carrier of the word, which is a member when the code passages
through the letters are (`SlotPlacementData.framePassage_bank`) and commutes with the regular projection
(`framePassage_regular`): `realized_passage`. The inverse passage is its adjoint (`realized_passageInv`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Decision.Spaces
  SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Fine
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace LinesPlacement

variable {L : ExactFieldPresentation} {D : RecordDatum L} {P : Type} [Fintype P] [DecidableEq P]
  {sortP : P → D.sorts} {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr}
  (Lp : LinesPlacement D sortP (Rp := Rp))

/-- **The passage of a carrier through a word is a member** at the chart of the word, for passages through the words
built from the passages `Ca` through the letters by successive passage: the literal exchange through the empty word,
`successiveCarrierPassage` through a product. -/
theorem wordChPass_mem {X : Type} [Fintype X] [DecidableEq X] {Xw : Word (Letter Rp)}
    {χX : Matrix (Fin (len Xw) → Fin qP ⊕ Fin qP) X ℂ} (isoX : χXᴴ * χX = 1)
    (wireX : (1 : Matrix X X ℂ) ∈ Rp.currentCodeMapBank (shores Xw) (shores Xw) (currents Xw) (currents Xw) χX χX)
    (Ca : ∀ a : Fin D.letters, Matrix (Fin (D.letterDim a) × X) (X × Fin (D.letterDim a)) ℂ)
    (hCa : ∀ a, Ca a ∈ Rp.currentCodeMapBank (Fin.append (shores Xw) (shores (Lp.letterWord a)))
      (Fin.append (shores (Lp.letterWord a)) (shores Xw)) (Fin.append (currents Xw) (currents (Lp.letterWord a)))
      (Fin.append (currents (Lp.letterWord a)) (currents Xw)) (orderedProductChart χX (Lp.letterChart a))
      (orderedProductChart (Lp.letterChart a) χX))
    (Cw : ∀ w : List (Fin D.letters), Matrix (WordIdx D.letterDim w × X) (X × WordIdx D.letterDim w) ℂ)
    (hnil : Cw [] = SymPlGH.CopyPartition.coordinateCodeExchange (D := X) (X := Unit))
    (hcons : ∀ a w, Cw (a :: w) = SymPlGH.CopyPartition.successiveCarrierPassage (Ca a) (Cw w)) :
    ∀ w : List (Fin D.letters), Cw w ∈ Rp.currentCodeMapBank
      (Fin.append (shores Xw) (shores (Lp.wordW w))) (Fin.append (shores (Lp.wordW w)) (shores Xw))
      (Fin.append (currents Xw) (currents (Lp.wordW w))) (Fin.append (currents (Lp.wordW w)) (currents Xw))
      (orderedProductChart χX (Lp.wordCh w)) (orderedProductChart (Lp.wordCh w) χX)
  | [] => by
    rw [hnil]
    exact bank_unitPass _ _ wireX
  | a :: w => by
    have h := Rp.currentCodeMapBank_successiveCarrierPassage isoX (Lp.letterIso a) (Lp.wordCh_iso w) (hCa a)
      (wordChPass_mem isoX wireX Ca hCa Cw hnil hcons w) (Lp.letterWire a) (Lp.wordCh_wire w)
    have r := Rp.currentCodeMapBank_recastCuts
      (u' := Fin.append (shores Xw) (shores (Lp.wordW (a :: w))))
      (v' := Fin.append (shores (Lp.wordW (a :: w))) (shores Xw))
      (p' := Fin.append (currents Xw) (currents (Lp.wordW (a :: w))))
      (q' := Fin.append (currents (Lp.wordW (a :: w))) (currents Xw))
      (A' := orderedProductChart χX (Lp.wordCh (a :: w)))
      (B' := orderedProductChart (Lp.wordCh (a :: w)) χX) h rfl rfl
      (congrArg (Fin.append (shores Xw)) (shores_tensor _ _).symm)
      (congrArg (fun x => Fin.append x (shores Xw)) (shores_tensor _ _).symm)
      (congrArg (Fin.append (currents Xw)) (currents_tensor _ _).symm)
      (congrArg (fun x => Fin.append x (currents Xw)) (currents_tensor _ _).symm)
      (Equiv.refl _) (Equiv.refl _) (by ext z x; rfl) (by ext z x; rfl)
    rw [hcons]
    exact r

end LinesPlacement

section RegularWords

variable {L : ExactFieldPresentation} {D : RecordDatum L} {T : Type} [Fintype T] [DecidableEq T]
  (ι : Matrix T D.Reg ℂ)

/-- The line projection of a reference followed by a word is `ι ιᴴ ⊗ 1`. -/
theorem lineProjR_ref_word (w : List (Fin D.letters)) :
    lineProjR ι (.prod .ref (.word w)) =
      (ι * ιᴴ) ⊗ₖ (1 : Matrix (WordIdx D.letterDim w) (WordIdx D.letterDim w) ℂ) := by
  change (ιᴴ ⊗ₖ (1 : Matrix (WordIdx D.letterDim w) (WordIdx D.letterDim w) ℂ))ᴴ *
    (ιᴴ ⊗ₖ (1 : Matrix (WordIdx D.letterDim w) (WordIdx D.letterDim w) ℂ)) = _
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul]

/-- The line projection of a word followed by a reference is `1 ⊗ ι ιᴴ`. -/
theorem lineProjR_word_ref (w : List (Fin D.letters)) :
    lineProjR ι (.prod (.word w) .ref) =
      (1 : Matrix (WordIdx D.letterDim w) (WordIdx D.letterDim w) ℂ) ⊗ₖ (ι * ιᴴ) := by
  change ((1 : Matrix (WordIdx D.letterDim w) (WordIdx D.letterDim w) ℂ) ⊗ₖ ιᴴ)ᴴ *
    ((1 : Matrix (WordIdx D.letterDim w) (WordIdx D.letterDim w) ℂ) ⊗ₖ ιᴴ) = _
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul]

end RegularWords

namespace LinePlacement

variable {L : ExactFieldPresentation} {D : RecordDatum L} {P : Type} [Fintype P] [DecidableEq P]
  {sortP : P → D.sorts} {T : Type} [Fintype T] [DecidableEq T] {qP : ℕ} {Pr : Presentation qP qP}
  {Rp : ResiduePalette Pr} (Lp : LinePlacement D sortP T (Rp := Rp)) (w : List (Fin D.letters))
  {FP : Matrix (WordIdx D.letterDim w × T) (T × WordIdx D.letterDim w) ℂ}
  (passF : FP ∈ Rp.currentCodeMapBank (Fin.append (shores Lp.frameWord) (shores (Lp.wordW w)))
    (Fin.append (shores (Lp.wordW w)) (shores Lp.frameWord)) (Fin.append (currents Lp.frameWord)
      (currents (Lp.wordW w))) (Fin.append (currents (Lp.wordW w)) (currents Lp.frameWord))
    (orderedProductChart Lp.frameChart (Lp.wordCh w)) (orderedProductChart (Lp.wordCh w) Lp.frameChart))

include passF in
/-- **The passage of the frame through a word is a member** between the reference beside the word and the word
beside the reference. -/
theorem shapeMem_framePassage : Lp.ShapeMem (.prod .ref (.word w)) (.prod (.word w) .ref) FP := by
  right
  have r := ResiduePalette.scaledMem_recastCuts
    (u' := shores (Lp.shapeWord (.prod .ref (.word w))))
    (v' := shores (Lp.shapeWord (.prod (.word w) .ref)))
    (p' := currents (Lp.shapeWord (.prod .ref (.word w))))
    (q' := currents (Lp.shapeWord (.prod (.word w) .ref)))
    (A' := Lp.shapeChart (.prod .ref (.word w))) (B' := Lp.shapeChart (.prod (.word w) .ref))
    (ResiduePalette.scaledMem_of_mem passF) rfl rfl
    (shores_tensor _ _).symm (shores_tensor _ _).symm (currents_tensor _ _).symm (currents_tensor _ _).symm
    (Equiv.refl _) (Equiv.refl _) (by ext z x; rfl) (by ext z x; rfl)
  exact r

variable {ι : Matrix T D.Reg ℂ} (hι : ιᴴ * ι = 1)
  (reg : FP * ((ι * ιᴴ) ⊗ₖ (1 : Matrix (WordIdx D.letterDim w) (WordIdx D.letterDim w) ℂ)) =
    ((1 : Matrix (WordIdx D.letterDim w) (WordIdx D.letterDim w) ℂ) ⊗ₖ (ι * ιᴴ)) * FP)

include passF hι reg in
/-- **The compressed passage of the frame through a word is realized** by the passage of the frame, when the passage
commutes with the regular projection. -/
theorem realized_passage :
    Lp.Realized ι (.prod .ref (.word w)) (.prod (.word w) .ref)
      (((1 : Matrix (WordIdx D.letterDim w) (WordIdx D.letterDim w) ℂ) ⊗ₖ ιᴴ) * FP *
        (ι ⊗ₖ (1 : Matrix (WordIdx D.letterDim w) (WordIdx D.letterDim w) ℂ))) := by
  refine (Lp.realized_compress hι (Lp.shapeMem_framePassage w passF) ?_).congr Lp ι ?_
  · rw [lineProjR_word_ref, lineProjR_ref_word]
    exact reg.symm
  · change ((1 : Matrix (WordIdx D.letterDim w) (WordIdx D.letterDim w) ℂ) ⊗ₖ ιᴴ) * FP *
      (ιᴴ ⊗ₖ (1 : Matrix (WordIdx D.letterDim w) (WordIdx D.letterDim w) ℂ))ᴴ = _
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one]

end LinePlacement

/-! ## The passages at the placement of a code family -/

variable {L : ExactFieldPresentation} {D : RecordDatum L} {F : CodeFamily D.sorts} {n : ℕ}
  (sort : Fin (n + 2) → D.sorts) {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr}
  (S : SlotPlacementData D F (Rp := Rp)) (R : F.SlotResolution sort D.rdim)
  (P : ∀ a : Fin D.letters, F.Carrier (Fin (D.letterDim a)))

namespace SlotPlacementData

variable (hP : ∀ a s, (P a).pass s ∈ Rp.currentCodeMapBank
  (Fin.append (shores (S.codeWord s)) (shores (S.letterWord a)))
  (Fin.append (shores (S.letterWord a)) (shores (S.codeWord s)))
  (Fin.append (currents (S.codeWord s)) (currents (S.letterWord a)))
  (Fin.append (currents (S.letterWord a)) (currents (S.codeWord s)))
  (orderedProductChart (S.codeChart s) (S.letterChart a)) (orderedProductChart (S.letterChart a) (S.codeChart s)))

include hP in
/-- **The passage of a code through a word is a member** at the chart of the word: the literal exchange through the
empty word, the successive passage through the letters. -/
theorem word_ch_pass : ∀ (w : List (Fin D.letters)) (s : D.sorts),
    (wordCarrier D F P w).pass s ∈ Rp.currentCodeMapBank
      (Fin.append (shores (S.codeWord s)) (shores (S.wordW w)))
      (Fin.append (shores (S.wordW w)) (shores (S.codeWord s)))
      (Fin.append (currents (S.codeWord s)) (currents (S.wordW w)))
      (Fin.append (currents (S.wordW w)) (currents (S.codeWord s)))
      (orderedProductChart (S.codeChart s) (S.wordCh w)) (orderedProductChart (S.wordCh w) (S.codeChart s)) :=
  fun w s => S.toLines.wordChPass_mem (S.codeIso s) (S.codeWire s) (fun a => (P a).pass s) (fun a => hP a s)
    (fun w => (wordCarrier D F P w).pass s) rfl (fun _ _ => rfl) w

include hP in
/-- **The passage of the frame through the carrier of a word is a member** at the frame chart beside the chart of the
word: the cable of the passages of the codes of the slots. -/
theorem framePassage_bank (w : List (Fin D.letters)) :
    F.framePassage (wordCarrier D F P w) sort ∈ Rp.currentCodeMapBank
      (Fin.append (shores (S.frameWord sort)) (shores (S.wordW w)))
      (Fin.append (shores (S.wordW w)) (shores (S.frameWord sort)))
      (Fin.append (currents (S.frameWord sort)) (currents (S.wordW w)))
      (Fin.append (currents (S.wordW w)) (currents (S.frameWord sort)))
      (orderedProductChart (S.frameChart sort) (S.wordCh w)) (orderedProductChart (S.wordCh w) (S.frameChart sort)) :=
  currentCodeMapBank_frameCable (S.wordCh_iso w) (S.wordCh_wire w) (fun i => S.codeWord (sort i))
    (fun i => S.codeChart (sort i)) (fun i => S.codeIso (sort i)) (fun i => S.codeWire (sort i))
    (fun i => (wordCarrier D F P w).pass (sort i)) (fun i => S.word_ch_pass P hP w (sort i))

include hP in
/-- **The passage of the frame through a word is a member** between the reference beside the word and the word
beside the reference. -/
theorem shapeMem_framePassage (w : List (Fin D.letters)) :
    S.ShapeMem sort (.prod .ref (.word w)) (.prod (.word w) .ref) (F.framePassage (wordCarrier D F P w) sort) :=
  (S.toLine sort).shapeMem_framePassage w (S.framePassage_bank sort P hP w)

end SlotPlacementData

/-- The projection of a reference followed by a word is `ι ιᴴ ⊗ 1`. -/
theorem projR_ref_word (w : List (Fin D.letters)) :
    projR sort R (.prod .ref (.word w)) =
      (R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix (WordIdx D.letterDim w) (WordIdx D.letterDim w) ℂ) :=
  SymPlGH.Evaluation.Odd.Record.projR_prod_ref_word ..

namespace SlotPlacementData

variable (hP : ∀ a s, (P a).pass s ∈ Rp.currentCodeMapBank
  (Fin.append (shores (S.codeWord s)) (shores (S.letterWord a)))
  (Fin.append (shores (S.letterWord a)) (shores (S.codeWord s)))
  (Fin.append (currents (S.codeWord s)) (currents (S.letterWord a)))
  (Fin.append (currents (S.letterWord a)) (currents (S.codeWord s)))
  (orderedProductChart (S.codeChart s) (S.letterChart a)) (orderedProductChart (S.letterChart a) (S.codeChart s)))
  (laws : D.Laws)
  (hpass : ∀ (w : List (Fin D.letters)) y'' r r' y,
    L.complexEmbedding ((wordPassage (D.refPassage laws) w).c (y'', r) (r', y)) =
      F.compPass (wordCarrier D F P w) sort R.ι (y'', r) (r', y))

include hP hpass in
/-- **The passage of the reference through a word is realized** by the passage of the frame through the carrier of
the word. -/
theorem realized_passage (w : List (Fin D.letters)) :
    S.Realized sort R (.prod .ref (.word w)) (.prod (.word w) .ref)
      ((wordPassage (D.refPassage laws) w).c.map L.complexEmbedding) := by
  have hc : (wordPassage (D.refPassage laws) w).c.map L.complexEmbedding =
      ((1 : Matrix (WordIdx D.letterDim w) (WordIdx D.letterDim w) ℂ) ⊗ₖ R.ιᴴ) *
        F.framePassage (wordCarrier D F P w) sort *
          (R.ι ⊗ₖ (1 : Matrix (WordIdx D.letterDim w) (WordIdx D.letterDim w) ℂ)) := by
    ext ⟨y'', r⟩ ⟨r', y⟩
    rw [Matrix.map_apply, hpass]
    rfl
  exact LinePlacement.Realized.congr (S.toLine sort) R.ι
    ((S.toLine sort).realized_passage w (S.framePassage_bank sort P hP w) R.iso
      (by rw [R.range]; exact F.framePassage_regular (wordCarrier D F P w) sort)) hc.symm

include hP hpass in
/-- **The inverse passage of the reference through a word is realized** by the adjoint of the passage of the frame,
when the palette is closed under adjoints. -/
theorem realized_passageInv (adj : Rp.AdjointClosed) (w : List (Fin D.letters)) :
    S.Realized sort R (.prod (.word w) .ref) (.prod .ref (.word w))
      ((wordPassage (D.refPassage laws) w).cinv.map L.complexEmbedding) := by
  refine (S.realized_passage sort R P hP laws hpass w).adjoint sort S R adj |>.congr sort S R ?_
  rw [RecordDatum.wordPassage_cinv_eq_adj laws w]
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.map_apply, RecordDatum.adj, Matrix.transpose_apply,
    laws.conj_embedding]
  rfl

end SlotPlacementData

end SymPlGH.Evaluation.Odd.Record
