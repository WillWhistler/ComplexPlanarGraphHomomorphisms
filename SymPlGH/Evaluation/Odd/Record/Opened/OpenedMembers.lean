module

public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedFamily
public import SymPlGH.Evaluation.Odd.Record.OuterCodeLocal
public import SymPlGH.Problem.Paid.PaidSuccessiveCarrierPassage
public import SymPlGH.Core.Physical.PhysicalRegularTwoCarrierOpening
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# The passages through the opened words as members of the palette

Section 15 (the actual opened maps are composites of openings of actual maps of the palette),
Lemma 15.17 (actual half-passages and actual mutual symmetries, including with the old codes),
Theorem 15.11 (the passages of the outer codes through the charged letters and
their crossings are members), Lemma 13.19 (successive passages through a word).

* `oldCable_mem`: the passage of an outer code through an opened word is a member;
* `OpenedCode.ambPassA`, `OpenedCode.ambCable`, `OpenedCode.ambCable_mem`: the passage of the opened word of a new code
  through the opened word of another, at the letters by its members and at the pins by the inverses of the passages
  of the outer codes, is a member.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.CopyPartition
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes
  SymPlGH.Decision.Spaces Word
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}

open scoped Notation.Lp

/-! ## Compressing the passing object of a passage -/

section Compress

variable {K K' Y Z : Type} [Fintype K] [DecidableEq K] [Fintype K'] [DecidableEq K'] [Fintype Y] [DecidableEq Y]
  [Fintype Z] [DecidableEq Z]

/-- **The compression of the passing object of successive passages** is the successive passage of the compressions,
when the second passage keeps the range of the compression. -/
theorem compressPass_successive (A : Matrix (Y × K) (K × Y) ℂ) (B : Matrix (Z × K) (K × Z) ℂ) (J : Matrix K K' ℂ)
    (iso : Jᴴ * J = 1) (keepB : MatrixPassNatural B B (J * Jᴴ)) :
    ((1 : Matrix (Y × Z) (Y × Z) ℂ) ⊗ₖ J)ᴴ * successiveCarrierPassage A B * (J ⊗ₖ (1 : Matrix (Y × Z) (Y × Z) ℂ)) =
      successiveCarrierPassage (((1 : Matrix Y Y ℂ) ⊗ₖ J)ᴴ * A * (J ⊗ₖ (1 : Matrix Y Y ℂ)))
        (((1 : Matrix Z Z ℂ) ⊗ₖ J)ᴴ * B * (J ⊗ₖ (1 : Matrix Z Z ℂ))) := by
  have support : Bᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ (J * Jᴴ)) = ((J * Jᴴ) ⊗ₖ (1 : Matrix Z Z ℂ)) * Bᴴ := by
    have h := congrArg Matrix.conjTranspose keepB
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      Matrix.conjTranspose_conjTranspose] at h
    exact h.symm
  have e := restrictProbePassage_successive J Aᴴ Bᴴ (restrictProbePassage_block_slide_of_projection Bᴴ J iso support)
  rw [restrictProbePassage_eq_kron, restrictProbePassage_eq_kron, restrictProbePassage_eq_kron] at e
  have e2 := congrArg Matrix.conjTranspose e
  unfold successiveCarrierPassage
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc] at e2 ⊢
  exact e2

/-- **The literal passage is natural for every map of the passing object.** -/
theorem literal_natural (M : Matrix K K' ℂ) :
    MatrixPassNatural (coordinateCodeExchange (D := K') (X := Y)) (coordinateCodeExchange (D := K) (X := Y)) M := by
  rw [matrixPassNatural_iff_block]
  intro v u
  simp only [coordinateCodeExchange_block, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

/-- The literal passage keeps every range. -/
theorem literal_keep (M : Matrix K K ℂ) :
    MatrixPassNatural (coordinateCodeExchange (D := K) (X := Y)) (coordinateCodeExchange (D := K) (X := Y)) M :=
  literal_natural M

/-- The compression of the literal passage is the literal passage. -/
theorem literal_compress (J : Matrix K K' ℂ) (iso : Jᴴ * J = 1) :
    ((1 : Matrix Y Y ℂ) ⊗ₖ J)ᴴ * coordinateCodeExchange (D := K) (X := Y) * (J ⊗ₖ (1 : Matrix Y Y ℂ)) =
      coordinateCodeExchange (D := K') (X := Y) := by
  have h := literal_natural (Y := Y) J
  unfold MatrixPassNatural at h
  rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, iso, Matrix.one_kronecker_one, Matrix.one_mul]

/-- The list cable of passages natural for `M` is natural for `M`. -/
theorem listCable_keep (f : Fin (Charged.dLetters period) → Matrix (Fin q × K) (K × Fin q) ℂ) (M : Matrix K K ℂ) :
    ∀ w : List (Fin (Charged.dLetters period)), (∀ a ∈ w, MatrixPassNatural (f a) (f a) M) →
      MatrixPassNatural (listCable f w) (listCable f w) M
  | [], _ => literal_keep M
  | a :: w, h => MatrixPassNatural.successiveCarrier (h a List.mem_cons_self)
      (listCable_keep f M w fun b hb => h b (List.mem_cons_of_mem a hb))

/-- **The compression of the passing object of a passage through a word** is the passage of the compressions. -/
theorem listCable_compress (f : Fin (Charged.dLetters period) → Matrix (Fin q × K) (K × Fin q) ℂ)
    (g : Fin (Charged.dLetters period) → Matrix (Fin q × K') (K' × Fin q) ℂ) (J : Matrix K K' ℂ) (iso : Jᴴ * J = 1) :
    ∀ w : List (Fin (Charged.dLetters period)), (∀ a ∈ w, MatrixPassNatural (f a) (f a) (J * Jᴴ)) →
      (∀ a ∈ w, ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ J)ᴴ * f a * (J ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) = g a) →
      ((1 : Matrix (WordIdx (fun _ : Fin (Charged.dLetters period) => q) w)
          (WordIdx (fun _ : Fin (Charged.dLetters period) => q) w) ℂ) ⊗ₖ J)ᴴ * listCable f w *
        (J ⊗ₖ (1 : Matrix (WordIdx (fun _ : Fin (Charged.dLetters period) => q) w)
          (WordIdx (fun _ : Fin (Charged.dLetters period) => q) w) ℂ)) = listCable g w
  | [], _, _ => literal_compress J iso
  | a :: w, hk, hc => by
    show _ * successiveCarrierPassage (f a) (listCable f w) * _ = successiveCarrierPassage (g a) (listCable g w)
    rw [compressPass_successive _ _ J iso (listCable_keep f (J * Jᴴ) w fun b hb => hk b (List.mem_cons_of_mem a hb)),
      hc a List.mem_cons_self,
      listCable_compress f g J iso w (fun b hb => hk b (List.mem_cons_of_mem a hb))
        (fun b hb => hc b (List.mem_cons_of_mem a hb))]

end Compress

/-! ## The outer codes and the new codes passing the opened words -/

section Members

variable {X : SupportFinePalette (core D.presentation) pair.rightSupport pair.leftSupport}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ X.palette.rightOrder}
  (xfer : FineToLocal D period X hl hr) (C : FramedCyclicPresentation D period) (positive : 0 < q)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))

variable (S)

include xfer in
/-- **The passage of an outer code through the one-slot algebra is a member** (for Lemma 15.17). -/
theorem pinCable_mem (o : Bool) :
    successiveCarrierPassage (S.outer.cross o false) (S.outer.cross o true) ∈ (Lp).currentCodeMapBank
      (Fin.append (shores (outerCodeWord D period o)) (shores (oneSlotWord D period)))
      (Fin.append (shores (oneSlotWord D period)) (shores (outerCodeWord D period o)))
      (Fin.append (currents (outerCodeWord D period o)) (currents (oneSlotWord D period)))
      (Fin.append (currents (oneSlotWord D period)) (currents (outerCodeWord D period o)))
      (orderedProductChart (outerCodeChart S.charts o) (oneSlotChart S))
      (orderedProductChart (oneSlotChart S) (outerCodeChart S.charts o)) := by
  have hm := (Lp).currentCodeMapBank_successiveCarrierPassage (outerCodeChart_iso S.charts o)
    (outerCodeChart_iso S.charts false) (outerCodeChart_iso S.charts true)
    (outerCode_cross xfer S.charts S.hL S.hR o false) (outerCode_cross xfer S.charts S.hL S.hR o true)
    (outerCode_wire xfer S.charts false) (outerCode_wire xfer S.charts true)
  refine (Lp).currentCodeMapBank_recastCuts hm rfl rfl ?_ ?_ ?_ ?_ (Equiv.refl _) (Equiv.refl _) ?_ ?_
  · exact (congrArg (Fin.append (shores (outerCodeWord D period o)))
      (shores_tensor (outerCodeWord D period false) (outerCodeWord D period true))).symm
  · exact (congrArg (fun f => Fin.append f (shores (outerCodeWord D period o)))
      (shores_tensor (outerCodeWord D period false) (outerCodeWord D period true))).symm
  · exact (congrArg (Fin.append (currents (outerCodeWord D period o)))
      (currents_tensor (outerCodeWord D period false) (outerCodeWord D period true))).symm
  · exact (congrArg (fun f => Fin.append f (currents (outerCodeWord D period o)))
      (currents_tensor (outerCodeWord D period false) (outerCodeWord D period true))).symm
  · ext z ⟨x, ⟨y₁, y₂⟩⟩
    rfl
  · ext z ⟨⟨y₁, y₂⟩, x⟩
    rfl

/-- The passage of an outer code through an opened word: through the two pins, then the letters. -/
theorem oldCable_eq (o : Bool) (w : List (Fin (Charged.dLetters period))) :
    oldCable S o w = successiveCarrierPassage (successiveCarrierPassage (S.outer.cross o false) (S.outer.cross o true))
      (listCable (fun a => (chargedDCarrier period S.V S.W a).pass o) w) := by
  rw [← oldWordCarrier_pass]
  rfl

include xfer C positive in
/-- **The passage of an outer code through an opened word is a member** (Theorem 15.11 and
Lemma 13.19). -/
theorem oldCable_mem (o : Bool) (w : List (Fin (Charged.dLetters period))) :
    oldCable S o w ∈ (Lp).currentCodeMapBank
      (Fin.append (shores (outerCodeWord D period o)) (shores (openedKeptWord D period w)))
      (Fin.append (shores (openedKeptWord D period w)) (shores (outerCodeWord D period o)))
      (Fin.append (currents (outerCodeWord D period o)) (currents (openedKeptWord D period w)))
      (Fin.append (currents (openedKeptWord D period w)) (currents (outerCodeWord D period o)))
      (orderedProductChart (outerCodeChart S.charts o) (openedKeptChart S w))
      (orderedProductChart (openedKeptChart S w) (outerCodeChart S.charts o)) := by
  have word := listCable_mem C positive (outerCodeChart_iso S.charts o) (outerCode_wire xfer S.charts o)
    (fun a => (chargedDCarrier period S.V S.W a).pass o) w (fun a _ => chargedPass_mem xfer S a o)
  have hm := (Lp).currentCodeMapBank_successiveCarrierPassage (outerCodeChart_iso S.charts o) (oneSlotChart_iso S)
    (chargedWordChart_iso w) (pinCable_mem S xfer o) word (oneSlot_wire S xfer) (chargedWordChart_wire C positive w)
  rw [oldCable_eq]
  refine (Lp).currentCodeMapBank_recastCuts hm rfl rfl ?_ ?_ ?_ ?_ (Equiv.refl _) (Equiv.refl _) ?_ ?_
  · exact (congrArg (Fin.append (shores (outerCodeWord D period o)))
      (shores_tensor (oneSlotWord D period) (keptPalWord D period w))).symm
  · exact (congrArg (fun f => Fin.append f (shores (outerCodeWord D period o)))
      (shores_tensor (oneSlotWord D period) (keptPalWord D period w))).symm
  · exact (congrArg (Fin.append (currents (outerCodeWord D period o)))
      (currents_tensor (oneSlotWord D period) (keptPalWord D period w))).symm
  · exact (congrArg (fun f => Fin.append f (currents (outerCodeWord D period o)))
      (currents_tensor (oneSlotWord D period) (keptPalWord D period w))).symm
  · ext z ⟨x, ⟨y₁, y₂⟩⟩
    rfl
  · ext z ⟨⟨y₁, y₂⟩, x⟩
    rfl

variable {S}

namespace OpenedCode

variable (O : OpenedCode S)

/-- The half-passage of the opened word of the code through a letter: its member at a letter of charge `±1`, the
literal exchange at the other letters. -/
def ambPassA (a : Fin (Charged.dLetters period)) :
    Matrix (Fin q × openedIdx S O.word) (openedIdx S O.word × Fin q) ℂ :=
  if h : Charged.IsKeptD period a then O.passA a h else coordinateCodeExchange (D := openedIdx S O.word) (X := Fin q)

/-- The ambient passage of a kept letter is its passage. -/
theorem ambPassA_kept (a : Fin (Charged.dLetters period)) (ha : Charged.IsKeptD period a) :
    O.ambPassA a = O.passA a ha := dite_eq_left ha

/-- **The passage of the opened word of the code through an opened word** (Lemma 15.17): the inverses of the passages
of the outer codes through the opened word of the code at the pins, its half-passages at the letters. -/
def ambCable (w : List (Fin (Charged.dLetters period))) :
    Matrix (openedIdx S w × openedIdx S O.word) (openedIdx S O.word × openedIdx S w) ℂ :=
  successiveCarrierPassage (successiveCarrierPassage (oldCable S false O.word)ᴴ (oldCable S true O.word)ᴴ)
    (listCable O.ambPassA w)

include xfer C positive conj keep in
/-- **The passage of the opened word of a new code through an opened word of letters of charge `±1` is a member.** -/
theorem ambCable_mem (w : List (Fin (Charged.dLetters period))) (hw : ∀ a ∈ w, Charged.IsKeptD period a) :
    O.ambCable w ∈ (Lp).currentCodeMapBank
      (Fin.append (shores (openedKeptWord D period O.word)) (shores (openedKeptWord D period w)))
      (Fin.append (shores (openedKeptWord D period w)) (shores (openedKeptWord D period O.word)))
      (Fin.append (currents (openedKeptWord D period O.word)) (currents (openedKeptWord D period w)))
      (Fin.append (currents (openedKeptWord D period w)) (currents (openedKeptWord D period O.word)))
      (orderedProductChart (openedKeptChart S O.word) (openedKeptChart S w))
      (orderedProductChart (openedKeptChart S w) (openedKeptChart S O.word)) := by
  have pinF := local_adjoint C conj keep (oldCable_mem S xfer C positive false O.word)
  have pinT := local_adjoint C conj keep (oldCable_mem S xfer C positive true O.word)
  have hwire : (1 : Matrix (openedIdx S O.word) (openedIdx S O.word) ℂ) ∈ (Lp).currentCodeMapBank
      (shores (openedKeptWord D period O.word)) (shores (openedKeptWord D period O.word))
      (currents (openedKeptWord D period O.word)) (currents (openedKeptWord D period O.word))
      (openedKeptChart S O.word) (openedKeptChart S O.word) :=
    opened_wire (S := S) xfer (chargedWordChart_wire C positive O.word)
  have pins := (Lp).currentCodeMapBank_successiveCarrierPassage (openedKeptChart_iso S O.word)
    (outerCodeChart_iso S.charts false) (outerCodeChart_iso S.charts true) pinF pinT
    (outerCode_wire xfer S.charts false) (outerCode_wire xfer S.charts true)
  have pins' : successiveCarrierPassage (oldCable S false O.word)ᴴ (oldCable S true O.word)ᴴ ∈
      (Lp).currentCodeMapBank
      (Fin.append (shores (openedKeptWord D period O.word)) (shores (oneSlotWord D period)))
      (Fin.append (shores (oneSlotWord D period)) (shores (openedKeptWord D period O.word)))
      (Fin.append (currents (openedKeptWord D period O.word)) (currents (oneSlotWord D period)))
      (Fin.append (currents (oneSlotWord D period)) (currents (openedKeptWord D period O.word)))
      (orderedProductChart (openedKeptChart S O.word) (oneSlotChart S))
      (orderedProductChart (oneSlotChart S) (openedKeptChart S O.word)) := by
    refine (Lp).currentCodeMapBank_recastCuts pins rfl rfl ?_ ?_ ?_ ?_ (Equiv.refl _) (Equiv.refl _) ?_ ?_
    · exact (congrArg (Fin.append (shores (openedKeptWord D period O.word)))
        (shores_tensor (outerCodeWord D period false) (outerCodeWord D period true))).symm
    · exact (congrArg (fun f => Fin.append f (shores (openedKeptWord D period O.word)))
        (shores_tensor (outerCodeWord D period false) (outerCodeWord D period true))).symm
    · exact (congrArg (Fin.append (currents (openedKeptWord D period O.word)))
        (currents_tensor (outerCodeWord D period false) (outerCodeWord D period true))).symm
    · exact (congrArg (fun f => Fin.append f (currents (openedKeptWord D period O.word)))
        (currents_tensor (outerCodeWord D period false) (outerCodeWord D period true))).symm
    · ext z ⟨x, ⟨y₁, y₂⟩⟩
      rfl
    · ext z ⟨⟨y₁, y₂⟩, x⟩
      rfl
  have word := listCable_mem C positive (openedKeptChart_iso S O.word) hwire O.ambPassA w fun a ha => by
    rw [O.ambPassA_kept a (hw a ha)]
    exact O.passMem a _
  have hm := (Lp).currentCodeMapBank_successiveCarrierPassage (openedKeptChart_iso S O.word) (oneSlotChart_iso S)
    (chargedWordChart_iso w) pins' word (oneSlot_wire S xfer) (chargedWordChart_wire C positive w)
  refine (Lp).currentCodeMapBank_recastCuts hm rfl rfl ?_ ?_ ?_ ?_ (Equiv.refl _) (Equiv.refl _) ?_ ?_
  · exact (congrArg (Fin.append (shores (openedKeptWord D period O.word)))
      (shores_tensor (oneSlotWord D period) (keptPalWord D period w))).symm
  · exact (congrArg (fun f => Fin.append f (shores (openedKeptWord D period O.word)))
      (shores_tensor (oneSlotWord D period) (keptPalWord D period w))).symm
  · exact (congrArg (Fin.append (currents (openedKeptWord D period O.word)))
      (currents_tensor (oneSlotWord D period) (keptPalWord D period w))).symm
  · exact (congrArg (fun f => Fin.append f (currents (openedKeptWord D period O.word)))
      (currents_tensor (oneSlotWord D period) (keptPalWord D period w))).symm
  · ext z ⟨x, ⟨y₁, y₂⟩⟩
    rfl
  · ext z ⟨⟨y₁, y₂⟩, x⟩
    rfl

/-- The inverse passage of an outer code keeps the range of the code on its passing object. -/
theorem oldCable_adj_keep (o : Bool) :
    MatrixPassNatural (oldCable S o O.word)ᴴ (oldCable S o O.word)ᴴ (O.emb * O.embᴴ) := by
  have h := (matrixCarrierNaturality_iff_block _ _ _).mpr (O.oldE o)
  have h2 := congrArg Matrix.conjTranspose h
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    Matrix.conjTranspose_conjTranspose] at h2
  unfold MatrixPassNatural
  exact h2.symm

/-- Compressing the adjoint old cable by the embedding gives the adjoint old mixed passage. -/
theorem oldCable_adj_compress (o : Bool) :
    ((1 : Matrix (S.outer.X o) (S.outer.X o) ℂ) ⊗ₖ O.emb)ᴴ * (oldCable S o O.word)ᴴ *
        (O.emb ⊗ₖ (1 : Matrix (S.outer.X o) (S.outer.X o) ℂ)) = (oldMix S O.code O.word O.emb o)ᴴ := by
  unfold oldMix
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- **The compression of the passage of the opened word of a code through an opened word to the code** is the
passage of the code (the passages through the pins and the letters keep its range). -/
theorem ambCable_compress (w : List (Fin (Charged.dLetters period))) (hw : ∀ a ∈ w, Charged.IsKeptD period a) :
    ((1 : Matrix (openedIdx S w) (openedIdx S w) ℂ) ⊗ₖ O.emb)ᴴ * O.ambCable w *
        (O.emb ⊗ₖ (1 : Matrix (openedIdx S w) (openedIdx S w) ℂ)) = O.cable w := by
  have kw : ∀ a ∈ w, MatrixPassNatural (O.ambPassA a) (O.ambPassA a) (O.emb * O.embᴴ) := fun a ha => by
    rw [O.ambPassA_kept a (hw a ha)]
    exact O.passRange a (hw a ha)
  have cw : ∀ a ∈ w, ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ O.emb)ᴴ * O.ambPassA a *
      (O.emb ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) = O.letterPass a := fun a ha => by
    rw [O.ambPassA_kept a (hw a ha), O.passEq a (hw a ha), O.letterPass_kept a (hw a ha)]
  unfold ambCable cable wordCable
  rw [compressPass_successive _ _ O.emb O.embIso (listCable_keep O.ambPassA _ w kw),
    compressPass_successive _ _ O.emb O.embIso (O.oldCable_adj_keep true), O.oldCable_adj_compress false,
    O.oldCable_adj_compress true, listCable_compress O.ambPassA O.letterPass O.emb O.embIso w kw cw]

end OpenedCode

/-- **The crossing of the new codes is the compression of the member** (`crossEq`): the passage of the opened word of
the first through the opened word of the second, compressed by the two isometries. -/
theorem crossW_eq (Os Ot : OpenedCode S) :
    (Ot.emb ⊗ₖ Os.emb)ᴴ * Os.ambCable Ot.word * (Os.emb ⊗ₖ Ot.emb) = newCross Os Ot := by
  have hc := Os.ambCable_compress Ot.word Ot.kept
  have f1 : Ot.emb ⊗ₖ Os.emb = ((1 : Matrix (openedIdx S Ot.word) (openedIdx S Ot.word) ℂ) ⊗ₖ Os.emb) *
      (Ot.emb ⊗ₖ (1 : Matrix Os.code.H Os.code.H ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have f2 : Os.emb ⊗ₖ Ot.emb = (Os.emb ⊗ₖ (1 : Matrix (openedIdx S Ot.word) (openedIdx S Ot.word) ℂ)) *
      ((1 : Matrix Os.code.H Os.code.H ℂ) ⊗ₖ Ot.emb) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  unfold newCross
  rw [restrictProbePassage_eq_kron, ← hc, f1, f2, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker
    Ot.emb (1 : Matrix Os.code.H Os.code.H ℂ), Matrix.conjTranspose_one]
  simp only [Matrix.mul_assoc]

end Members

end SymPlGH.Evaluation.Odd.Record
