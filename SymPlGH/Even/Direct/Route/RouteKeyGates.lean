module

public import SymPlGH.Even.Direct.CarrierRightGate
public import SymPlGH.Even.Direct.Route.RouteRailCode

@[expose] public section

attribute [local simp] Function.swap

/-!
# The reader squares of the keys of the route in the coordinates of their letters

See Section 14 (a letter is a supported carrier, its packet with the
projection onto the range of its chart, read in orthonormal verification coordinates of that range; the strand blocks
of a letter are the blocks of the passages of its packet in these coordinates, and the dual carries the mates) and
Lemma 14.24 (the primary actions at the gates, with `c_(v,A) = v`, `c_(v,B) = g⁻¹`).

The strand blocks of the letter of a key in the table are the blocks of the passage of the strand through its packet
moved by the change of coordinates of the letter (`keyPass_conj`), and those of the dual letter are the transposed
blocks moved by the conjugate change (`keyPass_conj_dual`). So the reader square of a key at the gate of a strand
(`RouteKeyGateSquare`) follows from the reader square of the packet reader in the chart of the packet
(`readerSquare_matrix_conj`), with the passage of the reading code through the dual rail read in the table
(`localPassage_variant`, `localPassage_maximal`).

The carrier `W` of a tag at the gate of `A_R` (`routeKeyGateSquare_tag_right`, both orientations): the packet reader
is the class reader `θ(e_J) = E_J` (the mate reader for `Wᵛ`), the packet square is the evaluation identity of the
proof of Lemma 14.13 restricted to `θ(D)` (`carrierRight_readerSquare`, `carrierRight_readerSquare_dual`), and every
copy of the class code passes `A_R` by `g⁻¹`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle
open scoped Matrix

/-- Two unitary moves with the same rows at the two indices have the same entry. -/
theorem unitaryConj_congr {Y Y' Y'' : Type} [Fintype Y] (U : Matrix Y' Y ℂ) (U' : Matrix Y'' Y ℂ) (M : Matrix Y Y ℂ)
    {i j : Y'} {i' j' : Y''} (hi : ∀ c, U i c = U' i' c) (hj : ∀ c, U j c = U' j' c) :
    unitaryConj U M i j = unitaryConj U' M i' j' := by
  simp only [unitaryConj, Matrix.mul_apply, Matrix.conjTranspose_apply, hi, hj]

section Table

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (E : EvenTableLetters D DL DR C)

/-- The blocks of a passage of a strand at numbered colours (zero out of range). -/
def strandBlockAt {X : Type} (P : Matrix (X × Fin q) (Fin q × X) ℂ) (i m : ℕ) : Matrix X X ℂ :=
  if h : i < q ∧ m < q then passageBlock P ⟨i, h.1⟩ ⟨m, h.2⟩ else 0

/-- The strand block at values is the passage block. -/
theorem strandBlockAt_fin {X : Type} (P : Matrix (X × Fin q) (Fin q × X) ℂ) (i m : Fin q) :
    strandBlockAt P i m = passageBlock P i m := by
  unfold strandBlockAt
  rw [dite_eq_left (show (i : ℕ) < q ∧ (m : ℕ) < q from ⟨i.isLt, m.isLt⟩)]

variable (D DL DR C) in
/-- **The blocks of the passage of a strand through the packet of a key**, at numbered colours (zero out of range). -/
abbrev keyPacketBlock (k : EntranceTableKey D period phasePeriod DL DR) (s : Bool) (i m : ℕ) :
    Matrix (entranceTableSegment D DL DR C k).Index (entranceTableSegment D DL DR C k).Index ℂ :=
  strandBlockAt (packetPassage (entranceTableSegment D DL DR C k).packet s).operator i m

/-- The key packet block at values is the block of the packet passage. -/
theorem keyPacketBlock_fin (k : EntranceTableKey D period phasePeriod DL DR) (s : Bool) (i m : Fin q) :
    keyPacketBlock D DL DR C k s i m =
      passageBlock (packetPassage (entranceTableSegment D DL DR C k).packet s).operator i m :=
  strandBlockAt_fin _ i m

/-- **The strand blocks of the letter of a key are the packet blocks moved to the coordinates of the letter**
(Theorem 14.1). -/
theorem keyPass_conj (k : EntranceTableKey D period phasePeriod DL DR) (s : Bool) (i m : Fin q)
    (a' a : Fin (E.dim (tableLetterIndex D DL DR k))) :
    E.K.complexEmbedding (E.pass s (tableLetterIndex D DL DR k, false) i m a' a) =
      unitaryConj (letterChange E k) (keyPacketBlock D DL DR C k s i m) a' a := by
  have h := E.numberedPassage_read s k i m (finCongr (E.dim_index k) a') (finCongr (E.dim_index k) a)
  simp only [finCongr_apply, Fin.val_cast] at h
  rw [h, keyPacketBlock_fin]
  change passageBlock (transportCodePassage (chartComparison _ (E.numberedChart k)) _) i m _ _ = _
  rw [transportCodePassage_block']
  refine unitaryConj_congr _ _ _ (fun c => ?_) (fun c => ?_)
  all_goals
    simp only [chartComparison, EvenTableLetters.numberedChart, letterChange, letterCoordEquiv, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.submatrix_apply, id, Equiv.trans_apply, finCongr_apply]

/-- **The strand blocks of the dual letter of a key are the transposed packet blocks moved by the conjugate
change** (Theorem 14.1): the dual letter carries the genuine mates. -/
theorem keyPass_conj_dual (k : EntranceTableKey D period phasePeriod DL DR) (s : Bool) (i m : Fin q)
    (a' a : Fin (E.dim (tableLetterIndex D DL DR k))) :
    E.K.complexEmbedding (E.pass s (tableLetterIndex D DL DR k, true) i m a' a) =
      unitaryConj ((letterChange E k).map star)
        (strandBlockAt (oppositeProbePassage (packetPassage (entranceTableSegment D DL DR C k).packet s).operator)
          i m) a' a := by
  have hmate := E.mate s (tableLetterIndex D DL DR k, false) ((E.mem_oldLetters _).mpr ⟨k, rfl⟩) i m a' a
  simp only [Bool.not_false] at hmate
  rw [hmate, keyPass_conj E k s m i a a', strandBlockAt_fin, passageBlock_oppositeProbePassage,
    ← keyPacketBlock_fin, ← unitaryConj_transpose]
  rfl

end Table

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping)

/-- The passage of a copy of the class code through the dual rail of `A_R`, read in the table, is the entry of
`g⁻¹` (Lemma 14.24: `c_(v,B) = g⁻¹` for every copy). -/
theorem railTab_right_variant (w : ClassVariant D DL DR C) (r : ℕ) (m m' : Fin q)
    (x x' : EntranceCodeType D (L := L) (T := T) DR .classCode) :
    star ((routeLetters X).railTab true (.inl w) (r, true) ((routeLetters X).Ts.eZ .classCode x)
      ((routeLetters X).Ts.eZ .classCode x') m' m) =
      (classStrandR D DL DR C (nativeSourceOne C.large))ᴴ (x, m') (m, x') := by
  have h := (routeLetters X).localPassage_variant true w m m' x' x
  simp only [EvenTableLetters.railTab, ite_true]
  rw [h]
  rfl

/-- The change of coordinates of the letter of a tag, from the classes of its carrier. -/
abbrev tagChange (tag : RightCarryLabel period phasePeriod) :
    Matrix (Fin ((routeLetters X).dim (tableLetterIndex D DL DR (.inl (.inl tag))))) (carrierFine D DR) ℂ :=
  letterChange (routeLetters X) (.inl (.inl tag))

/-- **The reader of the labelled name of a tag** (Lemma 13.23): the class reader `E_J` moved by the change of
coordinates of its letter. -/
theorem routeKeyLabelledName_reader_tag (tag : RightCarryLabel period phasePeriod) :
    ∀ x, (routeKeyLabelledName X (.inl (.inl tag))).reader.proj x =
      unitaryConj (tagChange X tag) (embeddedOperator (diagonalReaderOf (Equiv.refl (carrierFine D DR))) x) :=
  fun _ => rfl

/-- **The reader of the dual of the labelled name of a tag** (Section 13): the mate class reader
`E_J` moved by the conjugate change of coordinates. -/
theorem routeKeyLabelledName_readerDual_tag (tag : RightCarryLabel period phasePeriod) :
    ∀ x, (routeKeyLabelledName X (.inl (.inl tag))).readerDual.proj x =
      unitaryConj ((tagChange X tag).map star)
        (embeddedOperator (diagonalReaderOf (Equiv.refl (carrierFine D DR))) x) :=
  fun _ => rfl

/-- The strand blocks of the letter of a tag are the blocks of the passages of its packet moved by the change of
coordinates of the letter. -/
theorem keyPass_conj_tag (tag : RightCarryLabel period phasePeriod) (s : Bool) (i m : Fin q)
    (a' a : Fin ((routeLetters X).dim (tableLetterIndex D DL DR (.inl (.inl tag))))) :
    (routeLetters X).K.complexEmbedding
        ((routeLetters X).pass s (tableLetterIndex D DL DR (.inl (.inl tag)), false) i m a' a) =
      unitaryConj (tagChange X tag) (strandBlockAt (packetPassage (C.packetAt DL.control tag).val s).operator i m)
        a' a :=
  keyPass_conj (routeLetters X) (.inl (.inl tag)) s i m a' a

/-- The strand blocks of the dual letter of a tag are the transposed blocks moved by the conjugate change. -/
theorem keyPass_conj_tag_dual (tag : RightCarryLabel period phasePeriod) (s : Bool) (i m : Fin q)
    (a' a : Fin ((routeLetters X).dim (tableLetterIndex D DL DR (.inl (.inl tag))))) :
    (routeLetters X).K.complexEmbedding
        ((routeLetters X).pass s (tableLetterIndex D DL DR (.inl (.inl tag)), true) i m a' a) =
      unitaryConj ((tagChange X tag).map star)
        (strandBlockAt (oppositeProbePassage (packetPassage (C.packetAt DL.control tag).val s).operator) i m) a' a :=
  keyPass_conj_dual (routeLetters X) (.inl (.inl tag)) s i m a' a

/-- **The packet square of a carrier at the gate of `A_R`, with the passage of a copy through the dual rail read in
the table** (proof of Lemmas 14.13 and 14.24). -/
theorem tagRightPacketSquare (tag : RightCarryLabel period phasePeriod) (w : ClassVariant D DL DR C) (r : ℕ)
    (x' : (localFamily (R := ClassVariant D DL DR C) (routeCodes X)).X (.inl w)) (m i : Fin q) :
    strandBlockAt (C.packetAt DL.control tag).val.right.operator i m *
        embeddedOperator (diagonalReaderOf (Equiv.refl (carrierFine D DR))) x' =
      ∑ x : (localFamily (R := ClassVariant D DL DR C) (routeCodes X)).X (.inl w), ∑ m' : Fin q,
        star ((routeLetters X).railTab true (.inl w) (r, true) ((routeLetters X).Ts.eZ .classCode x)
          ((routeLetters X).Ts.eZ .classCode x') m' m) •
        (embeddedOperator (diagonalReaderOf (Equiv.refl (carrierFine D DR))) x *
          strandBlockAt (C.packetAt DL.control tag).val.right.operator i m') := by
  rw [strandBlockAt_fin]
  refine (carrierRight_readerSquare D DL DR C X.finite tag (nativeSourceOne C.large) i m x').trans
    (Fintype.sum_equiv (Equiv.refl _) _ _ fun x => Finset.sum_congr rfl fun m' _ => ?_)
  rw [strandBlockAt_fin]
  exact congrArg (· • _) (railTab_right_variant X w r m m' x x').symm

/-- **The packet square of the mate carrier at the gate of `A_R`** (proof of Lemmas 14.13 and 14.24: genuine bends
give the duals). -/
theorem tagRightPacketSquare_dual (tag : RightCarryLabel period phasePeriod) (w : ClassVariant D DL DR C) (r : ℕ)
    (x' : (localFamily (R := ClassVariant D DL DR C) (routeCodes X)).X (.inl w)) (m i : Fin q) :
    strandBlockAt (oppositeProbePassage (C.packetAt DL.control tag).val.right.operator) i m *
        embeddedOperator (diagonalReaderOf (Equiv.refl (carrierFine D DR))) x' =
      ∑ x : (localFamily (R := ClassVariant D DL DR C) (routeCodes X)).X (.inl w), ∑ m' : Fin q,
        star ((routeLetters X).railTab true (.inl w) (r, true) ((routeLetters X).Ts.eZ .classCode x)
          ((routeLetters X).Ts.eZ .classCode x') m' m) •
        (embeddedOperator (diagonalReaderOf (Equiv.refl (carrierFine D DR))) x *
          strandBlockAt (oppositeProbePassage (C.packetAt DL.control tag).val.right.operator) i m') := by
  rw [strandBlockAt_fin]
  refine (carrierRight_readerSquare_dual D DL DR C X.finite tag (nativeSourceOne C.large) i m x').trans
    (Fintype.sum_equiv (Equiv.refl _) _ _ fun x => Finset.sum_congr rfl fun m' _ => ?_)
  rw [strandBlockAt_fin]
  exact congrArg (· • _) (railTab_right_variant X w r m m' x x').symm

/-- **The carrier of a tag has the reader square at the gate of `A_R`, in both orientations** (Lemma 14.24: at a
`B` gate it is the restriction to `θ(D)` of the cable identity for evaluation; Lemma 14.13): the class reader of
`W` and the mate class reader of `Wᵛ`, moved to the coordinates of the letter, with every copy of the class code
passing the dual rail of `A_R` by `g⁻¹`. -/
theorem routeKeyGateSquare_tag_right (tag : RightCarryLabel period phasePeriod) (o : Bool) :
    RouteKeyGateSquare X R (.inl (.inl tag)) o true := by
  cases o
  · intro x' m i a' a
    simp only [routeKeyLabelledName_reader_tag]
    exact readerSquare_matrix_conj (F₀ := routeCodes X) (t := .inl (sourceVariant D DL DR C tag.start))
      (fun x => embeddedOperator (diagonalReaderOf (Equiv.refl (carrierFine D DR))) x)
      (tagChange X tag) (letterChange_iso (routeLetters X) _) q q
      (fun t => (routeLetters X).railTab true t ((routeTable X R).L.strand true, true))
      (fun c j => (routeLetters X).Ts.eZ c j) (strandBlockAt (C.packetAt DL.control tag).val.right.operator)
      (fun i m a' a => (routeLetters X).K.complexEmbedding
        ((routeLetters X).pass true (tableLetterIndex D DL DR (.inl (.inl tag)), false) i m a' a))
      (fun i m a' a => keyPass_conj_tag X tag true i m a' a)
      (fun x' m i => tagRightPacketSquare X tag (sourceVariant D DL DR C tag.start) _ x' m i) x' m i a' a
  · intro x' m i a' a
    simp only [routeKeyLabelledName_readerDual_tag]
    exact readerSquare_matrix_conj (F₀ := routeCodes X)
      (t := .inl (carryVariantPerm D DL DR C X.fixed X.finite tag (sourceVariant D DL DR C tag.start)))
      (fun x => embeddedOperator (diagonalReaderOf (Equiv.refl (carrierFine D DR))) x)
      ((tagChange X tag).map star) (map_star_iso (letterChange_iso (routeLetters X) _)) q q
      (fun t => (routeLetters X).railTab true t ((routeTable X R).L.strand true, true))
      (fun c j => (routeLetters X).Ts.eZ c j)
      (strandBlockAt (oppositeProbePassage (C.packetAt DL.control tag).val.right.operator))
      (fun i m a' a => (routeLetters X).K.complexEmbedding
        ((routeLetters X).pass true (tableLetterIndex D DL DR (.inl (.inl tag)), true) i m a' a))
      (fun i m a' a => keyPass_conj_tag_dual X tag true i m a' a)
      (fun x' m i => tagRightPacketSquare_dual X tag _ _ x' m i) x' m i a' a

end Route

end SymPlGH.Record.Direct
