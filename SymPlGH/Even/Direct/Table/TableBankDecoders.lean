module

public import SymPlGH.Even.Direct.BankDecoderTable
public import SymPlGH.Even.Direct.Table.TableVacua
public import SymPlGH.Problem.Native.NativeFoldedBankDecoder

/-!
# The decoders of the bank currents in the replay table

Lemmas 14.7 and 14.20. The decoder `d_M = diag j_M` of a current `M` of the bank of the shore `s` is a decoder
coupon of the table on `[(n, true), A_s]`, `n` the letter of `M` (the bend of `d_M` along the dual letter); it
is the decoder of the inverse current of the vacuum coupon of `M` (TableVacua). Its entry at `[a', i]` is the
coordinate `a'` of the letter at the diagonal colouring `(i, i)` of the physical word of `M`. It has its own
root square and its opposite square in the state form, read from the squares of the folded
decoder of the selected current (`selectedBank_foldedDecoder_ownDiagonal`,
`selectedBank_foldedDecoder_opposite`).

* `diagonalDecoder_read`: the diagonal decoder through the coordinates of the letter is the diagonal row of
  the coordinates.
* `bankDecoderEntry`: the entry of the decoder coupon.
* `EvenTableLetters.bankDecoder_ownSquare_table`, `EvenTableLetters.bankDecoder_oppositeSquareL_table`,
  `EvenTableLetters.bankDecoder_oppositeSquareR_table`: the three decoder laws on `[(n, true)]`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
  FieldReaderCycle
open scoped BigOperators Matrix Kronecker

section Read

variable {I Bw S A : Type} [Fintype I] [DecidableEq I] [Fintype Bw] [DecidableEq Bw] [Fintype S] [DecidableEq S]
  [Fintype A]

omit [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S] in
/-- The conjugate transpose of a pin chart reads the pinned rows. -/
theorem pinChart_conjTranspose_mul (f : (I × I) ↪ Bw) (J : Matrix Bw S ℂ) (p : I × I) (s : S) :
    ((physicalPinChart f)ᴴ * J) p s = J (f p) s := by
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, physicalPinChart]

omit [DecidableEq Bw] in
/-- **The diagonal decoder in the coordinates of the letter** (for Lemma 14.13): for a chart `K Jc` of the letter with
`K` isometric, and coordinates `J` of the same range, `(Δᴴ Jc (Jᴴ K Jc)ᴴ)(i, s) = (Kᴴ J)((i, i), s)`. -/
theorem diagonalDecoder_read (K : Matrix Bw (I × I) ℂ) (hK : Kᴴ * K = 1) (Jc : Matrix (I × I) A ℂ)
    (J : Matrix Bw S ℂ) (hJ : Jᴴ * J = 1) (range : J * Jᴴ = (K * Jc) * (K * Jc)ᴴ) (i : I) (s : S) :
    ((coordinateCopy (C := I))ᴴ * Jc * (Jᴴ * (K * Jc))ᴴ) i s = (Kᴴ * J) (i, i) s := by
  have mid : Jc * (Jᴴ * (K * Jc))ᴴ = Kᴴ * J :=
    calc Jc * (Jᴴ * (K * Jc))ᴴ = Jc * ((K * Jc)ᴴ * J) := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      _ = (Kᴴ * K) * Jc * ((K * Jc)ᴴ * J) := by rw [hK, Matrix.one_mul]
      _ = Kᴴ * ((K * Jc) * (K * Jc)ᴴ * J) := by simp only [Matrix.mul_assoc]
      _ = Kᴴ * (J * Jᴴ * J) := by rw [range]
      _ = Kᴴ * J := by rw [Matrix.mul_assoc J, hJ, Matrix.mul_one]
  rw [Matrix.mul_assoc, mid]
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, coordinateCopy]

end Read

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}

/-- The colour of the strand of the shore `s`. -/
def bankShoreColour (q : ℕ) : Bool → (Fin q ↪ Fin q ⊕ Fin q)
  | false => Function.Embedding.mk Sum.inl Sum.inl_injective
  | true => FieldReaderCycle.rightCarryColour q q

/-- **The entry of the decoder coupon of a bank current** (for Lemma 14.13): at `[a', i]` the coordinate `a'` of the
letter at the diagonal colouring `(i, i)` of the physical word of the current. -/
def bankDecoderEntry (E : EvenTableLetters D DL DR C) (s : Bool) (M : TableBank DL DR s) : List ℕ → E.K.K
  | [a', i] => if h : i < q then
      E.embed (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR s M) a'
        (List.ofFn (physicalChannelNumbering (bankShoreColour q s) (⟨i, h⟩, ⟨i, h⟩))) else 0
  | _ => 0


/-- The scaled diagonal column law: a nonzero multiple of a decoder with the diagonal column law has it. -/
theorem diag_of_smul {X : Type} [Fintype X] {q : ℕ} (O : Matrix (X × Fin q) (Fin q × X) ℂ) (g : ℂ) (hg : g ≠ 0)
    (D : Matrix (Fin q) X ℂ) (diag : ∀ j, passageBlock O j j *ᵥ (g • D)ᴴ.col j = (g • D)ᴴ.col j) (j : Fin q) :
    passageBlock O j j *ᵥ Dᴴ.col j = Dᴴ.col j := by
  have e := diag j
  have hcol : (g • D)ᴴ.col j = star g • Dᴴ.col j := by
    ext x; simp [Matrix.conjTranspose_apply]
  rw [hcol, Matrix.mulVec_smul] at e
  exact smul_right_injective _ (star_ne_zero.mpr hg) e

/-- The scaled opposite square: a nonzero multiple of a decoder with the opposite square has it. -/
theorem square_of_smul {X : Type} [Fintype X] {q : ℕ} (U : Matrix (X × Fin q) (Fin q × X) ℂ)
    (Sx : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) (g : ℂ) (hg : g ≠ 0) (D : Matrix (Fin q) X ℂ)
    (square : Sx * ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ (g • D)) = ((g • D) ⊗ₖ 1) * U) :
    Sx * ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ D) = (D ⊗ₖ 1) * U := by
  rw [Matrix.kronecker_smul, Matrix.smul_kronecker, Matrix.mul_smul, Matrix.smul_mul] at square
  exact smul_right_injective _ hg square

namespace EvenTableLetters

variable (E : EvenTableLetters D DL DR C)

/-- The bank letters are old letters. -/
theorem bankKey_mem (s : Bool) (M : TableBank DL DR s) :
    (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR s M) ∈ E.oldLetters :=
  (E.mem_oldLetters _).mpr ⟨_, rfl⟩

/-- The coordinates of the letter of a current of `Bank_L`, on the physical word of the current. -/
abbrev bankJL (M : DL.Label) : Matrix (Fin 2 → Fin q ⊕ Fin q) (E.S (bankKey DL DR false M)) ℂ :=
  E.J (bankKey (period := period) (phasePeriod := phasePeriod) DL DR false M)

/-- The left bank decoder entry at a colour, read through the embedding. -/
theorem bankEntry_read_false (M : TableBank DL DR false) (a' i : ℕ) (ha : a' < (E.letter (bankKey DL DR false M)).dim)
    (hi : i < q) :
    E.K.complexEmbedding (bankDecoderEntry E false M [a', i]) =
      ((coordinateCopy (C := Fin q))ᴴ *
          L.carriedAtomProbeChart (ActualCurrentBank.selected (show DL.Label from M)).representative DL.root *
        ((E.bankJL M)ᴴ * (DL.labelPacketCut M).chart)ᴴ) ⟨i, hi⟩ ((E.eX (bankKey DL DR false M)).symm ⟨a', ha⟩) := by
  have range : E.bankJL M * (E.bankJL M)ᴴ = (DL.labelPacketCut M).chart * (DL.labelPacketCut M).chartᴴ :=
    E.range (bankKey DL DR false M)
  have iso : (E.bankJL M)ᴴ * E.bankJL M = 1 := E.iso (bankKey DL DR false M)
  rw [DL.labelPacketCut_chart M] at range ⊢
  simp only [SymPlGH.TwoSorted.NativeUniformCodeModel.physicalCarriedAtomChart] at range ⊢
  rw [diagonalDecoder_read _ (physicalPinChart_isometry _) _ _ iso range, pinChart_conjTranspose_mul]
  simp only [bankDecoderEntry, hi, dite_true]
  exact E.embed_read (bankKey DL DR false M) ⟨a', ha⟩ _

/-- The letter of a current of a bank. -/
abbrev bankN (_E : EvenTableLetters D DL DR C) (s : Bool) (M : TableBank DL DR s) : ℕ :=
  bankLetter (period := period) (phasePeriod := phasePeriod) DL DR s M

/-- The selected packet of a current of `Bank_L` at the source one (the packet of its key). -/
abbrev bankPacketL (M : TableBank DL DR false) :
    DL.SelectedBankPacket (show DL.Label from M) (C.source DL.control (nativeSourceOne C.large)) :=
  DL.selectedBankPacket DR.control M (C.source DL.control (nativeSourceOne C.large))

/-- The diagonal decoder of a current of `Bank_L` without its gauge. -/
abbrev bankDiagL (M : TableBank DL DR false) : Matrix (Fin q) (Fin L.split.blockCount) ℂ :=
  (coordinateCopy (C := Fin q))ᴴ * L.carriedAtomProbeChart (ActualCurrentBank.selected (show DL.Label from M)).representative DL.root

/-- The left bank passage at a strand, read through the embedding. -/
theorem bank_pass_l (M : TableBank DL DR false) (s : Bool) (j i u v : ℕ) :
    E.K.complexEmbedding (E.pass s (E.bankN false M, false) j i u v) =
      natBlock (reindexPassage (E.eX (bankKey DL DR false M)) (Equiv.refl (Fin q))
        (transportCodePassage ((E.bankJL M)ᴴ * (DL.labelPacketCut M).chart)
          (packetPassage (entranceTableSegment D DL DR C (bankKey DL DR false M)).packet s).operator)) j i u v := by
  rw [show E.bankN false M = tableLetterIndex D DL DR (bankKey DL DR false M) from rfl, E.pass_index s _ false]
  exact E.passRead (bankKey DL DR false M) s j i u v

/-- The left bank comparison is an isometry. -/
theorem bank_iso_l (M : TableBank DL DR false) :
    ((E.bankJL M)ᴴ * (DL.labelPacketCut M).chart)ᴴ * ((E.bankJL M)ᴴ * (DL.labelPacketCut M).chart) = 1 := by
  have range : E.bankJL M * (E.bankJL M)ᴴ = (DL.labelPacketCut M).chart * (DL.labelPacketCut M).chartᴴ :=
    E.range (bankKey DL DR false M)
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc (E.bankJL M),
    range, Matrix.mul_assoc, (DL.labelPacketCut M).isometry, Matrix.mul_one, (DL.labelPacketCut M).isometry]

/-- The left bank passage at its own strand, read through the embedding. -/
theorem bank_own_l (M : TableBank DL DR false) (j i u v : ℕ) :
    E.K.complexEmbedding (E.pass false (E.bankN false M, false) j i u v) =
      natBlock (reindexPassage (E.eX (bankKey DL DR false M)) (Equiv.refl (Fin q))
        (transportCodePassage ((E.bankJL M)ᴴ * (DL.labelPacketCut M).chart) (bankPacketL (C := C) M).own.operator))
        j i u v :=
  E.bank_pass_l M false j i u v

/-- The left bank passage at the opposite strand, read through the embedding. -/
theorem bank_opp_l (M : TableBank DL DR false) (j i u v : ℕ) :
    E.K.complexEmbedding (E.pass true (E.bankN false M, false) j i u v) =
      natBlock (reindexPassage (E.eX (bankKey DL DR false M)) (Equiv.refl (Fin q))
        (transportCodePassage ((E.bankJL M)ᴴ * (DL.labelPacketCut M).chart) (bankPacketL (C := C) M).opposite.operator))
        j i u v :=
  E.bank_pass_l M true j i u v

/-- The left diagonal reader is fixed by the diagonal block of its own passage. -/
theorem bankDiagL_diag (M : TableBank DL DR false) (j : Fin q) :
    passageBlock (bankPacketL (C := C) M).own.operator j j *ᵥ (bankDiagL M)ᴴ.col j = (bankDiagL M)ᴴ.col j :=
  diag_of_smul _ (DL.labelGauge : ℂ) (Units.ne_zero _) _ (fun j =>
    DL.selectedBank_foldedDecoder_ownDiagonal (show DL.Label from M) (bankPacketL (C := C) M) j) j

/-- The left diagonal reader satisfies the source square. -/
theorem bankDiagL_square (M : TableBank DL DR false) :
    checkerboardSourceCrossing (C.source DL.control (nativeSourceOne C.large)).matrix *
        ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ bankDiagL M) =
      (bankDiagL M ⊗ₖ 1) * (bankPacketL (C := C) M).opposite.operator :=
  square_of_smul _ _ (DL.labelGauge : ℂ) (Units.ne_zero _) _
    (DL.selectedBank_foldedDecoder_opposite (show DL.Label from M) (bankPacketL (C := C) M))

/-- **The own root square of the decoder of a current of `Bank_L`** (for Lemma 14.13), in the state form on the dual
letter. -/
theorem bankDecoder_ownSquare_false (M : TableBank DL DR false) (i j : ℕ) (hi : i < q) (hj : j < q) (z : List ℕ)
    (vz : Valid E.dim [(E.bankN false M, true)] z) :
    sumOver E.dim [(E.bankN false M, true)] (fun z' =>
        wordBlock q (E.pass false) [(E.bankN false M, true)] i j z z' * bankDecoderEntry E false M (z' ++ [j])) =
      if i = j then bankDecoderEntry E false M (z ++ [j]) else 0 :=
  bankDecoder_ownSquare E.K.complexEmbedding_injective (E.eX (bankKey DL DR false M))
    ((E.bankJL M)ᴴ * (DL.labelPacketCut M).chart) (E.bank_iso_l M)
    (bankPacketL (C := C) M).own.operator (bankPacketL (C := C) M).own.blocks (bankDiagL M) (bankDiagL_diag (C := C) M)
    _ (E.dim_index (bankKey DL DR false M)) (E.pass false) (E.bank_own_l M)
    (fun j i u v => E.mate false (_, false) (E.bankKey_mem false M) j i u v) _
    (fun a' i ha hi => E.bankEntry_read_false M a' i ha hi) i j hi hj z vz

/-- **The opposite square of the decoder of a current of `Bank_L`** (for Lemma 14.13), in the state form:
`Σ_x s_1(f, c; y, x) k(z ++ [x]) = Σ_z' h^Z_(y c)(z, z') k(z' ++ [f])` for the passage of `A_R`. -/
theorem bankDecoder_oppositeSquare_false (M : TableBank DL DR false) (y f c : ℕ) (hy : y < q) (hf : f < q)
    (hc : c < q) (z : List ℕ)
    (vz : Valid E.dim [(E.bankN false M, true)] z) :
    ∑ x : Fin q, crossingEntry E.H f c y x.val * bankDecoderEntry E false M (z ++ [x.val]) =
      sumOver E.dim [(E.bankN false M, true)] (fun z' =>
        wordBlock q (E.pass true) [(E.bankN false M, true)] y c z z' * bankDecoderEntry E false M (z' ++ [f])) :=
  bankDecoder_oppositeSquare E.K.complexEmbedding_injective (E.eX (bankKey DL DR false M))
    ((E.bankJL M)ᴴ * (DL.labelPacketCut M).chart) (E.bank_iso_l M)
    (bankPacketL (C := C) M).opposite.operator
    (checkerboardSourceCrossing (C.source DL.control (nativeSourceOne C.large)).matrix) (bankDiagL M)
    (bankDiagL_square (C := C) M)
    _ (E.dim_index (bankKey DL DR false M)) (E.pass true) (E.bank_opp_l M)
    (fun j i u v => E.mate true (_, false) (E.bankKey_mem false M) j i u v)
    (crossingEntry E.H) (unitCrossing_map D DL DR C E.ι E.star_emb E.ι_emb (nativeSourceOne C.large)) _
    (fun a' i ha hi => E.bankEntry_read_false M a' i ha hi) y f c hy hf hc z vz

/-- The coordinates of the letter of a current of `Bank_R`, on the physical word of the current. -/
abbrev bankJR (M : TableBank DL DR true) : Matrix (Fin 2 → Fin q ⊕ Fin q) (E.S (bankKey DL DR true M)) ℂ :=
  E.J (bankKey (period := period) (phasePeriod := phasePeriod) DL DR true M)

/-- The right bank decoder entry at a colour, read through the embedding. -/
theorem bankEntry_read_true (M : TableBank DL DR true) (a' i : ℕ) (ha : a' < (E.letter (bankKey DL DR true M)).dim)
    (hi : i < q) :
    E.K.complexEmbedding (bankDecoderEntry E true M [a', i]) =
      ((coordinateCopy (C := Fin q))ᴴ *
          T.carriedAtomProbeChart (ActualCurrentBank.selected (show DR.Label from M)).representative DR.root *
        ((E.bankJR M)ᴴ * (DR.labelPacketCut M).chart)ᴴ) ⟨i, hi⟩ ((E.eX (bankKey DL DR true M)).symm ⟨a', ha⟩) := by
  have range : E.bankJR M * (E.bankJR M)ᴴ = (DR.labelPacketCut M).chart * (DR.labelPacketCut M).chartᴴ :=
    E.range (bankKey DL DR true M)
  have iso : (E.bankJR M)ᴴ * E.bankJR M = 1 := E.iso (bankKey DL DR true M)
  rw [DR.labelPacketCut_chart M] at range ⊢
  simp only [SymPlGH.TwoSorted.NativeUniformCodeModel.physicalCarriedAtomChart] at range ⊢
  rw [diagonalDecoder_read _ (physicalPinChart_isometry _) _ _ iso range, pinChart_conjTranspose_mul]
  simp only [bankDecoderEntry, hi, dite_true]
  exact E.embed_read (bankKey DL DR true M) ⟨a', ha⟩ _

/-- The selected packet of a current of `Bank_R` at the source one (the packet of its key). -/
abbrev bankPacketR (M : TableBank DL DR true) :
    DR.SelectedBankPacket (show DR.Label from M) ((C.source DL.control (nativeSourceOne C.large)).mirrorSource DL.control) :=
  DR.selectedBankPacket DL.control M ((C.source DL.control (nativeSourceOne C.large)).mirrorSource DL.control)

/-- The diagonal decoder of a current of `Bank_R` without its gauge. -/
abbrev bankDiagR (M : TableBank DL DR true) : Matrix (Fin q) (Fin T.split.blockCount) ℂ :=
  (coordinateCopy (C := Fin q))ᴴ * T.carriedAtomProbeChart (ActualCurrentBank.selected (show DR.Label from M)).representative DR.root

/-- The right bank passage at a strand, read through the embedding. -/
theorem bank_pass_r (M : TableBank DL DR true) (s : Bool) (j i u v : ℕ) :
    E.K.complexEmbedding (E.pass s (E.bankN true M, false) j i u v) =
      natBlock (reindexPassage (E.eX (bankKey DL DR true M)) (Equiv.refl (Fin q))
        (transportCodePassage ((E.bankJR M)ᴴ * (DR.labelPacketCut M).chart)
          (packetPassage (entranceTableSegment D DL DR C (bankKey DL DR true M)).packet s).operator)) j i u v := by
  rw [show E.bankN true M = tableLetterIndex D DL DR (bankKey DL DR true M) from rfl, E.pass_index s _ false]
  exact E.passRead (bankKey DL DR true M) s j i u v

/-- The right bank comparison is an isometry. -/
theorem bank_iso_r (M : TableBank DL DR true) :
    ((E.bankJR M)ᴴ * (DR.labelPacketCut M).chart)ᴴ * ((E.bankJR M)ᴴ * (DR.labelPacketCut M).chart) = 1 := by
  have range : E.bankJR M * (E.bankJR M)ᴴ = (DR.labelPacketCut M).chart * (DR.labelPacketCut M).chartᴴ :=
    E.range (bankKey DL DR true M)
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc (E.bankJR M),
    range, Matrix.mul_assoc, (DR.labelPacketCut M).isometry, Matrix.mul_one, (DR.labelPacketCut M).isometry]

/-- The right bank passage at its own strand, read through the embedding. -/
theorem bank_own_r (M : TableBank DL DR true) (j i u v : ℕ) :
    E.K.complexEmbedding (E.pass true (E.bankN true M, false) j i u v) =
      natBlock (reindexPassage (E.eX (bankKey DL DR true M)) (Equiv.refl (Fin q))
        (transportCodePassage ((E.bankJR M)ᴴ * (DR.labelPacketCut M).chart) (bankPacketR (C := C) M).own.operator))
        j i u v :=
  E.bank_pass_r M true j i u v

/-- The right bank passage at the opposite strand, read through the embedding. -/
theorem bank_opp_r (M : TableBank DL DR true) (j i u v : ℕ) :
    E.K.complexEmbedding (E.pass false (E.bankN true M, false) j i u v) =
      natBlock (reindexPassage (E.eX (bankKey DL DR true M)) (Equiv.refl (Fin q))
        (transportCodePassage ((E.bankJR M)ᴴ * (DR.labelPacketCut M).chart) (bankPacketR (C := C) M).opposite.operator))
        j i u v :=
  E.bank_pass_r M false j i u v

/-- The right diagonal reader is fixed by the diagonal block of its own passage. -/
theorem bankDiagR_diag (M : TableBank DL DR true) (j : Fin q) :
    passageBlock (bankPacketR (C := C) M).own.operator j j *ᵥ (bankDiagR M)ᴴ.col j = (bankDiagR M)ᴴ.col j :=
  diag_of_smul _ (DR.labelGauge : ℂ) (Units.ne_zero _) _ (fun j =>
    DR.selectedBank_foldedDecoder_ownDiagonal (show DR.Label from M) (bankPacketR (C := C) M) j) j

/-- The right diagonal reader satisfies the mirrored source square. -/
theorem bankDiagR_square (M : TableBank DL DR true) :
    checkerboardSourceCrossing ((C.source DL.control (nativeSourceOne C.large)).mirrorSource DL.control).matrix *
        ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ bankDiagR M) =
      (bankDiagR M ⊗ₖ 1) * (bankPacketR (C := C) M).opposite.operator :=
  square_of_smul _ _ (DR.labelGauge : ℂ) (Units.ne_zero _) _
    (DR.selectedBank_foldedDecoder_opposite (show DR.Label from M) (bankPacketR (C := C) M))

/-- **The own root square of the decoder of a current of `Bank_R`** (for Lemma 14.13), in the state form on the dual
letter. -/
theorem bankDecoder_ownSquare_true (M : TableBank DL DR true) (i j : ℕ) (hi : i < q) (hj : j < q) (z : List ℕ)
    (vz : Valid E.dim [(E.bankN true M, true)] z) :
    sumOver E.dim [(E.bankN true M, true)] (fun z' =>
        wordBlock q (E.pass true) [(E.bankN true M, true)] i j z z' * bankDecoderEntry E true M (z' ++ [j])) =
      if i = j then bankDecoderEntry E true M (z ++ [j]) else 0 :=
  bankDecoder_ownSquare E.K.complexEmbedding_injective (E.eX (bankKey DL DR true M))
    ((E.bankJR M)ᴴ * (DR.labelPacketCut M).chart) (E.bank_iso_r M)
    (bankPacketR (C := C) M).own.operator (bankPacketR (C := C) M).own.blocks (bankDiagR M) (bankDiagR_diag (C := C) M)
    _ (E.dim_index (bankKey DL DR true M)) (E.pass true) (E.bank_own_r M)
    (fun j i u v => E.mate true (_, false) (E.bankKey_mem true M) j i u v) _
    (fun a' i ha hi => E.bankEntry_read_true M a' i ha hi) i j hi hj z vz

/-- **The opposite square of the decoder of a current of `Bank_R`** (for Lemma 14.13), in the state form:
`Σ_x s_1(f, c; y, x) k(z ++ [x]) = Σ_z' h^Z_(y c)(z, z') k(z' ++ [f])` for the passage of `A_R`. -/
theorem mirrorCrossing_map (f c y x : Fin q) :
    E.K.complexEmbedding (star (crossingEntry E.H y.val x.val f.val c.val)) =
      checkerboardSourceCrossing ((C.source DL.control (nativeSourceOne C.large)).mirrorSource DL.control).matrix
        (f, c) (y, x) := by
  rw [E.star_emb, show crossingEntry E.H y.val x.val f.val c.val =
      unitCrossing D E.ι (nativeSourceOne (phasePeriod := phasePeriod) C.large).val.val y.val x.val f.val c.val from rfl,
    unitCrossing_map D DL DR C E.ι E.star_emb E.ι_emb (nativeSourceOne C.large),
    show checkerboardSourceCrossing ((C.source DL.control (nativeSourceOne C.large)).mirrorSource DL.control).matrix =
      (checkerboardSourceCrossing (C.source DL.control (nativeSourceOne C.large)).matrix)ᴴ from
      checkerboardSourceCrossing_conjTranspose _]
  simp [Matrix.conjTranspose_apply]

/-- The right bank decoder satisfies the opposite square. -/
theorem bankDecoder_oppositeSquare_true (M : TableBank DL DR true) (y f c : ℕ) (hy : y < q) (hf : f < q)
    (hc : c < q) (z : List ℕ)
    (vz : Valid E.dim [(E.bankN true M, true)] z) :
    ∑ x : Fin q, star (crossingEntry E.H y x.val f c) * bankDecoderEntry E true M (z ++ [x.val]) =
      sumOver E.dim [(E.bankN true M, true)] (fun z' =>
        wordBlock q (E.pass false) [(E.bankN true M, true)] y c z z' * bankDecoderEntry E true M (z' ++ [f])) :=
  bankDecoder_oppositeSquare E.K.complexEmbedding_injective (E.eX (bankKey DL DR true M))
    ((E.bankJR M)ᴴ * (DR.labelPacketCut M).chart) (E.bank_iso_r M)
    (bankPacketR (C := C) M).opposite.operator
    (checkerboardSourceCrossing ((C.source DL.control (nativeSourceOne C.large)).mirrorSource DL.control).matrix) (bankDiagR M)
    (bankDiagR_square (C := C) M)
    _ (E.dim_index (bankKey DL DR true M)) (E.pass false) (E.bank_opp_r M)
    (fun j i u v => E.mate false (_, false) (E.bankKey_mem true M) j i u v)
    (fun f c y x => star (crossingEntry E.H y x f c)) E.mirrorCrossing_map _
    (fun a' i ha hi => E.bankEntry_read_true M a' i ha hi) y f c hy hf hc z vz

end EvenTableLetters

end SymPlGH.Record.Direct
