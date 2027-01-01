module

public import SymPlGH.Even.Direct.EntrancePadCodes
public import SymPlGH.Even.Direct.CarrierMaximalCodeReads
public import SymPlGH.Even.Direct.Table.TableCodeTransport
public import SymPlGH.Even.Direct.Typed.TypedCodeProbes

/-!
# The code passages of the table letters with their restriction identities

Lemma 14.24: every code passes every letter of the table by an actual
passage, and this passage is a restriction of physical passages. For `Q_s` through a carrier `W` it is the
restriction of the cable of the physical passage of `A_s` through `W`. For `D_R` through a carrier it is the class
restriction of the passage of `A_R`. For every code through a current on the source path `a → b` (a bank current
on `1 → 1`, a pad, a field current on `u → 1`) it is the restriction to the carried atom chart of the current of
the mixed cable of the passages `c^a` and `c^b` of the code through the strand of the current, at the sources `a`
and `b` of the path (Lemma 14.24).

* `tableProbeL`, `tableProbeR`: the probe placements of the three codes through each strand at every source, with
  the passages `codeStrandL`, `codeStrandR` (`tableProbeL_passage`, `tableProbeR_passage`).
* `KeyCodeRestricted`: the restriction identity of a code passage through the letter of a key.
* `exists_keyCodeReads`: code passages through every letter, each with its restriction identity.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
  FieldReaderCycle SymPlGH.Envelope
open scoped Matrix Kronecker

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  (D : FramedProductData P₀ R₀)
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData T)
  (C : D.RightEntranceCarriers DR.control period phasePeriod)

/-- The probe placements of the three codes through the strand `A_L` at the source `t` (for Lemma 14.24), with the
passages `codeStrandL t`. -/
def tableProbeL
    (fixed : ∀ n ≤ q, ∃ root : D.presentation.field.K, D.presentation.field.complexEmbedding root = balancedCopyScale n)
    (t : NativeSourceUnit period phasePeriod) :
    (c : EntranceCode) → NativeProbePlacement D.residuePalette
      (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
      D.presentation.field.complexEmbedding false (entranceCodeWord c) (entranceCodeChart D DL DR C c) :=
  Classical.choose (exists_typedCodeProbes_left D DL DR C fixed t)

/-- The passage of the left table probe is the left code strand. -/
theorem tableProbeL_passage
    (fixed : ∀ n ≤ q, ∃ root : D.presentation.field.K, D.presentation.field.complexEmbedding root = balancedCopyScale n)
    (t : NativeSourceUnit period phasePeriod) (c : EntranceCode) :
    (tableProbeL D DL DR C fixed t c).passage = codeStrandL D DL DR C t c :=
  Classical.choose_spec (exists_typedCodeProbes_left D DL DR C fixed t) c

/-- The probe placements of the three codes through the strand `A_R` at the source `t`, read at the mirrored
source (for Lemma 14.24), with the passages `codeStrandR t`. -/
def tableProbeR
    (fixed : ∀ n ≤ q, ∃ root : D.presentation.field.K, D.presentation.field.complexEmbedding root = balancedCopyScale n)
    (t : NativeSourceUnit period phasePeriod) :
    (c : EntranceCode) → NativeProbePlacement D.residuePalette (rightCarryColour q q)
      D.presentation.field.complexEmbedding true (entranceCodeWord c) (entranceCodeChart D DL DR C c) :=
  Classical.choose (exists_typedCodeProbes_right D DL DR C fixed t)

/-- The passage of the right table probe is the right code strand. -/
theorem tableProbeR_passage
    (fixed : ∀ n ≤ q, ∃ root : D.presentation.field.K, D.presentation.field.complexEmbedding root = balancedCopyScale n)
    (t : NativeSourceUnit period phasePeriod) (c : EntranceCode) :
    (tableProbeR D DL DR C fixed t c).passage = codeStrandR D DL DR C t c :=
  Classical.choose_spec (exists_typedCodeProbes_right D DL DR C fixed t) c

/-- The code passages through a letter, on the chart of its packet. -/
abbrev KeyCodeRead (k : EntranceTableKey D period phasePeriod DL DR) (c : EntranceCode) : Type :=
  CodeLetterRead D.residuePalette D.presentation.field.complexEmbedding
    (entranceTableSegment D DL DR C k).word (entranceTableSegment D DL DR C k).currents
    (entranceTableSegment D DL DR C k).packet.cut.chart (entranceCodeWord c) 0 (entranceCodeChart D DL DR C c)

/-- **The restriction identity of a code passage** (for Lemma 14.20): through a carrier, the passage of `Q_s` is the
restriction of the cable of the passage of `A_s` through the packet of the carrier (`Σ C (B ⊗ I) = (I ⊗ B) h`,
`B` the atom chart of the code), and the passage of `D_R` is the class restriction of the passage of `A_R`;
through a current of a bank on the source path `a → b` (a bank current on `1 → 1`, a pad, a field current on
`u → 1`), the passage of every code is the restriction to the carried atom chart of the current of the mixed
cable of the probe placements of the code through the strand of that shore at the sources `a` and `b`. -/
def KeyCodeRestricted
    (probeL : NativeSourceUnit period phasePeriod → (c : EntranceCode) → NativeProbePlacement D.residuePalette
      (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
      D.presentation.field.complexEmbedding false (entranceCodeWord c) (entranceCodeChart D DL DR C c))
    (probeR : NativeSourceUnit period phasePeriod → (c : EntranceCode) → NativeProbePlacement D.residuePalette
      (rightCarryColour q q) D.presentation.field.complexEmbedding true (entranceCodeWord c)
      (entranceCodeChart D DL DR C c)) :
    (k : EntranceTableKey D period phasePeriod DL DR) → (c : EntranceCode) → KeyCodeRead D DL DR C k c → Prop
  | .inl (.inl tag), .right, Rd =>
    successiveCablePassage (C.packetAt DL.control tag).val.right.operator (C.packetAt DL.control tag).val.right.operator *
        (T.codeAtomProbeChart DR.root ⊗ₖ (1 : Matrix (FieldReaderClass (rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2)) (FieldReaderClass (rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2)) ℂ)) =
      ((1 : Matrix (FieldReaderClass (rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2)) (FieldReaderClass (rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2)) ℂ) ⊗ₖ T.codeAtomProbeChart DR.root) *
        (@id (Matrix ((FieldReaderClass (rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2)) × Fin T.split.blockCount) (Fin T.split.blockCount × (FieldReaderClass (rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2))) ℂ) Rd.operator)
  | .inl (.inl tag), .left, Rd =>
    successiveCablePassage (C.packetAt DL.control tag).val.left.operator (C.packetAt DL.control tag).val.left.operator *
        (L.codeAtomProbeChart DL.root ⊗ₖ (1 : Matrix (FieldReaderClass (rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2)) (FieldReaderClass (rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2)) ℂ)) =
      ((1 : Matrix (FieldReaderClass (rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2)) (FieldReaderClass (rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2)) ℂ) ⊗ₖ L.codeAtomProbeChart DL.root) *
        (@id (Matrix ((FieldReaderClass (rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2)) × Fin L.split.blockCount) (Fin L.split.blockCount × (FieldReaderClass (rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2))) ℂ) Rd.operator)
  | .inl (.inl tag), .classCode, Rd =>
    Rd.operator = rightCarryClassPassage (DR.control.hostPacketCut.chartᴴ * (C.originalNeutralCarryReader DL.control tag).chart)
      (C.packetAt DL.control tag).val.right.operator
  | .inl (.inr (.inl x)), c, Rd =>
    Rd.operator = restrictProbePassage (L.carriedAtomProbeChart x.selected.representative DL.root)
      (mixedProbePassage (probeL (nativeSourceOne C.large) c).passage (probeL (nativeSourceOne C.large) c).passage)
  | .inl (.inr (.inr y)), c, Rd =>
    Rd.operator = restrictProbePassage (T.carriedAtomProbeChart y.selected.representative DR.root)
      (mixedProbePassage (probeR (nativeSourceOne C.large) c).passage (probeR (nativeSourceOne C.large) c).passage)
  | .inr (.inl (false, a, b)), c, Rd =>
    Rd.operator = restrictProbePassage (L.carriedAtomProbeChart DL.identityBankLabel.selected.representative DL.root)
      (mixedProbePassage (probeL a c).passage (probeL b c).passage)
  | .inr (.inl (true, a, b)), c, Rd =>
    Rd.operator = restrictProbePassage (T.carriedAtomProbeChart DR.identityBankLabel.selected.representative DR.root)
      (mixedProbePassage (probeR a c).passage (probeR b c).passage)
  | .inr (.inr (.inl (x, u))), c, Rd =>
    Rd.operator = restrictProbePassage (L.carriedAtomProbeChart x.selected.representative DL.root)
      (mixedProbePassage (probeL u.val c).passage (probeL (nativeSourceOne C.large) c).passage)
  | .inr (.inr (.inr (y, u))), c, Rd =>
    Rd.operator = restrictProbePassage (T.carriedAtomProbeChart y.selected.representative DR.root)
      (mixedProbePassage (probeR u.val c).passage (probeR (nativeSourceOne C.large) c).passage)

omit [Nonempty (Fin q)] in
/-- Casting the chart keeps the operator. -/
theorem CodeLetterRead.castChart_operator {l r n b : ℕ} {P : Presentation l r} {R : ResiduePalette P}
    {embed : P.field.K →+* ℂ} {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
    {u : Fin n → Bool} {p : Fin n → R.PortCurrent} {chart chart' : Matrix (Fin n → Fin l ⊕ Fin r) X ℂ}
    {codeWord : Fin b → Bool} {codeCurrent : Fin b → R.PortCurrent} {J : Matrix (Fin b → Fin l ⊕ Fin r) Z ℂ}
    (W : CodeLetterRead R embed u p chart codeWord codeCurrent J) (h : chart = chart') :
    (W.castChart h).operator = W.operator := by
  subst h
  rfl

/-- A code passage read on equal charts of the code. -/
def CodeLetterRead.castCodeChart {l r n b : ℕ} {P : Presentation l r} {R : ResiduePalette P}
    {embed : P.field.K →+* ℂ} {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
    {u : Fin n → Bool} {p : Fin n → R.PortCurrent} {chart : Matrix (Fin n → Fin l ⊕ Fin r) X ℂ}
    {codeWord : Fin b → Bool} {codeCurrent : Fin b → R.PortCurrent} {J J' : Matrix (Fin b → Fin l ⊕ Fin r) Z ℂ}
    (W : CodeLetterRead R embed u p chart codeWord codeCurrent J) (h : J = J') :
    CodeLetterRead R embed u p chart codeWord codeCurrent J' :=
  h ▸ W

omit [Nonempty (Fin q)] in
/-- Casting the code chart keeps the operator. -/
theorem CodeLetterRead.castCodeChart_operator {l r n b : ℕ} {P : Presentation l r} {R : ResiduePalette P}
    {embed : P.field.K →+* ℂ} {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
    {u : Fin n → Bool} {p : Fin n → R.PortCurrent} {chart : Matrix (Fin n → Fin l ⊕ Fin r) X ℂ}
    {codeWord : Fin b → Bool} {codeCurrent : Fin b → R.PortCurrent} {J J' : Matrix (Fin b → Fin l ⊕ Fin r) Z ℂ}
    (W : CodeLetterRead R embed u p chart codeWord codeCurrent J) (h : J = J') :
    (W.castCodeChart h).operator = W.operator := by
  subst h
  rfl

set_option maxHeartbeats 700000 in
/-- **Every code passes every table letter with its restriction identity** (Section 13): the passages of the
codes through the letters of the table, on the charts of their packets, each the restriction of physical
passages; through a current on the path `a → b` the mixed cable of the probe placements at `a` and `b`. -/
theorem exists_keyCodeReads
    (fixed : ∀ n ≤ q, ∃ root : D.presentation.field.K, D.presentation.field.complexEmbedding root = balancedCopyScale n) :
    ∃ reads : ∀ k c, KeyCodeRead D DL DR C k c, ∀ k c,
      KeyCodeRestricted D DL DR C (tableProbeL D DL DR C fixed) (tableProbeR D DL DR C fixed) k c (reads k c) := by
  have : Nonempty (Fin q) := ⟨⟨0, C.positive⟩⟩
  have : Nonempty (FieldReaderClass (rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2)) :=
    ⟨fieldReaderClass _ ⟨0, C.positive⟩⟩
  have : Nonempty (Fin L.split.blockCount) := ⟨DL.root⟩
  have : Nonempty (Fin T.split.blockCount) := ⟨DR.root⟩
  suffices h : ∀ k c, ∃ Rd : KeyCodeRead D DL DR C k c,
      KeyCodeRestricted D DL DR C (tableProbeL D DL DR C fixed) (tableProbeR D DL DR C fixed) k c Rd by
    choose reads hreads using h
    exact ⟨reads, hreads⟩
  intro k c
  have : Nonempty (EntranceCodeType D (L := L) (T := T) DR c) := by
    cases c <;> unfold EntranceCodeType <;> infer_instance
  rcases k with (tag | x | y) | (⟨side, a, b⟩ | ⟨x, u⟩ | ⟨y, u⟩)
  · cases c
    · obtain ⟨Rd, restr, -⟩ := (C.packetAt DL.control tag).val.right.exists_maximalCodeRead DR
      exact ⟨Rd, restr⟩
    · obtain ⟨Rd, restr, -⟩ := (C.packetAt DL.control tag).val.left.exists_maximalCodeRead DL
      exact ⟨Rd, restr⟩
    · obtain ⟨-, blocks, -, paid, -⟩ := C.exists_originalRightNeutralCarryPassage DL.control tag
      have code : (C.originalNeutralCarryReader DL.control tag).chart = D.classCodeChart DR C :=
        D.originalNeutralCarryReader_chart_classCode DR C DL.control tag
      exact ⟨(CodeLetterRead.ofPaid _ _ paid blocks).castCodeChart code, CodeLetterRead.castCodeChart_operator _ code⟩
  · have chart : (entranceTableSegment D DL DR C (.inl (.inr (.inl x)))).packet.cut.chart =
        L.physicalCarriedAtomChart x.selected.representative DL.root := DL.labelPacketCut_chart x
    exact ⟨(CodeLetterRead.ofRestricted (DL.exists_restrictedMixedCodeProbe x
      (tableProbeL D DL DR C fixed (nativeSourceOne C.large) c)
      (tableProbeL D DL DR C fixed (nativeSourceOne C.large) c)).choose_spec).castChart
      chart.symm, CodeLetterRead.castChart_operator _ _⟩
  · have chart : (entranceTableSegment D DL DR C (.inl (.inr (.inr y)))).packet.cut.chart =
        T.physicalCarriedAtomChart y.selected.representative DR.root := DR.labelPacketCut_chart y
    exact ⟨(CodeLetterRead.ofRestricted (DR.exists_restrictedMixedCodeProbe y
      (tableProbeR D DL DR C fixed (nativeSourceOne C.large) c)
      (tableProbeR D DL DR C fixed (nativeSourceOne C.large) c)).choose_spec).castChart
      chart.symm, CodeLetterRead.castChart_operator _ _⟩
  · cases side
    · have chart : (entranceTableSegment D DL DR C (.inr (.inl (false, a, b)))).packet.cut.chart =
          L.physicalCarriedAtomChart DL.identityBankLabel.selected.representative DL.root :=
        DL.labelPacketCut_chart DL.identityBankLabel
      exact ⟨(CodeLetterRead.ofRestricted (DL.exists_restrictedMixedCodeProbe DL.identityBankLabel
        (tableProbeL D DL DR C fixed a c) (tableProbeL D DL DR C fixed b c)).choose_spec).castChart chart.symm,
        CodeLetterRead.castChart_operator _ _⟩
    · have chart : (entranceTableSegment D DL DR C (.inr (.inl (true, a, b)))).packet.cut.chart =
          T.physicalCarriedAtomChart DR.identityBankLabel.selected.representative DR.root := by
        change (DR.rightIdentitySourcePath DL.control (C.source DL.control) a b).1.cut.chart = _
        rw [DR.rightIdentitySourcePath_cut DL.control (C.source DL.control) a b, ← DR.labelPacketCut_identity]
        exact DR.labelPacketCut_chart DR.identityBankLabel
      exact ⟨(CodeLetterRead.ofRestricted (DR.exists_restrictedMixedCodeProbe DR.identityBankLabel
        (tableProbeR D DL DR C fixed a c) (tableProbeR D DL DR C fixed b c)).choose_spec).castChart chart.symm,
        CodeLetterRead.castChart_operator _ _⟩
  · have chart : (entranceTableSegment D DL DR C (.inr (.inr (.inl (x, u))))).packet.cut.chart =
        L.physicalCarriedAtomChart x.selected.representative DL.root := DL.labelPacketCut_chart x
    exact ⟨(CodeLetterRead.ofRestricted (DL.exists_restrictedMixedCodeProbe x
      (tableProbeL D DL DR C fixed u.val c) (tableProbeL D DL DR C fixed (nativeSourceOne C.large) c)).choose_spec).castChart
      chart.symm, CodeLetterRead.castChart_operator _ _⟩
  · have chart : (entranceTableSegment D DL DR C (.inr (.inr (.inr (y, u))))).packet.cut.chart =
        T.physicalCarriedAtomChart y.selected.representative DR.root := DR.labelPacketCut_chart y
    exact ⟨(CodeLetterRead.ofRestricted (DR.exists_restrictedMixedCodeProbe y
      (tableProbeR D DL DR C fixed u.val c) (tableProbeR D DL DR C fixed (nativeSourceOne C.large) c)).choose_spec).castChart
      chart.symm, CodeLetterRead.castChart_operator _ _⟩

end SymPlGH.Record.Direct
