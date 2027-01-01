module

public import SymPlGH.Even.Direct.Table.TableVariantGates
public import SymPlGH.Even.Direct.Table.TableCurrentCubes
public import SymPlGH.Even.Direct.CarryClassRight
public import SymPlGH.Even.Support.ExchangeDiag

/-!
# The cubes of the packets for the copies of the class code

Lemma 14.24 (the slide of a carry and its `B` version, the own gate and the opposite gate of a current, and the gate
square). The
packet of every key has the cube of every copy `v` of the class code with both strands: a carry by the slide on
`A_L` (`carryVariantMap_slide_mem`) and by the square with `g⁻¹` at both sources on `A_R` (`carryClassRight_cube`); a
current at the source one, a pad and a field current by the own gate (`bank_ownGate`, the passages of the copies
carrying the COPY diagonal of their strand by `exchange_diag`) and by the opposite gate (`label_oppositeCube`) of its
bank. At a current the copies are not permuted.

* `EvenTableLetters.variantPacketCube_all`: the cubes of the packets of all keys for all copies.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Even.Support FieldReaderCycle
open scoped Matrix Kronecker

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  (D : FramedProductData P₀ R₀)
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData T)
  (C : D.RightEntranceCarriers DR.control period phasePeriod)
  (fixed : ∀ n ≤ q, ∃ root : D.presentation.field.K, D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (finite : ∀ m (word : Fin m → Bool), (ResidueBoundaryGadget.rays D.residuePalette word).Finite)

/-- The permutation of the copies by the letter of a carry is the permutation of the carry. -/
theorem tablePerm_carry (tag : RightCarryLabel period phasePeriod) :
    tablePerm D DL DR C fixed finite (tableLetterIndex D DL DR (.inl (.inl tag)), false) =
      carryVariantPerm D DL DR C fixed finite tag := by
  unfold tablePerm
  rw [keyAt_index _ _ (tableLetterIndex_injective D DL DR)]
  rfl

/-- The letter of a key other than a carry does not permute the copies. -/
theorem tablePerm_current (k : EntranceTableKey D period phasePeriod DL DR) (hk : ∀ tag, k ≠ .inl (.inl tag))
    (o : Bool) : tablePerm D DL DR C fixed finite (tableLetterIndex D DL DR k, o) = 1 := by
  unfold tablePerm
  rw [keyAt_index _ _ (tableLetterIndex_injective D DL DR)]
  rcases k with (tag | x | y) | (⟨side, a, b⟩ | ⟨x, u⟩ | ⟨y, u⟩)
  · exact (hk tag rfl).elim
  all_goals rfl

namespace EvenTableLetters

variable {D DL DR C} (E : EvenTableLetters D DL DR C)

include fixed finite in
/-- **The own gate of a current of `Bank_L` for a copy** (Lemma 14.24, with `c_(v,A) = v`). -/
theorem bankL_variantOwnCube (x : DL.Label) (v : ClassVariant D DL DR C) :
    successiveCablePassage (ownPass D DL x)
        (restrictProbePassage (L.carriedAtomProbeChart x.selected.representative DL.root)
          (mixedProbePassage v.val v.val)) *
        (v.val ⊗ₖ (1 : Matrix (Fin L.split.blockCount) (Fin L.split.blockCount) ℂ)) =
      ((1 : Matrix (Fin L.split.blockCount) (Fin L.split.blockCount) ℂ) ⊗ₖ v.val) *
        successiveCablePassage (restrictProbePassage (L.carriedAtomProbeChart x.selected.representative DL.root)
          (mixedProbePassage v.val v.val)) (ownPass D DL x) := by
  have : Nonempty (EntranceCodeType D (L := L) (T := T) DR .classCode) := entranceCodeType_nonempty D DL DR .classCode
  have : Finite (ClassVariant D DL DR C) := (classVariants_finite D DL DR C finite).to_subtype
  let : Fintype (ClassVariant D DL DR C) := Fintype.ofFinite _
  let : DecidableEq (ClassVariant D DL DR C) := Classical.decEq _
  obtain ⟨Xv, hXv⟩ := v.property
  have diag := exchange_diag Xv DL.control
  rw [hXv, ← variantProbe_passage D DL DR C fixed v] at diag
  have h := bank_ownGate D DL x (variantProbe D DL DR C fixed v) (variantProbe D DL DR C fixed v) diag diag
  simpa only [variantProbe_passage] using h

include fixed in
/-- **The own gate of a current of `Bank_R` for a copy** (Lemma 14.24, with `c_(v,B) = g⁻¹`). -/
theorem bankR_variantOwnCube (y : DR.Label) :
    successiveCablePassage (ownPass D DR y)
        (restrictProbePassage (T.carriedAtomProbeChart y.selected.representative DR.root)
          (mixedProbePassage (codeStrandR D DL DR C (nativeSourceOne C.large) .classCode)
            (codeStrandR D DL DR C (nativeSourceOne C.large) .classCode))) *
        (codeStrandR D DL DR C (nativeSourceOne C.large) .classCode ⊗ₖ
          (1 : Matrix (Fin T.split.blockCount) (Fin T.split.blockCount) ℂ)) =
      ((1 : Matrix (Fin T.split.blockCount) (Fin T.split.blockCount) ℂ) ⊗ₖ
          codeStrandR D DL DR C (nativeSourceOne C.large) .classCode) *
        successiveCablePassage (restrictProbePassage (T.carriedAtomProbeChart y.selected.representative DR.root)
          (mixedProbePassage (codeStrandR D DL DR C (nativeSourceOne C.large) .classCode)
            (codeStrandR D DL DR C (nativeSourceOne C.large) .classCode))) (ownPass D DR y) := by
  have : Nonempty (EntranceCodeType D (L := L) (T := T) DR .classCode) := entranceCodeType_nonempty D DL DR .classCode
  obtain ⟨Eg, hEg⟩ := exists_gInvExchange (D := D) (DL := DL) (DR := DR) (C := C) (nativeSourceOne C.large)
  have diag := exchange_diag Eg DR.control
  rw [hEg, ← tableProbeR_passage D DL DR C fixed (nativeSourceOne C.large) .classCode] at diag
  have h := bank_ownGate D DR y (tableProbeR D DL DR C fixed (nativeSourceOne C.large) .classCode)
    (tableProbeR D DL DR C fixed (nativeSourceOne C.large) .classCode) diag diag
  simpa only [tableProbeR_passage] using h

include fixed finite in
/-- **The opposite gate of a current of `Bank_L` for a copy** (the square of a current with the opposite strand,
with the same `g⁻¹` and the same `v` in the other roles). -/
theorem bankL_variantOppositeCube (x : DL.Label) (a b : NativeSourceUnit period phasePeriod)
    (v : ClassVariant D DL DR C) :
    successiveCablePassage
        (restrictProbePassage (L.carriedAtomProbeChart x.selected.representative DL.root)
          (mixedProbePassage (checkerboardSourceCrossing (C.source DL.control a).matrix)
            (checkerboardSourceCrossing (C.source DL.control b).matrix)))
        (restrictProbePassage (L.carriedAtomProbeChart x.selected.representative DL.root)
          (mixedProbePassage v.val v.val)) *
        (codeStrandR D DL DR C (nativeSourceOne C.large) .classCode ⊗ₖ
          (1 : Matrix (Fin L.split.blockCount) (Fin L.split.blockCount) ℂ)) =
      ((1 : Matrix (Fin L.split.blockCount) (Fin L.split.blockCount) ℂ) ⊗ₖ
          codeStrandR D DL DR C (nativeSourceOne C.large) .classCode) *
        successiveCablePassage
          (restrictProbePassage (L.carriedAtomProbeChart x.selected.representative DL.root)
            (mixedProbePassage v.val v.val))
          (restrictProbePassage (L.carriedAtomProbeChart x.selected.representative DL.root)
            (mixedProbePassage (checkerboardSourceCrossing (C.source DL.control a).matrix)
              (checkerboardSourceCrossing (C.source DL.control b).matrix))) := by
  have : Nonempty (EntranceCodeType D (L := L) (T := T) DR .classCode) := entranceCodeType_nonempty D DL DR .classCode
  have : Finite (ClassVariant D DL DR C) := (classVariants_finite D DL DR C finite).to_subtype
  let : Fintype (ClassVariant D DL DR C) := Fintype.ofFinite _
  let : DecidableEq (ClassVariant D DL DR C) := Classical.decEq _
  obtain ⟨Eg, hEg⟩ := exists_gInvExchange (D := D) (DL := DL) (DR := DR) (C := C) (nativeSourceOne C.large)
  have h := D.label_oppositeCube DL x (fun _ => variantProbe D DL DR C fixed v) (C.source DL.control) DR.control Eg
    a b (finite _ _)
  simp only [variantProbe_passage, hEg] at h
  exact h

include fixed finite in
/-- **The opposite gate of a current of `Bank_R` for a copy** (the square of a current with the opposite strand,
with one and the same `v` at both values of `t`). -/
theorem bankR_variantOppositeCube (y : DR.Label) (a b : NativeSourceUnit period phasePeriod)
    (v : ClassVariant D DL DR C) :
    successiveCablePassage
        (restrictProbePassage (T.carriedAtomProbeChart y.selected.representative DR.root)
          (mixedProbePassage (checkerboardSourceCrossing ((C.source DL.control a).mirrorSource DL.control).matrix)
            (checkerboardSourceCrossing ((C.source DL.control b).mirrorSource DL.control).matrix)))
        (restrictProbePassage (T.carriedAtomProbeChart y.selected.representative DR.root)
          (mixedProbePassage (codeStrandR D DL DR C (nativeSourceOne C.large) .classCode)
            (codeStrandR D DL DR C (nativeSourceOne C.large) .classCode))) *
        (v.val ⊗ₖ (1 : Matrix (Fin T.split.blockCount) (Fin T.split.blockCount) ℂ)) =
      ((1 : Matrix (Fin T.split.blockCount) (Fin T.split.blockCount) ℂ) ⊗ₖ v.val) *
        successiveCablePassage
          (restrictProbePassage (T.carriedAtomProbeChart y.selected.representative DR.root)
            (mixedProbePassage (codeStrandR D DL DR C (nativeSourceOne C.large) .classCode)
              (codeStrandR D DL DR C (nativeSourceOne C.large) .classCode)))
          (restrictProbePassage (T.carriedAtomProbeChart y.selected.representative DR.root)
            (mixedProbePassage (checkerboardSourceCrossing ((C.source DL.control a).mirrorSource DL.control).matrix)
              (checkerboardSourceCrossing ((C.source DL.control b).mirrorSource DL.control).matrix))) := by
  have : Nonempty (EntranceCodeType D (L := L) (T := T) DR .classCode) := entranceCodeType_nonempty D DL DR .classCode
  obtain ⟨Xv, hXv⟩ := v.property
  have h := D.label_oppositeCube DR y (fun _ => tableProbeR D DL DR C fixed (nativeSourceOne C.large) .classCode)
    (fun t => (C.source DL.control t).mirrorSource DL.control) DL.control Xv a b (finite _ _)
  simp only [tableProbeR_passage, hXv] at h
  exact h

include fixed finite in
/-- **The cubes of the packet of a carry for a copy** (the defining equation of the permutation of a carry on
`A_L`, its `B` version on `A_R`). -/
theorem variantPacketCube_carry (tag : RightCarryLabel period phasePeriod) (s : Bool) (v : ClassVariant D DL DR C) :
    VariantPacketCube fixed finite (keyVariantReads D DL DR C fixed finite) s (.inl (.inl tag)) v := by
  have hRead : (keyVariantReads D DL DR C fixed finite (.inl (.inl tag)) v).operator = carryClassPass D DL DR C tag :=
    keyVariantReads_restricted D DL DR C fixed finite (.inl (.inl tag)) v
  unfold VariantPacketCube
  rw [hRead, tablePerm_carry]
  cases s
  · exact (carryVariantMap_slide_mem D DL DR C fixed finite tag v.property).1
  · exact carryClassRight_cube D DL DR C fixed finite tag (nativeSourceOne C.large)

include fixed finite in
/-- **The cubes of the packet of a current of `Bank_L` for a copy** at the source one. -/
theorem variantPacketCube_bankL (x : DL.Label) (s : Bool) (v : ClassVariant D DL DR C) :
    VariantPacketCube fixed finite (keyVariantReads D DL DR C fixed finite) s (.inl (.inr (.inl x))) v := by
  have hRead : (keyVariantReads D DL DR C fixed finite (.inl (.inr (.inl x))) v).operator =
      restrictProbePassage (L.carriedAtomProbeChart x.selected.representative DL.root)
        (mixedProbePassage v.val v.val) :=
    keyVariantReads_restricted D DL DR C fixed finite (.inl (.inr (.inl x))) v
  unfold VariantPacketCube
  rw [hRead, tablePerm_current D DL DR C fixed finite (.inl (.inr (.inl x))) (fun _ h => by cases h),
    Equiv.Perm.one_apply]
  cases s
  · have own : (packetPassage (entranceTableSegment D DL DR C (.inl (.inr (.inl x)))).packet false).operator =
        ownPass D DL x :=
      (DL.selectedBankPacket DR.control x (C.source DL.control (nativeSourceOne C.large))).ownRead
    rw [own]
    exact bankL_variantOwnCube fixed finite x v
  · have opp : (packetPassage (entranceTableSegment D DL DR C (.inl (.inr (.inl x)))).packet true).operator =
        restrictProbePassage (L.carriedAtomProbeChart x.selected.representative DL.root)
          (mixedProbePassage (checkerboardSourceCrossing (C.source DL.control (nativeSourceOne C.large)).matrix)
            (checkerboardSourceCrossing (C.source DL.control (nativeSourceOne C.large)).matrix)) :=
      (DL.selectedBankPacket DR.control x (C.source DL.control (nativeSourceOne C.large))).oppositeRead
    rw [opp]
    exact bankL_variantOppositeCube fixed finite x _ _ v

include fixed finite in
/-- **The cubes of the packet of a current of `Bank_R` for a copy** at the source one. -/
theorem variantPacketCube_bankR (y : DR.Label) (s : Bool) (v : ClassVariant D DL DR C) :
    VariantPacketCube fixed finite (keyVariantReads D DL DR C fixed finite) s (.inl (.inr (.inr y))) v := by
  have hRead : (keyVariantReads D DL DR C fixed finite (.inl (.inr (.inr y))) v).operator =
      restrictProbePassage (T.carriedAtomProbeChart y.selected.representative DR.root)
        (mixedProbePassage (codeStrandR D DL DR C (nativeSourceOne C.large) .classCode)
          (codeStrandR D DL DR C (nativeSourceOne C.large) .classCode)) :=
    keyVariantReads_restricted D DL DR C fixed finite (.inl (.inr (.inr y))) v
  unfold VariantPacketCube
  rw [hRead, tablePerm_current D DL DR C fixed finite (.inl (.inr (.inr y))) (fun _ h => by cases h),
    Equiv.Perm.one_apply]
  cases s
  · have opp : (packetPassage (entranceTableSegment D DL DR C (.inl (.inr (.inr y)))).packet false).operator =
        restrictProbePassage (T.carriedAtomProbeChart y.selected.representative DR.root)
          (mixedProbePassage
            (checkerboardSourceCrossing ((C.source DL.control (nativeSourceOne C.large)).mirrorSource DL.control).matrix)
            (checkerboardSourceCrossing ((C.source DL.control (nativeSourceOne C.large)).mirrorSource DL.control).matrix)) :=
      (DR.selectedBankPacket DL.control y
        ((C.source DL.control (nativeSourceOne C.large)).mirrorSource DL.control)).oppositeRead
    rw [opp]
    exact bankR_variantOppositeCube fixed finite y _ _ v
  · have own : (packetPassage (entranceTableSegment D DL DR C (.inl (.inr (.inr y)))).packet true).operator =
        ownPass D DR y :=
      (DR.selectedBankPacket DL.control y ((C.source DL.control (nativeSourceOne C.large)).mirrorSource DL.control)).ownRead
    rw [own]
    exact bankR_variantOwnCube fixed y

include fixed finite in
/-- **The cubes of the packet of a pad of the shore L for a copy** on the path `a → b`. -/
theorem variantPacketCube_padL (a b : NativeSourceUnit period phasePeriod) (s : Bool) (v : ClassVariant D DL DR C) :
    VariantPacketCube fixed finite (keyVariantReads D DL DR C fixed finite) s (.inr (.inl (false, a, b))) v := by
  have hRead : (keyVariantReads D DL DR C fixed finite (.inr (.inl (false, a, b))) v).operator =
      restrictProbePassage (L.carriedAtomProbeChart DL.identityBankLabel.selected.representative DL.root)
        (mixedProbePassage v.val v.val) :=
    keyVariantReads_restricted D DL DR C fixed finite (.inr (.inl (false, a, b))) v
  unfold VariantPacketCube
  rw [hRead, tablePerm_current D DL DR C fixed finite (.inr (.inl (false, a, b))) (fun _ h => by cases h),
    Equiv.Perm.one_apply]
  cases s
  · have own : (packetPassage (entranceTableSegment D DL DR C (.inr (.inl (false, a, b)))).packet false).operator =
        ownPass D DL DL.identityBankLabel :=
      (DL.selectedBankPathPacket DR.control DL.identityBankLabel (C.source DL.control a)
        (C.source DL.control b)).ownRead
    rw [own]
    exact bankL_variantOwnCube fixed finite DL.identityBankLabel v
  · have opp : (packetPassage (entranceTableSegment D DL DR C (.inr (.inl (false, a, b)))).packet true).operator =
        restrictProbePassage (L.carriedAtomProbeChart DL.identityBankLabel.selected.representative DL.root)
          (mixedProbePassage (checkerboardSourceCrossing (C.source DL.control a).matrix)
            (checkerboardSourceCrossing (C.source DL.control b).matrix)) :=
      (DL.selectedBankPathPacket DR.control DL.identityBankLabel (C.source DL.control a)
        (C.source DL.control b)).oppositeRead
    rw [opp]
    exact bankL_variantOppositeCube fixed finite DL.identityBankLabel a b v

include fixed finite in
/-- **The cubes of the packet of a pad of the shore R for a copy** on the path `a → b`. -/
theorem variantPacketCube_padR (a b : NativeSourceUnit period phasePeriod) (s : Bool) (v : ClassVariant D DL DR C) :
    VariantPacketCube fixed finite (keyVariantReads D DL DR C fixed finite) s (.inr (.inl (true, a, b))) v := by
  have hRead : (keyVariantReads D DL DR C fixed finite (.inr (.inl (true, a, b))) v).operator =
      restrictProbePassage (T.carriedAtomProbeChart DR.identityBankLabel.selected.representative DR.root)
        (mixedProbePassage (codeStrandR D DL DR C (nativeSourceOne C.large) .classCode)
          (codeStrandR D DL DR C (nativeSourceOne C.large) .classCode)) :=
    keyVariantReads_restricted D DL DR C fixed finite (.inr (.inl (true, a, b))) v
  unfold VariantPacketCube
  rw [hRead, tablePerm_current D DL DR C fixed finite (.inr (.inl (true, a, b))) (fun _ h => by cases h),
    Equiv.Perm.one_apply]
  cases s
  · have opp : (packetPassage (entranceTableSegment D DL DR C (.inr (.inl (true, a, b)))).packet false).operator =
        restrictProbePassage (T.carriedAtomProbeChart DR.identityBankLabel.selected.representative DR.root)
          (mixedProbePassage (checkerboardSourceCrossing ((C.source DL.control a).mirrorSource DL.control).matrix)
            (checkerboardSourceCrossing ((C.source DL.control b).mirrorSource DL.control).matrix)) :=
      DR.rightIdentitySourcePath_left DL.control (C.source DL.control) a b
    rw [opp]
    exact bankR_variantOppositeCube fixed finite DR.identityBankLabel a b v
  · have own : (packetPassage (entranceTableSegment D DL DR C (.inr (.inl (true, a, b)))).packet true).operator =
        ownPass D DR DR.identityBankLabel :=
      DR.rightIdentitySourcePath_right DL.control (C.source DL.control) a b
    rw [own]
    exact bankR_variantOwnCube fixed DR.identityBankLabel

include fixed finite in
/-- **The cubes of the packet of a field current of `Bank_L` for a copy** on the path `u → 1`. -/
theorem variantPacketCube_fieldL (x : DL.Label) (u : {u : NativeSourceUnit period phasePeriod // u.val.val ≠ 1})
    (s : Bool) (v : ClassVariant D DL DR C) :
    VariantPacketCube fixed finite (keyVariantReads D DL DR C fixed finite) s (.inr (.inr (.inl (x, u)))) v := by
  have hRead : (keyVariantReads D DL DR C fixed finite (.inr (.inr (.inl (x, u)))) v).operator =
      restrictProbePassage (L.carriedAtomProbeChart x.selected.representative DL.root)
        (mixedProbePassage v.val v.val) :=
    keyVariantReads_restricted D DL DR C fixed finite (.inr (.inr (.inl (x, u)))) v
  unfold VariantPacketCube
  rw [hRead, tablePerm_current D DL DR C fixed finite (.inr (.inr (.inl (x, u)))) (fun _ h => by cases h),
    Equiv.Perm.one_apply]
  cases s
  · have own : (packetPassage (entranceTableSegment D DL DR C (.inr (.inr (.inl (x, u))))).packet false).operator =
        ownPass D DL x :=
      (DL.selectedBankPathPacket DR.control x (C.source DL.control u.val)
        (C.source DL.control (nativeSourceOne C.large))).ownRead
    rw [own]
    exact bankL_variantOwnCube fixed finite x v
  · have opp : (packetPassage (entranceTableSegment D DL DR C (.inr (.inr (.inl (x, u))))).packet true).operator =
        restrictProbePassage (L.carriedAtomProbeChart x.selected.representative DL.root)
          (mixedProbePassage (checkerboardSourceCrossing (C.source DL.control u.val).matrix)
            (checkerboardSourceCrossing (C.source DL.control (nativeSourceOne C.large)).matrix)) :=
      (DL.selectedBankPathPacket DR.control x (C.source DL.control u.val)
        (C.source DL.control (nativeSourceOne C.large))).oppositeRead
    rw [opp]
    exact bankL_variantOppositeCube fixed finite x u.val (nativeSourceOne C.large) v

include fixed finite in
/-- **The cubes of the packet of a field current of `Bank_R` for a copy** on the path `u → 1`. -/
theorem variantPacketCube_fieldR (y : DR.Label) (u : {u : NativeSourceUnit period phasePeriod // u.val.val ≠ 1})
    (s : Bool) (v : ClassVariant D DL DR C) :
    VariantPacketCube fixed finite (keyVariantReads D DL DR C fixed finite) s (.inr (.inr (.inr (y, u)))) v := by
  have hRead : (keyVariantReads D DL DR C fixed finite (.inr (.inr (.inr (y, u)))) v).operator =
      restrictProbePassage (T.carriedAtomProbeChart y.selected.representative DR.root)
        (mixedProbePassage (codeStrandR D DL DR C (nativeSourceOne C.large) .classCode)
          (codeStrandR D DL DR C (nativeSourceOne C.large) .classCode)) :=
    keyVariantReads_restricted D DL DR C fixed finite (.inr (.inr (.inr (y, u)))) v
  unfold VariantPacketCube
  rw [hRead, tablePerm_current D DL DR C fixed finite (.inr (.inr (.inr (y, u)))) (fun _ h => by cases h),
    Equiv.Perm.one_apply]
  cases s
  · have opp : (packetPassage (entranceTableSegment D DL DR C (.inr (.inr (.inr (y, u))))).packet false).operator =
        restrictProbePassage (T.carriedAtomProbeChart y.selected.representative DR.root)
          (mixedProbePassage (checkerboardSourceCrossing ((C.source DL.control u.val).mirrorSource DL.control).matrix)
            (checkerboardSourceCrossing
              ((C.source DL.control (nativeSourceOne C.large)).mirrorSource DL.control).matrix)) :=
      (DR.selectedBankPathPacket DL.control y ((C.source DL.control u.val).mirrorSource DL.control)
        ((C.source DL.control (nativeSourceOne C.large)).mirrorSource DL.control)).oppositeRead
    rw [opp]
    exact bankR_variantOppositeCube fixed finite y u.val (nativeSourceOne C.large) v
  · have own : (packetPassage (entranceTableSegment D DL DR C (.inr (.inr (.inr (y, u))))).packet true).operator =
        ownPass D DR y :=
      (DR.selectedBankPathPacket DL.control y ((C.source DL.control u.val).mirrorSource DL.control)
        ((C.source DL.control (nativeSourceOne C.large)).mirrorSource DL.control)).ownRead
    rw [own]
    exact bankR_variantOwnCube fixed y

include fixed finite in
/-- **The packet of every key has the cube of every copy with both strands** (the square of a letter with a
physical strand). -/
theorem variantPacketCube_all (s : Bool) (k : EntranceTableKey D period phasePeriod DL DR)
    (v : ClassVariant D DL DR C) :
    VariantPacketCube fixed finite (keyVariantReads D DL DR C fixed finite) s k v := by
  rcases k with (tag | x | y) | (⟨side, a, b⟩ | ⟨x, u⟩ | ⟨y, u⟩)
  · exact variantPacketCube_carry fixed finite tag s v
  · exact variantPacketCube_bankL fixed finite x s v
  · exact variantPacketCube_bankR fixed finite y s v
  · cases side
    · exact variantPacketCube_padL fixed finite a b s v
    · exact variantPacketCube_padR fixed finite a b s v
  · exact variantPacketCube_fieldL fixed finite x u s v
  · exact variantPacketCube_fieldR fixed finite y u s v

end EvenTableLetters

end SymPlGH.Record.Direct
