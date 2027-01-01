module

public import SymPlGH.Even.Direct.RailIdentified
public import SymPlGH.Evaluation.Odd.Record.TypedTwist

@[expose] public section

attribute [local simp] Function.swap

/-!
# The names of the even datum read the blocks of the table

Lemmas 14.24 and 14.34 (the passages of a code, the matrix `τ^(a)` on the underlying carrier, the unmixed code cable
of a current, and the passage through a letter at a lift by the local reads); Lemmas 14.7, 14.24 and 14.32.

The table reads the passage of the copy `v` of the class code through a letter by the actual passage of the copy
through the packet of its key (`EvenTableLetters.variantPass`), and the passage of a pointed code by its actual passage
(`EvenTableLetters.codePass`); together these are the passages of the local codes (`EvenTableLetters.localCodePass`).
Both are numbered transports of the reads by the chart change `(J k)ᴴ A` of the key. Moved to the letter coordinates by
that same chart change (`EvenTableLetters.keyUnitary`), a carrier of the local codes whose passages are the reads of
the table has the blocks of the table (`EvenTableLetters.conj_keyUnitary_block`).

* The carriers of the names read the table at their keys (`EvenTableLetters.KeyCarrierReads`). A current, a pad and a
  field current of `Bank_L` pass the copy `v` by the restriction of the unmixed cable of `v` and a pointed code by the
  restriction of the cable of its passage through `A_L`, which is the same at every source; on `Bank_R` the copies
  pass by the cable of `g⁻¹` (`keyCarrierReads_bankL`, `_bankR`, `_padL`, `_padR`, `_fieldL`, `_fieldR`). The carrier
  `W` of a tag passes every copy by the class passage `τ` and a pointed code by the restriction of the cable of the
  physical passage of its strand, determined by its cable identity since the atom chart of the code is an isometry
  (`keyCarrierReads_tag`, `eq_of_one_kronecker_isometry`).
* `EvenTableLetters.NameIdentified`: the two orientations of a labelled name pass every local code by the blocks of the
  table at the two orientations of its letter; the dual orientation follows from the forward one by the mates of the
  table and of the name (`EvenTableLetters.nameIdentified_of_forward`). The names of the currents, the pads, the field
  currents and the carriers, moved by the chart changes of their keys, read the table
  (`leftBankLabelledName_identified_bank`, …, `carrierLabelledName_identified`).
* `typedDatum_letterCarrier_block`, `EvenTableLetters.typedDatum_identified`: a typed letter `(x, λ)` of the typed datum
  passes the global code `c` by the table block of the local code `λ c` at `x` (Lemma 14.34).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.TwoSorted FieldReaderCycle
open scoped Matrix

/-! ## Numbered transports -/

section Numbered

variable {S X Z : Type} [Fintype S] [DecidableEq S] [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  {d m p : ℕ}

/-- **A chart change numbered in the letter coordinates**: the rows of `W` read through the numbering `eX`, on
`Fin m` with `m = d`. -/
def keyNumbered (W : Matrix S X ℂ) (eX : S ≃ Fin d) (h : m = d) : Matrix (Fin m) X ℂ :=
  W.submatrix ((finCongr h).trans eX.symm) id

/-- The numbered key matrix is an isometry. -/
theorem keyNumbered_iso (W : Matrix S X ℂ) (eX : S ≃ Fin d) (h : m = d) (iso : Wᴴ * W = 1) :
    (keyNumbered W eX h)ᴴ * keyNumbered W eX h = 1 := by
  unfold keyNumbered
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, iso, Matrix.submatrix_id_id]

/-- The numbered key matrix is a coisometry. -/
theorem keyNumbered_coiso (W : Matrix S X ℂ) (eX : S ≃ Fin d) (h : m = d) (coiso : W * Wᴴ = 1) :
    keyNumbered W eX h * (keyNumbered W eX h)ᴴ = 1 := by
  unfold keyNumbered
  rw [Matrix.conjTranspose_submatrix]
  change W.submatrix ((finCongr h).trans eX.symm) (Equiv.refl X) *
    Wᴴ.submatrix (Equiv.refl X) ((finCongr h).trans eX.symm) = 1
  rw [Matrix.submatrix_mul_equiv, coiso, Matrix.submatrix_one_equiv]

/-- **The blocks of a passage moved by a numbered chart change are the numbered blocks of the passage moved by the
chart change** (Theorem 14.1). -/
theorem passageBlock_transport_keyNumbered (W : Matrix S X ℂ) (eX : S ≃ Fin d) (h : m = d) (eZ : Z ≃ Fin p)
    (Op : Matrix (X × Z) (Z × X) ℂ) (j l : Z) (a b : Fin m) :
    passageBlock (transportCodePassage (keyNumbered W eX h) Op) j l a b =
      natBlock (reindexPassage eX eZ (transportCodePassage W Op)) (eZ j) (eZ l) a b := by
  have ha : (a : ℕ) < d := h ▸ a.isLt
  have hb : (b : ℕ) < d := h ▸ b.isLt
  rw [natBlock_lt _ (eZ j).isLt (eZ l).isLt ha hb, transportCodePassage_block, passageBlock_reindexPassage]
  simp only [Fin.eta, Equiv.symm_apply_apply, Matrix.submatrix_apply, transportCodePassage_block]
  unfold keyNumbered
  change (W.submatrix ((finCongr h).trans eX.symm) (Equiv.refl X) * passageBlock Op j l *
      (W.submatrix ((finCongr h).trans eX.symm) (Equiv.refl X))ᴴ) a b = _
  rw [Matrix.conjTranspose_submatrix]
  have hB : passageBlock Op j l = (passageBlock Op j l).submatrix (Equiv.refl X) (Equiv.refl X) := rfl
  rw [hB, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  rfl

open scoped Kronecker in
/-- **An isometry tensored on the right cancels** (the uniqueness of a restriction of a cable, Corollary 13.8):
`(1 ⊗ B) X = (1 ⊗ B) Y` gives `X = Y` when `Bᴴ B = 1`. -/
theorem eq_of_one_kronecker_isometry {I A Bc N : Type} [Fintype I] [DecidableEq I] [Fintype A] [Fintype Bc]
    [DecidableEq Bc] (B : Matrix A Bc ℂ) (hB : Bᴴ * B = 1) {X' Y' : Matrix (I × Bc) N ℂ}
    (h : ((1 : Matrix I I ℂ) ⊗ₖ B) * X' = ((1 : Matrix I I ℂ) ⊗ₖ B) * Y') : X' = Y' := by
  have h' := congrArg (fun W => ((1 : Matrix I I ℂ) ⊗ₖ Bᴴ) * W) h
  simp only [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hB, Matrix.one_kronecker_one] at h'
  exact h'

end Numbered

/-! ## The passages of the local codes through the letters of the table -/

section Table

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}

namespace EvenTableLetters

variable (E : EvenTableLetters D DL DR C)

/-- **The chart change of a key in the letter coordinates** (Theorem 14.1): `(J k)ᴴ A` from the
coordinates of the packet
of the key to the orthonormal coordinates of its letter, numbered by `eX k`. -/
def keyUnitary (k : EntranceTableKey D period phasePeriod DL DR) {m : ℕ} (h : m = (E.letter k).dim) :
    Matrix (Fin m) (entranceTableSegment D DL DR C k).Index ℂ :=
  keyNumbered ((E.J k)ᴴ * (entranceTableSegment D DL DR C k).packet.cut.chart) (E.eX k) h

/-- The key unitary is an isometry. -/
theorem keyUnitary_iso (k : EntranceTableKey D period phasePeriod DL DR) {m : ℕ} (h : m = (E.letter k).dim) :
    (E.keyUnitary k h)ᴴ * E.keyUnitary k h = 1 :=
  keyNumbered_iso _ _ h (keyTransport_iso D DL DR C E.S E.J E.range k)

/-- The key unitary is a coisometry. -/
theorem keyUnitary_coiso (k : EntranceTableKey D period phasePeriod DL DR) {m : ℕ} (h : m = (E.letter k).dim) :
    E.keyUnitary k h * (E.keyUnitary k h)ᴴ = 1 := by
  refine keyNumbered_coiso _ _ h ?_
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
    ← Matrix.mul_assoc (entranceTableSegment D DL DR C k).packet.cut.chart, ← E.range k, Matrix.mul_assoc, E.iso k,
    Matrix.mul_one, E.iso k]

/-- **The passages of the local codes through the letters of the table** (Lemma 14.24): a copy by
its variant passage, a pointed code by its code passage. -/
def localCodePass (reads : ∀ k (_ : ClassVariant D DL DR C), KeyCodeRead D DL DR C k .classCode) :
    VariantCode D DL DR C → Blocks E.K.K
  | .inl v => E.variantPass reads v
  | .inr b => E.codePass (entranceCodeNum (LocalCode.forget (.inr b : VariantCode D DL DR C)))

/-- **The blocks of a copy through a letter are its read moved to the letter coordinates** (Lemma 14.24). -/
theorem localCodePass_key_inl (reads : ∀ k (_ : ClassVariant D DL DR C), KeyCodeRead D DL DR C k .classCode)
    (k : EntranceTableKey D period phasePeriod DL DR) (v : ClassVariant D DL DR C) {m : ℕ}
    (h : m = (E.letter k).dim) (j l : EntranceCodeType D (L := L) (T := T) DR .classCode) (a b : Fin m) :
    E.K.complexEmbedding (E.localCodePass reads (.inl v) (tableLetterIndex D DL DR k, false)
        (E.Ts.eZ .classCode j) (E.Ts.eZ .classCode l) a b) =
      passageBlock (transportCodePassage (E.keyUnitary k h) (reads k v).operator) j l a b := by
  rw [keyUnitary, passageBlock_transport_keyNumbered _ _ h (E.Ts.eZ .classCode)]
  exact E.variantPass_key reads v k _ _ _ _

/-- **The blocks of a pointed code through a letter are its read moved to the letter coordinates** (Lemma 14.24). -/
theorem localCodePass_key_inr (reads : ∀ k (_ : ClassVariant D DL DR C), KeyCodeRead D DL DR C k .classCode)
    (k : EntranceTableKey D period phasePeriod DL DR) (b : Bool) {m : ℕ} (h : m = (E.letter k).dim)
    (j l : EntranceCodeType D (L := L) (T := T) DR (LocalCode.forget (.inr b : VariantCode D DL DR C)))
    (a b' : Fin m) :
    E.K.complexEmbedding (E.localCodePass reads (.inr b) (tableLetterIndex D DL DR k, false)
        (E.Ts.eZ _ j) (E.Ts.eZ _ l) a b') =
      passageBlock (transportCodePassage (E.keyUnitary k h)
        (E.codeReads k (LocalCode.forget (.inr b : VariantCode D DL DR C))).operator) j l a b' := by
  cases b
  · exact (E.codePass_key 1 k _ _ _ _).trans
      (passageBlock_transport_keyNumbered _ (E.eX k) h (E.Ts.eZ .left) _ j l a b').symm
  · exact (E.codePass_key 0 k _ _ _ _).trans
      (passageBlock_transport_keyNumbered _ (E.eX k) h (E.Ts.eZ .right) _ j l a b').symm

end EvenTableLetters

end Table

/-! ## The carriers of the names read the table -/

section Carriers

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  (D : FramedProductData P₀ R₀)
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData T)
  (C : D.RightEntranceCarriers DR.control period phasePeriod)
  [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (ex : ∀ s t : EntranceCode, NativeProbeExchange D.residuePalette D.presentation.field.complexEmbedding
      (entranceCodeWord s) (entranceCodeWord t) (entranceCodeChart D DL DR C s) (entranceCodeChart D DL DR C t))
  (opposite : ∀ s t, (ex t s).exchange = (ex s t).exchangeᴴ)
  (fixes : ∀ s, (ex s s).exchange * copyMatrix (EntranceCodeType D (L := L) (T := T) DR s) =
    copyMatrix (EntranceCodeType D (L := L) (T := T) DR s))
  (probes : ∀ c, Nonempty (NativeProbePlacement D.residuePalette (FieldReaderCycle.rightCarryColour q q)
    D.presentation.field.complexEmbedding true (entranceCodeWord c) (entranceCodeChart D DL DR C c)))
  (fixed : ∀ n ≤ q, ∃ root : D.presentation.field.K, D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (M : MarkedMirrorPlacement D.residuePalette)
  (edge : ∀ i j, D.presentation.field.complexEmbedding (D.presentation.block i j ^ (M.period - 1)) =
    star (D.presentation.field.complexEmbedding (D.presentation.block i j)))
  (left : ∀ i a, D.presentation.field.complexEmbedding (D.presentation.leftFields.get (M.leftLabel i) a) =
    star (D.presentation.field.complexEmbedding (D.presentation.leftFields.get i a)))
  (right : ∀ i a, D.presentation.field.complexEmbedding (D.presentation.rightFields.get (M.rightLabel i) a) =
    star (D.presentation.field.complexEmbedding (D.presentation.rightFields.get i a)))
  (conjK : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ z, D.presentation.field.complexEmbedding (conjK z) = star (D.presentation.field.complexEmbedding z))
  (finite : ∀ m (word : Fin m → Bool), (ResidueBoundaryGadget.rays D.residuePalette word).Finite)

/-- **A letter which is not the carry of a tag permutes the variants by one** (for Lemma 14.32). -/
theorem tablePerm_index_of_ne_tag (k : EntranceTableKey D period phasePeriod DL DR)
    (hk : ∀ tag, k ≠ .inl (.inl tag)) (o : Bool) :
    tablePerm D DL DR C fixed finite (tableLetterIndex D DL DR k, o) = 1 := by
  unfold tablePerm
  dsimp only
  rw [keyAt_index _ _ (tableLetterIndex_injective D DL DR) k]
  rcases k with (tag | x | y) | (⟨side, a, b⟩ | ⟨x, u⟩ | ⟨y, u⟩)
  · exact (hk tag rfl).elim
  all_goals rfl

/-- **The carry of a tag permutes the variants by the permutation of the carry** (for Lemma 14.32). -/
theorem tablePerm_index_tag (tag : RightCarryLabel period phasePeriod) :
    tablePerm D DL DR C fixed finite (tableLetterIndex D DL DR (.inl (.inl tag)), false) =
      carryVariantPerm D DL DR C fixed finite tag := by
  unfold tablePerm
  dsimp only
  rw [keyAt_index _ _ (tableLetterIndex_injective D DL DR) (.inl (.inl tag))]
  rfl

variable {D DL DR C} (E : EvenTableLetters D DL DR C)

namespace EvenTableLetters

/-- **A carrier of the local codes reads the table at a key** (Section 13): on the coordinates of the packet of the
key, every copy passes it by its read and every pointed code by the read of the table. -/
def KeyCarrierReads (reads : ∀ k (_ : ClassVariant D DL DR C), KeyCodeRead D DL DR C k .classCode)
    (k : EntranceTableKey D period phasePeriod DL DR)
    (P : (localCodes D DL DR C ex opposite fixes probes M edge left right conjK keep finite).Carrier
      (entranceTableSegment D DL DR C k).Index) : Prop :=
  (∀ v, P.pass (.inl v) = (reads k v).operator) ∧
    ∀ b, P.pass (.inr b) = (E.codeReads k (LocalCode.forget (.inr b : VariantCode D DL DR C))).operator

/-- **A carrier reading the table at a key, moved to the letter coordinates, has the blocks of the table**
(Lemma 14.24). -/
theorem conj_keyUnitary_block (reads : ∀ k (_ : ClassVariant D DL DR C), KeyCodeRead D DL DR C k .classCode)
    (k : EntranceTableKey D period phasePeriod DL DR) {m : ℕ} (h : m = (E.letter k).dim)
    (P : (localCodes D DL DR C ex opposite fixes probes M edge left right conjK keep finite).Carrier
      (entranceTableSegment D DL DR C k).Index)
    (hP : E.KeyCarrierReads ex opposite fixes probes M edge left right conjK keep finite reads k P)
    (c : VariantCode D DL DR C)
    (j l : (localCodes D DL DR C ex opposite fixes probes M edge left right conjK keep finite).X c) (a b : Fin m) :
    passageBlock ((P.conj (E.keyUnitary k h) (E.keyUnitary_iso k h) (E.keyUnitary_coiso k h)).pass c) j l a b =
      E.K.complexEmbedding (E.localCodePass reads c (tableLetterIndex D DL DR k, false)
        (E.Ts.eZ (LocalCode.forget c) j) (E.Ts.eZ (LocalCode.forget c) l) a b) := by
  cases c with
  | inl v =>
    change passageBlock (transportCodePassage (E.keyUnitary k h) (P.pass (.inl v))) j l a b = _
    rw [hP.1 v]
    exact (E.localCodePass_key_inl reads k v h j l a b).symm
  | inr b' =>
    change passageBlock (transportCodePassage (E.keyUnitary k h) (P.pass (.inr b'))) j l a b = _
    rw [hP.2 b']
    exact (E.localCodePass_key_inr reads k b' h j l a b).symm

/-- **A labelled name reads the table at a letter** (Lemmas 14.7 and 14.24): both
orientations of the name pass every local code by the blocks of the table at the two orientations of the letter
`n`. -/
def NameIdentified (reads : ∀ k (_ : ClassVariant D DL DR C), KeyCodeRead D DL DR C k .classCode) (n : ℕ) {m : ℕ}
    {σ : Equiv.Perm (ClassVariant D DL DR C)} {s₀ : VariantCode D DL DR C}
    (N : LabelledName (R := ClassVariant D DL DR C)
      (carrierCodes D DL DR C ex opposite fixes probes M edge left right conjK keep finite) m σ s₀) : Prop :=
  ∀ (o : Bool) (c : VariantCode D DL DR C)
    (j l : (localCodes D DL DR C ex opposite fixes probes M edge left right conjK keep finite).X c) (a b : Fin m),
    passageBlock ((N.carrier o).pass c) j l a b =
      E.K.complexEmbedding (E.localCodePass reads c (n, o) (E.Ts.eZ (LocalCode.forget c) j)
        (E.Ts.eZ (LocalCode.forget c) l) a b)

/-- **The dual orientation of a name reads the table when the forward one does** (Lemmas 14.7 and 14.24): the dual
orientation carries the label-shifted mates of the forward one, and the dual letter of the table carries the
label-shifted mates, by the same permutation. -/
theorem nameIdentified_of_forward (n : ℕ) (hn : n ∈ E.oldLetters) {m : ℕ}
    {σ : Equiv.Perm (ClassVariant D DL DR C)} {s₀ : VariantCode D DL DR C}
    (N : LabelledName (R := ClassVariant D DL DR C)
      (carrierCodes D DL DR C ex opposite fixes probes M edge left right conjK keep finite) m σ s₀)
    (hσ : σ = tablePerm D DL DR C fixed finite (n, false))
    (fwd : ∀ (c : VariantCode D DL DR C)
      (j l : (localCodes D DL DR C ex opposite fixes probes M edge left right conjK keep finite).X c) (a b : Fin m),
      passageBlock ((N.carrier false).pass c) j l a b =
        E.K.complexEmbedding (E.localCodePass (keyVariantReads D DL DR C fixed finite) c (n, false)
          (E.Ts.eZ (LocalCode.forget c) j) (E.Ts.eZ (LocalCode.forget c) l) a b)) :
    E.NameIdentified ex opposite fixes probes M edge left right conjK keep finite
      (keyVariantReads D DL DR C fixed finite) n N := by
  intro o c j l a b
  cases o
  · exact fwd c j l a b
  · cases c with
    | inl w =>
      obtain ⟨v, rfl⟩ : ∃ v, σ v = w := ⟨σ.symm w, σ.apply_symm_apply w⟩
      have hm := congrFun (congrFun (N.mate_inl v j l) a) b
      rw [hm, Matrix.transpose_apply, fwd (.inl v) l j b a]
      have hmate := E.variantPass_mate fixed finite (keyVariantReads_shared D DL DR C fixed finite) (n, false) hn v
        (E.Ts.eZ .classCode j) (E.Ts.eZ .classCode l) a b
      rw [← hσ] at hmate
      exact congrArg E.K.complexEmbedding hmate.symm
    | inr b' =>
      have hm := congrFun (congrFun (N.mate_inr b' j l) a) b
      rw [hm, Matrix.transpose_apply, fwd (.inr b') l j b a]
      exact congrArg E.K.complexEmbedding
        (E.codeMate (entranceCodeNum (LocalCode.forget (.inr b' : VariantCode D DL DR C))) (n, false) hn _ _ _ _).symm

/-- **A name whose forward orientation is a carrier reading the table at a key, moved to the letter coordinates, reads
the table** (Lemmas 14.7 and 14.24), when the name permutes the variants as the letter of the key. -/
theorem nameIdentified_of_keyCarrier (k : EntranceTableKey D period phasePeriod DL DR) {m : ℕ}
    (h : m = (E.letter k).dim) {σ : Equiv.Perm (ClassVariant D DL DR C)} {s₀ : VariantCode D DL DR C}
    (N : LabelledName (R := ClassVariant D DL DR C)
      (carrierCodes D DL DR C ex opposite fixes probes M edge left right conjK keep finite) m σ s₀)
    (P : (localCodes D DL DR C ex opposite fixes probes M edge left right conjK keep finite).Carrier
      (entranceTableSegment D DL DR C k).Index)
    (hP : E.KeyCarrierReads ex opposite fixes probes M edge left right conjK keep finite
      (keyVariantReads D DL DR C fixed finite) k P)
    (hN : N.carrier false = P.conj (E.keyUnitary k h) (E.keyUnitary_iso k h) (E.keyUnitary_coiso k h))
    (hσ : σ = tablePerm D DL DR C fixed finite (tableLetterIndex D DL DR k, false)) :
    E.NameIdentified ex opposite fixes probes M edge left right conjK keep finite
      (keyVariantReads D DL DR C fixed finite) (tableLetterIndex D DL DR k) N :=
  E.nameIdentified_of_forward ex opposite fixes probes fixed M edge left right conjK keep finite _
    ((E.mem_oldLetters _).mpr ⟨k, rfl⟩) N hσ fun c j l a b => by
      rw [hN]
      exact E.conj_keyUnitary_block ex opposite fixes probes M edge left right conjK keep finite _ k h P hP c j l a b

/-! ### The carriers of the currents, the pads and the field currents -/

/-- **A current of `Bank_L` reads the table** (Lemma 14.24): the copy `v` passes it by
the restriction of the unmixed cable of `v`, a pointed code by the restriction of the cable of its passage through `A_L`
at the source one. -/
theorem keyCarrierReads_bankL (x : DL.Label) :
    E.KeyCarrierReads ex opposite fixes probes M edge left right conjK keep finite
      (keyVariantReads D DL DR C fixed finite) (.inl (.inr (.inl x)))
      (localBankCarrierL D DL DR C ex opposite fixes probes fixed M edge left right conjK keep finite x) := by
  refine ⟨fun v => ?_, fun b => ?_⟩
  · rw [localBankCarrierL_variant]
    exact Eq.symm (keyVariantReads_restricted D DL DR C fixed finite (.inl (.inr (.inl x))) v)
  · refine Eq.trans ?_
      (Eq.symm (E.codeRestricted (.inl (.inr (.inl x))) (LocalCode.forget (.inr b : VariantCode D DL DR C))))
    change restrictProbePassage (L.carriedAtomProbeChart x.selected.representative DL.root)
        (mixedProbePassage
          (tableProbeL D DL DR C fixed (nativeSourceOne C.large)
            (LocalCode.forget (.inr b : VariantCode D DL DR C))).passage
          (tableProbeL D DL DR C fixed (nativeSourceOne C.large)
            (LocalCode.forget (.inr b : VariantCode D DL DR C))).passage) =
      restrictProbePassage (L.carriedAtomProbeChart x.selected.representative DL.root)
        (mixedProbePassage (E.probeL (nativeSourceOne C.large) _).passage
          (E.probeL (nativeSourceOne C.large) _).passage)
    rw [tableProbeL_passage, E.probeL_pass]

/-- **A current of `Bank_R` reads the table** (Lemma 14.24): every copy passes it by the
restriction of the unmixed cable of `g⁻¹`, a pointed code by the restriction of the cable of its passage through `A_R`
at the source one. -/
theorem keyCarrierReads_bankR (y : DR.Label) :
    E.KeyCarrierReads ex opposite fixes probes M edge left right conjK keep finite
      (keyVariantReads D DL DR C fixed finite) (.inl (.inr (.inr y)))
      (localBankCarrierR D DL DR C ex opposite fixes probes fixed M edge left right conjK keep finite y) := by
  refine ⟨fun v => ?_, fun b => ?_⟩
  · change restrictProbePassage (T.carriedAtomProbeChart y.selected.representative DR.root)
        (mixedProbePassage (localProbeR D DL DR C ex opposite fixes probes fixed (.inl v)).passage
          (localProbeR D DL DR C ex opposite fixes probes fixed (.inl v)).passage) = _
    rw [localProbeR_passage]
    exact Eq.symm (keyVariantReads_restricted D DL DR C fixed finite (.inl (.inr (.inr y))) v)
  · refine Eq.trans ?_
      (Eq.symm (E.codeRestricted (.inl (.inr (.inr y))) (LocalCode.forget (.inr b : VariantCode D DL DR C))))
    change restrictProbePassage (T.carriedAtomProbeChart y.selected.representative DR.root)
        (mixedProbePassage (localProbeR D DL DR C ex opposite fixes probes fixed (.inr b)).passage
          (localProbeR D DL DR C ex opposite fixes probes fixed (.inr b)).passage) =
      restrictProbePassage (T.carriedAtomProbeChart y.selected.representative DR.root)
        (mixedProbePassage (E.probeR (nativeSourceOne C.large) _).passage
          (E.probeR (nativeSourceOne C.large) _).passage)
    rw [localProbeR_passage, E.probeR_pass]

/-- **A pad of `Bank_L` reads the table** (Lemma 14.24: the source change on a pad has cost zero; Lemma 14.24):
the copy `v` passes it by the restriction of the unmixed cable of `v` to the identity current, a pointed code by the
restriction of the mixed cable of its passages through `A_L` at the two sources of the pad, which are the same. -/
theorem keyCarrierReads_padL (a b : NativeSourceUnit period phasePeriod) :
    E.KeyCarrierReads ex opposite fixes probes M edge left right conjK keep finite
      (keyVariantReads D DL DR C fixed finite) (.inr (.inl (false, a, b)))
      (localBankCarrierL D DL DR C ex opposite fixes probes fixed M edge left right conjK keep finite
        DL.identityBankLabel) := by
  refine ⟨fun v => ?_, fun b' => ?_⟩
  · rw [localBankCarrierL_variant]
    exact Eq.symm (keyVariantReads_restricted D DL DR C fixed finite (.inr (.inl (false, a, b))) v)
  · refine Eq.trans ?_
      (Eq.symm (E.codeRestricted (.inr (.inl (false, a, b))) (LocalCode.forget (.inr b' : VariantCode D DL DR C))))
    change restrictProbePassage (L.carriedAtomProbeChart DL.identityBankLabel.selected.representative DL.root)
        (mixedProbePassage
          (tableProbeL D DL DR C fixed (nativeSourceOne C.large)
            (LocalCode.forget (.inr b' : VariantCode D DL DR C))).passage
          (tableProbeL D DL DR C fixed (nativeSourceOne C.large)
            (LocalCode.forget (.inr b' : VariantCode D DL DR C))).passage) =
      restrictProbePassage (L.carriedAtomProbeChart DL.identityBankLabel.selected.representative DL.root)
        (mixedProbePassage (E.probeL a _).passage (E.probeL b _).passage)
    have ha : codeStrandL D DL DR C a (LocalCode.forget (.inr b' : VariantCode D DL DR C)) =
        codeStrandL D DL DR C (nativeSourceOne C.large) (LocalCode.forget (.inr b' : VariantCode D DL DR C)) :=
      E.codeStrand_maximal_sourceFree fixed finite false b' a _
    have hb : codeStrandL D DL DR C b (LocalCode.forget (.inr b' : VariantCode D DL DR C)) =
        codeStrandL D DL DR C (nativeSourceOne C.large) (LocalCode.forget (.inr b' : VariantCode D DL DR C)) :=
      E.codeStrand_maximal_sourceFree fixed finite false b' b _
    simp only [tableProbeL_passage, E.probeL_pass, ha, hb]

/-- **A pad of `Bank_R` reads the table** (Lemma 14.24): every copy passes it by the restriction of
the unmixed cable of `g⁻¹` to the identity current, a pointed code by the restriction of the mixed cable of its
passages through `A_R` at the two sources of the pad, which are the same. -/
theorem keyCarrierReads_padR (a b : NativeSourceUnit period phasePeriod) :
    E.KeyCarrierReads ex opposite fixes probes M edge left right conjK keep finite
      (keyVariantReads D DL DR C fixed finite) (.inr (.inl (true, a, b)))
      (localBankCarrierR D DL DR C ex opposite fixes probes fixed M edge left right conjK keep finite
        DR.identityBankLabel) := by
  refine ⟨fun v => ?_, fun b' => ?_⟩
  · change restrictProbePassage (T.carriedAtomProbeChart DR.identityBankLabel.selected.representative DR.root)
        (mixedProbePassage (localProbeR D DL DR C ex opposite fixes probes fixed (.inl v)).passage
          (localProbeR D DL DR C ex opposite fixes probes fixed (.inl v)).passage) = _
    rw [localProbeR_passage]
    exact Eq.symm (keyVariantReads_restricted D DL DR C fixed finite (.inr (.inl (true, a, b))) v)
  · refine Eq.trans ?_
      (Eq.symm (E.codeRestricted (.inr (.inl (true, a, b))) (LocalCode.forget (.inr b' : VariantCode D DL DR C))))
    change restrictProbePassage (T.carriedAtomProbeChart DR.identityBankLabel.selected.representative DR.root)
        (mixedProbePassage (localProbeR D DL DR C ex opposite fixes probes fixed (.inr b')).passage
          (localProbeR D DL DR C ex opposite fixes probes fixed (.inr b')).passage) =
      restrictProbePassage (T.carriedAtomProbeChart DR.identityBankLabel.selected.representative DR.root)
        (mixedProbePassage (E.probeR a _).passage (E.probeR b _).passage)
    have ha : codeStrandR D DL DR C a (LocalCode.forget (.inr b' : VariantCode D DL DR C)) =
        codeStrandR D DL DR C (nativeSourceOne C.large) (LocalCode.forget (.inr b' : VariantCode D DL DR C)) :=
      E.codeStrand_maximal_sourceFree fixed finite true b' a _
    have hb : codeStrandR D DL DR C b (LocalCode.forget (.inr b' : VariantCode D DL DR C)) =
        codeStrandR D DL DR C (nativeSourceOne C.large) (LocalCode.forget (.inr b' : VariantCode D DL DR C)) :=
      E.codeStrand_maximal_sourceFree fixed finite true b' b _
    simp only [localProbeR_passage, E.probeR_pass, ha, hb]

/-- **A field current of `Bank_L` reads the table** (Lemma 14.24: the code cable is unmixed also on a field current
of a nonconstant path; Lemma 14.24). -/
theorem keyCarrierReads_fieldL (x : DL.Label) (u : {u : NativeSourceUnit period phasePeriod // u.val.val ≠ 1}) :
    E.KeyCarrierReads ex opposite fixes probes M edge left right conjK keep finite
      (keyVariantReads D DL DR C fixed finite) (.inr (.inr (.inl (x, u))))
      (localBankCarrierL D DL DR C ex opposite fixes probes fixed M edge left right conjK keep finite x) := by
  refine ⟨fun v => ?_, fun b' => ?_⟩
  · rw [localBankCarrierL_variant]
    exact Eq.symm (keyVariantReads_restricted D DL DR C fixed finite (.inr (.inr (.inl (x, u)))) v)
  · refine Eq.trans ?_
      (Eq.symm (E.codeRestricted (.inr (.inr (.inl (x, u)))) (LocalCode.forget (.inr b' : VariantCode D DL DR C))))
    change restrictProbePassage (L.carriedAtomProbeChart x.selected.representative DL.root)
        (mixedProbePassage
          (tableProbeL D DL DR C fixed (nativeSourceOne C.large)
            (LocalCode.forget (.inr b' : VariantCode D DL DR C))).passage
          (tableProbeL D DL DR C fixed (nativeSourceOne C.large)
            (LocalCode.forget (.inr b' : VariantCode D DL DR C))).passage) =
      restrictProbePassage (L.carriedAtomProbeChart x.selected.representative DL.root)
        (mixedProbePassage (E.probeL u.val _).passage (E.probeL (nativeSourceOne C.large) _).passage)
    have hu : codeStrandL D DL DR C u.val (LocalCode.forget (.inr b' : VariantCode D DL DR C)) =
        codeStrandL D DL DR C (nativeSourceOne C.large) (LocalCode.forget (.inr b' : VariantCode D DL DR C)) :=
      E.codeStrand_maximal_sourceFree fixed finite false b' u.val _
    simp only [tableProbeL_passage, E.probeL_pass, hu]

/-- **A field current of `Bank_R` reads the table** (Lemma 14.24). -/
theorem keyCarrierReads_fieldR (y : DR.Label) (u : {u : NativeSourceUnit period phasePeriod // u.val.val ≠ 1}) :
    E.KeyCarrierReads ex opposite fixes probes M edge left right conjK keep finite
      (keyVariantReads D DL DR C fixed finite) (.inr (.inr (.inr (y, u))))
      (localBankCarrierR D DL DR C ex opposite fixes probes fixed M edge left right conjK keep finite y) := by
  refine ⟨fun v => ?_, fun b' => ?_⟩
  · change restrictProbePassage (T.carriedAtomProbeChart y.selected.representative DR.root)
        (mixedProbePassage (localProbeR D DL DR C ex opposite fixes probes fixed (.inl v)).passage
          (localProbeR D DL DR C ex opposite fixes probes fixed (.inl v)).passage) = _
    rw [localProbeR_passage]
    exact Eq.symm (keyVariantReads_restricted D DL DR C fixed finite (.inr (.inr (.inr (y, u)))) v)
  · refine Eq.trans ?_
      (Eq.symm (E.codeRestricted (.inr (.inr (.inr (y, u)))) (LocalCode.forget (.inr b' : VariantCode D DL DR C))))
    change restrictProbePassage (T.carriedAtomProbeChart y.selected.representative DR.root)
        (mixedProbePassage (localProbeR D DL DR C ex opposite fixes probes fixed (.inr b')).passage
          (localProbeR D DL DR C ex opposite fixes probes fixed (.inr b')).passage) =
      restrictProbePassage (T.carriedAtomProbeChart y.selected.representative DR.root)
        (mixedProbePassage (E.probeR u.val _).passage (E.probeR (nativeSourceOne C.large) _).passage)
    have hu : codeStrandR D DL DR C u.val (LocalCode.forget (.inr b' : VariantCode D DL DR C)) =
        codeStrandR D DL DR C (nativeSourceOne C.large) (LocalCode.forget (.inr b' : VariantCode D DL DR C)) :=
      E.codeStrand_maximal_sourceFree fixed finite true b' u.val _
    simp only [localProbeR_passage, E.probeR_pass, hu]

end EvenTableLetters

/-! ### The names of the currents, the pads and the field currents -/

section BankNames

variable
  (ψL : Fin L.split.blockCount ≃ (variantFamily D DL DR C ex opposite fixes probes
    (V := ClassVariant D DL DR C)).X (.inr false))
  (rL : (variantFamily D DL DR C ex opposite fixes probes (V := ClassVariant D DL DR C)).X (.inr false))
  (vacuumL : ∀ a, passageBlock (localProbeL D DL DR C ex opposite fixes probes fixed (.inr false)).passage rL a =
    L.split.codeAtom (ψL.symm a))
  (flipsL : (localCodes D DL DR C ex opposite fixes probes M edge left right conjK keep finite).PointFlips
    (.inr false) rL)
  (ψR : Fin T.split.blockCount ≃ (variantFamily D DL DR C ex opposite fixes probes
    (V := ClassVariant D DL DR C)).X (.inr true))
  (rR : (variantFamily D DL DR C ex opposite fixes probes (V := ClassVariant D DL DR C)).X (.inr true))
  (vacuumR : ∀ a, passageBlock (localProbeR D DL DR C ex opposite fixes probes fixed (.inr true)).passage rR a =
    T.split.codeAtom (ψR.symm a))
  (flipsR : (localCodes D DL DR C ex opposite fixes probes M edge left right conjK keep finite).PointFlips
    (.inr true) rR)

/-- The forward orientation of a current of `Bank_L` as a labelled name is its carrier moved by the unitary. -/
theorem leftBankLabelledName_carrier_false (x : DL.Label) {n : ℕ} (V : Matrix (Fin n) (Fin L.split.blockCount) ℂ)
    (iso : Vᴴ * V = 1) (coiso : V * Vᴴ = 1) :
    (leftBankLabelledName D DL DR C ex opposite fixes probes fixed M edge left right conjK keep finite x ψL rL vacuumL
        flipsL V iso coiso).carrier false =
      (localBankCarrierL D DL DR C ex opposite fixes probes fixed M edge left right conjK keep finite x).conj
        V iso coiso := by
  rw [leftBankLabelledName, LabelledName.ofNameCarriersOne_carrier]
  rfl

/-- The forward orientation of a current of `Bank_R` as a labelled name is its carrier moved by the unitary. -/
theorem rightBankLabelledName_carrier_false (y : DR.Label) {n : ℕ} (V : Matrix (Fin n) (Fin T.split.blockCount) ℂ)
    (iso : Vᴴ * V = 1) (coiso : V * Vᴴ = 1) :
    (rightBankLabelledName D DL DR C ex opposite fixes probes fixed M edge left right conjK keep finite y ψR rR vacuumR
        flipsR V iso coiso).carrier false =
      (localBankCarrierR D DL DR C ex opposite fixes probes fixed M edge left right conjK keep finite y).conj
        V iso coiso := by
  rw [rightBankLabelledName, LabelledName.ofNameCarriersOne_carrier]
  rfl

namespace EvenTableLetters

/-- **A current of `Bank_L` as a name reads the table** (Lemmas 14.24, 14.34 and 14.32): moved to the
letter coordinates by the chart change of its key. -/
theorem leftBankLabelledName_identified_bank (x : DL.Label) {m : ℕ} (h : m = (E.letter (.inl (.inr (.inl x)))).dim) :
    E.NameIdentified ex opposite fixes probes M edge left right conjK keep finite
      (keyVariantReads D DL DR C fixed finite)
      (tableLetterIndex D DL DR (period := period) (phasePeriod := phasePeriod) (.inl (.inr (.inl x))))
      (leftBankLabelledName D DL DR C ex opposite fixes probes fixed M edge left right conjK keep finite x ψL rL vacuumL
        flipsL (E.keyUnitary (.inl (.inr (.inl x))) h) (E.keyUnitary_iso _ h) (E.keyUnitary_coiso _ h)) :=
  E.nameIdentified_of_keyCarrier ex opposite fixes probes fixed M edge left right conjK keep finite _ h _ _
    (E.keyCarrierReads_bankL ex opposite fixes probes fixed M edge left right conjK keep finite x)
    (leftBankLabelledName_carrier_false ex opposite fixes probes fixed M edge left right conjK keep finite
      ψL rL vacuumL flipsL x _ _ _)
    (tablePerm_index_of_ne_tag D DL DR C fixed finite _ (by intro _ h; cases h) false).symm

/-- **A pad of `Bank_L` as a name reads the table** (Lemmas 14.24, 14.34 and 14.32): the identity
current of the shore, moved to the letter coordinates by the chart change of the pad. -/
theorem leftBankLabelledName_identified_pad (a b : NativeSourceUnit period phasePeriod) {m : ℕ}
    (h : m = (E.letter (.inr (.inl (false, a, b)))).dim) :
    E.NameIdentified ex opposite fixes probes M edge left right conjK keep finite
      (keyVariantReads D DL DR C fixed finite)
      (tableLetterIndex D DL DR (period := period) (phasePeriod := phasePeriod) (.inr (.inl (false, a, b))))
      (leftBankLabelledName D DL DR C ex opposite fixes probes fixed M edge left right conjK keep finite
        DL.identityBankLabel ψL rL vacuumL flipsL (E.keyUnitary (.inr (.inl (false, a, b))) h)
        (E.keyUnitary_iso _ h) (E.keyUnitary_coiso _ h)) :=
  E.nameIdentified_of_keyCarrier ex opposite fixes probes fixed M edge left right conjK keep finite _ h _ _
    (E.keyCarrierReads_padL ex opposite fixes probes fixed M edge left right conjK keep finite a b)
    (leftBankLabelledName_carrier_false ex opposite fixes probes fixed M edge left right conjK keep finite
      ψL rL vacuumL flipsL _ _ _ _)
    (tablePerm_index_of_ne_tag D DL DR C fixed finite _ (by intro _ h; cases h) false).symm

/-- **A field current of `Bank_L` as a name reads the table** (Lemmas 14.24, 14.34 and 14.32). -/
theorem leftBankLabelledName_identified_field (x : DL.Label)
    (u : {u : NativeSourceUnit period phasePeriod // u.val.val ≠ 1}) {m : ℕ}
    (h : m = (E.letter (.inr (.inr (.inl (x, u))))).dim) :
    E.NameIdentified ex opposite fixes probes M edge left right conjK keep finite
      (keyVariantReads D DL DR C fixed finite)
      (tableLetterIndex D DL DR (period := period) (phasePeriod := phasePeriod) (.inr (.inr (.inl (x, u)))))
      (leftBankLabelledName D DL DR C ex opposite fixes probes fixed M edge left right conjK keep finite x ψL rL vacuumL
        flipsL (E.keyUnitary (.inr (.inr (.inl (x, u)))) h) (E.keyUnitary_iso _ h) (E.keyUnitary_coiso _ h)) :=
  E.nameIdentified_of_keyCarrier ex opposite fixes probes fixed M edge left right conjK keep finite _ h _ _
    (E.keyCarrierReads_fieldL ex opposite fixes probes fixed M edge left right conjK keep finite x u)
    (leftBankLabelledName_carrier_false ex opposite fixes probes fixed M edge left right conjK keep finite
      ψL rL vacuumL flipsL x _ _ _)
    (tablePerm_index_of_ne_tag D DL DR C fixed finite _ (by intro _ h; cases h) false).symm

/-- **A current of `Bank_R` as a name reads the table** (Lemmas 14.24, 14.34 and 14.32). -/
theorem rightBankLabelledName_identified_bank (y : DR.Label) {m : ℕ}
    (h : m = (E.letter (.inl (.inr (.inr y)))).dim) :
    E.NameIdentified ex opposite fixes probes M edge left right conjK keep finite
      (keyVariantReads D DL DR C fixed finite)
      (tableLetterIndex D DL DR (period := period) (phasePeriod := phasePeriod) (.inl (.inr (.inr y))))
      (rightBankLabelledName D DL DR C ex opposite fixes probes fixed M edge left right conjK keep finite y ψR rR
        vacuumR flipsR (E.keyUnitary (.inl (.inr (.inr y))) h) (E.keyUnitary_iso _ h) (E.keyUnitary_coiso _ h)) :=
  E.nameIdentified_of_keyCarrier ex opposite fixes probes fixed M edge left right conjK keep finite _ h _ _
    (E.keyCarrierReads_bankR ex opposite fixes probes fixed M edge left right conjK keep finite y)
    (rightBankLabelledName_carrier_false ex opposite fixes probes fixed M edge left right conjK keep finite
      ψR rR vacuumR flipsR y _ _ _)
    (tablePerm_index_of_ne_tag D DL DR C fixed finite _ (by intro _ h; cases h) false).symm

/-- **A pad of `Bank_R` as a name reads the table** (Lemmas 14.24, 14.34 and 14.32). -/
theorem rightBankLabelledName_identified_pad (a b : NativeSourceUnit period phasePeriod) {m : ℕ}
    (h : m = (E.letter (.inr (.inl (true, a, b)))).dim) :
    E.NameIdentified ex opposite fixes probes M edge left right conjK keep finite
      (keyVariantReads D DL DR C fixed finite)
      (tableLetterIndex D DL DR (period := period) (phasePeriod := phasePeriod) (.inr (.inl (true, a, b))))
      (rightBankLabelledName D DL DR C ex opposite fixes probes fixed M edge left right conjK keep finite
        DR.identityBankLabel ψR rR vacuumR flipsR (E.keyUnitary (.inr (.inl (true, a, b))) h)
        (E.keyUnitary_iso _ h) (E.keyUnitary_coiso _ h)) :=
  E.nameIdentified_of_keyCarrier ex opposite fixes probes fixed M edge left right conjK keep finite _ h _ _
    (E.keyCarrierReads_padR ex opposite fixes probes fixed M edge left right conjK keep finite a b)
    (rightBankLabelledName_carrier_false ex opposite fixes probes fixed M edge left right conjK keep finite
      ψR rR vacuumR flipsR _ _ _ _)
    (tablePerm_index_of_ne_tag D DL DR C fixed finite _ (by intro _ h; cases h) false).symm

/-- **A field current of `Bank_R` as a name reads the table** (Lemmas 14.24, 14.34 and 14.32). -/
theorem rightBankLabelledName_identified_field (y : DR.Label)
    (u : {u : NativeSourceUnit period phasePeriod // u.val.val ≠ 1}) {m : ℕ}
    (h : m = (E.letter (.inr (.inr (.inr (y, u))))).dim) :
    E.NameIdentified ex opposite fixes probes M edge left right conjK keep finite
      (keyVariantReads D DL DR C fixed finite)
      (tableLetterIndex D DL DR (period := period) (phasePeriod := phasePeriod) (.inr (.inr (.inr (y, u)))))
      (rightBankLabelledName D DL DR C ex opposite fixes probes fixed M edge left right conjK keep finite y ψR rR
        vacuumR flipsR (E.keyUnitary (.inr (.inr (.inr (y, u)))) h) (E.keyUnitary_iso _ h)
        (E.keyUnitary_coiso _ h)) :=
  E.nameIdentified_of_keyCarrier ex opposite fixes probes fixed M edge left right conjK keep finite _ h _ _
    (E.keyCarrierReads_fieldR ex opposite fixes probes fixed M edge left right conjK keep finite y u)
    (rightBankLabelledName_carrier_false ex opposite fixes probes fixed M edge left right conjK keep finite
      ψR rR vacuumR flipsR y _ _ _)
    (tablePerm_index_of_ne_tag D DL DR C fixed finite _ (by intro _ h; cases h) false).symm

end EvenTableLetters

end BankNames

/-! ### The carrier `W` of a tag -/

section Tag

variable (tag : RightCarryLabel period phasePeriod)
  (anchorR : ∀ (t : EntranceCode) (d : EntranceCodeType D (L := L) (T := T) DR t),
      (ex .right t).exchange *ᵥ
          (Pi.single ((DR.root : EntranceCodeType D (L := L) (T := T) DR .right), d) 1 :
            EntranceCodeType D (L := L) (T := T) DR .right × EntranceCodeType D (L := L) (T := T) DR t → ℂ) =
        Pi.single (d, (DR.root : EntranceCodeType D (L := L) (T := T) DR .right)) 1)
  (anchorL : ∀ (t : EntranceCode) (d : EntranceCodeType D (L := L) (T := T) DR t),
      (ex .left t).exchange *ᵥ
          (Pi.single ((DL.root : EntranceCodeType D (L := L) (T := T) DR .left), d) 1 :
            EntranceCodeType D (L := L) (T := T) DR .left × EntranceCodeType D (L := L) (T := T) DR t → ℂ) =
        Pi.single (d, (DL.root : EntranceCodeType D (L := L) (T := T) DR .left)) 1)
  (U : ∀ c, NativeProbePlacement D.residuePalette (FieldReaderCycle.rightCarryColour q q)
      D.presentation.field.complexEmbedding true (entranceCodeWord c) (entranceCodeChart D DL DR C c))
  (colR : ∀ (t : EntranceCode) (a : EntranceCodeType D (L := L) (T := T) DR t),
      (ex t .right).exchange *ᵥ (Pi.single (a, (DR.root : EntranceCodeType D (L := L) (T := T) DR .right)) 1 :
        EntranceCodeType D (L := L) (T := T) DR t × EntranceCodeType D (L := L) (T := T) DR .right → ℂ) =
      Pi.single ((DR.root : EntranceCodeType D (L := L) (T := T) DR .right), a) 1)
  (colL : ∀ (t : EntranceCode) (a : EntranceCodeType D (L := L) (T := T) DR t),
      (ex t .left).exchange *ᵥ (Pi.single (a, (DL.root : EntranceCodeType D (L := L) (T := T) DR .left)) 1 :
        EntranceCodeType D (L := L) (T := T) DR t × EntranceCodeType D (L := L) (T := T) DR .left → ℂ) =
      Pi.single ((DL.root : EntranceCodeType D (L := L) (T := T) DR .left), a) 1)

namespace EvenTableLetters

/-- **The carrier `W` of a tag reads the table** (Lemma 14.24): every copy passes it by the class passage `τ`, a pointed
code by the restriction of the cable of the physical passage of its strand, which the cable identity determines since
the atom chart of the code is an isometry. -/
theorem keyCarrierReads_tag :
    E.KeyCarrierReads ex opposite fixes probes M edge left right conjK keep finite
      (keyVariantReads D DL DR C fixed finite) (.inl (.inl tag))
      (localCarrierW D DL DR C ex opposite fixes probes M edge left right conjK keep finite tag anchorR anchorL U) := by
  refine ⟨fun v => ?_, fun b => ?_⟩
  · change (entranceCarrierW D DL DR C tag ex opposite fixes probes M edge left right conjK keep finite anchorR anchorL
      U).pass .classCode = _
    rw [entranceCarrierW_pass, carrierPass_classCode_eq]
    exact Eq.symm (keyVariantReads_restricted D DL DR C fixed finite (.inl (.inl tag)) v)
  · change (entranceCarrierW D DL DR C tag ex opposite fixes probes M edge left right conjK keep finite anchorR anchorL
      U).pass (LocalCode.forget (.inr b : VariantCode D DL DR C)) = _
    rw [entranceCarrierW_pass]
    cases b
    · exact eq_of_one_kronecker_isometry (L.codeAtomProbeChart DL.root) (L.codeAtomProbeChart_isometry DL.root)
        ((carrierPass_left_cable D DL DR C tag).symm.trans (E.codeRestricted (.inl (.inl tag)) .left))
    · exact eq_of_one_kronecker_isometry (T.codeAtomProbeChart DR.root) (T.codeAtomProbeChart_isometry DR.root)
        ((carrierPass_right_cable D DL DR C tag).symm.trans (E.codeRestricted (.inl (.inl tag)) .right))

end EvenTableLetters

/-- The forward orientation of the carrier `W` of a tag as a labelled name is the carrier of the local codes moved by
the unitary. -/
theorem carrierLabelledName_carrier_false {n : ℕ} (V : Matrix (Fin n) (carrierFine D DR) ℂ) (iso : Vᴴ * V = 1)
    (coiso : V * Vᴴ = 1) :
    (carrierLabelledName D DL DR C ex opposite fixes probes fixed M edge left right conjK keep finite tag anchorR
        anchorL U colR colL V iso coiso).carrier false =
      (localCarrierW D DL DR C ex opposite fixes probes M edge left right conjK keep finite tag anchorR anchorL U).conj
        V iso coiso := by
  rw [carrierLabelledName, LabelledName.ofNameCarriersComap_carrier]
  exact carrier_ext fun c => rfl

namespace EvenTableLetters

/-- **The carrier `W` of a tag as a name reads the table** (Lemmas 14.24, 14.34 and 14.32): moved to the letter
coordinates by the chart change of the tag. -/
theorem carrierLabelledName_identified {m : ℕ} (h : m = (E.letter (.inl (.inl tag))).dim) :
    E.NameIdentified ex opposite fixes probes M edge left right conjK keep finite
      (keyVariantReads D DL DR C fixed finite)
      (tableLetterIndex D DL DR (period := period) (phasePeriod := phasePeriod) (.inl (.inl tag)))
      (carrierLabelledName D DL DR C ex opposite fixes probes fixed M edge left right conjK keep finite tag anchorR
        anchorL U colR colL (E.keyUnitary (.inl (.inl tag)) h) (E.keyUnitary_iso _ h) (E.keyUnitary_coiso _ h)) :=
  E.nameIdentified_of_keyCarrier ex opposite fixes probes fixed M edge left right conjK keep finite _ h _ _
    (E.keyCarrierReads_tag ex opposite fixes probes fixed M edge left right conjK keep finite tag anchorR anchorL U)
    (carrierLabelledName_carrier_false ex opposite fixes probes fixed M edge left right conjK keep finite tag anchorR
      anchorL U colR colL _ _ _)
    (tablePerm_index_tag D DL DR C fixed finite tag).symm

end EvenTableLetters

end Tag

end Carriers

/-! ## The typed letters read the table -/

section Typed

open SymPlGH.Evaluation.Odd.Record

variable {R : Type} [Fintype R] [DecidableEq R] {F₀ : CodeFamily EntranceCode} {names : List ℕ} {dimOf : ℕ → ℕ}
  (σ' : ℕ → Equiv.Perm R) (s₀ : ℕ → LocalCode R) (N : ∀ n, n ∈ names → LabelledName F₀ (dimOf n) (σ' n) (s₀ n))
  {K' : Type} [Field K'] {e : K' →+* ℂ} (names_pos : 0 < names.length) {m : ℕ}
  (sort : Fin (m + 2) → LocalCode R) {k : ℕ} (Rs : (localFamily (R := R) F₀).SlotResolution sort k)
  (full : ∀ s, (localFamily (R := R) F₀).slotCount sort s = Fintype.card ((localFamily (R := R) F₀).X s))
  (cross_algebraic : ∀ s t x y, IsAlgebraic ℚ ((localFamily (R := R) F₀).cross s t x y))
  (ι_algebraic : ∀ x i, IsAlgebraic ℚ (Rs.ι x i))
  (carrier_algebraic : ∀ n hn o s u v, IsAlgebraic ℚ (((N n hn).carrier o).pass s u v))
  (reader_algebraic : ∀ n hn x u v, IsAlgebraic ℚ ((N n hn).reader.proj x u v))
  (readerDual_algebraic : ∀ n hn x u v, IsAlgebraic ℚ ((N n hn).readerDual.proj x u v))
  (coupons : ℕ) (couponWords : Fin coupons → Word × Word) (couponTable : Fin coupons → List ℕ → List ℕ → K')
  (table_algebraic : ∀ x, IsAlgebraic ℚ (e x)) (Aact : RangeActuals Rs)

/-- **A typed letter passes a global code by the table block of the local code at its lift** (Lemma 14.34): when both
orientations of every name among the letters of a table pass every local code by the blocks `tab` of the table at the
two orientations of its letter, the letter `x` at the left lift `l` of the typed datum passes the global code `c` by the
block of the local code `l c` at `x`, in either orientation. -/
theorem typedDatum_letterCarrier_block (s : Letter → Equiv.Perm R) (hcons : ∀ n, s (n, false) = σ' n)
    (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹) (old : ℕ → Prop)
    (tab : LocalCode R → Letter → ℕ → ℕ → ℕ → ℕ → ℂ) (num : ∀ c : EntranceCode, F₀.X c → ℕ)
    (hN : ∀ n (hn : n ∈ names), old n → ∀ (o : Bool) (c : LocalCode R) (j l : (localFamily (R := R) F₀).X c)
      (a b : Fin (dimOf n)),
      passageBlock (((N n hn).carrier o).pass c) j l a b =
        tab c (n, o) (num (LocalCode.forget c) j) (num (LocalCode.forget c) l) a b)
    (x : Letter) (hx : x.1 ∈ names) (ho : old x.1) (l : Equiv.Perm R) (c : LocalCode R)
    (j p : (localFamily (R := R) F₀).X c)
    (a b : Fin ((typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic
      reader_algebraic readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).dim
        ((typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
          readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).lo (typedLetter s x l)))) :
    passageBlock (((typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic
        reader_algebraic readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).letterCarrier
          ((typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
            readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).lo (typedLetter s x l))).pass c)
        j p a b =
      tab (LocalCode.relabel l c) x (num (LocalCode.forget c) j) (num (LocalCode.forget c) p) a b := by
  have hdim : dimOf x.1 = (typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic
      reader_algebraic readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).dim
        ((typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
          readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).lo (typedLetter s x l)) := by
    rw [EvenDatumCore.dim_lo _ (typedName_mem R hx _)]
    exact (typedDimOf_typedName R dimOf x.1 _).symm
  have key := typedDatum_letterCarrier_pass σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic
    carrier_algebraic reader_algebraic readerDual_algebraic coupons couponWords couponTable table_algebraic Aact s
    hcons mate x hx l c (finCongr hdim) (fun _ => rfl) ((finCongr hdim).symm a) j p ((finCongr hdim).symm b)
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at key
  refine key.trans ?_
  cases c with
  | inl v => exact hN x.1 hx ho x.2 (.inl (l v)) j p ((finCongr hdim).symm a) ((finCongr hdim).symm b)
  | inr b' => exact hN x.1 hx ho x.2 (.inr b') j p ((finCongr hdim).symm a) ((finCongr hdim).symm b)

end Typed

/-! ## The typed letters of the names of the even datum read the table -/

section TypedNames

open SymPlGH.Evaluation.Odd.Record

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}
  [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (ex : ∀ s t : EntranceCode, NativeProbeExchange D.residuePalette D.presentation.field.complexEmbedding
      (entranceCodeWord s) (entranceCodeWord t) (entranceCodeChart D DL DR C s) (entranceCodeChart D DL DR C t))
  (opposite : ∀ s t, (ex t s).exchange = (ex s t).exchangeᴴ)
  (fixes : ∀ s, (ex s s).exchange * copyMatrix (EntranceCodeType D (L := L) (T := T) DR s) =
    copyMatrix (EntranceCodeType D (L := L) (T := T) DR s))
  (probes : ∀ c, Nonempty (NativeProbePlacement D.residuePalette (FieldReaderCycle.rightCarryColour q q)
    D.presentation.field.complexEmbedding true (entranceCodeWord c) (entranceCodeChart D DL DR C c)))
  (fixed : ∀ n ≤ q, ∃ root : D.presentation.field.K, D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (M : MarkedMirrorPlacement D.residuePalette)
  (edge : ∀ i j, D.presentation.field.complexEmbedding (D.presentation.block i j ^ (M.period - 1)) =
    star (D.presentation.field.complexEmbedding (D.presentation.block i j)))
  (left : ∀ i a, D.presentation.field.complexEmbedding (D.presentation.leftFields.get (M.leftLabel i) a) =
    star (D.presentation.field.complexEmbedding (D.presentation.leftFields.get i a)))
  (right : ∀ i a, D.presentation.field.complexEmbedding (D.presentation.rightFields.get (M.rightLabel i) a) =
    star (D.presentation.field.complexEmbedding (D.presentation.rightFields.get i a)))
  (conjK : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ z, D.presentation.field.complexEmbedding (conjK z) = star (D.presentation.field.complexEmbedding z))
  (finite : ∀ m (word : Fin m → Bool), (ResidueBoundaryGadget.rays D.residuePalette word).Finite)
  (E : EvenTableLetters D DL DR C)
  {names : List ℕ} {dimOf : ℕ → ℕ} (σ' : ℕ → Equiv.Perm (ClassVariant D DL DR C))
  (s₀ : ℕ → VariantCode D DL DR C)
  (N : ∀ n, n ∈ names → LabelledName (R := ClassVariant D DL DR C)
    (carrierCodes D DL DR C ex opposite fixes probes M edge left right conjK keep finite) (dimOf n) (σ' n) (s₀ n))
  {K' : Type} [Field K'] {e : K' →+* ℂ} (names_pos : 0 < names.length) {m : ℕ}
  (sort : Fin (m + 2) → VariantCode D DL DR C) {k : ℕ}
  (Rs : (localFamily (R := ClassVariant D DL DR C)
    (carrierCodes D DL DR C ex opposite fixes probes M edge left right conjK keep finite)).SlotResolution sort k)
  (full : ∀ s, (localFamily (R := ClassVariant D DL DR C)
    (carrierCodes D DL DR C ex opposite fixes probes M edge left right conjK keep finite)).slotCount sort s =
      Fintype.card ((localFamily (R := ClassVariant D DL DR C)
        (carrierCodes D DL DR C ex opposite fixes probes M edge left right conjK keep finite)).X s))
  (cross_algebraic : ∀ s t x y, IsAlgebraic ℚ ((localFamily (R := ClassVariant D DL DR C)
    (carrierCodes D DL DR C ex opposite fixes probes M edge left right conjK keep finite)).cross s t x y))
  (ι_algebraic : ∀ x i, IsAlgebraic ℚ (Rs.ι x i))
  (carrier_algebraic : ∀ n hn o s u v, IsAlgebraic ℚ (((N n hn).carrier o).pass s u v))
  (reader_algebraic : ∀ n hn x u v, IsAlgebraic ℚ ((N n hn).reader.proj x u v))
  (readerDual_algebraic : ∀ n hn x u v, IsAlgebraic ℚ ((N n hn).readerDual.proj x u v))
  (coupons : ℕ) (couponWords : Fin coupons → Word × Word) (couponTable : Fin coupons → List ℕ → List ℕ → K')
  (table_algebraic : ∀ x, IsAlgebraic ℚ (e x)) (Aact : RangeActuals Rs)

/-- **The typed letters of the even datum read the table** (Lemmas 14.7, 14.24 and 14.34): when
every name among the old letters reads the table (`EvenTableLetters.NameIdentified`), the letter `x` at the left lift
`l` of the typed datum passes the global code `c` by the block of the table of the local code `l c` at `x`: the copy
`l v` for the global copy `v`, the pointed code itself for a pointed code. -/
theorem EvenTableLetters.typedDatum_identified (s : Letter → Equiv.Perm (ClassVariant D DL DR C))
    (hcons : ∀ n, s (n, false) = σ' n) (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)
    (hN : ∀ n (hn : n ∈ names), n ∈ E.oldLetters →
      E.NameIdentified ex opposite fixes probes M edge left right conjK keep finite
        (keyVariantReads D DL DR C fixed finite) n (N n hn))
    (x : Letter) (hx : x.1 ∈ names) (ho : x.1 ∈ E.oldLetters) (l : Equiv.Perm (ClassVariant D DL DR C))
    (c : VariantCode D DL DR C)
    (j p : (localCodes D DL DR C ex opposite fixes probes M edge left right conjK keep finite).X c)
    (a b : Fin ((typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic
      reader_algebraic readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).dim
        ((typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
          readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).lo (typedLetter s x l)))) :
    passageBlock (((typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic
        reader_algebraic readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).letterCarrier
          ((typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
            readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).lo (typedLetter s x l))).pass c)
        j p a b =
      E.K.complexEmbedding (E.localCodePass (keyVariantReads D DL DR C fixed finite) (LocalCode.relabel l c) x
        (E.Ts.eZ (LocalCode.forget c) j) (E.Ts.eZ (LocalCode.forget c) p) a b) :=
  typedDatum_letterCarrier_block σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic
    reader_algebraic readerDual_algebraic coupons couponWords couponTable table_algebraic Aact s hcons mate
    (· ∈ E.oldLetters)
    (fun c y j l a b => E.K.complexEmbedding (E.localCodePass (keyVariantReads D DL DR C fixed finite) c y j l a b))
    (fun c j => E.Ts.eZ c j) hN x hx ho l c j p a b

end TypedNames

end SymPlGH.Record.Direct
