module

public import SymPlGH.Even.Direct.VariantCarriers
public import SymPlGH.Evaluation.Odd.Record.TypedAlphabet

/-!
# The labelled names from the names of the even datum

See Lemma 14.24: one copy `D_v` of `D` for each label; on the underlying carrier the matrix is always
`τ^(a)`; the currents; a physical strand, a code used as a reading leg, or a physical host has permutation identity;
a carry read on the left at type `λ` has sort `λ⁻¹ v_a`, and read on the right `(σ_X λ)⁻¹ v_b`, the same.

The labelled names of the typed alphabet (`LabelledName`) come from the names of the even datum in two ways.

* `LabelledName.ofNameCarriersOne`: a name of the local family read by a pointed code, at the permutation one: a
  physical rail, read by the pointed code of its shore at its root, and a current or a pad of a bank, read by the
  left action of the atoms of its pointed code. The orientations, readers, letter facts and cup laws are those of
  the name.
* `LabelledName.ofNameCarriersComap`: a name of the entrance codes read by the class code, pulled back to the local
  codes (`CodeFamily.Carrier.comap`, `CodeFamily.Reader.comap`), at any permutation `σ`: the carrier `W` of a tag.
  Every copy of the class code passes both orientations by the class passage, so the dual at `σ v` carries the mate
  of the letter at `v`; the letter is read by the variant `v` and its dual by `σ v`, with the projections of the
  class readers.

The code family of the local codes of the class variants is the local family of the entrance codes
(`localCodes_eq_localFamily`). The names of the even datum (`railNameCarriers`, `bankNameCarriers`,
`carrierNameCarriers`) give the labelled names `leftRailLabelledName`, `rightRailLabelledName`,
`leftBankLabelledName`, `rightBankLabelledName` (permutation one) and `carrierLabelledName` (the permutation
`carryVariantPerm tag` of the carry, read by the variant of the start of the tag).

A labelled name moves along equalities of its dimension, its permutation and its reading code (`LabelledName.cast`),
and the typed names of a labelled name have its lines and its entries (`LabelledName.typed_isLine`,
`LabelledName.typed_entriesIn`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames

variable {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] {F : CodeFamily σ}
  {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **A carrier pulled back along a function of the codes**: the code `t` passes by the passage of `f t`. -/
def CodeFamily.Carrier.comap (P : F.Carrier Y) (f : τ → σ) : (F.comap f).Carrier Y where
  pass t := P.pass (f t)
  unitary t := P.unitary (f t)
  magic t := P.magic (f t)
  braid s t := P.braid (f s) (f t)

/-- The pass of a pulled back carrier is the pass at the image. -/
theorem CodeFamily.Carrier.comap_pass (P : F.Carrier Y) (f : τ → σ) (t : τ) :
    (P.comap f).pass t = P.pass (f t) :=
  rfl

/-- **A reader pulled back along a function of the codes**: a reader by the code `f t₀` reads the pulled-back
carrier by `t₀`, with the same projections. -/
def CodeFamily.Reader.comap {P : F.Carrier Y} (f : τ → σ) (t₀ : τ) (ρ : F.Reader P (f t₀)) :
    (F.comap f).Reader (P.comap f) t₀ where
  proj := ρ.proj
  herm := ρ.herm
  orth := ρ.orth
  sum := ρ.sum
  natural t a c x := ρ.natural (f t) a c x

end SymPlGH.Evaluation.Frames

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted
  SymPlGH.TwoSorted.MarkedRectangularOperator FieldReaderCycle
open scoped Matrix

section Names

variable {R : Type} [Fintype R] [DecidableEq R] {F₀ : CodeFamily EntranceCode} {n : ℕ}

/-- **A name read by a pointed code, at the permutation one** (Lemmas 13.19 and 14.24: a physical strand, a current
and a pad have permutation identity, and a current is read by the pointed code of its shore at every lift): the
orientations, the readers, the letter facts and the cup laws of a name of the local family read by `.inr b`. -/
def LabelledName.ofNameCarriersOne (N : NameCarriers (localFamily (R := R) F₀) n) (b : Bool)
    (hsort : N.sort = fun _ => .inr b) : LabelledName (R := R) F₀ n 1 (.inr b) := by
  obtain ⟨carrier, mate, sort, reader, isLine, facts, _, cupLaw⟩ := N
  subst hsort
  exact
    { carrier := carrier
      mate_inl := fun v j l => mate (.inl v) j l
      mate_inr := fun b' j l => mate (.inr b') j l
      reader := reader false
      readerDual := reader true
      isLine := isLine
      facts := facts false
      factsDual := facts true
      cupLaw := by
        have h := cupLaw false
        simp only [cast_eq] at h
        exact h
      cupLawDual := by
        have h := cupLaw true
        simp only [cast_eq] at h
        exact h }

/-- The carrier of the labelled name with one carrier is the carrier of the name. -/
theorem LabelledName.ofNameCarriersOne_carrier (N : NameCarriers (localFamily (R := R) F₀) n) (b : Bool)
    (hsort : N.sort = fun _ => .inr b) : (LabelledName.ofNameCarriersOne N b hsort).carrier = N.carrier := by
  cases N
  dsimp only at hsort
  subst hsort
  rfl

/-- **A name read by the class code, pulled back to the local codes** (Lemma 14.24: on the underlying carrier the
matrix of a carry is always `τ^(a)`; Lemma 13.19: a carry read on the left by `v` is read on the right by `σ v`):
every copy of the class code passes the orientations by the class passage, so the dual at `σ v` carries the mate of
the letter at `v`; the letter is read by the variant `v` and its dual by `σ v`, with the projections of the class
readers. -/
def LabelledName.ofNameCarriersComap (N : NameCarriers F₀ n) (hsort : N.sort = fun _ => .classCode)
    (σ : Equiv.Perm R) (v : R) : LabelledName F₀ n σ (.inl v) := by
  obtain ⟨carrier, mate, sort, reader, isLine, facts, _, cupLaw⟩ := N
  subst hsort
  exact
    { carrier := fun o => (carrier o).comap LocalCode.forget
      mate_inl := fun _ j l => mate .classCode j l
      mate_inr := fun b j l => mate (LocalCode.forget (.inr b : LocalCode R)) j l
      reader := CodeFamily.Reader.comap LocalCode.forget (.inl v) (reader false)
      readerDual := CodeFamily.Reader.comap LocalCode.forget (.inl (σ v)) (reader true)
      isLine := isLine
      facts := facts false
      factsDual := facts true
      cupLaw := by
        have h := cupLaw false
        simp only [cast_eq] at h
        exact h
      cupLawDual := by
        have h := cupLaw true
        simp only [cast_eq] at h
        exact h }

/-- The carrier of the pulled back labelled name at `o` is the carrier of `N` at `o` pulled back
    along forgetting the code. -/
theorem LabelledName.ofNameCarriersComap_carrier (N : NameCarriers F₀ n) (hsort : N.sort = fun _ => .classCode)
    (σ : Equiv.Perm R) (v : R) (o : Bool) :
    (LabelledName.ofNameCarriersComap N hsort σ v).carrier o = (N.carrier o).comap LocalCode.forget := by
  cases N
  dsimp only at hsort
  subst hsort
  rfl

/-- **A labelled name moved along equalities of its dimension, its permutation and its reading code.** -/
def LabelledName.cast {n' : ℕ} {σ σ' : Equiv.Perm R} {s₀ s₀' : LocalCode R} (hn : n = n') (hσ : σ = σ')
    (hs : s₀ = s₀') (N : LabelledName F₀ n σ s₀) : LabelledName F₀ n' σ' s₀' := by
  subst hn hσ hs
  exact N

/-- A property of the labelled names passes along `LabelledName.cast`. -/
theorem LabelledName.cast_prop {n' : ℕ} {σ σ' : Equiv.Perm R} {s₀ s₀' : LocalCode R} (hn : n = n') (hσ : σ = σ')
    (hs : s₀ = s₀') (N : LabelledName F₀ n σ s₀)
    (P : ∀ (m : ℕ) (τ : Equiv.Perm R) (t₀ : LocalCode R), LabelledName F₀ m τ t₀ → Prop) (hP : P n σ s₀ N) :
    P n' σ' s₀' (N.cast hn hσ hs) := by
  subst hn hσ hs
  exact hP

/-- The carriers and readers of a labelled name have their entries in a subfield. -/
def LabelledName.EntriesIn {σ : Equiv.Perm R} {s₀ : LocalCode R} (S : Subfield ℂ) (N : LabelledName F₀ n σ s₀) :
    Prop :=
  (∀ o s u v, (N.carrier o).pass s u v ∈ S) ∧ (∀ x u v, N.reader.proj x u v ∈ S) ∧
    ∀ x u v, N.readerDual.proj x u v ∈ S

/-- **The typed name of a labelled name has its lines** (for Lemma 14.32): the typed name at every lift reads the
orientations of the name as lines exactly when the name does. -/
theorem LabelledName.typed_isLine {σ : Equiv.Perm R} : ∀ {s₀ : LocalCode R} (N : LabelledName F₀ n σ s₀)
    (l : Equiv.Perm R), (N.typed l).isLine = N.isLine
  | .inl _, _, _ => rfl
  | .inr _, _, _ => rfl

/-- **The typed name of a labelled name has its entries** (for Lemma 14.32): at every lift the global carrier passes a
code by an untyped passage of the name, and the global readers have the projections of its readers. -/
theorem LabelledName.typed_entriesIn {σ : Equiv.Perm R} (S : Subfield ℂ) :
    ∀ {s₀ : LocalCode R} (N : LabelledName F₀ n σ s₀), N.EntriesIn S → ∀ l : Equiv.Perm R,
      (∀ o c u v, ((N.typed l).carrier o).pass c u v ∈ S) ∧ ∀ o x u v, ((N.typed l).reader o).proj x u v ∈ S
  | .inl _, N, h, l => by
    refine ⟨fun o c u v => ?_, fun o x u v => ?_⟩
    · rw [N.typed_carrier l o]
      cases c with
      | inl w => exact h.1 o (.inl ((if o then σ * l else l) w)) u v
      | inr b => exact h.1 o (.inr b) u v
    · cases o
      · exact h.2.1 x u v
      · exact h.2.2 x u v
  | .inr _, N, h, l => by
    refine ⟨fun o c u v => ?_, fun o x u v => ?_⟩
    · rw [N.typed_carrier l o]
      cases c with
      | inl w => exact h.1 o (.inl ((if o then σ * l else l) w)) u v
      | inr b => exact h.1 o (.inr b) u v
    · cases o
      · exact h.2.1 x u v
      · exact h.2.2 x u v

end Names

section Local

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  (D : FramedProductData P₀ R₀)
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData T)
  (C : D.RightEntranceCarriers DR.control period phasePeriod)
  (ex : ∀ s t : EntranceCode, NativeProbeExchange D.residuePalette D.presentation.field.complexEmbedding
      (entranceCodeWord s) (entranceCodeWord t) (entranceCodeChart D DL DR C s) (entranceCodeChart D DL DR C t))
  (opposite : ∀ s t, (ex t s).exchange = (ex s t).exchangeᴴ)
  (fixes : ∀ s, (ex s s).exchange * copyMatrix (EntranceCodeType D (L := L) (T := T) DR s) =
    copyMatrix (EntranceCodeType D (L := L) (T := T) DR s))
  (probes : ∀ c, Nonempty (NativeProbePlacement D.residuePalette (FieldReaderCycle.rightCarryColour q q)
    D.presentation.field.complexEmbedding true (entranceCodeWord c) (entranceCodeChart D DL DR C c)))
  (fixed : ∀ n ≤ q, ∃ root : D.presentation.field.K, D.presentation.field.complexEmbedding root = balancedCopyScale n)
  [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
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

/-- **The rail `A_L` as a labelled name** (for Lemma 14.32): the strand carrying the copy `D_v` by `v`, read by
`Q_L` at its root, at the permutation one. -/
def leftRailLabelledName
    (flips : (localCodes D DL DR C ex opposite fixes probes M edge left right conjK keep finite).PointFlips
      (.inr false) DL.root)
    {n : ℕ} (V : Matrix (Fin n) (Fin q) ℂ) (iso : Vᴴ * V = 1) (coiso : V * Vᴴ = 1) :
    LabelledName (R := ClassVariant D DL DR C)
      (carrierCodes D DL DR C ex opposite fixes probes M edge left right conjK keep finite) n 1 (.inr false) :=
  LabelledName.ofNameCarriersOne
    (F₀ := carrierCodes D DL DR C ex opposite fixes probes M edge left right conjK keep finite)
    (railNameCarriers D (variantFamily D DL DR C ex opposite fixes probes (V := ClassVariant D DL DR C)) M edge left
      right conjK keep finite DL.control (localProbeL D DL DR C ex opposite fixes probes fixed) (.inr false) DL.root
      flips V iso coiso)
    false rfl

/-- **The rail `A_R` as a labelled name** (for Lemma 14.32): the strand carrying every copy by `g⁻¹`, read by
`Q_R` at its root, at the permutation one. -/
def rightRailLabelledName
    (flips : (localCodes D DL DR C ex opposite fixes probes M edge left right conjK keep finite).PointFlips
      (.inr true) DR.root)
    {n : ℕ} (V : Matrix (Fin n) (Fin q) ℂ) (iso : Vᴴ * V = 1) (coiso : V * Vᴴ = 1) :
    LabelledName (R := ClassVariant D DL DR C)
      (carrierCodes D DL DR C ex opposite fixes probes M edge left right conjK keep finite) n 1 (.inr true) :=
  LabelledName.ofNameCarriersOne
    (F₀ := carrierCodes D DL DR C ex opposite fixes probes M edge left right conjK keep finite)
    (railNameCarriers D (variantFamily D DL DR C ex opposite fixes probes (V := ClassVariant D DL DR C)) M edge left
      right conjK keep finite DR.control (localProbeR D DL DR C ex opposite fixes probes fixed) (.inr true) DR.root
      flips V iso coiso)
    true rfl

/-- **A current or a pad of `Bank_L` as a labelled name** (Lemmas 13.19 and 14.24): the current carrying the copy
`D_v` by the unmixed cable of `v`, read by the left action of the atoms of `Q_L`, at the permutation one. -/
def leftBankLabelledName (x : DL.Label)
    (ψ : Fin L.split.blockCount ≃ (variantFamily D DL DR C ex opposite fixes probes
      (V := ClassVariant D DL DR C)).X (.inr false))
    (r : (variantFamily D DL DR C ex opposite fixes probes (V := ClassVariant D DL DR C)).X (.inr false))
    (vacuum : ∀ a, passageBlock (localProbeL D DL DR C ex opposite fixes probes fixed (.inr false)).passage r a =
      L.split.codeAtom (ψ.symm a))
    (flips : (localCodes D DL DR C ex opposite fixes probes M edge left right conjK keep finite).PointFlips
      (.inr false) r)
    {n : ℕ} (V : Matrix (Fin n) (Fin L.split.blockCount) ℂ) (iso : Vᴴ * V = 1) (coiso : V * Vᴴ = 1) :
    LabelledName (R := ClassVariant D DL DR C)
      (carrierCodes D DL DR C ex opposite fixes probes M edge left right conjK keep finite) n 1 (.inr false) :=
  LabelledName.ofNameCarriersOne
    (F₀ := carrierCodes D DL DR C ex opposite fixes probes M edge left right conjK keep finite)
    (bankNameCarriers D (variantFamily D DL DR C ex opposite fixes probes (V := ClassVariant D DL DR C)) M edge left
      right conjK keep finite DL (localProbeL D DL DR C ex opposite fixes probes fixed) x (.inr false) ψ r vacuum
      flips V iso coiso)
    false rfl

/-- **A current or a pad of `Bank_R` as a labelled name** (Lemmas 13.19 and 14.24): the current carrying every copy
by the unmixed cable of `g⁻¹`, read by the left action of the atoms of `Q_R`, at the permutation one. -/
def rightBankLabelledName (y : DR.Label)
    (ψ : Fin T.split.blockCount ≃ (variantFamily D DL DR C ex opposite fixes probes
      (V := ClassVariant D DL DR C)).X (.inr true))
    (r : (variantFamily D DL DR C ex opposite fixes probes (V := ClassVariant D DL DR C)).X (.inr true))
    (vacuum : ∀ a, passageBlock (localProbeR D DL DR C ex opposite fixes probes fixed (.inr true)).passage r a =
      T.split.codeAtom (ψ.symm a))
    (flips : (localCodes D DL DR C ex opposite fixes probes M edge left right conjK keep finite).PointFlips
      (.inr true) r)
    {n : ℕ} (V : Matrix (Fin n) (Fin T.split.blockCount) ℂ) (iso : Vᴴ * V = 1) (coiso : V * Vᴴ = 1) :
    LabelledName (R := ClassVariant D DL DR C)
      (carrierCodes D DL DR C ex opposite fixes probes M edge left right conjK keep finite) n 1 (.inr true) :=
  LabelledName.ofNameCarriersOne
    (F₀ := carrierCodes D DL DR C ex opposite fixes probes M edge left right conjK keep finite)
    (bankNameCarriers D (variantFamily D DL DR C ex opposite fixes probes (V := ClassVariant D DL DR C)) M edge left
      right conjK keep finite DR (localProbeR D DL DR C ex opposite fixes probes fixed) y (.inr true) ψ r vacuum
      flips V iso coiso)
    true rfl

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

/-- **The carrier `W` of a tag as a labelled name** (for Lemma 14.32): `W` read by the class reader at
the variant of the start of the tag, its mate `Wᵛ` by the mate class reader at the image of that variant under the
permutation of the carry, which is the variant of the finish of the tag (`carryVariantPerm_sourceVariant`). -/
def carrierLabelledName {n : ℕ} (V : Matrix (Fin n) (carrierFine D DR) ℂ) (iso : Vᴴ * V = 1) (coiso : V * Vᴴ = 1) :
    LabelledName (carrierCodes D DL DR C ex opposite fixes probes M edge left right conjK keep finite) n
      (carryVariantPerm D DL DR C fixed finite tag) (.inl (sourceVariant D DL DR C tag.start)) :=
  LabelledName.ofNameCarriersComap
    (carrierNameCarriers D DL DR C tag ex opposite fixes probes M edge left right conjK keep finite colR colL anchorR
      anchorL U V iso coiso)
    rfl _ _

end Local

end SymPlGH.Record.Direct
