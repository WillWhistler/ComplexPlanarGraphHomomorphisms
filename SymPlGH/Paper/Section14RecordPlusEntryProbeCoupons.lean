module

public import SymPlGH.Paper.Section14RecordPlusEntryTablesLines
public import SymPlGH.Paper.Section14RecordProbeBankRestricted

/-!
# The probe bank of the transports of the expansion

The transports of the states of `D⁺` (Lemma 14.37) read the probe rows of nested subdivisions built from genuine cups,
identities and the typed coupons of two kinds of coupons of the datum of the expansion: the coupons of the route and the
crossings of the forward colours from the right (`PlusProbeIdx`). The coupons of the typed datum of these kinds, with
the genuine cups and caps, are the probe coupons (`PlusProbeCoupon`). The probe bank of the expansion
(`plusProbeBank`) is a finite family of nonzero probe rows, each at one input word, one left output block and one output
column, whose lines contain the probe rows of the expressions of probe coupons at the input words of length at most `3`
whenever such a bank exists (`plusProbeBank_bank`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)

/-- **The coupons of the datum of the expansion read by the transports**: the coupons of the route and the crossings
of the forward colours from the right. -/
def PlusProbeIdx (k₀ : Fin (plusCore X R ex).coupons) : Prop :=
  (∃ j, k₀ = plusOldIdxD X R ex j) ∨
    ∃ (s : Bool) (y : Letter) (h : PlusKey.cross s false true false y ∈ plusKeysAt X R ex),
      k₀ = plusKeyIdx X R ex (.cross s false true false y) h

/-- **The probe coupons of the typed datum of the expansion**: the genuine cups and caps, and the typed coupons at every
lift of the coupons read by the transports. -/
def PlusProbeCoupon (k : Fin (plusTDatum X R ex).signature.coupons) : Prop :=
  (plusTD X R ex).coupons ≤ k.val ∨
    ∃ (k₀ : Fin (plusCore X R ex).coupons) (ρ : Equiv.Perm (ClassVariant D DL DR C)), PlusProbeIdx X R ex k₀ ∧
      k = (plusTD X R ex).tableCoupon (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
        ((plusTypedCouponsOf X R ex).num (.inl (k₀, ρ)))

/-- A family of probe rows with its supports. -/
abbrev PlusProbeFamily : Type :=
  Σ nb : ℕ, (Fin nb → (plusML X R ex).PRow) × (Fin nb → List (Fin (plusTDatum X R ex).letters)) ×
    (Fin nb → Fin (plusML X R ex).blocks) × (Fin nb → Fin (plusML X R ex).blocks)

/-- The laws of a family of probe rows: nonzero, supported at one input word, one left output block and one output
column. -/
def PlusProbeFamily.Laws (B : PlusProbeFamily X R ex) : Prop :=
  (∀ r, B.2.1 r ≠ 0) ∧ ∀ r (p : Σ u : List (Fin (plusTDatum X R ex).letters), (plusML X R ex).BasisIdx u)
    (o q : (plusML X R ex).UnitIdx), B.2.1 r p o q ≠ 0 → p.1 = B.2.2.1 r ∧ o.1 = B.2.2.2.1 r ∧ q.1 = B.2.2.2.2 r

/-- The family is a bank of the probe rows of the expressions of probe coupons at the input words of length at most
`3`. -/
def PlusProbeFamily.Bank (B : PlusProbeFamily X R ex) : Prop :=
  ∀ {u v : List (Fin (plusTDatum X R ex).letters)} (e : Expr (plusTDatum X R ex).signature u v)
    (ℓ : Expr.Labels (plusTDatum X R ex).Perms (plusTDatum X R ex).readerCount e), u.length ≤ 3 →
    Bend.CouponsIn (PlusProbeCoupon X R ex) e → (plusTDatum X R ex).ConsistentNode (plusTD_laws X R ex) e ℓ →
    ∀ (h : (plusTDatum X R ex).Perms) (sv : SelWord (plusTDatum X R ex)) (ev : sv.letters = v),
    (∀ s ∈ sv, (plusML X R ex).isLine s.1) → ∀ c : Fin (plusML X R ex).blocks,
    InLinesP B.2.1 ((plusMLs X R ex).prow e ℓ h sv ev c)

theorem plusProbeFamily_exists :
    ∃ B : PlusProbeFamily X R ex, B.Laws ∧ (ProbeRowBankIn (plusMLs X R ex) 3 (PlusProbeCoupon X R ex) → B.Bank) := by
  by_cases hB : ProbeRowBankIn (plusMLs X R ex) 3 (PlusProbeCoupon X R ex)
  · obtain ⟨nb, brep, bword, bleft, bcol, hne, hsupp, hbank⟩ := hB
    exact ⟨⟨nb, brep, bword, bleft, bcol⟩, ⟨hne, hsupp⟩, fun _ => fun e ℓ hu he hc h sv ev hl c =>
      hbank e ℓ hu he hc h sv ev hl c⟩
  · exact ⟨⟨0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0⟩, ⟨fun r => r.elim0, fun r => r.elim0⟩,
      fun h => (hB h).elim⟩

/-- **The probe bank of the transports of the expansion**, chosen once. -/
def plusProbeBank : PlusProbeFamily X R ex := (plusProbeFamily_exists X R ex).choose

/-- The number of the rows of the probe bank. -/
abbrev plusProbeN : ℕ := (plusProbeBank X R ex).1
/-- The rows of the probe bank. -/
abbrev plusProbeRep : Fin (plusProbeN X R ex) → (plusML X R ex).PRow := (plusProbeBank X R ex).2.1
/-- The input words of the rows of the probe bank. -/
abbrev plusProbeWord : Fin (plusProbeN X R ex) → List (Fin (plusTDatum X R ex).letters) := (plusProbeBank X R ex).2.2.1
/-- The left output blocks of the rows of the probe bank. -/
abbrev plusProbeLeft : Fin (plusProbeN X R ex) → Fin (plusML X R ex).blocks := (plusProbeBank X R ex).2.2.2.1
/-- The output columns of the rows of the probe bank. -/
abbrev plusProbeCol : Fin (plusProbeN X R ex) → Fin (plusML X R ex).blocks := (plusProbeBank X R ex).2.2.2.2

theorem plusProbeRep_ne (r : Fin (plusProbeN X R ex)) : plusProbeRep X R ex r ≠ 0 :=
  (plusProbeFamily_exists X R ex).choose_spec.1.1 r

theorem plusProbeRep_supp (r : Fin (plusProbeN X R ex))
    (p : Σ u : List (Fin (plusTDatum X R ex).letters), (plusML X R ex).BasisIdx u) (o q : (plusML X R ex).UnitIdx)
    (h : plusProbeRep X R ex r p o q ≠ 0) :
    p.1 = plusProbeWord X R ex r ∧ o.1 = plusProbeLeft X R ex r ∧ q.1 = plusProbeCol X R ex r :=
  (plusProbeFamily_exists X R ex).choose_spec.1.2 r p o q h

/-- **The probe bank holds the probe rows of the expressions of probe coupons** at the input words of length at most
`3`, when such a bank exists. -/
theorem plusProbeBank_bank (hB : ProbeRowBankIn (plusMLs X R ex) 3 (PlusProbeCoupon X R ex)) :
    (plusProbeBank X R ex).Bank :=
  (plusProbeFamily_exists X R ex).choose_spec.2 hB

end SymPlGH.Paper.Section14Record
