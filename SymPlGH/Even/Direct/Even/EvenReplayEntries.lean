module

public import SymPlGH.Even.Direct.Table.TableCatalogueBuild
public import SymPlGH.Even.Direct.BankLetterCoordinates
public import SymPlGH.Even.Direct.DecoderLaws
public import SymPlGH.Even.Direct.IslandStripWord

/-!
# The coupon table of the replay table of an even datum

Theorem 14.1 (every coupon fixed with the datum, at one type), Lemmas 14.13 and 14.20 (Lemma 14.20: the decoders and
the charts of the currents), Section 14 (the transport), Section 14 (Section 14), Lemma 14.7 (Section 14: the decoder
squares).

The labels of the table are numbered by `TableLabel.number` (TableLabels); the transport is the label `5`. Every label
reads one entry on one type and is zero off it:

* the old labels: the entries of the old-label catalogue (`EvenTableLetters.OldCatalogue`);
* the field decoders `k'_f` of the vertex states, on `zword ++ [A_s]`, given with the entrance (Section 14);
* the decoder of the inverse current of the vacuum of `M`, on `[(M, true), A_s]`: the diagonal of the chart of `M`
  (`bankDecoderEntry`);
* the constant decoder, on `[A_s]`: the entry `1` (Section 14);
* the chart of `M`, on `[(M, false), (A_s, true), (A_s, false)]`: `chart_t(z, x) = conj M_t(x, z)`, the conjugate
  matrix coordinates of the letter (Lemma 14.20), the bent range projection of the letter. The coordinate `t`
  read on the dual letter `(M, true)` is the element `T_t = M_t^*` of the inverse current `N = M^v` (Section 14), and
  `chart_t(z, x) = T_t(z, x)` (the convention of `islandCandidate_text`); its unnormalised form is scaled by the
  inverse of the unit of the vacuum (Lemma 14.22);
* the transport label: the transports of the currents through old words (Section 14), given with the transports;
* the host passage label `hostPassLabel`, the first number above the labels: the host passage of its word at a matrix
  unit (Section 14);
* the labels of the island coupons above it (`islandLabelAt`, `islandEntry`): the unit and the split of the enlarged
  COPY, the enlarged strip, the enlarged leaf and the closure of each chart, on their types, their words read off the
  type (Lemma 14.37).

* `EvenTableLetters.vacUnit`: the unit with which the flagged vacuum is the row sums of the coordinates.
* `EvenTableInputs`: the entries supplied with the entrance and the transports.
* `EvenTableInputs.tableEntry`, `tableCoupon`: the coupon table.
* `tableCoupon_number`, `tableCoupon_transport`, `tableCoupon_hostPass`: its values.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.TwoSorted
open scoped BigOperators

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}

namespace EvenTableLetters

variable (E : EvenTableLetters D DL DR C)

/-- The number of old letters of the table: the number of keys. -/
abbrev letterCount (_E : EvenTableLetters D DL DR C) : ℕ := Fintype.card (EntranceTableKey D period phasePeriod DL DR)

/-- The letter of the strand of the shore `s`: `n` for `A_L`, `n + 1` for `A_R`. -/
def strandLetter (s : Bool) : ℕ := if s then E.letterCount + 1 else E.letterCount

/-- The matrix coordinate of the letter of a current of the bank of the shore `s`. -/
def bankCoord : (s : Bool) → TableBank DL DR s → ℕ → Fin q → Fin q → E.K.K
  | false, M => E.bankCoordL M
  | true, M => E.bankCoordR M

/-- **The chart of a current** (for Lemma 9.17): at `[t, z, x]` the conjugate matrix coordinate
`conj M_t(x, z) = M_t^*(z, x)`, the element `M_t^*` of the inverse current read in the plane order (the strand port
`A_s^v` first). -/
def chartEntry (s : Bool) (M : TableBank DL DR s) : List ℕ → E.K.K
  | [t, z, x] => if h : x < q ∧ z < q then star (E.bankCoord s M t ⟨x, h.1⟩ ⟨z, h.2⟩) else 0
  | _ => 0

/-- **The unit of the flagged vacuum** (for Lemma 14.13): the flagged vacuum of a current is this unit times the
row sums of the matrix coordinates of its letter. -/
def vacUnit : (s : Bool) → TableBank DL DR s → E.K.Kˣ
  | false, M => (E.bankVacuumL_row M).choose
  | true, M => (E.bankVacuumR_row M).choose

/-- The left vacuum state is the vacuum unit times the row sum of the bank coordinates. -/
theorem vacUnit_spec_false (M : TableBank DL DR false) (a : ℕ) (ha : a < E.dim (E.bankN false M)) (u : Fin q) :
    E.vacStateL M [a] = E.vacUnit false M * ∑ v : Fin q, E.bankCoord false M a u v :=
  (E.bankVacuumL_row M).choose_spec a ha u

/-- The right vacuum state is the vacuum unit times the row sum of the bank coordinates. -/
theorem vacUnit_spec_true (M : TableBank DL DR true) (a : ℕ) (ha : a < E.dim (E.bankN true M)) (u : Fin q) :
    E.vacStateR M [a] = E.vacUnit true M * ∑ v : Fin q, E.bankCoord true M a u v :=
  (E.bankVacuumR_row M).choose_spec a ha u

end EvenTableLetters

/-- **The entries supplied with the entrance and the transports** (Lemmas 14.13, 14.20 and 14.21): the completed
coupons of the catalogue, the field decoders of the vertex states on their input words, and the entries of the
transport label. -/
structure EvenTableInputs (E : EvenTableLetters D DL DR C) (St : Bool → Type) (Cat : Type) where
  Cpl : E.CompletedCoupons Cat
  fieldWord : ∀ s, St s → Word
  fieldEntry : ∀ s, St s → List ℕ → E.K.K
  transportEntry : Word → Word → List ℕ → List ℕ → E.K.K

namespace EvenTableInputs

variable {E : EvenTableLetters D DL DR C} {St : Bool → Type} {Cat : Type} (I : EvenTableInputs E St Cat)

/-- The old-label catalogue of the table. -/
def catalogue : E.OldCatalogue St Cat := E.oldCatalogue I.Cpl

/-- The entries of the catalogue are the old entries. -/
theorem catalogue_entry : I.catalogue.entry = E.oldEntry I.Cpl := rfl

/-- **The entry of a label on a type** (Theorem 14.1): the one entry of the label on its type, zero off it. -/
def tableEntry : TableLabel (TableBank DL DR) St Cat → Word → Word → List ℕ → List ℕ → E.K.K
  | .fieldDecoder s m, U, V, o, i =>
    if U = [] ∧ V = I.fieldWord s m ++ [(E.strandLetter s, false)] ∧ i = [] then I.fieldEntry s m o else 0
  | .vacuumDecoder s M, U, V, o, i =>
    if U = [] ∧ V = [(bankLetter (period := period) (phasePeriod := phasePeriod) DL DR s M, true),
        (E.strandLetter s, false)] ∧ i = [] then bankDecoderEntry E s M o else 0
  | .unitDecoder s, U, V, _, i => if U = [] ∧ V = [(E.strandLetter s, false)] ∧ i = [] then 1 else 0
  | .chart s M, U, V, o, i =>
    if U = [] ∧ V = [(bankLetter (period := period) (phasePeriod := phasePeriod) DL DR s M, false),
        (E.strandLetter s, true), (E.strandLetter s, false)] ∧ i = [] then E.chartEntry s M o else 0
  | .chartRaw s M, U, V, o, i =>
    if U = [] ∧ V = [(bankLetter (period := period) (phasePeriod := phasePeriod) DL DR s M, false),
        (E.strandLetter s, true), (E.strandLetter s, false)] ∧ i = [] then ((E.vacUnit s M)⁻¹ : E.K.Kˣ) * E.chartEntry s M o else 0
  | x, U, V, o, i =>
    if U = [] ∧ V = oldWord (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR) I.catalogue.prod
        I.catalogue.word x ∧ i = [] then I.catalogue.entry x o else 0

variable [∀ s, Fintype (St s)] [Fintype Cat]

/-- **The label of the host passage coupon** (for Lemma 14.13): the first number above the numbers of the labels. -/
def hostPassLabel (_I : EvenTableInputs E St Cat) : ℕ := 6 + Fintype.card (TableLabel (TableBank DL DR) St Cat)

/-- The host pass label is at least six. -/
theorem six_le_hostPassLabel : 6 ≤ I.hostPassLabel := Nat.le_add_right 6 _

/-- No numbered label is the host pass label. -/
theorem number_ne_hostPassLabel (x : TableLabel (TableBank DL DR) St Cat) : TableLabel.number x ≠ I.hostPassLabel := by
  have := (Fintype.equivFin (TableLabel (TableBank DL DR) St Cat) x).isLt
  unfold TableLabel.number hostPassLabel
  omega

/-- The dimensions of the letters of the replay table: `q` on the strands and the host, those of the table letters
elsewhere. -/
def islandDim (_I : EvenTableInputs E St Cat) : ℕ → ℕ :=
  (physicalAlphabet (tablePhysicalLabels E.letterCount) E.H ⟨E.dim,fun _ _ _ _ _ => 0⟩).dim

open Classical in
/-- **The entries of the coupons of the island owners** (for Lemma 14.13), each read on its type and its words read off
the type: `k = 0, 1` the unit of the enlarged COPY, `2, 3` the split of an enlarged leg, `4, 5` the enlarged strip, `6, 7`
the enlarged leaf (the shore the parity of `k`), and `8 + 2 ch + b` the closure of the chart `ch` of the shore `b`. -/
def islandEntry (k : ℕ) : Word → Word → List ℕ → List ℕ → E.K.K := fun U V o i =>
  if k < 2 then (if o.getD 0 0 = i.getD 0 0 ∧ o.getD 2 0 = i.getD 1 0 then 1 else 0)
  else if k < 4 then
    (if o.getD 0 0 = i.getD 0 0 ∧ o.getD 2 0 = o.getD 3 0 ∧ o.getD 5 0 = i.getD 2 0 then 1 else 0) *
      (if AllEqual [i.getD 1 0,o.getD 1 0,o.getD 4 0] then 1 else 0)
  else if k < 6 then
    sumOver I.islandDim (islandStripWord V) (fun yi => sumOver I.islandDim (WordNode.dualWord (islandStripWord V))
      (fun yi' => wordBlock q (E.pass (decide (k % 2 = 1))) (islandStripWord V) (o.getD (islandStripWord V).length 0)
          (i.getD 0 0) (o.take (islandStripWord V).length) yi *
        wordBlock q (E.pass (decide (k % 2 = 1))) (islandStripWord V) (o.getD ((islandStripWord V).length + 1) 0)
          (i.getD 1 0) yi yi'.reverse *
        wordBlock q (E.pass (decide (k % 2 = 1))) (WordNode.dualWord (islandStripWord V)) (i.getD 2 0)
          (o.getD ((islandStripWord V).length + 2) 0) (o.drop ((islandStripWord V).length + 3)) yi'))
  else if k < 8 then
    wordBlock q (E.pass (decide (k % 2 = 1))) V (i.getD (V.length + 1) 0) (i.getD 0 0) o ((i.drop 1).take V.length)
  else
    if h : ∃ x : TableLabel (TableBank DL DR) St Cat, TableLabel.number x = (k - 8) / 2 then
      I.tableEntry h.choose [] [((U.headD (0,false)).1,false),(E.strandLetter (decide ((k - 8) % 2 = 1)),true),
        (E.strandLetter (decide ((k - 8) % 2 = 1)),false)] (i ++ o) []
    else 0

/-- The shore bit of a strand letter: `1` on the letter of `A_R`. -/
def shoreBit (_I : EvenTableInputs E St Cat) (a : ℕ) : ℕ := if a = E.strandLetter true then 1 else 0

/-- **The label of the island coupon `k`**: the numbers above the host passage label. -/
def islandLabelAt (k : ℕ) : ℕ := I.hostPassLabel + 1 + k

omit [∀ s, Fintype (St s)] [Fintype Cat] in
/-- The shore bit of the strand letter of a shore. -/
theorem shoreBit_strandLetter (s : Bool) : I.shoreBit (E.strandLetter s) = if s then 1 else 0 := by
  cases s <;> simp [shoreBit,EvenTableLetters.strandLetter]

/-- The colours of an index list split by three colours between two lists. -/
theorem getD_rails (yo : List ℕ) (a b c : ℕ) (yo' : List ℕ) :
    (yo ++ ([a,b,c] ++ yo')).getD yo.length 0 = a ∧ (yo ++ ([a,b,c] ++ yo')).getD (yo.length + 1) 0 = b ∧
      (yo ++ ([a,b,c] ++ yo')).getD (yo.length + 2) 0 = c ∧ (yo ++ ([a,b,c] ++ yo')).take yo.length = yo ∧
      (yo ++ ([a,b,c] ++ yo')).drop (yo.length + 3) = yo' := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> simp [List.getD_eq_getElem?_getD,List.drop_append]

open Classical in
/-- **The coupon table** (Theorem 14.1): the entry of the label with a given number, the transports at the transport
label, the host passage of its word at a matrix unit at the host passage label (Section 14), the coupons of the
island owners above it (Lemma 14.37), zero at every other number. -/
def tableCoupon (l : ℕ) : Word → Word → List ℕ → List ℕ → E.K.K :=
  if h : ∃ x : TableLabel (TableBank DL DR) St Cat, TableLabel.number x = l then I.tableEntry h.choose
  else if l = tableTransportLabel then I.transportEntry
  else if l = I.hostPassLabel then fun _ V o _ => hostPassEntryOf q E.hostBlock V o
  else if I.hostPassLabel < l then I.islandEntry (l - (I.hostPassLabel + 1)) else fun _ _ _ _ => 0

/-- The table coupon of a numbered label is its table entry. -/
theorem tableCoupon_number (x : TableLabel (TableBank DL DR) St Cat) :
    I.tableCoupon (TableLabel.number x) = I.tableEntry x := by
  unfold tableCoupon
  split
  · rename_i h; rw [TableLabel.number_injective h.choose_spec]
  · rename_i h; exact absurd ⟨x, rfl⟩ h

/-- The table coupon of the transport label is the transport entry. -/
theorem tableCoupon_transport : I.tableCoupon tableTransportLabel = I.transportEntry := by
  unfold tableCoupon
  split
  · rename_i h
    obtain ⟨x, hx⟩ := h
    have := TableLabel.six_le_number x
    rw [hx] at this
    exact absurd this (by decide)
  · simp

/-- The table coupon of the host pass label is the host pass entry. -/
theorem tableCoupon_hostPass :
    I.tableCoupon I.hostPassLabel = fun _ V o _ => hostPassEntryOf q E.hostBlock V o := by
  unfold tableCoupon
  split
  · rename_i h
    obtain ⟨x, hx⟩ := h
    exact absurd hx (I.number_ne_hostPassLabel x)
  · have ne : I.hostPassLabel ≠ tableTransportLabel := by
      have := I.six_le_hostPassLabel
      unfold tableTransportLabel
      omega
    rw [ite_eq_right ne, ite_eq_left rfl]

/-- The numbers of the labels lie below the host passage label. -/
theorem number_lt_hostPassLabel (x : TableLabel (TableBank DL DR) St Cat) : TableLabel.number x < I.hostPassLabel := by
  have := (Fintype.equivFin (TableLabel (TableBank DL DR) St Cat) x).isLt
  unfold TableLabel.number hostPassLabel
  omega

/-- **At the label of the island coupon `k` the coupon table reads its entry** (for Lemma 14.13). -/
theorem tableCoupon_islandLabelAt (k : ℕ) : I.tableCoupon (I.islandLabelAt k) = I.islandEntry k := by
  unfold tableCoupon islandLabelAt
  split
  · rename_i h
    obtain ⟨x, hx⟩ := h
    have := I.number_lt_hostPassLabel x
    omega
  · have h5 : I.hostPassLabel + 1 + k ≠ tableTransportLabel := by
      have := I.six_le_hostPassLabel
      unfold tableTransportLabel
      omega
    have hh : I.hostPassLabel + 1 + k ≠ I.hostPassLabel := by omega
    have hl : I.hostPassLabel < I.hostPassLabel + 1 + k := by omega
    rw [ite_eq_right h5,ite_eq_right hh,ite_eq_left hl,Nat.add_sub_cancel_left]

omit [∀ s, Fintype (St s)] [Fintype Cat] in
/-- On the old labels the coupon table is the coupon table of the old-label catalogue. -/
theorem tableEntry_old (x : TableLabel (TableBank DL DR) St Cat) (hx : x.IsOld = true) :
    I.tableEntry x = fun U V o i => if U = [] ∧ V = oldWord (bankLetter (period := period) (phasePeriod := phasePeriod)
      DL DR) I.catalogue.prod I.catalogue.word x ∧ i = [] then I.catalogue.entry x o else 0 := by
  cases x <;> simp_all [TableLabel.IsOld] <;> rfl

end EvenTableInputs

end SymPlGH.Record.Direct
