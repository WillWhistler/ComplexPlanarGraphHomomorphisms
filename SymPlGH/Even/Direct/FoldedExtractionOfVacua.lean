module

public import SymPlGH.Even.Direct.Even.EvenReplayTable

/-!
# The vacua, decoders and current products of the folded extraction of an even replay table

See Section 14.
On the replay table of an even datum the data of the folded extraction attached to the vacua are read off the
labels: the vacuum of a current `M` of the bank of the shore `s` carries the letter of `M`, the decoder of the inverse
current of `M` and, as its scale, the unit `vacUnit` of the vacuum; each shore has its constant decoder; the current
products and their adjoints are those of the old-label catalogue, with its scales.

* `EvenTableLetters.bankVacuumReader`: the vacuum reader Section 14 in the coordinates of the letter of a bank current,
  from the own blocks of Lemma 14.13, the magic laws of the passage and the constant row sums of the coordinates (the
  law `vacuumFold`).
* `EvenTableLetters.letterPath_bankN`: the letter of a bank current is based at the source one (the law `vacBased`).
* `EvenTableInputs.foldVacLetter`, `foldVacuumOf`, `foldVacDecoder`, `foldVacScale`, `foldUnitDecoder`,
  `foldProductLetter`, `foldProduct`, `foldProductScale`, `foldProductAdjoint`, `foldProductAdjointScale`, with the
  laws of the corresponding fields of `ReplayTable.FoldedExtraction` at the replay table of the inputs.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.TwoSorted
open scoped BigOperators

/-- The number of a label lies in the numbers of a property exactly when the label has the property. -/
theorem TableLabel.number_mem_numbersWhere_iff {Bank St : Bool → Type} {Cat : Type} [∀ s, Fintype (Bank s)]
    [∀ s, Fintype (St s)] [Fintype Cat] {p : TableLabel Bank St Cat → Bool} (x : TableLabel Bank St Cat) :
    TableLabel.number x ∈ TableLabel.numbersWhere p ↔ p x = true := by
  rw [TableLabel.mem_numbersWhere]
  constructor
  · rintro ⟨l, hl, e⟩
    rwa [TableLabel.number_injective e] at hl
  · intro h
    exact ⟨x, h, rfl⟩

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}

namespace EvenTableLetters

variable (E : EvenTableLetters D DL DR C)

/-- The letters of the bank currents name them: equal letters have equal shores and equal currents. -/
theorem bankN_eq_iff {s s' : Bool} (M : TableBank DL DR s) (M' : TableBank DL DR s') :
    E.bankN s M = E.bankN s' M' ↔ (⟨s, M⟩ : Σ s, TableBank DL DR s) = ⟨s', M'⟩ := by
  constructor
  · intro h
    cases s <;> cases s'
    · rw [bankLetter_injective false h]
    · exact absurd h (bankLetter_disjoint M M')
    · exact absurd h.symm (bankLetter_disjoint M' M)
    · rw [bankLetter_injective true h]
  · intro h
    cases h
    rfl

open Classical in
/-- The current of a bank with a given letter (none on the other letters). -/
def bankAt (N : ℕ) : Option (Σ s, TableBank DL DR s) :=
  if h : ∃ p : Σ s, TableBank DL DR s, E.bankN p.1 p.2 = N then some h.choose else none

/-- The bank of a bank letter is its bank member. -/
theorem bankAt_bankN (s : Bool) (M : TableBank DL DR s) : E.bankAt (E.bankN s M) = some ⟨s, M⟩ := by
  have h : ∃ p : Σ s, TableBank DL DR s, E.bankN p.1 p.2 = E.bankN s M := ⟨⟨s, M⟩, rfl⟩
  rw [bankAt, dite_eq_left h]
  exact congrArg some ((E.bankN_eq_iff _ _).mp h.choose_spec)

/-- The two currents of one bank with the given letters (none otherwise). -/
def bankPairAt (M₁ M₂ : ℕ) : Option (Σ s, TableBank DL DR s × TableBank DL DR s) :=
  match E.bankAt M₁, E.bankAt M₂ with
  | some ⟨false, A⟩, some ⟨false, B⟩ => some ⟨false, A, B⟩
  | some ⟨true, A⟩, some ⟨true, B⟩ => some ⟨true, A, B⟩
  | _, _ => none

/-- The bank pair of two bank letters is the pair of members. -/
theorem bankPairAt_bankN (s : Bool) (A B : TableBank DL DR s) :
    E.bankPairAt (E.bankN s A) (E.bankN s B) = some ⟨s, A, B⟩ := by
  rw [bankPairAt, E.bankAt_bankN, E.bankAt_bankN]
  cases s <;> rfl

/-- The entry of the decoder coupon of a bank current at a colour is the diagonal coordinate of the letter. -/
theorem bankDecoderEntry_coord (s : Bool) (M : TableBank DL DR s) (a' x : ℕ) (hx : x < q) :
    bankDecoderEntry E s M [a', x] = E.bankCoord s M a' ⟨x, hx⟩ ⟨x, hx⟩ := by
  cases s <;> simp [bankDecoderEntry, hx, bankCoord, bankCoordL, bankCoordR]

/-- **The vacuum reader of a bank current** (Section 14 at `L = I_N`), in the coordinates `M_a` of the letter
`N` of a current `M` of the bank of the shore `s`: the diagonal block of the own passage through the dual letter
`(N, true)` applied to the flagged vacuum `ω(a) = u Σ_v M_a(x, v)` is `u M_a'(x, x)`, `u` the unit of the vacuum.
The block is `h_(x x)(a', a) = q M_a'(x, x) conj(M_a(x, x))` (Lemma 14.13 and the mate of the dual letter). Where the
diagonal of the coordinates at `x` is nonzero, the idempotence of the block gives `q Σ_a |M_a(x, x)|² = 1` and the
orthogonality of the blocks of the column `x` gives `Σ_a conj(M_a(x, x)) M_a(x, v) = 0` for `v ≠ x`; where it
vanishes, both sides are zero. -/
theorem bankVacuumReader (s : Bool) (M : TableBank DL DR s) (x : ℕ) (hx : x < q) (a' : ℕ)
    (ha' : a' < E.dim (E.bankN s M)) (vac : ℕ → E.K.K)
    (hvac : ∀ a, a < E.dim (E.bankN s M) → vac a = E.vacUnit s M * ∑ v : Fin q, E.bankCoord s M a ⟨x, hx⟩ v) :
    ∑ a : Fin (E.dim (E.bankN s M)), E.pass s (E.bankN s M, true) x x a' a.val * vac a.val =
      (E.vacUnit s M : E.K.K) * E.bankCoord s M a' ⟨x, hx⟩ ⟨x, hx⟩ := by
  have old : E.bankN s M ∈ E.oldLetters := E.bankKey_mem s M
  have hq : (q : E.K.K) ≠ 0 := E.q_nonzero
  -- the own blocks of the letter at the input colour `x`
  have own : ∀ (v : ℕ) (hv : v < q) (a b : ℕ), a < E.dim (E.bankN s M) → b < E.dim (E.bankN s M) →
      E.pass s (E.bankN s M, false) v x a b =
        (q : E.K.K) * star (E.bankCoord s M a ⟨x, hx⟩ ⟨v, hv⟩) * E.bankCoord s M b ⟨x, hx⟩ ⟨v, hv⟩ :=
    fun v hv a b ha hb => E.bankOwn_coord s M v x a b hv hx ha hb
  -- the diagonal block of the dual letter
  have dual : ∀ a : Fin (E.dim (E.bankN s M)), E.pass s (E.bankN s M, true) x x a' a.val =
      (q : E.K.K) * star (E.bankCoord s M a.val ⟨x, hx⟩ ⟨x, hx⟩) * E.bankCoord s M a' ⟨x, hx⟩ ⟨x, hx⟩ := by
    intro a
    rw [show (E.bankN s M, true) = ((E.bankN s M, false).1, !(E.bankN s M, false).2) from rfl, E.mate s _ old]
    exact own x hx a.val a' a.isLt ha'
  have expand : ∑ a : Fin (E.dim (E.bankN s M)), E.pass s (E.bankN s M, true) x x a' a.val * vac a.val =
      (q : E.K.K) * (E.vacUnit s M : E.K.K) * E.bankCoord s M a' ⟨x, hx⟩ ⟨x, hx⟩ *
        ∑ a : Fin (E.dim (E.bankN s M)), star (E.bankCoord s M a.val ⟨x, hx⟩ ⟨x, hx⟩) *
          ∑ v : Fin q, E.bankCoord s M a.val ⟨x, hx⟩ v := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [dual a, hvac a.val a.isLt]
    ring
  rw [expand]
  by_cases hz : ∀ a : Fin (E.dim (E.bankN s M)), E.bankCoord s M a.val ⟨x, hx⟩ ⟨x, hx⟩ = 0
  · rw [hz ⟨a', ha'⟩]
    ring
  push Not at hz
  obtain ⟨a₀, ha₀⟩ := hz
  -- the norm of the diagonal coordinates, from the idempotence of the diagonal block
  have norm : (q : E.K.K) * ∑ c : Fin (E.dim (E.bankN s M)),
      star (E.bankCoord s M c.val ⟨x, hx⟩ ⟨x, hx⟩) * E.bankCoord s M c.val ⟨x, hx⟩ ⟨x, hx⟩ = 1 := by
    have e := (E.magic s).idempotent (E.bankN s M, false) old x x hx hx a₀.val a₀.val a₀.isLt a₀.isLt
    rw [Finset.sum_congr rfl fun c _ => by
      rw [own x hx a₀.val c.val a₀.isLt c.isLt, own x hx c.val a₀.val c.isLt a₀.isLt],
      own x hx a₀.val a₀.val a₀.isLt a₀.isLt] at e
    have live : (q : E.K.K) * star (E.bankCoord s M a₀.val ⟨x, hx⟩ ⟨x, hx⟩) *
        E.bankCoord s M a₀.val ⟨x, hx⟩ ⟨x, hx⟩ ≠ 0 :=
      mul_ne_zero (mul_ne_zero hq (star_ne_zero.mpr ha₀)) ha₀
    have key : ((q : E.K.K) * star (E.bankCoord s M a₀.val ⟨x, hx⟩ ⟨x, hx⟩) *
        E.bankCoord s M a₀.val ⟨x, hx⟩ ⟨x, hx⟩) * ((q : E.K.K) * ∑ c : Fin (E.dim (E.bankN s M)),
          star (E.bankCoord s M c.val ⟨x, hx⟩ ⟨x, hx⟩) * E.bankCoord s M c.val ⟨x, hx⟩ ⟨x, hx⟩) =
        ∑ c : Fin (E.dim (E.bankN s M)),
          (q : E.K.K) * star (E.bankCoord s M a₀.val ⟨x, hx⟩ ⟨x, hx⟩) * E.bankCoord s M c.val ⟨x, hx⟩ ⟨x, hx⟩ *
            ((q : E.K.K) * star (E.bankCoord s M c.val ⟨x, hx⟩ ⟨x, hx⟩) * E.bankCoord s M a₀.val ⟨x, hx⟩ ⟨x, hx⟩) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      ring
    refine mul_left_cancel₀ live ?_
    rw [key, e, mul_one]
  -- the diagonal coordinates are orthogonal to the other columns of the row `x`
  have orth : ∀ v : Fin q, v ≠ ⟨x, hx⟩ → ∑ c : Fin (E.dim (E.bankN s M)),
      star (E.bankCoord s M c.val ⟨x, hx⟩ ⟨x, hx⟩) * E.bankCoord s M c.val ⟨x, hx⟩ v = 0 := by
    intro v hv
    have hvx : v.val ≠ x := fun h => hv (Fin.ext h)
    by_cases hm : ∀ c : Fin (E.dim (E.bankN s M)), E.bankCoord s M c.val ⟨x, hx⟩ v = 0
    · simp [hm]
    push Not at hm
    obtain ⟨a₁, ha₁⟩ := hm
    have e := (E.magic s).orthogonal (E.bankN s M, false) old v.val x x v.isLt hx hx hvx a₁.val a₀.val a₁.isLt
      a₀.isLt
    rw [Finset.sum_congr rfl fun c _ => by
      rw [own v.val v.isLt a₁.val c.val a₁.isLt c.isLt, own x hx c.val a₀.val c.isLt a₀.isLt]] at e
    simp only [Fin.eta] at e
    have e2 : ((q : E.K.K) * star (E.bankCoord s M a₁.val ⟨x, hx⟩ v) *
        ((q : E.K.K) * E.bankCoord s M a₀.val ⟨x, hx⟩ ⟨x, hx⟩)) *
        ∑ c : Fin (E.dim (E.bankN s M)),
          star (E.bankCoord s M c.val ⟨x, hx⟩ ⟨x, hx⟩) * E.bankCoord s M c.val ⟨x, hx⟩ v = 0 := by
      rw [← e, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      ring
    rcases mul_eq_zero.mp e2 with h | h
    · exact absurd h (mul_ne_zero (mul_ne_zero hq (star_ne_zero.mpr ha₁)) (mul_ne_zero hq ha₀))
    · exact h
  have rows : ∑ a : Fin (E.dim (E.bankN s M)), star (E.bankCoord s M a.val ⟨x, hx⟩ ⟨x, hx⟩) *
      ∑ v : Fin q, E.bankCoord s M a.val ⟨x, hx⟩ v =
      ∑ c : Fin (E.dim (E.bankN s M)),
        star (E.bankCoord s M c.val ⟨x, hx⟩ ⟨x, hx⟩) * E.bankCoord s M c.val ⟨x, hx⟩ ⟨x, hx⟩ := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_eq_single (⟨x, hx⟩ : Fin q)]
    · intro v _ hv
      exact orth v hv
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [rows]
  calc
    _ = (E.vacUnit s M : E.K.K) * E.bankCoord s M a' ⟨x, hx⟩ ⟨x, hx⟩ *
          ((q : E.K.K) * ∑ c : Fin (E.dim (E.bankN s M)),
            star (E.bankCoord s M c.val ⟨x, hx⟩ ⟨x, hx⟩) * E.bankCoord s M c.val ⟨x, hx⟩ ⟨x, hx⟩) := by
      ring
    _ = _ := by rw [norm, mul_one]

/-- **The letter of a bank current is based at the source one** (for Lemma 14.13): its packet is the selected bank
packet at the source one on both sides. -/
theorem letterPath_bankN (s : Bool) (M : TableBank DL DR s) : E.letterPath (E.bankN s M) = (1, 1) := by
  change keyPath D DL DR C (defaultKey D DL DR C)
    (tableLetterIndex D DL DR (bankKey (period := period) (phasePeriod := phasePeriod) DL DR s M)) = (1, 1)
  unfold keyPath
  rw [keyAt_index _ _ (tableLetterIndex_injective D DL DR)]
  cases s <;> rfl

end EvenTableLetters

namespace EvenTableInputs

variable {E : EvenTableLetters D DL DR C} {St : Bool → Type} {Cat : Type} [∀ s, Fintype (St s)] [Fintype Cat]
  (I : EvenTableInputs E St Cat)

open Classical in
/-- The label with a given number (none on the numbers of no label). -/
def tableLabelAt (_I : EvenTableInputs E St Cat) (ω : ℕ) : Option (TableLabel (TableBank DL DR) St Cat) :=
  if h : ∃ x : TableLabel (TableBank DL DR) St Cat, TableLabel.number x = ω then some h.choose else none

/-- The table label of a numbered label is the label. -/
theorem tableLabelAt_number (x : TableLabel (TableBank DL DR) St Cat) :
    I.tableLabelAt (labelNumber x) = some x := by
  have h : ∃ y : TableLabel (TableBank DL DR) St Cat, TableLabel.number y = labelNumber x := ⟨x, rfl⟩
  rw [tableLabelAt, dite_eq_left h]
  exact congrArg some (TableLabel.number_injective h.choose_spec)

/-- **The letter of the current of a vacuum** (for Lemma 14.13): `N` at the vacuum of the current
`M` with letter `N`. -/
def foldVacLetter (ω : ℕ) : ℕ :=
  match I.tableLabelAt ω with
  | some (.vacuum s M) => E.bankN s M
  | _ => 0

/-- **The vacuum of the current with a given letter** (for Lemma 14.13); off the bank currents the label of the host
passage, a number above the physical labels. -/
def foldVacuumOf (I : EvenTableInputs E St Cat) (N : ℕ) : ℕ :=
  match E.bankAt N with
  | some ⟨s, M⟩ => labelNumber (.vacuum s M : TableLabel (TableBank DL DR) St Cat)
  | none => I.hostPassLabel

/-- **The decoder of the inverse current of a vacuum** (for Lemma 14.13). -/
def foldVacDecoder (ω : ℕ) : ℕ :=
  match I.tableLabelAt ω with
  | some (.vacuum s M) => labelNumber (.vacuumDecoder s M : TableLabel (TableBank DL DR) St Cat)
  | _ => 0

/-- **The scale of a vacuum** (for Lemma 14.13): the unit `vacUnit` of the flagged vacuum. -/
def foldVacScale (ω : ℕ) : E.K.Kˣ :=
  match I.tableLabelAt ω with
  | some (.vacuum s M) => E.vacUnit s M
  | _ => 1

/-- **The constant decoder of a shore** (for Lemma 14.13). -/
def foldUnitDecoder (_I : EvenTableInputs E St Cat) (s : Bool) : ℕ :=
  labelNumber (.unitDecoder s : TableLabel (TableBank DL DR) St Cat)

/-- **The letter of the product current** (for Lemma 14.13): the letter of `M₁₂` for two currents of one bank, the first
letter otherwise. -/
def foldProductLetter (_I : EvenTableInputs E St Cat) (M₁ M₂ : ℕ) : ℕ :=
  match E.bankPairAt M₁ M₂ with
  | some ⟨s, A, B⟩ => E.bankN s (E.tableProd s A B)
  | none => M₁

/-- **The current product** `R₁₂` (for Lemma 14.13) of two currents of one bank; the product of the identity current of
`Bank_L` with itself otherwise. -/
def foldProduct (_I : EvenTableInputs E St Cat) (M₁ M₂ : ℕ) : ℕ :=
  match E.bankPairAt M₁ M₂ with
  | some ⟨s, A, B⟩ => labelNumber (.product s A B : TableLabel (TableBank DL DR) St Cat)
  | none => labelNumber (.product false DL.identityBankLabel DL.identityBankLabel :
      TableLabel (TableBank DL DR) St Cat)

/-- **The scale of a current product** (for Lemma 14.13), from the old-label catalogue. -/
def foldProductScale (M₁ M₂ : ℕ) : E.K.Kˣ :=
  match E.bankPairAt M₁ M₂ with
  | some ⟨s, A, B⟩ => I.catalogue.productScale s A B
  | none => 1

/-- **The adjoint current product** `R₁₂^*` (for Lemma 14.13); the adjoint product of the identity
current of `Bank_L` with
itself otherwise. -/
def foldProductAdjoint (_I : EvenTableInputs E St Cat) (M₁ M₂ : ℕ) : ℕ :=
  match E.bankPairAt M₁ M₂ with
  | some ⟨s, A, B⟩ => labelNumber (.productAdjoint s A B : TableLabel (TableBank DL DR) St Cat)
  | none => labelNumber (.productAdjoint false DL.identityBankLabel DL.identityBankLabel :
      TableLabel (TableBank DL DR) St Cat)

/-- **The scale of an adjoint current product** (for Lemma 14.13), from the old-label catalogue. -/
def foldProductAdjointScale (M₁ M₂ : ℕ) : E.K.Kˣ :=
  match E.bankPairAt M₁ M₂ with
  | some ⟨s, A, B⟩ => I.catalogue.productAdjointScale s A B
  | none => 1

/-- The folded vacuum letter of a vacuum label is its bank letter. -/
theorem foldVacLetter_vacuum (s : Bool) (M : TableBank DL DR s) :
    I.foldVacLetter (labelNumber (.vacuum s M : TableLabel (TableBank DL DR) St Cat)) = E.bankN s M := by
  rw [foldVacLetter, I.tableLabelAt_number]

/-- The folded vacuum decoder of a vacuum label is its vacuum decoder label. -/
theorem foldVacDecoder_vacuum (s : Bool) (M : TableBank DL DR s) :
    I.foldVacDecoder (labelNumber (.vacuum s M : TableLabel (TableBank DL DR) St Cat)) =
      labelNumber (.vacuumDecoder s M : TableLabel (TableBank DL DR) St Cat) := by
  rw [foldVacDecoder, I.tableLabelAt_number]

/-- The folded vacuum scale of a vacuum label is its vacuum unit. -/
theorem foldVacScale_vacuum (s : Bool) (M : TableBank DL DR s) :
    I.foldVacScale (labelNumber (.vacuum s M : TableLabel (TableBank DL DR) St Cat)) = E.vacUnit s M := by
  rw [foldVacScale, I.tableLabelAt_number]

/-- The folded vacuum of a bank letter is its vacuum label. -/
theorem foldVacuumOf_bankN (s : Bool) (M : TableBank DL DR s) :
    I.foldVacuumOf (E.bankN s M) = labelNumber (.vacuum s M : TableLabel (TableBank DL DR) St Cat) := by
  rw [foldVacuumOf, E.bankAt_bankN]

omit [∀ s, Fintype (St s)] [Fintype Cat] in
/-- The folded product letter of two bank letters is the bank letter of their product. -/
theorem foldProductLetter_bankN (s : Bool) (A B : TableBank DL DR s) :
    I.foldProductLetter (E.bankN s A) (E.bankN s B) = E.bankN s (E.tableProd s A B) := by
  rw [foldProductLetter, E.bankPairAt_bankN]

/-- The folded product of two bank letters is their product label. -/
theorem foldProduct_bankN (s : Bool) (A B : TableBank DL DR s) :
    I.foldProduct (E.bankN s A) (E.bankN s B) = labelNumber (.product s A B : TableLabel (TableBank DL DR) St Cat) := by
  rw [foldProduct, E.bankPairAt_bankN]

omit [∀ s, Fintype (St s)] [Fintype Cat] in
/-- The folded product scale of two bank letters is the product scale of the catalogue. -/
theorem foldProductScale_bankN (s : Bool) (A B : TableBank DL DR s) :
    I.foldProductScale (E.bankN s A) (E.bankN s B) = I.catalogue.productScale s A B := by
  rw [foldProductScale, E.bankPairAt_bankN]

/-- The folded product adjoint of two bank letters is their product adjoint label. -/
theorem foldProductAdjoint_bankN (s : Bool) (A B : TableBank DL DR s) :
    I.foldProductAdjoint (E.bankN s A) (E.bankN s B) =
      labelNumber (.productAdjoint s A B : TableLabel (TableBank DL DR) St Cat) := by
  rw [foldProductAdjoint, E.bankPairAt_bankN]

omit [∀ s, Fintype (St s)] [Fintype Cat] in
/-- The folded product adjoint scale of two bank letters is the product adjoint scale of the
catalogue. -/
theorem foldProductAdjointScale_bankN (s : Bool) (A B : TableBank DL DR s) :
    I.foldProductAdjointScale (E.bankN s A) (E.bankN s B) = I.catalogue.productAdjointScale s A B := by
  rw [foldProductAdjointScale, E.bankPairAt_bankN]

variable (FD : I.FieldDecoderSquares) (typing : RouteTyping)

/-- The vacuum label of a bank member is a vacuum of the replay table. -/
theorem vacuum_mem_vacua (s : Bool) (M : TableBank DL DR s) :
    labelNumber (.vacuum s M : TableLabel (TableBank DL DR) St Cat) ∈ (I.replayTable FD typing).vacua s :=
  (TableLabel.number_mem_numbersWhere_iff _).mpr (by simp [TableLabel.isVacuum])

/-- An old label of the product kind: old, no bounded local map, no vacuum. -/
theorem product_old (x : TableLabel (TableBank DL DR) St Cat) (hx : x.IsOld = true)
    (hv : ∀ s, x.isVacuum s = false) :
    labelNumber x ∈ (I.replayTable FD typing).oldLabels ∧ labelNumber x ∉ (I.replayTable FD typing).localLabels ∧
      ∀ s, labelNumber x ∉ (I.replayTable FD typing).vacua s := by
  refine ⟨(TableLabel.number_mem_numbersWhere_iff _).mpr hx, List.not_mem_nil, fun s h => ?_⟩
  have := (TableLabel.number_mem_numbersWhere_iff (p := TableLabel.isVacuum s) x).mp h
  rw [hv s] at this
  exact Bool.false_ne_true this

/-- **The field `letterOld`**: the letter of the current of a vacuum is an old letter. -/
theorem fold_letterOld : ∀ s, ∀ ω ∈ (I.replayTable FD typing).vacua s,
    I.foldVacLetter ω ∈ (I.replayTable FD typing).oldLetters := by
  intro s ω hω
  obtain ⟨M, rfl⟩ := mem_vacua (I.replayTable_fit FD typing) s ω hω
  rw [I.foldVacLetter_vacuum]
  exact E.bankKey_mem s M

/-- **The field `decoderMem`**: the decoder of the inverse current of a vacuum is a decoder of its shore. -/
theorem fold_decoderMem : ∀ s, ∀ ω ∈ (I.replayTable FD typing).vacua s,
    I.foldVacDecoder ω ∈ (I.replayTable FD typing).decoders s := by
  intro s ω hω
  obtain ⟨M, rfl⟩ := mem_vacua (I.replayTable_fit FD typing) s ω hω
  rw [I.foldVacDecoder_vacuum]
  exact (TableLabel.number_mem_numbersWhere_iff _).mpr (by simp [TableLabel.IsDecoder])

/-- **The field `unitMem`**: the constant decoder of a shore is a decoder of that shore. -/
theorem fold_unitMem : ∀ s, I.foldUnitDecoder s ∈ (I.replayTable FD typing).decoders s := fun s =>
  (TableLabel.number_mem_numbersWhere_iff _).mpr (by simp [TableLabel.IsDecoder])

/-- The strand letter of the replay table at a side is the strand letter of that side. -/
theorem replayTable_strandLetter (s : Bool) :
    (if s then (I.replayTable FD typing).L.strandR else (I.replayTable FD typing).L.strandL) = E.strandLetter s := by
  cases s <;> rfl

/-- **The field `unitEntry`** (for Lemma 14.13): the constant decoder reads `1` at every colour. -/
theorem fold_unitEntry : ∀ s, ∀ x, x < (I.replayTable FD typing).q →
    (I.replayTable FD typing).old.coupon (I.foldUnitDecoder s) []
      [((if s then (I.replayTable FD typing).L.strandR else (I.replayTable FD typing).L.strandL), false)] [x] [] = 1 := by
  intro s x _
  rw [I.replayTable_strandLetter FD typing s]
  change I.tableCoupon (labelNumber (.unitDecoder s : TableLabel (TableBank DL DR) St Cat)) [] _ [x] [] = 1
  rw [labelNumber, I.tableCoupon_number, I.tableEntry_unitDecoder]
  simp

/-- **The field `vacuumOf_letter`**: the vacuum of the letter of the current of a vacuum is that vacuum. -/
theorem fold_vacuumOf_letter : ∀ s, ∀ ω ∈ (I.replayTable FD typing).vacua s,
    I.foldVacuumOf (I.foldVacLetter ω) = ω := by
  intro s ω hω
  obtain ⟨M, rfl⟩ := mem_vacua (I.replayTable_fit FD typing) s ω hω
  rw [I.foldVacLetter_vacuum, I.foldVacuumOf_bankN]

/-- **The field `vacBased`** (Section 14: the current `N` of the left bank is based at 1): the letter of the current of
a vacuum has the source path `1 → 1`. -/
theorem fold_vacBased : ∀ s, ∀ ω ∈ (I.replayTable FD typing).vacua s,
    (I.replayTable FD typing).letterPath (I.foldVacLetter ω) = (1, 1) := by
  intro s ω hω
  obtain ⟨M, rfl⟩ := mem_vacua (I.replayTable_fit FD typing) s ω hω
  rw [I.foldVacLetter_vacuum]
  exact E.letterPath_bankN s M

/-- **The field `vacuumFold`** (Section 14 at `L = I_N`): the diagonal block of the own passage through the
dual letter applied to the flagged vacuum is the unit of the vacuum times the decoder of the inverse current. -/
theorem fold_vacuumFold : ∀ s, ∀ ω ∈ (I.replayTable FD typing).vacua s, ∀ x, x < (I.replayTable FD typing).q →
    ∀ a', a' < (I.replayTable FD typing).old.dim (I.foldVacLetter ω) →
    ∑ a : Fin ((I.replayTable FD typing).old.dim (I.foldVacLetter ω)),
        (I.replayTable FD typing).pass s (I.foldVacLetter ω, true) x x a' a.val *
          (I.replayTable FD typing).old.coupon ω [] [(I.foldVacLetter ω, true)] [a.val] [] =
      (I.foldVacScale ω : E.K.K) * (I.replayTable FD typing).old.coupon (I.foldVacDecoder ω) []
        [(I.foldVacLetter ω, true),
          ((if s then (I.replayTable FD typing).L.strandR else (I.replayTable FD typing).L.strandL), false)]
        [a', x] [] := by
  intro s ω hω x hx a' ha'
  obtain ⟨M, rfl⟩ := mem_vacua (I.replayTable_fit FD typing) s ω hω
  rw [I.replayTable_strandLetter FD typing s]
  rw [I.foldVacLetter_vacuum] at ha' ⊢
  rw [I.foldVacScale_vacuum, I.foldVacDecoder_vacuum]
  change ∑ a : Fin (E.dim (E.bankN s M)), E.pass s (E.bankN s M, true) x x a' a.val *
      I.tableCoupon (labelNumber (.vacuum s M : TableLabel (TableBank DL DR) St Cat)) [] [(E.bankN s M, true)]
        [a.val] [] =
    (E.vacUnit s M : E.K.K) * I.tableCoupon (labelNumber (.vacuumDecoder s M : TableLabel (TableBank DL DR) St Cat))
      [] [(E.bankN s M, true), (E.strandLetter s, false)] [a', x] []
  change x < q at hx
  change a' < E.dim (E.bankN s M) at ha'
  rw [labelNumber, I.tableCoupon_number (.vacuumDecoder s M), I.tableEntry_vacuumDecoder]
  simp only [List.singleton_append, ite_true]
  rw [E.bankDecoderEntry_coord s M a' x hx]
  exact E.bankVacuumReader s M x hx a' ha' _ fun a ha => I.tableCoupon_vacuum s M a ha ⟨x, hx⟩

/-- **The field `productOld`**: a current product is an old coupon, no bounded local map and no vacuum. -/
theorem fold_productOld : ∀ M₁ M₂, I.foldProduct M₁ M₂ ∈ (I.replayTable FD typing).oldLabels ∧
    I.foldProduct M₁ M₂ ∉ (I.replayTable FD typing).localLabels ∧
      ∀ s, I.foldProduct M₁ M₂ ∉ (I.replayTable FD typing).vacua s := by
  intro M₁ M₂
  unfold foldProduct
  split
  · exact I.product_old FD typing _ rfl fun _ => rfl
  · exact I.product_old FD typing _ rfl fun _ => rfl

/-- **The field `productAdjointOld`**: an adjoint current product is an old coupon, no bounded local map and no
vacuum. -/
theorem fold_productAdjointOld : ∀ M₁ M₂, I.foldProductAdjoint M₁ M₂ ∈ (I.replayTable FD typing).oldLabels ∧
    I.foldProductAdjoint M₁ M₂ ∉ (I.replayTable FD typing).localLabels ∧
      ∀ s, I.foldProductAdjoint M₁ M₂ ∉ (I.replayTable FD typing).vacua s := by
  intro M₁ M₂
  unfold foldProductAdjoint
  split
  · exact I.product_old FD typing _ rfl fun _ => rfl
  · exact I.product_old FD typing _ rfl fun _ => rfl

/-- **The field `productLetterOld`**: the letter of a product current is an old letter. -/
theorem fold_productLetterOld : ∀ M₁ M₂, M₁ ∈ (I.replayTable FD typing).oldLetters →
    M₂ ∈ (I.replayTable FD typing).oldLetters → I.foldProductLetter M₁ M₂ ∈ (I.replayTable FD typing).oldLetters := by
  intro M₁ M₂ h₁ _
  unfold foldProductLetter
  split
  · exact E.bankKey_mem _ _
  · exact h₁

/-- **The field `productMem`** (for Lemma 14.13): the product current of two vacua of a bank is a current of that bank,
with its vacuum. -/
theorem fold_productMem : ∀ s, ∀ ω₁ ∈ (I.replayTable FD typing).vacua s, ∀ ω₂ ∈ (I.replayTable FD typing).vacua s,
    I.foldVacuumOf (I.foldProductLetter (I.foldVacLetter ω₁) (I.foldVacLetter ω₂)) ∈ (I.replayTable FD typing).vacua s ∧
      I.foldVacLetter (I.foldVacuumOf (I.foldProductLetter (I.foldVacLetter ω₁) (I.foldVacLetter ω₂))) =
        I.foldProductLetter (I.foldVacLetter ω₁) (I.foldVacLetter ω₂) := by
  intro s ω₁ hω₁ ω₂ hω₂
  obtain ⟨A, rfl⟩ := mem_vacua (I.replayTable_fit FD typing) s ω₁ hω₁
  obtain ⟨B, rfl⟩ := mem_vacua (I.replayTable_fit FD typing) s ω₂ hω₂
  rw [I.foldVacLetter_vacuum, I.foldVacLetter_vacuum, I.foldProductLetter_bankN, I.foldVacuumOf_bankN,
    I.foldVacLetter_vacuum]
  exact ⟨I.vacuum_mem_vacua FD typing s _, rfl⟩

/-- The vacuum coupon of a current at its type is the catalogue entry of the vacuum. -/
theorem tableCoupon_vacuum_entry (s : Bool) (M : TableBank DL DR s) (o : List ℕ) :
    I.tableCoupon (labelNumber (.vacuum s M : TableLabel (TableBank DL DR) St Cat)) [] [(E.bankN s M, true)] o [] =
      I.catalogue.entry (.vacuum s M) o := by
  rw [labelNumber, I.tableCoupon_number, I.tableEntry_old _ rfl]
  simp [oldWord]

/-- The product coupon at its type is the catalogue entry of the product. -/
theorem tableCoupon_product (s : Bool) (A B : TableBank DL DR s) (o : List ℕ) :
    I.tableCoupon (labelNumber (.product s A B : TableLabel (TableBank DL DR) St Cat)) []
      [(E.bankN s A, false), (E.bankN s B, false), (E.bankN s (E.tableProd s A B), true)] o [] =
      I.catalogue.entry (.product s A B) o := by
  rw [labelNumber, I.tableCoupon_number, I.tableEntry_old _ rfl]
  exact ite_eq_left ⟨rfl, rfl, rfl⟩

/-- The adjoint product coupon at its type is the catalogue entry of the adjoint product. -/
theorem tableCoupon_productAdjoint (s : Bool) (A B : TableBank DL DR s) (o : List ℕ) :
    I.tableCoupon (labelNumber (.productAdjoint s A B : TableLabel (TableBank DL DR) St Cat)) []
      [(E.bankN s (E.tableProd s A B), false), (E.bankN s B, true), (E.bankN s A, true)] o [] =
      I.catalogue.entry (.productAdjoint s A B) o := by
  rw [labelNumber, I.tableCoupon_number, I.tableEntry_old _ rfl]
  exact ite_eq_left ⟨rfl, rfl, rfl⟩

/-- **The field `productVacuum`** (for Lemma 14.13): `R₁₂(ω₁ ⊗ ω₂) = σ ω₁₂`, the scale of the catalogue. -/
theorem fold_productVacuum : ∀ s, ∀ ω₁ ∈ (I.replayTable FD typing).vacua s, ∀ ω₂ ∈ (I.replayTable FD typing).vacua s,
    ∀ n, n < (I.replayTable FD typing).old.dim (I.foldProductLetter (I.foldVacLetter ω₁) (I.foldVacLetter ω₂)) →
      ∑ a : Fin ((I.replayTable FD typing).old.dim (I.foldVacLetter ω₁)),
        ∑ b : Fin ((I.replayTable FD typing).old.dim (I.foldVacLetter ω₂)),
          (I.replayTable FD typing).old.coupon (I.foldProduct (I.foldVacLetter ω₁) (I.foldVacLetter ω₂)) []
            [(I.foldVacLetter ω₁, false), (I.foldVacLetter ω₂, false),
              (I.foldProductLetter (I.foldVacLetter ω₁) (I.foldVacLetter ω₂), true)]
            [a.val, b.val, n] [] *
          ((I.replayTable FD typing).old.coupon ω₁ [] [(I.foldVacLetter ω₁, true)] [a.val] [] *
            (I.replayTable FD typing).old.coupon ω₂ [] [(I.foldVacLetter ω₂, true)] [b.val] []) =
        (I.foldProductScale (I.foldVacLetter ω₁) (I.foldVacLetter ω₂) : E.K.K) *
          (I.replayTable FD typing).old.coupon
            (I.foldVacuumOf (I.foldProductLetter (I.foldVacLetter ω₁) (I.foldVacLetter ω₂))) []
            [(I.foldProductLetter (I.foldVacLetter ω₁) (I.foldVacLetter ω₂), true)] [n] [] := by
  intro s ω₁ hω₁ ω₂ hω₂ n hn
  obtain ⟨A, rfl⟩ := mem_vacua (I.replayTable_fit FD typing) s ω₁ hω₁
  obtain ⟨B, rfl⟩ := mem_vacua (I.replayTable_fit FD typing) s ω₂ hω₂
  rw [I.foldVacLetter_vacuum, I.foldVacLetter_vacuum] at hn ⊢
  rw [I.foldProductLetter_bankN] at hn ⊢
  rw [I.foldProduct_bankN, I.foldProductScale_bankN, I.foldVacuumOf_bankN]
  change ∑ a : Fin (E.dim (E.bankN s A)), ∑ b : Fin (E.dim (E.bankN s B)),
      I.tableCoupon (labelNumber (.product s A B : TableLabel (TableBank DL DR) St Cat)) []
        [(E.bankN s A, false), (E.bankN s B, false), (E.bankN s (E.tableProd s A B), true)] [a.val, b.val, n] [] *
      (I.tableCoupon (labelNumber (.vacuum s A : TableLabel (TableBank DL DR) St Cat)) [] [(E.bankN s A, true)]
          [a.val] [] *
        I.tableCoupon (labelNumber (.vacuum s B : TableLabel (TableBank DL DR) St Cat)) [] [(E.bankN s B, true)]
          [b.val] []) =
    (I.catalogue.productScale s A B : E.K.K) *
      I.tableCoupon (labelNumber (.vacuum s (E.tableProd s A B) : TableLabel (TableBank DL DR) St Cat)) []
        [(E.bankN s (E.tableProd s A B), true)] [n] []
  simp only [I.tableCoupon_vacuum_entry, I.tableCoupon_product]
  exact I.catalogue.productVacuum s A B n hn

/-- **The field `productAdjointVacuum`** (for Lemma 14.13): `R₁₂^* ω₁₂ = σ ω₁ ⊗ ω₂`, the scale of the catalogue. -/
theorem fold_productAdjointVacuum : ∀ s, ∀ ω₁ ∈ (I.replayTable FD typing).vacua s,
    ∀ ω₂ ∈ (I.replayTable FD typing).vacua s, ∀ a b,
      a < (I.replayTable FD typing).old.dim (I.foldVacLetter ω₁) →
      b < (I.replayTable FD typing).old.dim (I.foldVacLetter ω₂) →
      ∑ n : Fin ((I.replayTable FD typing).old.dim (I.foldProductLetter (I.foldVacLetter ω₁) (I.foldVacLetter ω₂))),
          (I.replayTable FD typing).old.coupon (I.foldProductAdjoint (I.foldVacLetter ω₁) (I.foldVacLetter ω₂)) []
            [(I.foldProductLetter (I.foldVacLetter ω₁) (I.foldVacLetter ω₂), false), (I.foldVacLetter ω₂, true),
              (I.foldVacLetter ω₁, true)]
            [n.val, b, a] [] *
          (I.replayTable FD typing).old.coupon
            (I.foldVacuumOf (I.foldProductLetter (I.foldVacLetter ω₁) (I.foldVacLetter ω₂))) []
            [(I.foldProductLetter (I.foldVacLetter ω₁) (I.foldVacLetter ω₂), true)] [n.val] [] =
        (I.foldProductAdjointScale (I.foldVacLetter ω₁) (I.foldVacLetter ω₂) : E.K.K) *
          (I.replayTable FD typing).old.coupon ω₁ [] [(I.foldVacLetter ω₁, true)] [a] [] *
          (I.replayTable FD typing).old.coupon ω₂ [] [(I.foldVacLetter ω₂, true)] [b] [] := by
  intro s ω₁ hω₁ ω₂ hω₂ a b ha hb
  obtain ⟨A, rfl⟩ := mem_vacua (I.replayTable_fit FD typing) s ω₁ hω₁
  obtain ⟨B, rfl⟩ := mem_vacua (I.replayTable_fit FD typing) s ω₂ hω₂
  rw [I.foldVacLetter_vacuum] at ha ⊢
  rw [I.foldVacLetter_vacuum] at hb ⊢
  rw [I.foldProductLetter_bankN, I.foldProductAdjoint_bankN, I.foldProductAdjointScale_bankN,
    I.foldVacuumOf_bankN]
  change ∑ n : Fin (E.dim (E.bankN s (E.tableProd s A B))),
      I.tableCoupon (labelNumber (.productAdjoint s A B : TableLabel (TableBank DL DR) St Cat)) []
        [(E.bankN s (E.tableProd s A B), false), (E.bankN s B, true), (E.bankN s A, true)] [n.val, b, a] [] *
      I.tableCoupon (labelNumber (.vacuum s (E.tableProd s A B) : TableLabel (TableBank DL DR) St Cat)) []
        [(E.bankN s (E.tableProd s A B), true)] [n.val] [] =
    (I.catalogue.productAdjointScale s A B : E.K.K) *
      I.tableCoupon (labelNumber (.vacuum s A : TableLabel (TableBank DL DR) St Cat)) [] [(E.bankN s A, true)] [a] [] *
      I.tableCoupon (labelNumber (.vacuum s B : TableLabel (TableBank DL DR) St Cat)) [] [(E.bankN s B, true)] [b] []
  simp only [I.tableCoupon_vacuum_entry, I.tableCoupon_productAdjoint]
  exact I.catalogue.productAdjointVacuum s A B a b ha hb

end EvenTableInputs

end SymPlGH.Record.Direct
