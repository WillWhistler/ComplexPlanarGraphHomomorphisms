module

public import SymPlGH.Even.Direct.Typed.TypedReaderDiag
public import SymPlGH.Even.Direct.KeyNameIdentified
public import SymPlGH.Even.Direct.Even.EvenTransportSel

/-!
# The reader square of a letter at a gate, from the names to the typed datum

Lemma 14.24 (the primary actions: the reader square of a letter at the gate of a physical strand),
Lemma 13.19 (the gate squares and the reader squares give equality of the two selections at a gate: the reading
leg moves across the physical strand by its physical passage, with the cable of the slots on that strand),
Lemmas 13.19 and 13.25 (the letter
`(x, λ)` is read by the untyped reader at the local code of its lift, and passes the global code `c` by the passage of
the local code `λ c`); Lemma 14.24 (the reader squares hold at each
travelling argument, bent for the reverse orientation).

The **reader square of a reader at a gate** (`ReaderSquareAt`): for the blocks `h_(i m)` of the passage of a
physical strand through the letter (output colour `i`, input colour `m`) and the passage `r_t` of the reading code
through the output strand, `h_(i m) ρ_(x') = Σ_(x, m') conj(r_t(x, x')_(m' m)) ρ_x h_(i m')`. This is the code form
`LetterCode` of the reader square of the travelling letter of the passage `[z, Aᵛ] → [Aᵛ, z]` of a dual rail from the
right, entry by entry (`letterCode_of_readerSquareAt`).

The square moves from a name to the typed names at every lift (`LabelledName.readerSquareAt_typed`: the typed reader
has the projections of the untyped one, and the global sort `c` is read at the local code of the lift), to the typed
letters of the typed datum (`typedDatum_letterReader_readerSquareAt`), along `LabelledName.cast`
(`LabelledName.readerSquareAt_cast`), and from the chart of a packet to the coordinates of a letter by a unitary
change (`readerSquareAt_conj`, `readerSquareAt_conj_star`). Together (`typedDatum_letterCode_of_squares`): if both
orientations of the name of a letter have the reader square at the gate of a rail whose name reads the table, the
passage of the dual rail through the typed letter at every lift has the code form of the reader square of the letter.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record
open scoped Matrix Kronecker

/-! ## The reader square at a gate -/

section Square

variable {R : Type} [Fintype R] [DecidableEq R] {F₀ : CodeFamily EntranceCode}

/-- **The reader square of a reader at a gate** (Lemma 14.24): with the blocks `hA i m` of the physical
strand through the letter (output colour `i`, input colour `m`, `qc` output and `qb` input colours) and the blocks
`rail t j l f y` of the passage of the reading code `t` through the output strand (code from `l` to `j`, strand from
`y` to `f`), at the numbering `num` of the points of the codes:
`h_(i m) ρ_(x') = Σ_(x, m') conj(rail_t(x, x')_(m' m)) ρ_x h_(i m')`. -/
def ReaderSquareAt {n : ℕ} {P : (localFamily (R := R) F₀).Carrier (Fin n)} {t : LocalCode R}
    (ρ : (localFamily (R := R) F₀).Reader P t) (qc qb : ℕ) (rail : LocalCode R → ℕ → ℕ → ℕ → ℕ → ℂ)
    (num : ∀ c : EntranceCode, F₀.X c → ℕ) (hA : ℕ → ℕ → ℕ → ℕ → ℂ) : Prop :=
  ∀ (x' : (localFamily (R := R) F₀).X t) (m : Fin qc) (i : Fin qb) (a' a : Fin n),
    ∑ a'' : Fin n, hA i m a' a'' * ρ.proj x' a'' a =
      ∑ x, ∑ m' : Fin qc, star (rail t (num (LocalCode.forget t) x) (num (LocalCode.forget t) x') m' m) *
        ∑ a'' : Fin n, ρ.proj x a' a'' * hA i m' a'' a

/-- The square at equal numbers of strand colours. -/
theorem readerSquareAt_congr_dims {n : ℕ} {P : (localFamily (R := R) F₀).Carrier (Fin n)} {t : LocalCode R}
    {ρ : (localFamily (R := R) F₀).Reader P t} {q qc qb : ℕ} (hc : qc = q) (hb : qb = q)
    {rail : LocalCode R → ℕ → ℕ → ℕ → ℕ → ℂ} {num : ∀ c : EntranceCode, F₀.X c → ℕ}
    {hA : ℕ → ℕ → ℕ → ℕ → ℂ} (h : ReaderSquareAt ρ q q rail num hA) : ReaderSquareAt ρ qc qb rail num hA := by
  subst hc hb
  exact h

end Square

/-! ## From the chart of a packet to the coordinates of a letter -/

section Conj

variable {R : Type} [Fintype R] [DecidableEq R] {F₀ : CodeFamily EntranceCode} {Y : Type} [Fintype Y]
  [DecidableEq Y]

/-- The reader square in matrix form: the packet blocks `H i m` with a reader `ρ` of their coordinates. -/
theorem readerSquare_matrix_conj {n : ℕ} {t : LocalCode R} (proj : (localFamily (R := R) F₀).X t → Matrix Y Y ℂ)
    (V : Matrix (Fin n) Y ℂ) (iso : Vᴴ * V = 1) (qc qb : ℕ) (rail : LocalCode R → ℕ → ℕ → ℕ → ℕ → ℂ)
    (num : ∀ c : EntranceCode, F₀.X c → ℕ) (H : ℕ → ℕ → Matrix Y Y ℂ) (hA : ℕ → ℕ → ℕ → ℕ → ℂ)
    (hH : ∀ (i : Fin qb) (m : Fin qc) (a' a : Fin n), hA i m a' a = unitaryConj V (H i m) a' a)
    (hsq : ∀ (x' : (localFamily (R := R) F₀).X t) (m : Fin qc) (i : Fin qb),
      H i m * proj x' = ∑ x, ∑ m' : Fin qc,
        star (rail t (num (LocalCode.forget t) x) (num (LocalCode.forget t) x') m' m) • (proj x * H i m'))
    (x' : (localFamily (R := R) F₀).X t) (m : Fin qc) (i : Fin qb) (a' a : Fin n) :
    ∑ a'' : Fin n, hA i m a' a'' * unitaryConj V (proj x') a'' a =
      ∑ x, ∑ m' : Fin qc, star (rail t (num (LocalCode.forget t) x) (num (LocalCode.forget t) x') m' m) *
        ∑ a'' : Fin n, unitaryConj V (proj x) a' a'' * hA i m' a'' a := by
  have left : ∑ a'' : Fin n, hA i m a' a'' * unitaryConj V (proj x') a'' a =
      unitaryConj V (H i m * proj x') a' a := by
    simp only [hH, ← Matrix.mul_apply]
    rw [unitaryConj_mul iso]
  have right : ∀ x (m' : Fin qc), ∑ a'' : Fin n, unitaryConj V (proj x) a' a'' * hA i m' a'' a =
      unitaryConj V (proj x * H i m') a' a := by
    intro x m'
    simp only [hH, ← Matrix.mul_apply]
    rw [unitaryConj_mul iso]
  rw [left, hsq x' m i]
  simp only [unitaryConj_sum, unitaryConj_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun m' _ => by rw [right x m']

end Conj

/-! ## Labelled names and typed names -/

section Labelled

variable {R : Type} [Fintype R] [DecidableEq R] {F₀ : CodeFamily EntranceCode} {n : ℕ} {σ : Equiv.Perm R}

/-- **A labelled name moved along equalities keeps its reader squares.** -/
theorem LabelledName.readerSquareAt_cast {n' : ℕ} {σ' : Equiv.Perm R} {s₀ s₀' : LocalCode R} (hn : n = n')
    (hσ : σ = σ') (hs : s₀ = s₀') (N : LabelledName F₀ n σ s₀) (qc qb : ℕ)
    (rail : LocalCode R → ℕ → ℕ → ℕ → ℕ → ℂ) (num : ∀ c : EntranceCode, F₀.X c → ℕ)
    (hA : ℕ → ℕ → ℕ → ℕ → ℂ) :
    (ReaderSquareAt N.reader qc qb rail num hA → ReaderSquareAt (N.cast hn hσ hs).reader qc qb rail num hA) ∧
      (ReaderSquareAt N.readerDual qc qb rail num hA →
        ReaderSquareAt (N.cast hn hσ hs).readerDual qc qb rail num hA) := by
  subst hn hσ hs
  exact ⟨id, id⟩

/-- **The typed name at a lift has the reader squares of the name** (Lemmas 13.19 and 13.25): the typed reader has the
projections of the untyped one, and the code of global sort `c` passes the strand of the orientation at the local
code `λ c` of the lift `λ` of that orientation. -/
theorem LabelledName.readerSquareAt_typed {s₀ : LocalCode R} (N : LabelledName F₀ n σ s₀) (μ : Equiv.Perm R)
    (qc qb : ℕ) (rail : LocalCode R → ℕ → ℕ → ℕ → ℕ → ℂ) (num : ∀ c : EntranceCode, F₀.X c → ℕ)
    (hA hA' : ℕ → ℕ → ℕ → ℕ → ℂ) :
    (ReaderSquareAt N.reader qc qb rail num hA →
      ReaderSquareAt ((N.typed μ).reader false) qc qb (fun t => rail (LocalCode.relabel μ t)) num hA) ∧
    (ReaderSquareAt N.readerDual qc qb rail num hA' →
      ReaderSquareAt ((N.typed μ).reader true) qc qb (fun t => rail (LocalCode.relabel (σ * μ) t)) num hA') := by
  cases s₀ with
  | inl v =>
    refine ⟨fun h x' m i a' a => ?_, fun h x' m i a' a => ?_⟩
    · have e : LocalCode.relabel μ (.inl (μ⁻¹ v)) = (.inl v : LocalCode R) := by
        simp [LocalCode.relabel]
      change _ = ∑ x, ∑ m' : Fin qc, star (rail (LocalCode.relabel μ (.inl (μ⁻¹ v)))
        (num .classCode x) (num .classCode x') m' m) * _
      rw [e]
      exact h x' m i a' a
    · have e : LocalCode.relabel (σ * μ) (.inl (μ⁻¹ v)) = LocalCode.relabel σ (.inl v : LocalCode R) := by
        simp [LocalCode.relabel, Equiv.Perm.mul_apply]
      change _ = ∑ x, ∑ m' : Fin qc, star (rail (LocalCode.relabel (σ * μ) (.inl (μ⁻¹ v)))
        (num .classCode x) (num .classCode x') m' m) * _
      rw [e]
      exact h x' m i a' a
  | inr b =>
    refine ⟨fun h x' m i a' a => ?_, fun h x' m i a' a => ?_⟩
    · exact h x' m i a' a
    · exact h x' m i a' a

end Labelled

/-! ## The typed letters of the typed datum -/

section TypedDatum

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

/-- The reader squares of the typed names at their values. -/
theorem readerSquareAt_typed_aux (v : ℕ) (hv : (Nat.unpair v).1 ∈ names) {n : ℕ} {μ : Equiv.Perm R}
    (h : v = typedName R n μ) (hn : n ∈ names) (o : Bool) (qc qb : ℕ) (rail : LocalCode R → ℕ → ℕ → ℕ → ℕ → ℂ)
    (num : ∀ c : EntranceCode, F₀.X c → ℕ) (hA : ℕ → ℕ → ℕ → ℕ → ℂ)
    (hU : ReaderSquareAt (((N n hn).typed μ).reader o) qc qb rail num hA) :
    ReaderSquareAt (((N (Nat.unpair v).1 hv).typed (typedLift R (Nat.unpair v).2)).reader o) qc qb rail num hA := by
  subst h
  have key : ∀ (m' : ℕ) (hm : m' ∈ names) (μ' : Equiv.Perm R), m' = n → μ' = μ →
      ReaderSquareAt (((N m' hm).typed μ').reader o) qc qb rail num hA := by
    rintro m' hm μ' rfl rfl
    exact hU
  exact key _ hv _ (typedName_name R n μ) (typedName_lift R n μ)

/-- **The reader square of a typed letter of the typed datum is that of its name typed at the left lift of its
forward orientation** (Lemmas 13.19 and 13.25). -/
theorem typedDatum_letterReader_readerSquareAt (s : Letter → Equiv.Perm R) (x : Letter) (hx : x.1 ∈ names)
    (l : Equiv.Perm R) (qc qb : ℕ) (rail : LocalCode R → ℕ → ℕ → ℕ → ℕ → ℂ)
    (num : ∀ c : EntranceCode, F₀.X c → ℕ) (hA : ℕ → ℕ → ℕ → ℕ → ℂ)
    (hU : ReaderSquareAt (((N x.1 hx).typed (if x.2 then s x * l else l)).reader x.2) qc qb rail num hA) :
    ReaderSquareAt ((typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic
        reader_algebraic readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).letterReader
          ((typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
            readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).lo (typedLetter s x l)))
      qc qb rail num hA := by
  have hi : (typedNames R names)[nameOf ((typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic
      carrier_algebraic reader_algebraic readerDual_algebraic coupons couponWords couponTable table_algebraic
        Aact).lo (typedLetter s x l))] = typedName R x.1 (if x.2 then s x * l else l) := by
    simp only [EvenDatumCore.lo, nameOf_nameLetter, typedLetter]
    exact typedDatum_getElem_nameIdx σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic
      reader_algebraic readerDual_algebraic coupons couponWords couponTable table_algebraic Aact hx _
  have ho : orientOf ((typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic
      reader_algebraic readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).lo
        (typedLetter s x l)) = x.2 := by
    simp [EvenDatumCore.lo, typedLetter]
  have key := readerSquareAt_typed_aux σ' s₀ N _ (name_mem_of_mem_typedNames R (List.getElem_mem _)) hi hx x.2 qc qb
    rail num hA hU
  change ReaderSquareAt ((typedNameCarriers σ' s₀ N (nameOf ((typedDatum σ' s₀ N names_pos sort Rs full
    cross_algebraic ι_algebraic carrier_algebraic reader_algebraic readerDual_algebraic coupons couponWords
      couponTable table_algebraic Aact).lo (typedLetter s x l)))).reader (orientOf ((typedDatum σ' s₀ N names_pos
        sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic readerDual_algebraic coupons
          couponWords couponTable table_algebraic Aact).lo (typedLetter s x l)))) qc qb rail num hA
  rw [ho]
  exact key

end TypedDatum

/-! ## The code form of the reader square at the passage of a dual rail -/

section LetterCode

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ}

/-- **The code form of the reader square at the passage of a dual rail** (Lemma 14.24): for a letter `a`
whose reader has the square at the gate of the strand, with the output rail `c` passing the sort of the reader, and a
matrix `B: a b → c a` whose entries are the blocks of the strand through the letter, `B((m, a'), (a, i)) =
h_(i m)(a', a)`, `B` carries the code reader of `a` to the code reader of `a` passed through `c`. -/
theorem letterCode_of_readerSquareAt {T : EvenDatumCore K' e names dimOf}
    (a b c : Fin (2 * names.length)) (B : Matrix (WordIdx T.dim [c, a]) (WordIdx T.dim [a, b]) ℂ)
    (hA : ℕ → ℕ → ℕ → ℕ → ℂ) (hB : ∀ (m : Fin (T.dim c)) (a' a'' : Fin (T.dim a)) (i : Fin (T.dim b)),
      B (m, (a', ())) (a'', (i, ())) = hA i m a' a'')
    (square : ∀ (x' : T.family.X (T.inputs.letterSort a)) (m : Fin (T.dim c)) (i : Fin (T.dim b))
      (a' a'' : Fin (T.dim a)),
      ∑ a3 : Fin (T.dim a), hA i m a' a3 * (T.letterReader a).proj x' a3 a'' =
        ∑ x, ∑ m' : Fin (T.dim c), star (passageBlock ((T.letterCarrier c).pass (T.inputs.letterSort a)) x x' m' m) *
          ∑ a3 : Fin (T.dim a), (T.letterReader a).proj x a' a3 * hA i m' a3 a'') :
    T.LetterCode a b c B := by
  intro x'
  ext ⟨m, a', ⟨⟩⟩ ⟨a'', i, ⟨⟩⟩
  have lhs : (B * ((T.letterReader a).proj x' ⊗ₖ (1 : Matrix (WordIdx T.dim [b]) (WordIdx T.dim [b]) ℂ)))
      (m, (a', ())) (a'', (i, ())) = ∑ a3 : Fin (T.dim a), hA i m a' a3 * (T.letterReader a).proj x' a3 a'' := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a3 _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
    · simp [Matrix.kroneckerMap_apply, hB]
    · intro i' _ hi'
      simp [Matrix.kroneckerMap_apply, hi']
    · simp
  have rhs : ((∑ x, (passageBlock ((T.letterCarrier c).pass (T.inputs.letterSort a)) x x')ᴴ ⊗ₖ
        ((T.letterReader a).proj x ⊗ₖ (1 : Matrix Unit Unit ℂ))) * B) (m, (a', ())) (a'', (i, ())) =
      ∑ x, ∑ m' : Fin (T.dim c), star (passageBlock ((T.letterCarrier c).pass (T.inputs.letterSort a)) x x' m' m) *
        ∑ a3 : Fin (T.dim a), (T.letterReader a).proj x a' a3 * hA i m' a3 a'' := by
    rw [Matrix.sum_mul, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun m' _ => ?_
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a3 _ => ?_
    simp [Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply, hB, mul_assoc]
  rw [lhs, rhs]
  exact square x' m i a' a''

end LetterCode

/-! ## The passage of a dual rail through a typed letter -/

section TypedLetterCode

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

/-- **The passage of a dual rail through a typed letter has the code form of the reader square of the letter**
(Lemmas 13.19, 13.25 and 14.24): when the names among the letters `old` pass every local code by the blocks
`tab` of a table, the rail `r` is among them, the matrix `B: [(z, l), (rᵛ, ρ)] → [(rᵛ, l), (z, l)]` has the strand
blocks `hA` of the letter `z`, and the orientation `z.2` of the name of `z` has the reader square at the gate of the
rail, read at the local codes. The typed letter is read at the left lift of its forward orientation, and the dual
rail at `l` passes the global sort `c` at the local code `l c`, which is the code read by the orientation. -/
theorem typedDatum_letterCode_of_squares (s : Letter → Equiv.Perm R) (hcons : ∀ n, s (n, false) = σ' n)
    (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹) (old : ℕ → Prop)
    (tab : LocalCode R → Letter → ℕ → ℕ → ℕ → ℕ → ℂ) (num : ∀ c : EntranceCode, F₀.X c → ℕ)
    (hN : ∀ n (hn : n ∈ names), old n → ∀ (o : Bool) (c : LocalCode R) (j l : (localFamily (R := R) F₀).X c)
      (a b : Fin (dimOf n)),
      passageBlock (((N n hn).carrier o).pass c) j l a b = tab c (n, o) (num (LocalCode.forget c) j)
        (num (LocalCode.forget c) l) a b)
    (r : ℕ) (hr : r ∈ names) (hro : old r) (z : Letter) (hz : z.1 ∈ names) (l ρ : Equiv.Perm R)
    (B : Matrix (WordIdx (typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic
        reader_algebraic readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).dim
        [(typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
          readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).lo (typedLetter s (r, true) l),
         (typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
          readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).lo (typedLetter s z l)])
      (WordIdx (typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic
        reader_algebraic readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).dim
        [(typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
          readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).lo (typedLetter s z l),
         (typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
          readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).lo (typedLetter s (r, true) ρ)])
      ℂ)
    (hA : ℕ → ℕ → ℕ → ℕ → ℂ) (hB : ∀ m a' a'' i, B (m, (a', ())) (a'', (i, ())) = hA i m a' a'')
    (hF : z.2 = false → ReaderSquareAt (N z.1 hz).reader
      ((typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
        readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).dim
        ((typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
          readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).lo (typedLetter s (r, true) l)))
      ((typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
        readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).dim
        ((typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
          readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).lo (typedLetter s (r, true) ρ)))
      (fun t => tab t (r, true)) num hA)
    (hD : z.2 = true → ReaderSquareAt (N z.1 hz).readerDual
      ((typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
        readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).dim
        ((typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
          readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).lo (typedLetter s (r, true) l)))
      ((typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
        readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).dim
        ((typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
          readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).lo (typedLetter s (r, true) ρ)))
      (fun t => tab t (r, true)) num hA) :
    (typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
      readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).LetterCode
      ((typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
        readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).lo (typedLetter s z l))
      ((typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
        readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).lo (typedLetter s (r, true) ρ))
      ((typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
        readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).lo (typedLetter s (r, true) l))
      B := by
  have hT : ∀ qc qb : ℕ, (z.2 = false → ReaderSquareAt (N z.1 hz).reader qc qb (fun t => tab t (r, true)) num hA) →
      (z.2 = true → ReaderSquareAt (N z.1 hz).readerDual qc qb (fun t => tab t (r, true)) num hA) →
      ReaderSquareAt (((N z.1 hz).typed (if z.2 then s z * l else l)).reader z.2) qc qb
        (fun t => tab (LocalCode.relabel l t) (r, true)) num hA := by
    clear hF hD hB B
    intro qc qb hF' hD'
    obtain ⟨n, o⟩ := z
    cases o
    · exact ((N n hz).readerSquareAt_typed l qc qb (fun t => tab t (r, true)) num hA hA).1 (hF' rfl)
    · have hl : σ' n * (s (n, true) * l) = l := by
        have hm : s (n, true) = (s (n, false))⁻¹ := mate (n, false)
        rw [hm, hcons, ← mul_assoc, mul_inv_cancel, one_mul]
      have h := ((N n hz).readerSquareAt_typed (s (n, true) * l) qc qb (fun t => tab t (r, true)) num hA hA).2
        (hD' rfl)
      simp only [hl] at h
      exact h
  have hsq := typedDatum_letterReader_readerSquareAt σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic
    carrier_algebraic reader_algebraic readerDual_algebraic coupons couponWords couponTable table_algebraic Aact s z
    hz l _ _ (fun t => tab (LocalCode.relabel l t) (r, true)) num hA (hT _ _ hF hD)
  refine letterCode_of_readerSquareAt _ _ _ B hA hB fun x' m' i a' a'' => ?_
  refine (hsq x' m' i a' a'').trans (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun m'' _ => ?_)
  exact congrArg (fun w => star w * _) (typedDatum_letterCarrier_block σ' s₀ N names_pos sort Rs full cross_algebraic
    ι_algebraic carrier_algebraic reader_algebraic readerDual_algebraic coupons couponWords couponTable
    table_algebraic Aact s hcons mate old tab num hN (r, true) hr hro l _ x x' m'' m').symm

end TypedLetterCode

end SymPlGH.Record.Direct
