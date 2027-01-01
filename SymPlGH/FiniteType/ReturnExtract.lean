module

public import SymPlGH.FiniteType.ReturnCore
public import SymPlGH.FiniteType.PumpExtract

/-!
# A pump from one nonflat table, for a set of actual tables

The pump extraction of Section 26, mode independent. Let `Ex` be a set of
tables over a field `K` with a complex embedding `ι`, closed up to
complex scalars under

* positive entrywise powers (`PowClosed`: parallel copies);
* the complex Gram `t ↦ t t^*` (`ConjGramClosed`: "join its second end
  in series to the corresponding end of a reflected conjugate copy");
* `t ↦ t ∘ t̄` (`SchurClosed` of Section 26).

For `t ∈ Ex` write `A = ι ∘ t`, `X_k = A^{∘k}`, `G_k = X_k X_k^*` and
`P_k = G_k ∘ Ḡ_k` (`pumpCandidate ι t k`).

* `realizedBy_gram_pow`, `realizedBy_pumpCandidate`,
  `schurReturn_pumpCandidate`: `G_k` and `P_k` are realized, `P_k` as a
  return `D ∘ D̄` with `D = G_k`.
* `massUnary_rowCap`, `gramUnary_rowCap`, `columnUnary_colCap`: the
  unaries of the proof (squared row norms of `X_k`, row sums of
  `G_k^{∘r}`, column sums of `A^{∘n}`) are caps of realized tables
  (`RowCap`, `ColCap`), so actual neutral unaries.
* `pumpCandidate_of_nonflat`: if the caps of the tables of `Ex` are
  flat (`RowColTest`), every nonflat `t ∈ Ex` whose rows and columns are
  constant on the fibres of a map to `κ` has some `1 ≤ k ≤ card κ` with
  `P_k` an actual pump (`PumpAmong`); `actualReturn_of_nonflat`.
* `extractAlternative_of_nonflat`: with no unary hypothesis, for an
  exponent `e` killing the torsion ratios within the columns of `A`,
  one of `q + q^2 + 2` listed unaries is nonflat or some `P_k`,
  `k ≤ q = card κ`, is an actual pump (`ExtractAlternative`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.FiniteType

open SymPlGH
open scoped ComplexConjugate BigOperators Matrix

variable {C K : Type} [Fintype C] [Field K] (ι : K →+* ℂ) (Ex : Set (Matrix C C K))

/-- Closure under positive entrywise powers up to a complex scalar
(Section 26). -/
def PowClosed : Prop :=
  ∀ t ∈ Ex, ∀ k, 0 < k → RealizedBy ι Ex (Matrix.of fun x y => ι (t x y) ^ k)

/-- Closure under the complex Gram `t ↦ t t^*` up to a complex scalar
(Section 26). -/
def ConjGramClosed : Prop :=
  ∀ t ∈ Ex, RealizedBy ι Ex (Matrix.of fun x y => ∑ z, ι (t x z) * conj (ι (t y z)))

/-- The candidate `P_k = G_k ∘ Ḡ_k` of Section 26, with `X_k = A^{∘k}`,
`A = ι ∘ t` and `G_k = X_k X_k^*`. -/
def pumpCandidate (t : Matrix C C K) (k : ℕ) : Matrix C C ℝ :=
  schur (fun x y => ι (t x y) ^ k)

/-- The squared row norms of `X_k`, the diagonal of `G_k`. -/
def massUnary (t : Matrix C C K) (k : ℕ) : C → ℂ :=
  fun i => (sqNorm (fun j => ι (t i j) ^ k) : ℂ)

/-- The row sums of `G_k^{∘r}`. -/
def gramUnary (t : Matrix C C K) (k r : ℕ) : C → ℂ :=
  fun i => ∑ z, gram (fun x y => ι (t x y) ^ k) i z ^ r

/-- The column sums of `A^{∘n}`. -/
def columnUnary (t : Matrix C C K) (n : ℕ) : C → ℂ :=
  fun j => ∑ i, ι (t i j) ^ n

/-- A unary read by summing the second end of a table of `Ex`, up to a
complex scalar: an actual unary at the first end. -/
def RowCap (u : C → ℂ) : Prop :=
  ∃ s ∈ Ex, ∃ c : ℂ, ∀ x, u x = c * ι (∑ y, s x y)

/-- A unary read by summing the first end of a table of `Ex`, up to a
complex scalar: an actual unary at the second end. -/
def ColCap (u : C → ℂ) : Prop :=
  ∃ s ∈ Ex, ∃ c : ℂ, ∀ y, u y = c * ι (∑ x, s x y)

/-- **An actual pump among the first `n` candidates** (Section 26): for some
`1 ≤ k ≤ n`, `P_k` is a pump, realized by `Ex` up to a complex scalar, as
the return `D ∘ D̄` of a realized `D` (namely `D = G_k`). -/
def PumpAmong [DecidableEq C] (t : Matrix C C K) (n : ℕ) : Prop :=
  ∃ k, 0 < k ∧ k ≤ n ∧ IsPump (pumpCandidate ι t k) ∧
    RealizedBy ι Ex ((pumpCandidate ι t k).map (↑)) ∧ SchurReturn ι Ex (pumpCandidate ι t k)

/-- **The finite alternative of Section 26** for a table `t` at the
exponent `e` with the bound `n`: one of the squared row norms of the
`X_k`, the row sums of the `G_k^{∘r}` (`1 ≤ k, r ≤ n`) and the column
sums of `A^{∘e}` and `A^{∘2e}` fails to have torsion ratios, or some
`P_k`, `1 ≤ k ≤ n`, is an actual pump. -/
def ExtractAlternative [DecidableEq C] (t : Matrix C C K) (e n : ℕ) : Prop :=
  (∃ k, 0 < k ∧ k ≤ n ∧ ¬ HasTorsionRatios (massUnary ι t k)) ∨
    (∃ k, 0 < k ∧ k ≤ n ∧ ∃ r, 0 < r ∧ r ≤ n ∧ ¬ HasTorsionRatios (gramUnary ι t k r)) ∨
    ¬ HasTorsionRatios (columnUnary ι t e) ∨ ¬ HasTorsionRatios (columnUnary ι t (e * 2)) ∨
    PumpAmong ι Ex t n

omit [Fintype C] in
private theorem hasTorsionRatios_of_comp {I : Type*} {f : I → K}
    (h : HasTorsionRatios fun i => ι (f i)) : HasTorsionRatios f := by
  intro a b ha hb
  obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp
    (h a b ((map_ne_zero ι).mpr ha) ((map_ne_zero ι).mpr hb))
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, ι.injective ?_⟩
  rw [map_pow, map_div₀, hpow, map_one]

variable {ι Ex}

omit [Fintype C] in
/-- The entrywise squared modulus of a realized array is realized. -/
theorem realizedBy_normSq (hS : SchurClosed ι Ex) {D : Matrix C C ℂ} (hD : RealizedBy ι Ex D) :
    RealizedBy ι Ex (Matrix.of fun x y => (Complex.normSq (D x y) : ℂ)) := by
  obtain ⟨t, ht, c, rfl⟩ := hD
  have e : (Matrix.of fun x y => (Complex.normSq ((c • t.map ι) x y) : ℂ)) =
      ((Complex.normSq c : ℝ) : ℂ) • Matrix.of fun x y => (Complex.normSq (ι (t x y)) : ℂ) := by
    ext x y
    simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      Complex.normSq_mul, Complex.ofReal_mul]
  rw [e]
  exact realizedBy_smul (hS t ht) _

/-- **`G_k` is actual** (Section 26): the complex Gram of `X_k` is
realized. -/
theorem realizedBy_gram_pow (hP : PowClosed ι Ex) (hG : ConjGramClosed ι Ex)
    {t : Matrix C C K} (ht : t ∈ Ex) {k : ℕ} (hk : 0 < k) :
    RealizedBy ι Ex (gram (fun x y => ι (t x y) ^ k)) := by
  obtain ⟨s, hs, c, hc⟩ := hP t ht k hk
  have hxy : ∀ x y, ι (t x y) ^ k = c * ι (s x y) := fun x y => by
    have := congrFun (congrFun hc x) y
    simpa only [Matrix.of_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul] using this
  have e : gram (fun x y => ι (t x y) ^ k) =
      (c * conj c) • Matrix.of fun x y => ∑ z, ι (s x z) * conj (ι (s y z)) := by
    ext x y
    simp only [gram, cdot, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, hxy, map_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    ring
  rw [e]
  exact realizedBy_smul (hG s hs) _

/-- **`P_k` is actual** (Section 26): `P_k = G_k ∘ Ḡ_k` is realized. -/
theorem realizedBy_pumpCandidate (hP : PowClosed ι Ex) (hG : ConjGramClosed ι Ex)
    (hS : SchurClosed ι Ex) {t : Matrix C C K} (ht : t ∈ Ex) {k : ℕ} (hk : 0 < k) :
    RealizedBy ι Ex ((pumpCandidate ι t k).map (↑)) :=
  realizedBy_normSq hS (realizedBy_gram_pow hP hG ht hk)

/-- `P_k` is a return `D ∘ D̄` with `D = G_k` realized. -/
theorem schurReturn_pumpCandidate [DecidableEq C] (hP : PowClosed ι Ex)
    (hG : ConjGramClosed ι Ex) {t : Matrix C C K} (ht : t ∈ Ex) {k : ℕ} (hk : 0 < k) :
    SchurReturn ι Ex (pumpCandidate ι t k) :=
  ⟨gram (fun x y => ι (t x y) ^ k), realizedBy_gram_pow hP hG ht hk, rfl⟩

/-- An actual pump among the candidates is an actual return. -/
theorem PumpAmong.actual_return [DecidableEq C] {t : Matrix C C K} {n : ℕ}
    (h : PumpAmong ι Ex t n) : ActualReturn ι Ex := by
  obtain ⟨k, -, -, hp, hr, hs⟩ := h
  exact ⟨_, hp, hr, Or.inr hs⟩

/-- The row sums of a positive entrywise power of a realized array are a
cap. -/
theorem rowCap_sum_pow (hP : PowClosed ι Ex) {T : Matrix C C ℂ} (hT : RealizedBy ι Ex T)
    {k : ℕ} (hk : 0 < k) : RowCap ι Ex (fun x => ∑ y, T x y ^ k) := by
  obtain ⟨s, hs, c, rfl⟩ := hT
  obtain ⟨s', hs', c', hc'⟩ := hP s hs k hk
  refine ⟨s', hs', c ^ k * c', fun x => ?_⟩
  have e : ∀ y, ι (s x y) ^ k = c' * ι (s' x y) := fun y => by
    have := congrFun (congrFun hc' x) y
    simpa only [Matrix.of_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul] using this
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, mul_pow, e, map_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  ring

/-- The column sums of a positive entrywise power of a realized array
are a cap. -/
theorem colCap_sum_pow (hP : PowClosed ι Ex) {T : Matrix C C ℂ} (hT : RealizedBy ι Ex T)
    {k : ℕ} (hk : 0 < k) : ColCap ι Ex (fun y => ∑ x, T x y ^ k) := by
  obtain ⟨s, hs, c, rfl⟩ := hT
  obtain ⟨s', hs', c', hc'⟩ := hP s hs k hk
  refine ⟨s', hs', c ^ k * c', fun y => ?_⟩
  have e : ∀ x, ι (s x y) ^ k = c' * ι (s' x y) := fun x => by
    have := congrFun (congrFun hc' x) y
    simpa only [Matrix.of_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul] using this
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, mul_pow, e, map_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

/-- The squared row norms of `X_k` are a cap (Section 26). -/
theorem massUnary_rowCap (hP : PowClosed ι Ex) (hS : SchurClosed ι Ex) {t : Matrix C C K}
    (ht : t ∈ Ex) {k : ℕ} (hk : 0 < k) : RowCap ι Ex (massUnary ι t k) := by
  have h := rowCap_sum_pow hP (hS t ht) hk
  convert h using 2 with i
  simp only [massUnary, sqNorm, Matrix.of_apply, map_pow, Complex.ofReal_sum,
    Complex.ofReal_pow]

/-- The row sums of `G_k^{∘r}` are a cap (Section 26). -/
theorem gramUnary_rowCap (hP : PowClosed ι Ex) (hG : ConjGramClosed ι Ex) {t : Matrix C C K}
    (ht : t ∈ Ex) {k : ℕ} (hk : 0 < k) {r : ℕ} (hr : 0 < r) :
    RowCap ι Ex (gramUnary ι t k r) :=
  rowCap_sum_pow hP (realizedBy_gram_pow hP hG ht hk) hr

/-- The column sums of `A^{∘n}` are a cap. -/
theorem columnUnary_colCap (hP : PowClosed ι Ex) {t : Matrix C C K} (ht : t ∈ Ex) {n : ℕ}
    (hn : 0 < n) : ColCap ι Ex (columnUnary ι t n) := by
  have h := colCap_sum_pow hP (T := t.map ι) ⟨t, ht, 1, by rw [one_smul]⟩ hn
  convert h using 2 with y
  simp only [columnUnary, Matrix.map_apply]

/-- Under the unary tests of the tables of `Ex`, every row cap is flat. -/
theorem RowCap.hasTorsionRatios (hU : RowColTest Ex) {u : C → ℂ} (hu : RowCap ι Ex u) :
    HasTorsionRatios u := by
  obtain ⟨s, hs, c, hc⟩ := hu
  have e : u = fun x => c * ι (∑ y, s x y ^ 1) := funext fun x => by
    simp only [hc, pow_one]
  rw [e]
  exact hasTorsionRatios_smul_map ι (hU s hs 1 one_pos).1 c

/-- Under the unary tests of the tables of `Ex`, every column cap is flat. -/
theorem ColCap.hasTorsionRatios (hU : RowColTest Ex) {u : C → ℂ} (hu : ColCap ι Ex u) :
    HasTorsionRatios u := by
  obtain ⟨s, hs, c, hc⟩ := hu
  have e : u = fun y => c * ι (∑ x, s x y ^ 1) := funext fun y => by
    simp only [hc, pow_one]
  rw [e]
  exact hasTorsionRatios_smul_map ι (hU s hs 1 one_pos).2 c

/-- **The pump extraction of Section 26, mode independent.** Let the caps of the tables of
`Ex` be flat (`RowColTest`), let `Ex` be closed under positive entrywise
powers, the complex Gram and `t ↦ t ∘ t̄`, and let the complex image of
`t ∈ Ex` be constant on the fibres of `cl : C → κ` in both ends. If `t`
has a ratio of infinite order, some `P_k` with `1 ≤ k ≤ card κ` is an
actual pump: a pump realized by `Ex`, as the return `G_k ∘ Ḡ_k`. -/
theorem pumpCandidate_of_nonflat [DecidableEq C] {κ : Type*} [Fintype κ] (cl : C → κ)
    (hU : RowColTest Ex) (hP : PowClosed ι Ex) (hG : ConjGramClosed ι Ex)
    (hS : SchurClosed ι Ex) {t : Matrix C C K} (ht : t ∈ Ex)
    (twin : ∀ x x' y y', cl x = cl x' → cl y = cl y' → ι (t x y) = ι (t x' y'))
    (bad : ¬ HasTorsionRatios (fun p : C × C => t p.1 p.2)) :
    PumpAmong ι Ex t (Fintype.card κ) := by
  have bad' : ¬ HasTorsionRatios (fun p : C × C => ι (t p.1 p.2)) := fun h =>
    bad (hasTorsionRatios_of_comp ι h)
  obtain ⟨k, hk, hkq, hpump⟩ := exists_isPump_of_nonflat_twin (fun x y => ι (t x y)) cl cl twin
    (fun k hk _ => (massUnary_rowCap hP hS ht hk).hasTorsionRatios hU)
    (fun k hk _ r hr _ => (gramUnary_rowCap hP hG ht hk hr).hasTorsionRatios hU)
    (fun n hn => (columnUnary_colCap hP ht hn).hasTorsionRatios hU) bad'
  exact ⟨k, hk, hkq, hpump, realizedBy_pumpCandidate hP hG hS ht hk,
    schurReturn_pumpCandidate hP hG ht hk⟩

/-- An actual return from one nonflat table (Section 26). -/
theorem actualReturn_of_nonflat [DecidableEq C] {κ : Type*} [Fintype κ] (cl : C → κ)
    (hU : RowColTest Ex) (hP : PowClosed ι Ex) (hG : ConjGramClosed ι Ex)
    (hS : SchurClosed ι Ex) {t : Matrix C C K} (ht : t ∈ Ex)
    (twin : ∀ x x' y y', cl x = cl x' → cl y = cl y' → ι (t x y) = ι (t x' y'))
    (bad : ¬ HasTorsionRatios (fun p : C × C => t p.1 p.2)) : ActualReturn ι Ex :=
  (pumpCandidate_of_nonflat cl hU hP hG hS ht twin bad).actual_return

/-- **The finite alternative of Section 26, mode independent.** With
no unary hypothesis: let `Ex` be closed under positive entrywise powers,
the complex Gram and `t ↦ t ∘ t̄`, let the complex image of `t ∈ Ex` be
constant on the fibres of `cl : C → κ` in both ends, and let `e > 0` kill
every torsion ratio of two nonzero entries in one column of `ι ∘ t`. If
`t` has a ratio of infinite order, the alternative `ExtractAlternative`
holds at `e` with the bound `card κ`. -/
theorem extractAlternative_of_nonflat [DecidableEq C] {κ : Type*} [Fintype κ] (cl : C → κ)
    (hP : PowClosed ι Ex) (hG : ConjGramClosed ι Ex) (hS : SchurClosed ι Ex)
    {t : Matrix C C K} (ht : t ∈ Ex)
    (twin : ∀ x x' y y', cl x = cl x' → cl y = cl y' → ι (t x y) = ι (t x' y'))
    {e : ℕ} (he : 0 < e)
    (kill : ∀ x z y, ι (t x y) ≠ 0 → ι (t z y) ≠ 0 → IsOfFinOrder (ι (t x y) / ι (t z y)) →
      (ι (t x y) / ι (t z y)) ^ e = 1)
    (bad : ¬ HasTorsionRatios (fun p : C × C => t p.1 p.2)) :
    ExtractAlternative ι Ex t e (Fintype.card κ) := by
  have bad' : ¬ HasTorsionRatios (fun p : C × C => ι (t p.1 p.2)) := fun h =>
    bad (hasTorsionRatios_of_comp ι h)
  rcases nonflat_unary_or_isPump (fun x y => ι (t x y)) cl cl twin he kill bad' with
    h | h | h | h | ⟨k, hk, hkq, hpump⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨k, hk, hkq, hpump,
      realizedBy_pumpCandidate hP hG hS ht hk, schurReturn_pumpCandidate hP hG ht hk⟩)))

/-- Under the unary tests of the tables of `Ex` the listed unaries of
`ExtractAlternative` are flat, so its last alternative holds. -/
theorem ExtractAlternative.pump_among [DecidableEq C] (hU : RowColTest Ex) (hP : PowClosed ι Ex)
    (hG : ConjGramClosed ι Ex) (hS : SchurClosed ι Ex) {t : Matrix C C K} (ht : t ∈ Ex)
    {e n : ℕ} (he : 0 < e) (h : ExtractAlternative ι Ex t e n) : PumpAmong ι Ex t n := by
  rcases h with ⟨k, hk, -, hno⟩ | ⟨k, hk, -, r, hr, -, hno⟩ | hno | hno | h
  · exact absurd ((massUnary_rowCap hP hS ht hk).hasTorsionRatios hU) hno
  · exact absurd ((gramUnary_rowCap hP hG ht hk hr).hasTorsionRatios hU) hno
  · exact absurd ((columnUnary_colCap hP ht he).hasTorsionRatios hU) hno
  · exact absurd ((columnUnary_colCap hP ht (by omega)).hasTorsionRatios hU) hno
  · exact h

end SymPlGH.FiniteType
