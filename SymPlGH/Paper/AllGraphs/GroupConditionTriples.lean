module

public import SymPlGH.Paper.AllGraphs.TwinnedGadget

@[expose] public section

attribute [local simp] Function.swap

/-!
# The group condition by three rows

For a real Hadamard matrix `H` the group condition of Goldberg, Grohe, Jerrum and
Thurley has three equivalent forms, used in the proof of Theorem 8.8:

* the row half alone: the sets `G(H, l)` of entrywise row products do not depend
  on `l`; the column half then follows, since the rows form a group of which the
  columns are the characters;
* every entrywise product `H_i ∘ H_j ∘ H_x` of three rows is `±` a row; so the
  condition fails exactly when some product of three rows is neither a row nor
  the negative of one;
* `H` is equivalent (permuting rows and columns, changing signs of rows and
  columns) to a matrix with first row and first column of ones in which the
  entrywise product of any two rows is a row.

The column half is obtained by character sums: for columns `a, b, d, y` the
function `ψ(r) = H(r,a) H(r,b) H(r,d) H(r,y)` satisfies `ψ(u) = ψ(r) ψ(t) ψ(o)`
whenever `H_r ∘ H_t ∘ H_o = ± H_u`, and `r ↦ u` is a bijection, so
`Σ_r ψ(r)` is `0` or `± q`; by the Parseval identity some column `y` gives `± q`,
and then the product of the columns `a, b, d` is `±` the column `y`.
-/

namespace SymPlGH.Paper.AllGraphs

open SymPlGH.Paper.Example SymPlGH.Paper.RealHadamard
open scoped BigOperators

variable {q : ℕ}

/-- Every entrywise product `H_i ∘ H_j ∘ H_x` of three rows of `H` is a row of
`H` or the negative of a row. -/
def TripleRowProducts (H : Matrix (Fin q) (Fin q) ℤ) : Prop :=
  ∀ i j x, ∃ y, (fun c => H i c * H j c * H x c) = (fun c => H y c) ∨
    (fun c => H i c * H j c * H x c) = (fun c => -H y c)

/-- A sign: `1` or `-1`. -/
def IsSign (z : ℤ) : Prop := z = 1 ∨ z = -1

theorem IsSign.mul {a b : ℤ} (ha : IsSign a) (hb : IsSign b) : IsSign (a * b) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [IsSign]

theorem IsSign.mul_self {a : ℤ} (ha : IsSign a) : a * a = 1 := by
  rcases ha with rfl | rfl <;> norm_num

theorem isSign_entry {H : Matrix (Fin q) (Fin q) ℤ} (hH : IsRealHadamard H) (a b : Fin q) :
    IsSign (H a b) :=
  hH.entry a b

/-- The products of three rows in signed form: `H_i ∘ H_j ∘ H_x = ε H_y`. -/
theorem TripleRowProducts.exists_sign {H : Matrix (Fin q) (Fin q) ℤ}
    (h : TripleRowProducts H) (i j x : Fin q) :
    ∃ y ε, IsSign ε ∧ ∀ c, H i c * H j c * H x c = ε * H y c := by
  obtain ⟨y, hy | hy⟩ := h i j x
  · exact ⟨y, 1, Or.inl rfl, fun c => by rw [congrFun hy c, one_mul]⟩
  · exact ⟨y, -1, Or.inr rfl, fun c => by rw [congrFun hy c]; ring⟩

theorem tripleRowProducts_of_sign {H : Matrix (Fin q) (Fin q) ℤ}
    (h : ∀ i j x, ∃ y ε, IsSign ε ∧ ∀ c, H i c * H j c * H x c = ε * H y c) :
    TripleRowProducts H := by
  intro i j x
  obtain ⟨y, ε, hε, hy⟩ := h i j x
  refine ⟨y, ?_⟩
  rcases hε with rfl | rfl
  · left; funext c; rw [hy c, one_mul]
  · right; funext c; rw [hy c]; ring

/-! ## Rows -/

section Rows

variable {H : Matrix (Fin q) (Fin q) ℤ}

/-- If every product of three rows is `±` a row, the row half of the group
condition holds. -/
theorem rowProducts_of_tripleRowProducts (hH : IsRealHadamard H)
    (h : TripleRowProducts H) : ∀ l l', rowProducts H l = rowProducts H l' := by
  by_contra hgc
  obtain ⟨i, j, x, hw⟩ := exists_triple_of_not_rowProducts hH hgc
  obtain ⟨y, hy | hy⟩ := h i j x
  · exact (hw y).1 hy
  · exact (hw y).2 hy

/-- Under the row half of the group condition every product of three rows is
`±` a row: `H_i ∘ H_j ∈ G(H, j) = G(H, x)`, so `H_i ∘ H_j = ± H_y ∘ H_x`. -/
theorem tripleRowProducts_of_rowProducts (hH : IsRealHadamard H)
    (hgc : ∀ l l', rowProducts H l = rowProducts H l') : TripleRowProducts H := by
  intro i j x
  have hmem : (fun c => H i c * H j c) ∈ rowProducts H x :=
    hgc j x ▸ ⟨i, Or.inl rfl⟩
  obtain ⟨y, hy | hy⟩ := hmem
  · refine ⟨y, Or.inl (funext fun c => ?_)⟩
    have e : H i c * H j c = H y c * H x c := congrFun hy c
    have hx := hH.mul_self x c
    show H i c * H j c * H x c = H y c
    rw [e, mul_assoc, hx, mul_one]
  · refine ⟨y, Or.inr (funext fun c => ?_)⟩
    have e : H i c * H j c = -(H y c * H x c) := congrFun hy c
    have hx := hH.mul_self x c
    show H i c * H j c * H x c = -H y c
    rw [e]
    linear_combination (-H y c) * hx

/-- The row half of the group condition holds if and only if every product of
three rows is `±` a row. -/
theorem rowProducts_iff_tripleRowProducts (hH : IsRealHadamard H) :
    (∀ l l', rowProducts H l = rowProducts H l') ↔ TripleRowProducts H :=
  ⟨tripleRowProducts_of_rowProducts hH, rowProducts_of_tripleRowProducts hH⟩

end Rows

/-! ## Columns: the characters of the group of rows -/

section Columns

variable {H : Matrix (Fin q) (Fin q) ℤ}

/-- The map `r ↦ u` with `H_r ∘ H_t ∘ H_o = ± H_u` is injective. -/
theorem triple_index_injective (hH : IsRealHadamard H) (t o : Fin q) (u : Fin q → Fin q)
    (ε : Fin q → ℤ) (hε : ∀ r, IsSign (ε r))
    (hu : ∀ r c, H r c * H t c * H o c = ε r * H (u r) c) : Function.Injective u := by
  intro r r' huu
  by_contra hne
  have hpt : ∀ c, H r c * H r' c = ε r * ε r' := fun c => by
    have e1 := hu r c
    have e2 := hu r' c
    rw [← huu] at e2
    have ht := hH.mul_self t c
    have ho := hH.mul_self o c
    have hy := hH.mul_self (u r) c
    linear_combination (H r' c * H t c * H o c) * e1 + (ε r * H (u r) c) * e2 +
      -(H r c * H r' c * H o c * H o c) * ht - (H r c * H r' c) * ho +
      (ε r * ε r') * hy
  have hsum := hH.sum_row r r'
  rw [show (if r = r' then (q : ℤ) else 0) = 0 from by simp [hne], Finset.sum_congr rfl fun c _ => hpt c, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hq : (q : ℤ) ≠ 0 := by exact_mod_cast (Fin.pos r).ne'
  have hs : ε r * ε r' ≠ 0 := by
    rcases hε r with h1 | h1 <;> rcases hε r' with h2 | h2 <;> simp [h1, h2]
  exact mul_ne_zero hq hs hsum

/-- Under the row half of the group condition, for columns `a, b, d, y` the
character sum `Σ_r H(r,a) H(r,b) H(r,d) H(r,y)` is `0`, `q` or `-q`. -/
theorem colFourSum_trichotomy (hH : IsRealHadamard H) (hT : TripleRowProducts H)
    (a b d y : Fin q) :
    fourRowSum H.transpose a b d y = 0 ∨ fourRowSum H.transpose a b d y = q ∨
      fourRowSum H.transpose a b d y = -q := by
  set ψ : Fin q → ℤ := fun r => H r a * H r b * H r d * H r y with hψ
  have hS : fourRowSum H.transpose a b d y = ∑ r, ψ r := rfl
  have hψs : ∀ r, IsSign (ψ r) := fun r =>
    (((isSign_entry hH r a).mul (isSign_entry hH r b)).mul (isSign_entry hH r d)).mul
      (isSign_entry hH r y)
  have hrel : ∀ t, ∑ r, ψ r = (∑ r, ψ r) * (ψ t * ψ a) := by
    intro t
    choose u ε hε hu using fun r => hT.exists_sign r t a
    have hinj := triple_index_injective hH t a u ε hε hu
    have hbij : Function.Bijective u := Finite.injective_iff_bijective.mp hinj
    have hψu : ∀ r, ψ (u r) = ψ r * (ψ t * ψ a) := fun r => by
      have hrow : ∀ c, H (u r) c = ε r * (H r c * H t c * H a c) := fun c => by
        rw [hu r c, ← mul_assoc, (hε r).mul_self, one_mul]
      have h4 : ε r ^ 4 = 1 := by rcases hε r with h | h <;> rw [h] <;> norm_num
      simp only [hψ, hrow]
      linear_combination
        (H r a * H t a * H a a * (H r b * H t b * H a b) * (H r d * H t d * H a d) *
          (H r y * H t y * H a y)) * h4
    calc ∑ r, ψ r = ∑ r, ψ (Equiv.ofBijective u hbij r) :=
          (Equiv.sum_comp (Equiv.ofBijective u hbij) ψ).symm
      _ = ∑ r, ψ r * (ψ t * ψ a) := Finset.sum_congr rfl fun r _ => hψu r
      _ = (∑ r, ψ r) * (ψ t * ψ a) := (Finset.sum_mul _ _ _).symm
  rw [hS]
  by_cases hall : ∀ t, ψ t = ψ a
  · right
    rw [Finset.sum_congr rfl fun t _ => hall t, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rcases hψs a with h | h <;> rw [h] <;> simp
  · left
    push Not at hall
    obtain ⟨t, ht⟩ := hall
    have hneg : ψ t * ψ a = -1 := by
      rcases hψs t with h1 | h1 <;> rcases hψs a with h2 | h2 <;> simp_all
    have := hrel t
    rw [hneg] at this
    linarith

/-- Under the row half of the group condition every product of three columns
is `±` a column. -/
theorem tripleRowProducts_transpose (hH : IsRealHadamard H) (hT : TripleRowProducts H) :
    TripleRowProducts H.transpose := by
  have hHT := isRealHadamard_transpose hH
  intro a b d
  have hpars := sum_fourRowSum_sq hHT a b d
  have hex : ∃ y, fourRowSum H.transpose a b d y ≠ 0 := by
    by_contra hz
    push Not at hz
    simp only [hz, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero] at hpars
    have hq : (q : ℤ) ≠ 0 := by exact_mod_cast (Fin.pos a).ne'
    exact pow_ne_zero 2 hq hpars.symm
  obtain ⟨y, hy⟩ := hex
  refine ⟨y, eq_row_of_fourRowSum hHT a b d y ?_⟩
  rcases colFourSum_trichotomy hH hT a b d y with h | h | h
  · exact absurd h hy
  · exact Or.inl h
  · exact Or.inr h

/-- The row half of the group condition implies the column half: the rows form
a group of which the columns are the characters. -/
theorem rowProducts_transpose_of_rowProducts (hH : IsRealHadamard H)
    (hgc : ∀ l l', rowProducts H l = rowProducts H l') :
    ∀ l l', rowProducts H.transpose l = rowProducts H.transpose l' :=
  rowProducts_of_tripleRowProducts (isRealHadamard_transpose hH)
    (tripleRowProducts_transpose hH (tripleRowProducts_of_rowProducts hH hgc))

end Columns

/-! ## The group condition -/

section Condition

variable {H : Matrix (Fin q) (Fin q) ℤ}

/-- For a real Hadamard matrix the group condition is its row half. -/
theorem groupCondition_iff_rowProducts (hH : IsRealHadamard H) :
    GroupCondition H ↔ ∀ l l', rowProducts H l = rowProducts H l' :=
  ⟨fun h => h.1, fun h => ⟨h, rowProducts_transpose_of_rowProducts hH h⟩⟩

/-- For a real Hadamard matrix the group condition is its column half. -/
theorem groupCondition_iff_colProducts (hH : IsRealHadamard H) :
    GroupCondition H ↔ ∀ l l', rowProducts H.transpose l = rowProducts H.transpose l' := by
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  have := rowProducts_transpose_of_rowProducts (isRealHadamard_transpose hH) h
  rwa [Matrix.transpose_transpose] at this

/-- For a real Hadamard matrix the group condition holds if and only if every
entrywise product of three rows is a row or the negative of a row. -/
theorem groupCondition_iff_tripleRowProducts (hH : IsRealHadamard H) :
    GroupCondition H ↔ TripleRowProducts H :=
  (groupCondition_iff_rowProducts hH).trans (rowProducts_iff_tripleRowProducts hH)

/-- The group condition by three rows: a real Hadamard matrix fails the group
condition if and only if some entrywise product `H_i ∘ H_j ∘ H_x` of three rows
is neither a row nor the negative of a row. -/
theorem not_groupCondition_iff (hH : IsRealHadamard H) :
    ¬ GroupCondition H ↔ ∃ i j x, ∀ y, (fun c => H i c * H j c * H x c) ≠ (fun c => H y c) ∧
      (fun c => H i c * H j c * H x c) ≠ (fun c => -H y c) := by
  rw [groupCondition_iff_tripleRowProducts hH]
  constructor
  · intro h
    by_contra hall
    push Not at hall
    apply h
    intro i j x
    obtain ⟨y, hy⟩ := hall i j x
    by_cases h1 : (fun c => H i c * H j c * H x c) = (fun c => H y c)
    · exact ⟨y, Or.inl h1⟩
    · exact ⟨y, Or.inr (hy h1)⟩
  · rintro ⟨i, j, x, hw⟩ h
    obtain ⟨y, hy | hy⟩ := h i j x
    · exact (hw y).1 hy
    · exact (hw y).2 hy

end Condition

/-! ## Equivalent matrices -/

section Equivalence

/-- `N` is equivalent to `H`: it arises from `H` by permuting rows and columns
and multiplying rows and columns by signs,
`N(r, c) = s(r) t(c) H(σ r, τ c)`. -/
def HadamardEquivalent (H N : Matrix (Fin q) (Fin q) ℤ) : Prop :=
  ∃ (σ τ : Equiv.Perm (Fin q)) (s t : Fin q → ℤ), (∀ r, IsSign (s r)) ∧
    (∀ c, IsSign (t c)) ∧ ∀ r c, N r c = s r * t c * H (σ r) (τ c)

theorem HadamardEquivalent.refl (H : Matrix (Fin q) (Fin q) ℤ) : HadamardEquivalent H H :=
  ⟨1, 1, fun _ => 1, fun _ => 1, fun _ => Or.inl rfl, fun _ => Or.inl rfl,
    fun r c => by simp⟩

theorem HadamardEquivalent.symm {H N : Matrix (Fin q) (Fin q) ℤ}
    (h : HadamardEquivalent H N) : HadamardEquivalent N H := by
  obtain ⟨σ, τ, s, t, hs, ht, hN⟩ := h
  refine ⟨σ.symm, τ.symm, fun r => s (σ.symm r), fun c => t (τ.symm c), fun r => hs _,
    fun c => ht _, fun r c => ?_⟩
  have e := hN (σ.symm r) (τ.symm c)
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at e
  have h1 := (hs (σ.symm r)).mul_self
  have h2 := (ht (τ.symm c)).mul_self
  rw [e]
  linear_combination (-(t (τ.symm c) * t (τ.symm c) * H r c)) * h1 - H r c * h2

/-- Every product of three rows being `±` a row is invariant under equivalence. -/
theorem HadamardEquivalent.triple_row_products {H N : Matrix (Fin q) (Fin q) ℤ}
    (h : HadamardEquivalent H N) (hT : TripleRowProducts H) : TripleRowProducts N := by
  obtain ⟨σ, τ, s, t, hs, ht, hN⟩ := h
  refine tripleRowProducts_of_sign fun i j x => ?_
  obtain ⟨y, ε, hε, hy⟩ := hT.exists_sign (σ i) (σ j) (σ x)
  refine ⟨σ.symm y, s i * s j * s x * ε * s (σ.symm y),
    ((((hs i).mul (hs j)).mul (hs x)).mul hε).mul (hs _), fun c => ?_⟩
  have hA := hy (τ c)
  have ht2 := (ht c).mul_self
  have hs2 := (hs (σ.symm y)).mul_self
  rw [hN, hN, hN, hN, Equiv.apply_symm_apply]
  linear_combination (s i * s j * s x * t c ^ 3) * hA +
    (s i * s j * s x * ε * H y (τ c) * t c) * ht2 -
    (s i * s j * s x * ε * H y (τ c) * t c) * hs2

/-- The group condition in normalised form: a real Hadamard matrix of positive
order satisfies the group condition if and only if it is equivalent to a matrix
whose first row and first column are all ones and in which the entrywise product
of any two rows is a row. -/
theorem groupCondition_iff_exists_normalized [NeZero q] {H : Matrix (Fin q) (Fin q) ℤ}
    (hH : IsRealHadamard H) :
    (∃ N : Matrix (Fin q) (Fin q) ℤ, HadamardEquivalent H N ∧ (∀ c, N 0 c = 1) ∧
        (∀ r, N r 0 = 1) ∧ ∀ i j, ∃ k, (fun c => N i c * N j c) = (fun c => N k c)) ↔
      GroupCondition H := by
  rw [groupCondition_iff_tripleRowProducts hH]
  constructor
  · rintro ⟨N, hE, -, -, hmul⟩
    refine hE.symm.triple_row_products fun i j x => ?_
    obtain ⟨k, hk⟩ := hmul i j
    obtain ⟨l, hl⟩ := hmul k x
    refine ⟨l, Or.inl (funext fun c => ?_)⟩
    have e1 : N i c * N j c = N k c := congrFun hk c
    have e2 : N k c * N x c = N l c := congrFun hl c
    show N i c * N j c * N x c = N l c
    rw [e1, e2]
  · intro hT
    let N : Matrix (Fin q) (Fin q) ℤ := fun r c => H r 0 * (H 0 c * H 0 0) * H r c
    have hE : HadamardEquivalent H N :=
      ⟨1, 1, fun r => H r 0, fun c => H 0 c * H 0 0, fun r => isSign_entry hH r 0,
        fun c => (isSign_entry hH 0 c).mul (isSign_entry hH 0 0), fun r c => rfl⟩
    have hrow : ∀ c, N 0 c = 1 := fun c => by
      have h1 := hH.mul_self 0 0
      have h2 := hH.mul_self 0 c
      show H 0 0 * (H 0 c * H 0 0) * H 0 c = 1
      linear_combination (H 0 c * H 0 c) * h1 + h2
    have hcol : ∀ r, N r 0 = 1 := fun r => by
      have h1 := hH.mul_self 0 0
      have h2 := hH.mul_self r 0
      show H r 0 * (H 0 0 * H 0 0) * H r 0 = 1
      linear_combination (H r 0 * H r 0) * h1 + h2
    have hTN := hE.triple_row_products hT
    refine ⟨N, hE, hrow, hcol, fun i j => ?_⟩
    obtain ⟨k, ε, hε, hk⟩ := hTN.exists_sign i j 0
    have hk0 := hk 0
    simp only [hcol] at hk0
    have hε1 : ε = 1 := by linarith
    refine ⟨k, funext fun c => ?_⟩
    have := hk c
    rw [hrow c, mul_one, hε1, one_mul] at this
    exact this

end Equivalence

end SymPlGH.Paper.AllGraphs
