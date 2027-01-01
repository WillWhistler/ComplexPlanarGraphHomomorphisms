module

public import SymPlGH.Paper.MomentPartsPrinted
public import SymPlGH.Paper.TypeGivesConditionF
public import SymPlGH.Paper.Section9SplittingParts

/-!
# Theorem 10.1 and Lemma 10.5 at the printed objects

Let `Ψ` be a bipartite twinned Hadamard matrix of finite type, with a choice `T`
of its Hadamard factor and phases in which the Hadamard factor is dephased, and
let `N = N_odd 2^t`, with `N_odd` odd, be a period of the choice. By Lemma 9.1
and Theorem 9.2 the Hadamard factor splits as `χ_Ξ ⊗ C`.

* `SymPlGH.Paper.momentProductForm_full`: Theorem 10.1. There is such a
  splitting; and for every splitting of this kind every moment `μ_d` that is not
  zero has the product form `μ_{(α,x)}(d) = c_d g_d(α) f_d(x)`, its support is
  `U × V` with `U` a coset, and for the quotient `w` of `μ_d` by one of its
  nonzero entries the power `w^{N_odd}` depends on `x` only and `w^{2^t}` on `α`
  only on the support.
* `SymPlGH.Structure.Primary.twoPart_of_palette_full`: Lemma 10.5. In the same
  setting the two-power part `w_two(α,x)` (Section 2: the factor of two-power
  order in the unique splitting of a root of unity into a factor of odd order
  and one of two-power order) is the same for all `α ∈ U`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement
open SymPlGH SymPlGH.TwoSorted SymPlGH.FiniteType
open SymPlGH.TwoSorted.TwinPhaseCompletionData (CosetSupport)
open scoped Classical Matrix BigOperators

/-- `u` is **the two-power part** of `ζ` (Section 2): `ζ = o u` with `o` of odd
order and `u` of order a power of two. -/
def IsTwoPowerPart (u ζ : Qbar) : Prop :=
  ∃ o : Qbar, ζ = o * u ∧ (∃ k : ℕ, Odd k ∧ o ^ k = 1) ∧ ∃ s : ℕ, u ^ (2 ^ s) = 1

/-- The two-power part of a number is unique. -/
theorem IsTwoPowerPart.unique {u u' ζ : Qbar} (h : IsTwoPowerPart u ζ)
    (h' : IsTwoPowerPart u' ζ) : u = u' := by
  obtain ⟨o, e, ⟨k, hk, ok⟩, s, us⟩ := h
  obtain ⟨o', e', ⟨k', hk', ok'⟩, s', us'⟩ := h'
  have o0 : o ≠ 0 := fun h0 => by
    rw [h0, zero_pow hk.pos.ne'] at ok
    exact zero_ne_one ok
  have u0' : u' ≠ 0 := fun h0 => by
    rw [h0, zero_pow (by positivity)] at us'
    exact zero_ne_one us'
  have key : o' / o = u / u' := by
    rw [div_eq_div_iff o0 u0', ← e', e]; ring
  set v := u / u'
  have v1 : v ^ (2 ^ (s + s')) = 1 := by
    have a1 : u ^ (2 ^ (s + s')) = 1 := by rw [pow_add, pow_mul, us, one_pow]
    have a2 : u' ^ (2 ^ (s + s')) = 1 := by rw [pow_add, mul_comm, pow_mul, us', one_pow]
    simp only [v, div_pow, a1, a2, div_one]
  have v2 : v ^ (k * k') = 1 := by
    have a1 : o ^ (k * k') = 1 := by rw [pow_mul, ok, one_pow]
    have a2 : o' ^ (k * k') = 1 := by rw [mul_comm, pow_mul, ok', one_pow]
    simp only [v, ← key, div_pow, a1, a2, div_one]
  have cop : Nat.Coprime (2 ^ (s + s')) (k * k') :=
    Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr (hk.mul hk'))
  have : v ^ (2 ^ (s + s')).gcd (k * k') = 1 := pow_gcd_eq_one.mpr ⟨v1, v2⟩
  rw [cop, pow_one] at this
  have := (div_eq_one_iff_eq u0').1 this
  exact this

namespace TwinnedHadamardBlock

variable {l r : ℕ} {Ψ : Fin l → Fin r → Qbar}

/-- **A splitting of the Hadamard factor** of `T` as in Theorem 9.2, at
`N_odd 2^t`: an abelian group `Ξ` of odd order, `n ≥ 1` with `order = |Ξ| n`,
bijections of the rows with `Ξ × [n]` and of the columns with `Ξ^ × [n]` with
`H((α,x),(β,y)) = χ(α,β) C(x,y)`, `χ(α,β) = β(α)` the character table (its
entries `N_odd`th roots of unity), `C` a Hadamard matrix with `2^t`th roots of
unity as entries. -/
def IsSplitting (T : TwinnedHadamardBlock Ψ) (oddPeriod t : ℕ) {m n : ℕ}
    (χ : Matrix (Fin m) (Fin m) Qbar) (Cm : Matrix (Fin n) (Fin n) Qbar)
    (row column : Fin T.order ≃ Fin m × Fin n) {G : Type} [CommGroup G] [Fintype G]
    (oddRows : Fin m ≃ G) (oddColumns : Fin m ≃ (G →* ℂˣ)) : Prop :=
  Odd (Nat.card G) ∧ 0 < n ∧ T.order = Nat.card G * n ∧
    (∀ i j, T.core i j = χ (row i).1 (column j).1 * Cm (row i).2 (column j).2) ∧
    (∀ α β, SymPlGH.Bridge.qbarComplexEmbedding (χ α β) = (oddColumns β (oddRows α) : ℂ)) ∧
    (∀ α β, χ α β ^ oddPeriod = 1) ∧
    IsButsonHadamard Cm ∧ (∀ x y, Cm x y ^ (2 ^ t : ℕ) = 1)

/-- The moment `μ_{(α,x)}(d)` of `T` on a side, read in the coordinates of a
splitting. -/
def momentAtSplit (T : TwinnedHadamardBlock Ψ) {m n : ℕ} (row column : Fin T.order ≃ Fin m × Fin n)
    (side : Bool) (d : ℕ) (a : Fin m) (b : Fin n) : Qbar :=
  T.sideMoment (if side then 1 else 0) ((if side then column else row).symm (a, b)) d

/-- **The conclusions of Theorem 10.1** at a splitting: every moment `μ_d` that
is not zero is `c_d g_d(α) f_d(x)` with `c_d ≠ 0`, `g_d` zero exactly off the
projection `U` of the support, a coset of a subgroup of `Ξ` (of `Ξ^` on the
right), with `N_odd`th roots of unity as values on `U`, `f_d` zero exactly off the
projection `V`, with `2^t`th roots of unity as values on `V`; the support is
`U × V`; and for the quotient `w` of `μ_d` by any of its nonzero entries, on the
support `w^{N_odd}` depends on `x` only and `w^{2^t}` on `α` only. -/
def MomentLawConclusions (T : TwinnedHadamardBlock Ψ) (oddPeriod t : ℕ) {m n : ℕ}
    (row column : Fin T.order ≃ Fin m × Fin n) {G : Type} [CommGroup G]
    (oddRows : Fin m ≃ G) (oddColumns : Fin m ≃ (G →* ℂˣ)) : Prop :=
  ∀ (side : Bool) (d : ℕ), (∃ i, T.sideMoment (if side then 1 else 0) i d ≠ 0) →
    let μ := T.momentAtSplit row column side d
    (∃ (c : Qbar) (g : Fin m → Qbar) (f : Fin n → Qbar), c ≠ 0 ∧
      (∀ a b, μ a b = c * g a * f b) ∧
      (∀ a, g a ≠ 0 ↔ ∃ y, μ a y ≠ 0) ∧ (∀ a, g a ≠ 0 → g a ^ oddPeriod = 1) ∧
      (∀ b, f b ≠ 0 ↔ ∃ x, μ x b ≠ 0) ∧ (∀ b, f b ≠ 0 → f b ^ (2 ^ t : ℕ) = 1) ∧
      (side = false → CosetSupport oddRows g) ∧ (side = true → CosetSupport oddColumns g)) ∧
    (∀ a b, μ a b ≠ 0 ↔ (∃ y, μ a y ≠ 0) ∧ ∃ x, μ x b ≠ 0) ∧
    (∀ a₀ b₀, μ a₀ b₀ ≠ 0 →
      (∀ b a a', μ a b ≠ 0 → μ a' b ≠ 0 →
        (μ a b / μ a₀ b₀) ^ oddPeriod = (μ a' b / μ a₀ b₀) ^ oddPeriod) ∧
      (∀ a b b', μ a b ≠ 0 → μ a b' ≠ 0 →
        (μ a b / μ a₀ b₀) ^ (2 ^ t : ℕ) = (μ a b' / μ a₀ b₀) ^ (2 ^ t : ℕ)))

/-- The product form gives the support and the parts of the quotients. -/
theorem momentLawConclusions_of_productForm (T : TwinnedHadamardBlock Ψ) {oddPeriod t : ℕ}
    {m n : ℕ} (row column : Fin T.order ≃ Fin m × Fin n) {G : Type} [CommGroup G]
    (oddRows : Fin m ≃ G) (oddColumns : Fin m ≃ (G →* ℂˣ))
    (prod : ∀ (side : Bool) (d : ℕ), (∃ i, T.sideMoment (if side then 1 else 0) i d ≠ 0) →
      ∃ (c : Qbar) (g : Fin m → Qbar) (f : Fin n → Qbar), c ≠ 0 ∧
      (∀ a b, T.momentAtSplit row column side d a b = c * g a * f b) ∧
      (∀ a, g a ≠ 0 ↔ ∃ y, T.momentAtSplit row column side d a y ≠ 0) ∧
      (∀ a, g a ≠ 0 → g a ^ oddPeriod = 1) ∧
      (∀ b, f b ≠ 0 ↔ ∃ x, T.momentAtSplit row column side d x b ≠ 0) ∧
      (∀ b, f b ≠ 0 → f b ^ (2 ^ t : ℕ) = 1) ∧
      (side = false → CosetSupport oddRows g) ∧ (side = true → CosetSupport oddColumns g)) :
    T.MomentLawConclusions oddPeriod t row column oddRows oddColumns := by
  intro side d live
  obtain ⟨c, g, f, hc, hprod, hg, hgP, hf, hfQ, cosL, cosR⟩ := prod side d live
  have supp (a : Fin m) (b : Fin n) : T.momentAtSplit row column side d a b ≠ 0 ↔
      g a ≠ 0 ∧ f b ≠ 0 := by
    rw [hprod, mul_ne_zero_iff, mul_ne_zero_iff]
    exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨hc, h.1⟩, h.2⟩⟩
  refine ⟨⟨c, g, f, hc, hprod, hg, hgP, hf, hfQ, cosL, cosR⟩, fun a b => ?_, fun a₀ b₀ h₀ => ?_⟩
  · rw [supp, hg, hf]
  · refine ⟨fun b a a' ha ha' => ?_, fun a b b' hb hb' => ?_⟩
    · have e1 : T.momentAtSplit row column side d a b ^ oddPeriod =
          T.momentAtSplit row column side d a' b ^ oddPeriod := by
        simp only [hprod, mul_pow, hgP a ((supp a b).1 ha).1, hgP a' ((supp a' b).1 ha').1]
      rw [div_pow, div_pow, e1]
    · have e1 : T.momentAtSplit row column side d a b ^ (2 ^ t : ℕ) =
          T.momentAtSplit row column side d a b' ^ (2 ^ t : ℕ) := by
        simp only [hprod, mul_pow, hfQ b ((supp a b).1 hb).2, hfQ b' ((supp a b').1 hb').2]
      rw [div_pow, div_pow, e1]

/-- Every splitting gives the conclusions of Theorem 10.1. -/
theorem momentLawConclusions_of_isSplitting {T : TwinnedHadamardBlock Ψ}
    (ft : FiniteTypeBlock (Matrix.of Ψ)) {N : ℕ} (hN : T.IsPeriod N)
    {oddPeriod t : ℕ} (oddPeriodOdd : Odd oddPeriod) (period : N = oddPeriod * 2 ^ t)
    {m n : ℕ} (χ : Matrix (Fin m) (Fin m) Qbar) (Cm : Matrix (Fin n) (Fin n) Qbar)
    (row column : Fin T.order ≃ Fin m × Fin n) {G : Type} [CommGroup G] [Fintype G]
    (oddRows : Fin m ≃ G) (oddColumns : Fin m ≃ (G →* ℂˣ))
    (split : T.IsSplitting oddPeriod t χ Cm row column oddRows oddColumns) :
    T.MomentLawConclusions oddPeriod t row column oddRows oddColumns := by
  obtain ⟨oddG, -, -, tensor, read, outerRoots, hadC, innerRoots⟩ := split
  exact T.momentLawConclusions_of_productForm row column oddRows oddColumns fun side d live =>
    momentLaws ft hN oddPeriodOdd period χ Cm row column oddRows oddColumns oddG read outerRoots
      hadC innerRoots tensor side d live

/-- A dephased choice at a period `N_odd 2^t` has a splitting (Lemma 9.1 and
Theorem 9.2), whose factor `C` has a row and a column of ones. -/
theorem exists_isSplitting {T : TwinnedHadamardBlock Ψ}
    (ft : FiniteTypeBlock (Matrix.of Ψ)) {N : ℕ} (hN : T.IsPeriod N)
    {oddPeriod t : ℕ} (oddPeriodOdd : Odd oddPeriod) (period : N = oddPeriod * 2 ^ t)
    (firstRow : ∀ j, T.core ⟨0, T.order_pos⟩ j = 1)
    (firstColumn : ∀ i, T.core i ⟨0, T.order_pos⟩ = 1) :
    ∃ (m n : ℕ) (χ : Matrix (Fin m) (Fin m) Qbar) (Cm : Matrix (Fin n) (Fin n) Qbar)
      (row column : Fin T.order ≃ Fin m × Fin n) (G : Type) (_ : CommGroup G) (_ : Fintype G)
      (oddRows : Fin m ≃ G) (oddColumns : Fin m ≃ (G →* ℂˣ)),
      T.IsSplitting oddPeriod t χ Cm row column oddRows oddColumns ∧
      (∀ y, Cm (row ⟨0, T.order_pos⟩).2 y = 1) ∧ (∀ x, Cm x (column ⟨0, T.order_pos⟩).2 = 1) := by
  have tPos : 0 < t := by
    rcases Nat.eq_zero_or_pos t with h | h
    · subst h
      have := hN.even
      rw [period, pow_zero, mul_one] at this
      exact absurd this (Nat.not_even_iff_odd.2 oddPeriodOdd)
    · exact h
  have hF : ConditionF (Matrix.of fun a b => T.core a b) (oddPeriod * 2 ^ t) := by
    rw [← period]; exact T.conditionF_of_finiteTypeBlock ft hN
  obtain ⟨m, n, χ, Cm, row, column, G, iG, fG, oddRows, oddColumns, oddG, nPos, card, tensor,
      read, χroot, hadC, Croot, Crow, Ccol, -, -⟩ :=
    splitting_parts_of_conditionF (fun a b => T.core a b) T.order_pos T.core_hadamard oddPeriod t
      oddPeriodOdd tPos (fun i j => by rw [← period]; exact hN.core_pow i j)
      ⟨0, T.order_pos⟩ ⟨0, T.order_pos⟩ firstRow firstColumn hF
  exact ⟨m, n, χ, Cm, row, column, G, iG, fG, oddRows, oddColumns,
    ⟨oddG, nPos, card, tensor, read, χroot, hadC, Croot⟩, Crow, Ccol⟩

end TwinnedHadamardBlock

/-- **Theorem 10.1, the laws of a moment.** Let `Ψ` be a bipartite twinned
Hadamard matrix of finite type, with a choice `T` of its Hadamard factor and
phases in which the Hadamard factor is dephased (its first row and first column
consist of ones), and let `N = N_odd 2^t`, with `N_odd` odd, be a period of the
choice. Then the Hadamard factor splits as `χ_Ξ ⊗ C` (Lemma 9.1 and Theorem
9.2), and for every such splitting, every moment `μ_d` that is not zero has
support `U × V` with `U` a coset of a subgroup of `Ξ` (of `Ξ^` on the right); for
the quotient `w` of `μ_d` by one of its nonzero entries, on the support
`w^{N_odd}` depends on `x` only and `w^{2^t}` on `α` only; and
`μ_{(α,x)}(d) = c_d g_d(α) f_d(x)`, with `c_d ≠ 0`, `g_d` zero outside `U` with
`N_odd`th roots of unity as values on `U`, and `f_d` zero outside `V` with
`2^t`th roots of unity as values on `V`. -/
theorem momentProductForm_full {l r : ℕ} {Ψ : Fin l → Fin r → Qbar}
    (T : TwinnedHadamardBlock Ψ) (ft : FiniteTypeBlock (Matrix.of Ψ))
    (firstRow : ∀ j, T.core ⟨0, T.order_pos⟩ j = 1)
    (firstColumn : ∀ i, T.core i ⟨0, T.order_pos⟩ = 1)
    {N : ℕ} (hN : T.IsPeriod N) {oddPeriod t : ℕ} (oddPeriodOdd : Odd oddPeriod)
    (period : N = oddPeriod * 2 ^ t) :
    (∃ (m n : ℕ) (χ : Matrix (Fin m) (Fin m) Qbar) (Cm : Matrix (Fin n) (Fin n) Qbar)
      (row column : Fin T.order ≃ Fin m × Fin n) (G : Type) (_ : CommGroup G) (_ : Fintype G)
      (oddRows : Fin m ≃ G) (oddColumns : Fin m ≃ (G →* ℂˣ)),
      T.IsSplitting oddPeriod t χ Cm row column oddRows oddColumns ∧
      (∀ y, Cm (row ⟨0, T.order_pos⟩).2 y = 1) ∧ (∀ x, Cm x (column ⟨0, T.order_pos⟩).2 = 1)) ∧
    ∀ (m n : ℕ) (χ : Matrix (Fin m) (Fin m) Qbar) (Cm : Matrix (Fin n) (Fin n) Qbar)
      (row column : Fin T.order ≃ Fin m × Fin n) (G : Type) [CommGroup G] [Fintype G]
      (oddRows : Fin m ≃ G) (oddColumns : Fin m ≃ (G →* ℂˣ)),
      T.IsSplitting oddPeriod t χ Cm row column oddRows oddColumns →
      T.MomentLawConclusions oddPeriod t row column oddRows oddColumns :=
  ⟨TwinnedHadamardBlock.exists_isSplitting ft hN oddPeriodOdd period firstRow firstColumn,
    fun _ _ χ Cm row column _ _ _ oddRows oddColumns split =>
      TwinnedHadamardBlock.momentLawConclusions_of_isSplitting ft hN oddPeriodOdd period χ Cm
        row column oddRows oddColumns split⟩

/-- **Theorem 10.1 (the laws of a moment).** The printed statement: `momentProductForm_full`. -/
alias momentProductForm := momentProductForm_full

end SymPlGH.Paper

namespace SymPlGH.Structure.Primary

open SymPlGH.Paper SymPlGH.Paper.TwinnedHadamardBlock
open PlanarCounting.Statement SymPlGH.FiniteType

/-- **Lemma 10.5, the two-power part sees only `x`.** In the setting of Theorem
10.1 (`momentProductForm_full`), for every splitting of the dephased Hadamard
factor, every moment `μ_d` that is not zero, with support `U × V`, and the
quotient `w` of `μ_d` by one of its nonzero entries: for `x ∈ V` the two-power
part `w_two(α,x)` exists and is the same for all `α ∈ U`. -/
theorem twoPart_of_palette_full {l r : ℕ} {Ψ : Fin l → Fin r → Qbar}
    (T : TwinnedHadamardBlock Ψ) (ft : FiniteTypeBlock (Matrix.of Ψ))
    (firstRow : ∀ j, T.core ⟨0, T.order_pos⟩ j = 1)
    (firstColumn : ∀ i, T.core i ⟨0, T.order_pos⟩ = 1)
    {N : ℕ} (hN : T.IsPeriod N) {oddPeriod t : ℕ} (oddPeriodOdd : Odd oddPeriod)
    (period : N = oddPeriod * 2 ^ t) :
    (∃ (m n : ℕ) (χ : Matrix (Fin m) (Fin m) Qbar) (Cm : Matrix (Fin n) (Fin n) Qbar)
      (row column : Fin T.order ≃ Fin m × Fin n) (G : Type) (_ : CommGroup G) (_ : Fintype G)
      (oddRows : Fin m ≃ G) (oddColumns : Fin m ≃ (G →* ℂˣ)),
      T.IsSplitting oddPeriod t χ Cm row column oddRows oddColumns) ∧
    ∀ (m n : ℕ) (χ : Matrix (Fin m) (Fin m) Qbar) (Cm : Matrix (Fin n) (Fin n) Qbar)
      (row column : Fin T.order ≃ Fin m × Fin n) (G : Type) [CommGroup G] [Fintype G]
      (oddRows : Fin m ≃ G) (oddColumns : Fin m ≃ (G →* ℂˣ)),
      T.IsSplitting oddPeriod t χ Cm row column oddRows oddColumns →
      ∀ (side : Bool) (d : ℕ) (a₀ : Fin m) (b₀ : Fin n),
        T.momentAtSplit row column side d a₀ b₀ ≠ 0 →
        ∀ b, (∃ x, T.momentAtSplit row column side d x b ≠ 0) →
          ∃ u : Qbar, ∀ a, (∃ y, T.momentAtSplit row column side d a y ≠ 0) →
            IsTwoPowerPart u (T.momentAtSplit row column side d a b /
              T.momentAtSplit row column side d a₀ b₀) ∧
            ∀ u', IsTwoPowerPart u' (T.momentAtSplit row column side d a b /
              T.momentAtSplit row column side d a₀ b₀) → u' = u := by
  refine ⟨?_, fun m n χ Cm row column G _ _ oddRows oddColumns split side d a₀ b₀ h₀ b hb => ?_⟩
  · obtain ⟨m, n, χ, Cm, row, column, G, iG, fG, oddRows, oddColumns, split, -, -⟩ :=
      exists_isSplitting ft hN oddPeriodOdd period firstRow firstColumn
    exact ⟨m, n, χ, Cm, row, column, G, iG, fG, oddRows, oddColumns, split⟩
  obtain ⟨⟨c, g, f, hc, hprod, hg, hgP, hf, hfQ, -, -⟩, supp, -⟩ :=
    momentLawConclusions_of_isSplitting ft hN oddPeriodOdd period χ Cm row column oddRows
      oddColumns split side d ⟨_, h₀⟩
  have hprod' : ∀ a b, T.momentAtSplit row column side d a b = c * g a * f b := hprod
  have s₀ := h₀
  rw [hprod', mul_ne_zero_iff, mul_ne_zero_iff] at s₀
  obtain ⟨⟨-, g₀⟩, f₀⟩ := s₀
  have fb : f b ≠ 0 := (hf b).2 hb
  refine ⟨f b / f b₀, fun a ha => ?_⟩
  have ga : g a ≠ 0 := (hg a).2 ha
  have part : IsTwoPowerPart (f b / f b₀) (T.momentAtSplit row column side d a b /
      T.momentAtSplit row column side d a₀ b₀) := by
    refine ⟨g a / g a₀, ?_, ⟨oddPeriod, oddPeriodOdd, ?_⟩, t, ?_⟩
    · rw [hprod', hprod']; field_simp
    · rw [div_pow, hgP a ga, hgP a₀ g₀, div_one]
    · rw [div_pow, hfQ b fb, hfQ b₀ f₀, div_one]
  exact ⟨part, fun u' h' => h'.unique part⟩

/-- **Lemma 10.5 (the two-power part sees only x).** The printed statement: `twoPart_of_palette_full`. -/
alias twoPart_of_palette := twoPart_of_palette_full

end SymPlGH.Structure.Primary
