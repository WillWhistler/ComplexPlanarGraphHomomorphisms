module

public import SymPlGH.Paper.MomentLawsPrinted

/-!
# The support of a moment, its two-power part and its odd part
(Lemmas 10.2, 10.5, 10.6)

In the setting of Theorem 10.1 (`TwinnedHadamardBlock.momentLaws`), with the
moments `μ_d` of the choice `T` (`TwinnedHadamardBlock.sideMoment`) indexed by
pairs `(α, x)` through `row` on the left and `column` on the right:

* `momentSupport_product`: Lemma 10.2, the support of a moment is a product
  `U × V` with `U` a coset of a subgroup of `Ξ` (of `Ξ^` on the right).
* `moment_twoPart`: Lemma 10.5. For `x ∈ V` and `α, α' ∈ U`, the entries have
  equal `N_odd`th powers: the two-power part of the quotient of the moment by
  one of its nonzero entries depends on `x` only.
* `moment_oddPart`: Lemma 10.6. For `α ∈ U` and `x, x' ∈ V`, the entries have
  equal `2^t`th powers: the odd part of that quotient depends on `α` only.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.TwinnedHadamardBlock

open PlanarCounting.Statement
open SymPlGH SymPlGH.TwoSorted SymPlGH SymPlGH.FiniteType
open SymPlGH.TwoSorted.TwinPhaseCompletionData (CosetSupport)
open scoped Classical Matrix BigOperators

variable {l r : ℕ} {Ψ : Fin l → Fin r → Qbar} {T : TwinnedHadamardBlock Ψ}

private theorem moment_pow_eq {N : ℕ} (C : T.Completion N) (side : Bool) (d k : ℕ)
    (i j : Fin T.order)
    (h : C.data.normalizedMomentAt side d i ^ k = C.data.normalizedMomentAt side d j ^ k) :
    T.sideMoment (if side then 1 else 0) i d ^ k = T.sideMoment (if side then 1 else 0) j d ^ k := by
  rw [C.moment_eq, C.moment_eq, ← map_pow, ← map_pow, mul_pow, mul_pow, h]

private theorem cosetSupport_moment {N : ℕ} (C : T.Completion N) (side : Bool) (d : ℕ) {m : ℕ}
    {J : Type} [CommGroup J] (e : Fin m ≃ J) (idx : Fin m → Fin T.order)
    (h : CosetSupport e (fun a => C.data.normalizedMomentAt side d (idx a))) :
    CosetSupport e (fun a => T.sideMoment (if side then 1 else 0) (idx a) d) := by
  rcases h with zero | ⟨a₀, H, hH⟩
  · exact .inl fun a => by
      by_contra hne; exact (C.moment_ne_zero_iff side d _).1 hne (zero a)
  · exact .inr ⟨a₀, H, fun a => (C.moment_ne_zero_iff side d _).trans (hH a)⟩

variable (ft : FiniteTypeBlock (Matrix.of Ψ)) {N : ℕ} (hN : T.IsPeriod N)
    {oddPeriod t : ℕ} (oddPeriodOdd : Odd oddPeriod) (period : N = oddPeriod * 2 ^ t)
    {m n : ℕ} (χ : Matrix (Fin m) (Fin m) Qbar) (Cm : Matrix (Fin n) (Fin n) Qbar)
    (row column : Fin T.order ≃ Fin m × Fin n) {G : Type} [CommGroup G] [Fintype G]
    (oddRows : Fin m ≃ G) (oddColumns : Fin m ≃ (G →* ℂˣ)) (oddG : Odd (Nat.card G))
    (read : ∀ i j, SymPlGH.Bridge.qbarComplexEmbedding (χ i j) = (oddColumns j (oddRows i) : ℂ))
    (outerRoots : ∀ i j, χ i j ^ oddPeriod = 1)
    (hadC : IsButsonHadamard Cm) (innerRoots : ∀ i j, Cm i j ^ (2 ^ t : ℕ) = 1)
    (tensor : ∀ i j, T.core i j = χ (row i).1 (column j).1 * Cm (row i).2 (column j).2)

include ft hN oddPeriodOdd period read outerRoots hadC innerRoots tensor oddG

/-- **Lemma 10.2, the support of a moment.** In the setting of Theorem 10.1, the
support of every moment is a product: `(α, x)` is in the support exactly when
`α` is in the projection `U` and `x` is in the projection `V`; and `U` is a
coset of a subgroup of `Ξ` on the left (of `Ξ^` on the right): for every `x`
the support of `α ↦ μ_{(α,x)}(d)` is empty or such a coset. -/
theorem momentSupport_product (side : Bool) (d : ℕ) :
    (∀ a b, T.sideMoment (if side then 1 else 0) ((if side then column else row).symm (a, b)) d ≠ 0 ↔
      (∃ y, T.sideMoment (if side then 1 else 0) ((if side then column else row).symm (a, y)) d ≠ 0) ∧
      (∃ x, T.sideMoment (if side then 1 else 0) ((if side then column else row).symm (x, b)) d ≠ 0)) ∧
    (side = false → ∀ b, CosetSupport oddRows fun a => T.sideMoment 0 (row.symm (a, b)) d) ∧
    (side = true → ∀ b, CosetSupport oddColumns fun a => T.sideMoment 1 (column.symm (a, b)) d) := by
  obtain ⟨C, A, Cf, -, -, laws⟩ := exists_momentLaws ft hN oddPeriodOdd period χ Cm row column
    oddRows oddColumns oddG read outerRoots hadC innerRoots tensor
  refine ⟨fun a b => ?_, fun hs b => ?_, fun hs b => ?_⟩
  · simp only [C.moment_ne_zero_iff]
    exact laws.rectangle side d a b
  · subst hs
    exact cosetSupport_moment C false d oddRows _ (laws.leftCoset d b)
  · subst hs
    exact cosetSupport_moment C true d oddColumns _ (laws.rightCoset d b)

/-- **Lemma 10.5, the two-power part sees only `x`.** In the setting of Theorem
10.1, for `x` in the support and `α, α'` in the support the entries
`μ_{(α,x)}(d)` and `μ_{(α',x)}(d)` have equal `N_odd`th powers: their quotient,
an `N`th root of unity, has trivial two-power part, so the two-power part of the
quotient of the moment by one of its nonzero entries depends on `x` only. -/
theorem moment_twoPart (side : Bool) (d : ℕ) (b : Fin n) (a a' : Fin m)
    (ha : T.sideMoment (if side then 1 else 0) ((if side then column else row).symm (a, b)) d ≠ 0)
    (ha' : T.sideMoment (if side then 1 else 0) ((if side then column else row).symm (a', b)) d ≠ 0) :
    T.sideMoment (if side then 1 else 0) ((if side then column else row).symm (a, b)) d ^ oddPeriod =
      T.sideMoment (if side then 1 else 0) ((if side then column else row).symm (a', b)) d ^
        oddPeriod := by
  obtain ⟨C, A, Cf, -, -, laws⟩ := exists_momentLaws ft hN oddPeriodOdd period χ Cm row column
    oddRows oddColumns oddG read outerRoots hadC innerRoots tensor
  exact moment_pow_eq C side d _ _ _ (laws.twoPart side d b a a'
    ((C.moment_ne_zero_iff side d _).1 ha) ((C.moment_ne_zero_iff side d _).1 ha'))

/-- **Lemma 10.6, the odd part sees only `α`.** In the setting of Theorem 10.1,
for `α` in the support and `x, x'` in the support the entries `μ_{(α,x)}(d)` and
`μ_{(α,x')}(d)` have equal `2^t`th powers: their quotient has trivial odd part,
so the odd part of the quotient of the moment by one of its nonzero entries
depends on `α` only. This holds on both sides. -/
theorem moment_oddPart (side : Bool) (d : ℕ) (a : Fin m) (b b' : Fin n)
    (hb : T.sideMoment (if side then 1 else 0) ((if side then column else row).symm (a, b)) d ≠ 0)
    (hb' : T.sideMoment (if side then 1 else 0) ((if side then column else row).symm (a, b')) d ≠ 0) :
    T.sideMoment (if side then 1 else 0) ((if side then column else row).symm (a, b)) d ^ (2 ^ t : ℕ) =
      T.sideMoment (if side then 1 else 0) ((if side then column else row).symm (a, b')) d ^
        (2 ^ t : ℕ) := by
  obtain ⟨C, A, Cf, -, -, laws⟩ := exists_momentLaws ft hN oddPeriodOdd period χ Cm row column
    oddRows oddColumns oddG read outerRoots hadC innerRoots tensor
  exact moment_pow_eq C side d _ _ _ (laws.oddPart side d a b b'
    ((C.moment_ne_zero_iff side d _).1 hb) ((C.moment_ne_zero_iff side d _).1 hb'))

end SymPlGH.Paper.TwinnedHadamardBlock
