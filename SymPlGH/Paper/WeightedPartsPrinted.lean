module

public import SymPlGH.Paper.GadgetsConjugate
public import SymPlGH.Paper.QuadraticPhaseType
public import SymPlGH.Paper.ReductionValuePrinted
public import SymPlGH.Paper.Statement.LiftTransport

/-!
# The two-power part `𝒲` of `Ψ` as a weighted Hadamard matrix

The two-power part `𝒲` of a bipartite twinned Hadamard matrix in the setting of
Section 11 has the matrix `C`, of order `n`, with `2^t`th roots of unity as entries,
the period `2^t`, and at each side `s` and degree class `r` modulo `2^t` the weights
`f_{d₁} ⋯ f_{d_k}`, `k ≥ 0`, with `d₁ + ⋯ + d_k ≡ r` (`f` on the left, `f'` on the
right). It is a weighted Hadamard matrix (`twoPart`): its weights are finite in
number, since their values are `0` and `2^t`th roots of unity, the constant `1` is a
weight at the degree `0`, and the conjugate of a weight at `r` is a weight at `-r`.

A weighted Hadamard matrix has *finite type* (`WeightedHadamard.FiniteType`) if at
every boundary (the sides and the degrees modulo the period of the terminals) the
values of its gadgets lie on finitely many lines. The gadgets are those whose edges
join the two sides; a gadget with an edge inside one side has the value zero, which
lies on every line.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement
open scoped BigOperators Classical

/-- **Finite type of a weighted Hadamard matrix**: at every boundary, given by the
sides and the degrees modulo the period of the terminals, the values of its gadgets
lie on finitely many lines. -/
def WeightedHadamard.FiniteType {n ℓ : ℕ} (W : WeightedHadamard n ℓ) : Prop :=
  ∀ (k : ℕ) (word : Fin k → Fin 2) (deg : Fin k → ZMod ℓ),
    ((fun T => Submodule.span ℂ {T}) ''
      {T | ∃ Γ : WeightedGadget W k, (∀ e, Γ.side (Γ.graph.src e) ≠ Γ.side (Γ.graph.dst e)) ∧
        (∀ i, Γ.side (.inl i) = word i) ∧ (∀ i, ((vertexDegree Γ.graph (.inl i) : ℕ) : ZMod ℓ) = deg i) ∧
        T = Γ.value}).Finite

/-- The weight of a list of degrees on the side `s`: the product of the functions
`f s d`, read in `ℂ`. -/
def wordWeight {n : ℕ} (f : Fin 2 → ℕ → Fin n → Qbar) (s : Fin 2) (ds : List ℕ) : Fin n → ℂ :=
  fun x => SymPlGH.Bridge.qbarComplexEmbedding ((ds.map fun d => f s d x).prod)

theorem prod_root {n : ℕ} (f : Fin 2 → ℕ → Fin n → Qbar) {N : ℕ}
    (root : ∀ s d x, f s d x = 0 ∨ f s d x ^ N = 1) (s : Fin 2) (ds : List ℕ) (x : Fin n) :
    (ds.map fun d => f s d x).prod = 0 ∨ (ds.map fun d => f s d x).prod ^ N = 1 := by
  induction ds with
  | nil => right; simp
  | cons d ds ih =>
    simp only [List.map_cons, List.prod_cons]
    rcases root s d x with h | h
    · left; rw [h, zero_mul]
    rcases ih with h' | h'
    · left; rw [h', mul_zero]
    · right; rw [mul_pow, h, h', one_mul]

/-- **The two-power part `𝒲`**: the matrix `C`, the period `2^t`, and at each side
and degree class the products of the functions `f s d` whose degrees add up to the
class. -/
def twoPart {n : ℕ} (Cm : Matrix (Fin n) (Fin n) Qbar) {t : ℕ} (ht : 0 < t)
    (hadC : IsButsonHadamard Cm) (innerRoots : ∀ x y, Cm x y ^ (2 ^ t : ℕ) = 1)
    (f : Fin 2 → ℕ → Fin n → Qbar) (root : ∀ s d x, f s d x = 0 ∨ f s d x ^ (2 ^ t : ℕ) = 1) :
    WeightedHadamard n (2 ^ t) where
  core := Cm.map SymPlGH.Bridge.qbarComplexEmbedding
  core_pow a b := by rw [Matrix.map_apply, ← map_pow, innerRoots, map_one]
  core_orthogonal a b := by
    have h := congrFun (congrFun (IsButsonHadamard.map SymPlGH.Bridge.qbarComplexEmbedding hadC) a) b
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  period_pos := by positivity
  period_even := (Nat.even_pow.mpr ⟨even_two, ht.ne'⟩)
  weights s r := {w | ∃ ds : List ℕ, ((ds.sum : ℕ) : ZMod (2 ^ t)) = r ∧ w = wordWeight f s ds}
  weights_finite s r := by
    refine (SymPlGH.Paper.QuadraticPhase.finite_rootValued (H := Fin n) (2 ^ t) (by positivity)).subset ?_
    rintro _ ⟨ds, -, rfl⟩ x
    rcases prod_root f root s ds x with h | h
    · left; simp [wordWeight, h]
    · right; simp only [wordWeight]; rw [← map_pow, pow_mul', h, one_pow, map_one]
  one_mem s := ⟨[], by simp, by funext x; simp [wordWeight]⟩
  star_mem s r w := by
    rintro ⟨ds, hr, rfl⟩
    refine ⟨(List.replicate (2 ^ t - 1) ds).flatten, ?_, ?_⟩
    · rw [← hr]
      simp only [List.sum_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul, Nat.cast_mul]
      have : ((2 ^ t - 1 : ℕ) : ZMod (2 ^ t)) = -1 := by
        rw [Nat.cast_sub Nat.one_le_two_pow, ZMod.natCast_self, Nat.cast_one, zero_sub]
      rw [this, neg_one_mul]
    · funext x
      have e : ((List.replicate (2 ^ t - 1) ds).flatten.map fun d => f s d x).prod =
          (ds.map fun d => f s d x).prod ^ (2 ^ t - 1) := by
        rw [List.map_flatten, List.prod_flatten, List.map_replicate, List.map_replicate,
          List.prod_replicate]
      simp only [wordWeight, e, map_pow]
      rcases prod_root f root s ds x with h | h
      · rw [h, map_zero, star_zero, zero_pow (by have := Nat.one_lt_two_pow ht.ne'; omega)]
      · exact SymPlGH.GHStatement.finiteOrderPhase_conjugate_eq_power _ (2 ^ t) (by positivity)
          (by rw [← map_pow, h, map_one])

end SymPlGH.Paper
