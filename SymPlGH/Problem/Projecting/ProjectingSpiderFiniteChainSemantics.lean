module

public import SymPlGH.Problem.Projecting.ProjectingSpiderFiniteChainReindex
public import Mathlib.Data.List.OfFn

/-!
# Finite triangle-chain partition function

The local chain is a sum over colours of its internal vertices. Its
last-triangle recurrence is proved for an arbitrary ternary kernel and
unary weight over a commutative semiring.
-/

@[expose] public section

namespace SymPlGH.ProjectingSpider

open scoped BigOperators

variable {A K : Type}

/-- The unary is on the sole output for a chain with no triangles,
and on its first internal vertex otherwise. -/
def finiteChainUnary (u : A → K) (n : ℕ)
    (outer : Fin (n + 1) → A) (inner : Fin n → A) : K :=
  if h : n = 0 then u (outer ⟨0, by omega⟩)
  else u (inner ⟨0, by omega⟩)

/-- The weight of a finite triangle chain: the unary weights times the product of the triangle
    tables along the chain. -/
def finiteChainWeight [CommMonoid K] (T : A → A → A → K)
    (u : A → K) (n : ℕ)
    (outer : Fin (n + 1) → A) (inner : Fin n → A) : K :=
  finiteChainUnary u n outer inner *
    ∏ t : Fin n, chainRow T n outer inner t

/-- The value of a chain with `n` triangles and `n + 1` outputs. -/
def finiteChainSum [Fintype A] [CommSemiring K]
    (T : A → A → A → K)
    (u : A → K) (n : ℕ)
    (outer : Fin (n + 1) → A) : K :=
  ∑ inner : Fin n → A, finiteChainWeight T u n outer inner

/-- The outputs preceding the last one, read backwards for the
recursive chain convention. -/
def chainReverseInitial (n : ℕ)
    (outer : Fin (n + 1) → A) : List A :=
  (List.ofFn (fun t : Fin n => outer t.castSucc)).reverse

/-- The reverse initial colours of an extended chain prepend the new outer colour. -/
theorem chainReverseInitial_snoc (n : ℕ)
    (outer : Fin (n + 2) → A) (final : A) :
    chainReverseInitial (n + 1) outer =
      outer (Fin.last n).castSucc ::
        chainReverseInitial n (chainPrefixOuter n outer final) := by
  unfold chainReverseInitial
  rw [List.ofFn_succ']
  simp [chainPrefixOuter, Fin.snoc_castSucc]

/-- The reverse initial colours do not depend on the final outer colour. -/
theorem chainReverseInitial_prefix_eq (n : ℕ)
    (outer : Fin (n + 2) → A) (a b : A) :
    chainReverseInitial n (chainPrefixOuter n outer a) =
      chainReverseInitial n (chainPrefixOuter n outer b) := by
  simp [chainReverseInitial, chainPrefixOuter,
    Fin.snoc_castSucc]

/-- The same chain written as nested sums, peeling off the pair of
outputs nearest the final one. -/
def finiteChainFrom [Fintype A] [CommSemiring K]
    (T : A → A → A → K) (u : A → K)
    (head : A) : List A → K
  | [] => u head
  | next :: tail =>
      ∑ inner : A,
        finiteChainFrom T u inner tail * T inner head next

/-- The unary of an extended chain reads the extended inner colours. -/
theorem finiteChainUnary_snoc (u : A → K) (n : ℕ)
    (outer : Fin (n + 2) → A)
    (initial : Fin n → A) (final : A) :
    finiteChainUnary u (n + 1) outer
        (Fin.snoc (α := fun _ : Fin (n + 1) => A)
          initial final) =
      finiteChainUnary u n (chainPrefixOuter n outer final)
        initial := by
  cases n with
  | zero =>
      simp [finiteChainUnary, chainPrefixOuter]
      have hzero : (0 : Fin 1) = Fin.last 0 := by decide
      rw [hzero, Fin.snoc_last, Fin.snoc_last]
  | succ n =>
      simp [finiteChainUnary,
        Fin.snoc_apply_zero]

/-- The weight of an extended chain multiplies by the new triangle. -/
theorem finiteChainWeight_snoc [CommMonoid K]
    (T : A → A → A → K)
    (u : A → K) (n : ℕ)
    (outer : Fin (n + 2) → A)
    (initial : Fin n → A) (final : A) :
    finiteChainWeight T u (n + 1) outer
        (Fin.snoc (α := fun _ : Fin (n + 1) => A)
          initial final) =
      finiteChainWeight T u n
          (chainPrefixOuter n outer final) initial *
        T final (outer (Fin.last n).castSucc)
          (outer (Fin.last (n + 1))) := by
  unfold finiteChainWeight
  rw [finiteChainUnary_snoc, chainRows_snoc]
  rw [mul_assoc]

/-- Peeling off the last triangle exposes its internal colour and a
smaller chain whose final output has that colour. -/
theorem finiteChainSum_snoc [Fintype A] [CommSemiring K]
    (T : A → A → A → K)
    (u : A → K) (n : ℕ)
    (outer : Fin (n + 2) → A) :
    finiteChainSum T u (n + 1) outer =
      ∑ final : A,
        finiteChainSum T u n (chainPrefixOuter n outer final) *
          T final (outer (Fin.last n).castSucc)
            (outer (Fin.last (n + 1))) := by
  classical
  unfold finiteChainSum
  rw [sum_snoc_assignments n]
  apply Finset.sum_congr rfl
  intro final _
  simp_rw [finiteChainWeight_snoc]
  rw [Finset.sum_mul]

/-- The flat sum over internal colours equals the nested chain sum.
The symmetry condition is on the two output slots of each triangle. -/
theorem finiteChainSum_eq_from [Fintype A] [CommSemiring K]
    (T : A → A → A → K) (u : A → K)
    (hT : ∀ inner first second,
      T inner first second = T inner second first) :
    ∀ (n : ℕ) (outer : Fin (n + 1) → A),
      finiteChainSum T u n outer =
        finiteChainFrom T u (outer (Fin.last n))
          (chainReverseInitial n outer) := by
  intro n
  induction n with
  | zero =>
      intro outer
      classical
      simp [finiteChainSum, finiteChainWeight,
        finiteChainUnary, chainReverseInitial,
        finiteChainFrom]
  | succ n ih =>
      intro outer
      rw [finiteChainSum_snoc]
      rw [chainReverseInitial_snoc n outer
        (outer (Fin.last (n + 1)))]
      simp only [finiteChainFrom]
      apply Finset.sum_congr rfl
      intro final _
      rw [ih (chainPrefixOuter n outer final)]
      have hhead :
          chainPrefixOuter n outer final (Fin.last n) = final := by
        simp [chainPrefixOuter]
      rw [hhead]
      rw [chainReverseInitial_prefix_eq n outer final
        (outer (Fin.last (n + 1)))]
      rw [hT final (outer (Fin.last n).castSucc)
        (outer (Fin.last (n + 1)))]

end SymPlGH.ProjectingSpider
