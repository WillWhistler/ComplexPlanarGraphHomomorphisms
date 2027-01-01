module

public import SymPlGH.Even.Direct.IslandSwap
public import SymPlGH.Even.Direct.IslandReconstruction
public import SymPlGH.Even.Direct.PassageAlgebra

/-!
# The candidate of an island is natural for the own strand

See Section 14. Let `ψ` be a state on
the word `Y`, `a_(x z) := h^Y_(x z) ψ` for the blocks `h^Y` of the own passage of the strand `A_s` through `Y`, and
`α_t := Σ_(x,z) chart_t(z, x) a_(x z)`, so that the candidate is `J(e_t) = σ α_t`. If the individual range of `ψ`
lies in the span of the conjugate charts (`IslandRangeConj`: `a_(x z) = Σ_t conj(chart_t(z, x)) α_t`) and every
column of the chart is orthonormal up to `q` (`q Σ_x chart_t(i, x) conj(chart_t'(i, x)) = [t = t']`), then for
every colour `i`

  `α_t = q Σ_x chart_t(i, x) a_(x i)`,

so `α_t` is read from one column of the reader. The blocks of one column of `h^Y` are orthogonal projections, so
`h^Y_(j i) α_t = q chart_t(i, j) a_(j i) = Σ_t' q conj(chart_t'(i, j)) chart_t(i, j) α_t'`, which is the own
passage of the current of the chart (Lemma 14.13, `S_(j i)(t', t) = q conj(chart_t'(i, j)) chart_t(i, j)`):
the candidate is natural for the own strand (`islandCandidate_natural_own`). The column orthonormality of the
chart replaces the column-span and Gram steps of Lemma 14.20; no actuality of `ψ` enters beyond the range
condition.

* `islandAlpha_column`, `islandCandidate_natural_own`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH
open scoped BigOperators

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (X : T.FoldedExtraction)

/-- **The candidate is read from one column of the reader** (Lemma 14.20): under the range condition and the
column orthonormality of the chart, `Σ_(x,z) chart_t(z, x) a_(x z) = q Σ_x chart_t(i, x) a_(x i)`. -/
theorem islandAlpha_column (s : Bool) (chart : ℕ → ℕ) (ω : ℕ) (Y : Word) (ψ : List ℕ → K)
    (range : IslandRangeConj T X s chart ω Y ψ)
    (cols : ∀ t t', t < T.old.dim (X.vacLetter ω) → t' < T.old.dim (X.vacLetter ω) → ∀ i, i < T.q →
      (T.q : K) * ∑ x : Fin T.q, T.old.coupon (chart ω) [] (chartWord T X s ω) [t, i, x.val] [] *
        star (T.old.coupon (chart ω) [] (chartWord T X s ω) [t', i, x.val] []) = if t = t' then 1 else 0)
    (t : ℕ) (ht : t < T.old.dim (X.vacLetter ω)) (i : ℕ) (hi : i < T.q) (y : List ℕ) (vy : Valid T.old.dim Y y) :
    ∑ x : Fin T.q, ∑ z : Fin T.q, T.old.coupon (chart ω) [] (chartWord T X s ω) [t, z.val, x.val] [] *
        sumOver T.old.dim Y (fun y' => wordBlock T.q (T.pass s) Y x.val z.val y y' * ψ y') =
      (T.q : K) * ∑ x : Fin T.q, T.old.coupon (chart ω) [] (chartWord T X s ω) [t, i, x.val] [] *
        sumOver T.old.dim Y (fun y' => wordBlock T.q (T.pass s) Y x.val i y y' * ψ y') := by
  set c : ℕ → ℕ → ℕ → K := fun t x z => T.old.coupon (chart ω) [] (chartWord T X s ω) [t, z, x] []
  set a : ℕ → ℕ → K := fun x z => sumOver T.old.dim Y (fun y' => wordBlock T.q (T.pass s) Y x z y y' * ψ y')
  set α : ℕ → K := fun t => ∑ x : Fin T.q, ∑ z : Fin T.q, c t x.val z.val * a x.val z.val
  change α t = (T.q : K) * ∑ x : Fin T.q, c t x.val i * a x.val i
  have r : ∀ x : Fin T.q, a x.val i = ∑ t'' : Fin (T.old.dim (X.vacLetter ω)), star (c t''.val x.val i) * α t''.val :=
    fun x => (range y vy x.val i x.isLt hi).symm
  calc
    α t = ∑ t'' : Fin (T.old.dim (X.vacLetter ω)), (if t = t''.val then 1 else 0) * α t''.val := by
      rw [Finset.sum_eq_single ⟨t, ht⟩]
      · simp
      · intro b _ hb
        have : ¬ t = b.val := fun e => hb (Fin.ext e.symm)
        simp [this]
      · simp
    _ = ∑ t'' : Fin (T.old.dim (X.vacLetter ω)),
          ((T.q : K) * ∑ x : Fin T.q, c t x.val i * star (c t''.val x.val i)) * α t''.val :=
      Finset.sum_congr rfl fun t'' _ => by rw [cols t t''.val ht t''.isLt i hi]
    _ = _ := by
      simp only [r, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun t'' _ => by ring

/-- **The candidate is natural for the own strand** (Lemmas 14.20 and 14.22): under the range condition, the
column orthonormality of the chart, and the own blocks of the current of the chart
`S_(j i)(t', t) = q conj(chart_t'(i, j)) chart_t(i, j)` (Lemma 14.13), the candidate intertwines the own passage of
`Y` with that of the current. -/
theorem islandCandidate_natural_own (s : Bool) (chart : ℕ → ℕ) (σ : K) (ω : ℕ) (Y : Word)
    (hY : ∀ a ∈ Y, a.1 ∈ T.oldLetters) (ψ : List ℕ → K)
    (range : IslandRangeConj T X s chart ω Y ψ)
    (cols : ∀ t t', t < T.old.dim (X.vacLetter ω) → t' < T.old.dim (X.vacLetter ω) → ∀ i, i < T.q →
      (T.q : K) * ∑ x : Fin T.q, T.old.coupon (chart ω) [] (chartWord T X s ω) [t, i, x.val] [] *
        star (T.old.coupon (chart ω) [] (chartWord T X s ω) [t', i, x.val] []) = if t = t' then 1 else 0)
    (ownN : ∀ j i t' t, j < T.q → i < T.q → t' < T.old.dim (X.vacLetter ω) → t < T.old.dim (X.vacLetter ω) →
      T.pass s (X.vacLetter ω, true) j i t' t =
        (T.q : K) * star (T.old.coupon (chart ω) [] (chartWord T X s ω) [t', i, j] []) *
          T.old.coupon (chart ω) [] (chartWord T X s ω) [t, i, j] []) :
    IsNaturalMap T.old.dim T.q (T.pass s) [(X.vacLetter ω, true)] Y
      (fun y t => islandCandidate T X s chart σ ω Y ψ (t.headD 0) y) := by
  intro i j hi hj y' tt vy' vt
  obtain ⟨t, rfl, ht⟩ : ∃ t, tt = [t] ∧ t < T.old.dim (X.vacLetter ω) := by
    rcases vt with _ | ⟨h, rest⟩
    cases rest
    exact ⟨_, rfl, h⟩
  simp only [List.headD_cons]
  set c : ℕ → ℕ → ℕ → K := fun t x z => T.old.coupon (chart ω) [] (chartWord T X s ω) [t, z, x] []
  set a : ℕ → ℕ → List ℕ → K := fun x z y => sumOver T.old.dim Y (fun y'' => wordBlock T.q (T.pass s) Y x z y y'' * ψ y'')
  have col : ∀ t, t < T.old.dim (X.vacLetter ω) → ∀ y, Valid T.old.dim Y y →
      islandCandidate T X s chart σ ω Y ψ t y = σ * ((T.q : K) * ∑ x : Fin T.q, c t x.val i * a x.val i y) :=
    fun t ht y vy => by
      unfold islandCandidate
      rw [islandAlpha_column T X s chart ω Y ψ range cols t ht i hi y vy]
  -- the blocks of one column are orthogonal projections
  have proj : ∀ x : Fin T.q, sumOver T.old.dim Y (fun y => wordBlock T.q (T.pass s) Y j i y' y * a x.val i y) =
      if j = x.val then a j i y' else 0 := by
    intro x
    rw [sumOver_wordBlock_wordBlock]
    unfold wmul
    have e : ∀ y'', Valid T.old.dim Y y'' → sumOver T.old.dim Y (fun m => wordBlock T.q (T.pass s) Y j i y' m *
        wordBlock T.q (T.pass s) Y x.val i m y'') * ψ y'' =
        (if j = x.val then wordBlock T.q (T.pass s) Y j i y' y'' * ψ y'' else 0) := by
      intro y'' vy''
      rw [(T.magic s).wordBlock_orthogonal Y hY i j x.val hi y' y'' vy' vy'']
      split_ifs <;> simp
    rw [sumOver_congr _ _ e]
    split_ifs
    · rfl
    · simpa using sumOver_mul_left (dim := T.old.dim) Y (0 : K) (fun _ => (0 : K))
  have left : sumOver T.old.dim Y (fun y => wordBlock T.q (T.pass s) Y j i y' y *
      islandCandidate T X s chart σ ω Y ψ t y) = σ * ((T.q : K) * c t j i * a j i y') := by
    rw [sumOver_congr _ _ fun y vy => by rw [col t ht y vy]]
    have pt : ∀ y, wordBlock T.q (T.pass s) Y j i y' y * (σ * ((T.q : K) * ∑ x : Fin T.q, c t x.val i * a x.val i y)) =
        ∑ x : Fin T.q, σ * (T.q : K) * c t x.val i * (wordBlock T.q (T.pass s) Y j i y' y * a x.val i y) := by
      intro y
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [sumOver_congr _ _ fun y _ => pt y, sumOver_finset_sum]
    simp only [sumOver_mul_left, proj]
    rw [Finset.sum_eq_single ⟨j, hj⟩]
    · simp only [ite_true]; ring
    · intro b _ hb
      have : ¬ j = b.val := fun e => hb (Fin.ext e.symm)
      simp [this]
    · simp
  have right : sumOver T.old.dim [(X.vacLetter ω, true)] (fun x' => islandCandidate T X s chart σ ω Y ψ (x'.headD 0) y' *
        wordBlock T.q (T.pass s) [(X.vacLetter ω, true)] j i x' [t]) =
      ∑ t' : Fin (T.old.dim (X.vacLetter ω)), islandCandidate T X s chart σ ω Y ψ t'.val y' *
        T.pass s (X.vacLetter ω, true) j i t'.val t := by
    simp only [sumOver, wordBlock_single, hj, ite_true, List.headD_cons]
  rw [left, right]
  -- the column `j i` of the reader in the chart: `a_(j i) = Σ_t' conj(chart_t'(i, j)) α_t'`
  have r := range y' vy' j i hj hi
  have alpha : ∀ t' : Fin (T.old.dim (X.vacLetter ω)), islandCandidate T X s chart σ ω Y ψ t'.val y' =
      σ * ∑ x : Fin T.q, ∑ z : Fin T.q, c t'.val x.val z.val * a x.val z.val y' := fun _ => rfl
  simp only [alpha]
  change ∑ t' : Fin (T.old.dim (X.vacLetter ω)), star (c t'.val j i) *
      (∑ x : Fin T.q, ∑ z : Fin T.q, c t'.val x.val z.val * a x.val z.val y') = a j i y' at r
  rw [← r, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t' _ => ?_
  rw [ownN j i t'.val t hj hi t'.isLt ht]
  ring

end SymPlGH.Record.Direct
