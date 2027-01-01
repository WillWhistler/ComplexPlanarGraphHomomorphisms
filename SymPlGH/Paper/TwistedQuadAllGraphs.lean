module

public import SymPlGH.Paper.AllGraphs.RootsOfUnityHardness
public import SymPlGH.Paper.TwistedQuadRepresentation

/-!
# The matrices `Q_g` on all graphs

Section 50.7 of the paper, the step *The problem on all graphs*: if `g` has a monomial of degree
at least four, the problems of `Q_g` and of `bip(Q_g)` on all graphs are hard.

`Q_g` is a real symmetric Hadamard matrix of order `4^r` (`twistedQuad_mul_self_sum`). Take four
coordinates along which some derivative of `g` does not vanish, and two of them, `a` and `b`. At
the column `(β, l)` the entrywise product of the rows of `(0, e_a)`, `(0, 0)` and `(0, e_b)` is `-1`
to the power `β·(l + e_a + e_b) + g(l + e_a) + g(l) + g(l + e_b)`, and the row of a colour
`(α*, k*)` is `-1` to the power `(α* + β)·(k* + l) + g(k* + l)`. If the first were the second up to
sign, the terms that contain `β` would give `k* = e_a + e_b`, and then the second difference
`g(l + e_a + e_b) + g(l + e_a) + g(l + e_b) + g(l)` would be an affine function of `l`, which it is
not (`rowProduct_not_row`). So the step *Entries that are roots of unity* of Section 8.6 applies,
with `N = 2`, to `Q_g` (`twistedQuad_graphMatrixHard`) and to `bip(Q_g)`
(`twistedQuad_bipMatrix_graphMatrixHard`, and on bipartite multigraphs
`twistedQuad_bipMatrix_bipartiteGraphMatrixHard`).
-/

@[expose] public section

namespace SymPlGH.Paper

open SymPlGH.Statement SymPlGH.Problem.GraphMatrix SymPlGH.Paper.AllGraphs Finset Matrix
  TwistedQuad

namespace TwistedQuad

variable {r : ℕ}

theorem bitSign_mul_self (z : ZMod 2) : bitSign z * bitSign z = 1 := by
  revert z; decide

theorem vec_add_eq_zero_iff {v w : Fin r → ZMod 2} : v + w = 0 ↔ v = w := by
  constructor
  · intro h
    funext i
    have := congrFun h i
    simp only [Pi.add_apply, Pi.zero_apply] at this
    revert this
    generalize v i = s
    generalize w i = t
    revert s t
    decide
  · rintro rfl
    funext i
    exact zmod2_add_self _

/-- The exponent of the product of two entries in one column `(γ, l)`. -/
theorem entryExp_add_entryExp (g : (Fin r → ZMod 2) → ZMod 2) (x x' y : Col r) :
    entryExp g x y + entryExp g x' y = y.1 ⬝ᵥ (x.2 + x'.2) +
      (x.1 ⬝ᵥ x.2 + x'.1 ⬝ᵥ x'.2 + (x.1 + x'.1) ⬝ᵥ y.2 + g (x.2 + y.2) + g (x'.2 + y.2)) := by
  simp only [entryExp, add_dotProduct, dotProduct_add]
  rw [dotProduct_comm y.1 x.2, dotProduct_comm y.1 x'.2]
  ring_nf
  have h2 : (2 : ZMod 2) = 0 := rfl
  rw [show y.1 ⬝ᵥ y.2 * 2 = 0 by rw [h2, mul_zero]]
  ring

/-- **`Q_g` is a Hadamard matrix**: `Σ_y Q_g(x, y) Q_g(x', y) = 4^r [x = x']`. -/
theorem twistedQuad_mul_self_sum (g : (Fin r → ZMod 2) → ZMod 2) (x x' : Col r) :
    ∑ y : Col r, twistedQuad r g x y * twistedQuad r g x' y =
      if x = x' then 4 ^ r else 0 := by
  have hpt : ∀ γ l : Fin r → ZMod 2, twistedQuad r g x (γ, l) * twistedQuad r g x' (γ, l) =
      bitSign (γ ⬝ᵥ (x.2 + x'.2)) * bitSign (x.1 ⬝ᵥ x.2 + x'.1 ⬝ᵥ x'.2 + (x.1 + x'.1) ⬝ᵥ l +
        g (x.2 + l) + g (x'.2 + l)) := by
    intro γ l
    rw [twistedQuad_apply, twistedQuad_apply, ← bitSign_add, entryExp_add_entryExp, bitSign_add]
  rw [Fintype.sum_prod_type]
  simp only [hpt]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, sum_sign_dotProduct]
  by_cases h2 : x.2 = x'.2
  · have hz : x.2 + x'.2 = 0 := vec_add_eq_zero_iff.mpr h2
    simp only [hz, ite_true]
    -- the remaining sum over `l`
    have hrest : ∀ l : Fin r → ZMod 2, x.1 ⬝ᵥ x.2 + x'.1 ⬝ᵥ x'.2 + (x.1 + x'.1) ⬝ᵥ l +
        g (x.2 + l) + g (x'.2 + l) = (x.2 + l) ⬝ᵥ (x.1 + x'.1) := by
      intro l
      rw [← h2]
      have e1 : (x.2 + l) ⬝ᵥ (x.1 + x'.1) = x.1 ⬝ᵥ x.2 + x'.1 ⬝ᵥ x.2 + (x.1 + x'.1) ⬝ᵥ l := by
        rw [dotProduct_comm, dotProduct_add, add_dotProduct]
      rw [e1, add_assoc _ (g _) (g _), zmod2_add_self, add_zero]
    simp only [hrest]
    rw [← Finset.mul_sum]
    have hsh : ∑ l : Fin r → ZMod 2, bitSign ((x.2 + l) ⬝ᵥ (x.1 + x'.1)) =
        ∑ l : Fin r → ZMod 2, bitSign (l ⬝ᵥ (x.1 + x'.1)) :=
      Fintype.sum_equiv (Equiv.addLeft x.2) _ _ fun l => rfl
    rw [hsh, sum_sign_dotProduct]
    by_cases h1 : x.1 = x'.1
    · have hz1 : x.1 + x'.1 = 0 := vec_add_eq_zero_iff.mpr h1
      have hxx : x = x' := Prod.ext h1 h2
      rw [ite_eq_left hz1, ite_eq_left hxx]
      rw [← mul_pow]; norm_num
    · have hz1 : x.1 + x'.1 ≠ 0 := fun h => h1 (vec_add_eq_zero_iff.mp h)
      have hxx : x ≠ x' := fun h => h1 (congrArg Prod.fst h)
      simp [hz1, hxx]
  · have hz : x.2 + x'.2 ≠ 0 := fun h => h2 (vec_add_eq_zero_iff.mp h)
    have hxx : x ≠ x' := fun h => h2 (congrArg Prod.snd h)
    simp [hz, hxx]

theorem entryExp_zero_unit (g : (Fin r → ZMod 2) → ZMod 2) (u β l : Fin r → ZMod 2) :
    entryExp g (0, u) (β, l) = β ⬝ᵥ (u + l) + g (u + l) := by
  simp [entryExp]

/-- **Three rows whose product is not a row.** If `g` has a monomial of degree at least four,
there are coordinates `a`, `b` such that the product of the rows of `(0, e_a)`, `(0, 0)` and
`(0, e_b)` of `Q_g` is `±` no row: its exponent differs from the exponent of every row by a
nonconstant function of the column. -/
theorem rowProduct_not_row {g : (Fin r → ZMod 2) → ZMod 2}
    (hdeg : ∃ T : Finset (Fin r), 4 ≤ T.card ∧ anfCoeff g T ≠ 0) :
    ∃ a b : Fin r, ∀ (κ : ZMod 2) (y : Col r), ¬ ∀ z : Col r,
      entryExp g (0, unit a) z + entryExp g 0 z + entryExp g (0, unit b) z =
        κ + entryExp g y z := by
  classical
  obtain ⟨T, hT, hc⟩ := hdeg
  obtain ⟨A, hA, y₀, hy⟩ := exists_iterDeriv_ne_zero_of_anfCoeff hT hc
  obtain ⟨d, A₃, hd, rfl, hA₃⟩ := Finset.card_eq_succ.mp hA
  obtain ⟨c, A₂, hc', rfl, hA₂⟩ := Finset.card_eq_succ.mp hA₃
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hA₂
  have hq := not_affine_second hc' hd hy
  refine ⟨a, b, fun κ y h => hq ?_⟩
  have h0 : ∀ β l : Fin r → ZMod 2, entryExp g 0 (β, l) = β ⬝ᵥ l + g l := by
    intro β l; simp [entryExp]
  have hy' : ∀ β l : Fin r → ZMod 2, entryExp g y (β, l) =
      (y.1 + β) ⬝ᵥ (y.2 + l) + g (y.2 + l) := fun _ _ => rfl
  -- the terms with `β` give `y.2 = e_a + e_b`
  have hk : y.2 = unit a + unit b := by
    funext i
    have h1 := h (unit i, 0)
    have h2 := h (0, 0)
    simp only [entryExp_zero_unit, h0, hy', add_zero, dotProduct_zero, zero_dotProduct,
      add_dotProduct, single_dotProduct, one_mul, zero_add] at h1 h2
    simp only [Pi.add_apply]
    linear_combination (norm := ring_nf) h2 - h1
  refine ⟨κ + y.1 ⬝ᵥ (unit a + unit b), y.1, fun l => ?_⟩
  have h1 := h (0, l)
  rw [entryExp_zero_unit, entryExp_zero_unit, h0, hy', hk] at h1
  simp only [zero_dotProduct, zero_add, add_zero] at h1
  rw [iterDeriv_pair g hab]
  rw [add_comm (unit a) l, add_comm (unit b) l, show unit a + unit b + l = l + unit a + unit b by
    abel] at h1
  simp only [dotProduct_add] at h1 ⊢
  linear_combination (norm := (ring_nf; reduce_mod_char)) h1

end TwistedQuad

open TwistedQuad

section Hyps

variable {K : Type*} [Field K] [CharZero K] {r m : ℕ}

theorem card_col (r : ℕ) : Fintype.card (Col r) = 4 ^ r := by
  rw [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin, ← mul_pow]
  norm_num

omit [CharZero K] in
theorem twistedQuad_cast_sq (g : (Fin r → ZMod 2) → ZMod 2) (x y : Col r) :
    ((twistedQuad r g x y : ℤ) : K) ^ 2 = 1 := by
  rw [sq, ← Int.cast_mul, twistedQuad_apply, bitSign_mul_self, Int.cast_one]

omit [CharZero K] in
/-- The hypotheses of the step on roots of unity, `N = 2`, for `Q_g` in a numbering `e₀`. -/
theorem twistedQuad_rootHyps {g : (Fin r → ZMod 2) → ZMod 2} (e₀ : Fin m ≃ Col r) :
    (∀ a b : Fin m, ((twistedQuad r g (e₀ a) (e₀ b) : ℤ) : K) ^ 2 = 1) ∧
      ∀ a b : Fin m, ∑ c, ((twistedQuad r g (e₀ a) (e₀ c) : ℤ) : K) *
        ((twistedQuad r g (e₀ b) (e₀ c) : ℤ) : K) ^ (2 - 1) = if a = b then (m : K) else 0 := by
  refine ⟨fun a b => twistedQuad_cast_sq g _ _, fun a b => ?_⟩
  have hm : m = 4 ^ r := by rw [← card_col r, ← Fintype.card_fin m]; exact Fintype.card_congr e₀
  simp only [pow_one, show 2 - 1 = 1 from rfl]
  have hs := e₀.sum_comp (fun y => ((twistedQuad r g (e₀ a) y : ℤ) : K) *
    ((twistedQuad r g (e₀ b) y : ℤ) : K))
  rw [hs]
  simp only [← Int.cast_mul, ← Int.cast_sum, twistedQuad_mul_self_sum, e₀.injective.eq_iff]
  split_ifs <;> simp [hm]

/-- The failure of three rows of `Q_g` in a numbering `e₀`, over a field of characteristic zero. -/
theorem twistedQuad_rowFailure {g : (Fin r → ZMod 2) → ZMod 2}
    (hdeg : ∃ T : Finset (Fin r), 4 ≤ T.card ∧ anfCoeff g T ≠ 0) (e₀ : Fin m ≃ Col r) :
    ∃ a b x : Fin m, ∀ (y : Fin m) (l : K), ¬ ∀ c,
      ((twistedQuad r g (e₀ a) (e₀ c) : ℤ) : K) * ((twistedQuad r g (e₀ b) (e₀ c) : ℤ) : K) ^ (2 - 1) *
        ((twistedQuad r g (e₀ x) (e₀ c) : ℤ) : K) = l * ((twistedQuad r g (e₀ y) (e₀ c) : ℤ) : K) := by
  obtain ⟨a, b, hab⟩ := rowProduct_not_row hdeg
  refine ⟨e₀.symm (0, unit a), e₀.symm 0, e₀.symm (0, unit b), fun y l hl => ?_⟩
  simp only [Equiv.apply_symm_apply, show 2 - 1 = 1 from rfl, pow_one] at hl
  have hl' : ∀ z : Col r, ((twistedQuad r g (0, unit a) z * twistedQuad r g 0 z *
      twistedQuad r g (0, unit b) z : ℤ) : K) = l * ((twistedQuad r g (e₀ y) z : ℤ) : K) := by
    intro z
    have := hl (e₀.symm z)
    rw [Equiv.apply_symm_apply] at this
    push_cast
    exact this
  set z₀ : Col r := 0
  set κ : ZMod 2 := entryExp g (0, unit a) z₀ + entryExp g 0 z₀ + entryExp g (0, unit b) z₀ +
    entryExp g (e₀ y) z₀ with hκ
  have hlκ : l = ((bitSign κ : ℤ) : K) := by
    have h0 := hl' z₀
    simp only [twistedQuad_apply] at h0
    have hsq : ((bitSign (entryExp g (e₀ y) z₀) : ℤ) : K) *
        ((bitSign (entryExp g (e₀ y) z₀) : ℤ) : K) = 1 := by
      rw [← Int.cast_mul, bitSign_mul_self, Int.cast_one]
    calc l = l * ((bitSign (entryExp g (e₀ y) z₀) : ℤ) : K) *
          ((bitSign (entryExp g (e₀ y) z₀) : ℤ) : K) := by rw [mul_assoc, hsq, mul_one]
      _ = _ := by
          rw [← h0, hκ, bitSign_add, bitSign_add, bitSign_add]
          push_cast
          ring
  refine hab κ (e₀ y) fun z => ?_
  apply bitSign_injective
  have := hl' z
  rw [hlκ] at this
  simp only [twistedQuad_apply] at this
  have hz : bitSign (entryExp g (0, unit a) z) * bitSign (entryExp g 0 z) *
      bitSign (entryExp g (0, unit b) z) = bitSign κ * bitSign (entryExp g (e₀ y) z) := by
    exact_mod_cast this
  rw [bitSign_add, bitSign_add, bitSign_add]
  exact hz

end Hyps

/-- **`Q_g` is hard on all graphs** (Section 50.7). If `g` has a monomial of degree at least four,
then over every exact presentation and in every numbering `e` of the `4^r` colours, the problem of
`Q_g` on all graphs, loops and parallel edges allowed, is hard under adaptive exact reductions. -/
theorem twistedQuad_graphMatrixHard {r d n : ℕ} {g : (Fin r → ZMod 2) → ZMod 2}
    (hdeg : ∃ T : Finset (Fin r), 4 ≤ T.card ∧ anfCoeff g T ≠ 0) (P : Presentation d)
    (e : Fin n ≃ TwistedQuad.Col r) :
    GraphMatrixStructuredTuringHard (P.graphDomain n)
      (fun i i' => ((twistedQuad r g (e i) (e i') : ℤ) : P.K)) := by
  have : CharZero (P.graphDomain n).K :=
    charZero_of_injective_algebraMap (algebraMap ℚ (P.graphDomain n).K).injective
  obtain ⟨hr, hh⟩ := twistedQuad_rootHyps (K := (P.graphDomain n).K) (g := g) e
  exact rootHadamard_graphMatrixHard (N := 2) (P.graphDomain n) _ (by norm_num) hr hh
    (twistedQuad_rowFailure hdeg e)

/-- **`bip(Q_g)` is hard on all graphs** (Section 50.7). If `g` has a monomial of degree at least
four, then over every exact presentation, for every numbering `e₀` of the colours of `Q_g` and every
numbering `e` of the `2 · 4^r` colours of `bip(Q_g)`, the problem of `bip(Q_g)` on all graphs is
hard under adaptive exact reductions. -/
theorem twistedQuad_bipMatrix_graphMatrixHard {r d n m : ℕ} {g : (Fin r → ZMod 2) → ZMod 2}
    (hdeg : ∃ T : Finset (Fin r), 4 ≤ T.card ∧ anfCoeff g T ≠ 0) (P : Presentation d)
    (e₀ : Fin m ≃ TwistedQuad.Col r) (e : Fin n ≃ Bool × Fin m) :
    GraphMatrixStructuredTuringHard (P.graphDomain n)
      (fun i i' => bipMatrix (fun u v => ((twistedQuad r g (e₀ u) (e₀ v) : ℤ) : P.K))
        (e i) (e i')) := by
  have : CharZero P.K := charZero_of_injective_algebraMap (algebraMap ℚ P.K).injective
  obtain ⟨hr, hh⟩ := twistedQuad_rootHyps (K := P.K) (g := g) e₀
  exact rootHadamard_bipMatrix_graphMatrixHard (N := 2) P _ (by norm_num) hr hh
    (Or.inl (twistedQuad_rowFailure hdeg e₀)) e

/-- **`bip(Q_g)` is hard on bipartite multigraphs**, under the hypotheses of
`twistedQuad_bipMatrix_graphMatrixHard`. -/
theorem twistedQuad_bipMatrix_bipartiteGraphMatrixHard {r d n m : ℕ}
    {g : (Fin r → ZMod 2) → ZMod 2}
    (hdeg : ∃ T : Finset (Fin r), 4 ≤ T.card ∧ anfCoeff g T ≠ 0) (P : Presentation d)
    (e₀ : Fin m ≃ TwistedQuad.Col r) (e : Fin n ≃ Bool × Fin m) :
    BipartiteGraphMatrixStructuredTuringHard (P.graphDomain n)
      (fun i i' => bipMatrix (fun u v => ((twistedQuad r g (e₀ u) (e₀ v) : ℤ) : P.K))
        (e i) (e i')) := by
  have : CharZero P.K := charZero_of_injective_algebraMap (algebraMap ℚ P.K).injective
  obtain ⟨hr, hh⟩ := twistedQuad_rootHyps (K := P.K) (g := g) e₀
  exact rootHadamard_bipMatrix_bipartiteGraphMatrixHard (N := 2) P _ (by norm_num) hr hh
    (Or.inl (twistedQuad_rowFailure hdeg e₀)) e

end SymPlGH.Paper
