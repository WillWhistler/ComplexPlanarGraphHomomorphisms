module

public import SymPlGH.Paper.Example.Hadamard

/-!
# Summing the twin bits and the shores

Summing the twin bit at a vertex gives `2` at even degree and `0` at odd
degree. A colouring with nonzero weight assigns opposite shores to the ends of
every edge, so only proper shore assignments contribute, each with the sum over
Hadamard indices of `∏ₑ H(a_left, a_right)`.
-/

@[expose] public section

namespace SymPlGH.Paper.Example

open PlanarCounting.Statement

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {q : ℕ}

instance (G : MultiGraph V E) : DecidablePred G.ProperSide := fun side =>
  inferInstanceAs (Decidable (∀ e, side (G.src e) ≠ side (G.dst e)))

/-- The factor of an edge from `x` to `y` for a shore assignment: `H` is read
with the index on the shore `false` first. -/
def sidedFactor (H : Matrix (Fin q) (Fin q) ℤ) (side : V → Bool) (a : V → Fin q)
    (x y : V) : ℤ :=
  if side x = false then H (a x) (a y) else H (a y) (a x)

/-- For a fixed shore assignment, the sum over Hadamard indices of the product
of the edge factors. -/
def sidedValue (G : MultiGraph V E) (H : Matrix (Fin q) (Fin q) ℤ)
    (side : V → Bool) : ℤ :=
  ∑ a : V → Fin q, ∏ e, sidedFactor H side a (G.src e) (G.dst e)

theorem prod_comp_endpoint {M : Type} [CommMonoid M] (g : E → V) (f : V → M) :
    ∏ e, f (g e) = ∏ v, f v ^ (Finset.univ.filter fun e => g e = v).card := by
  rw [← Finset.prod_fiberwise Finset.univ g (fun e => f (g e))]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [Finset.prod_congr rfl
    (fun e he => congrArg f (Finset.mem_filter.mp he).2 :
      ∀ e ∈ Finset.univ.filter (fun e => g e = v), f (g e) = f v),
    Finset.prod_const]

/-- Summing the twin bits: `2` per vertex if every degree is even, else `0`. -/
theorem sum_twin_bits (G : MultiGraph V E) :
    ∑ b : V → Bool, ∏ e, ((-1 : ℤ) ^ ((b (G.src e)).toNat + (b (G.dst e)).toNat)) =
      if ∀ v, Even (degree G v) then 2 ^ Fintype.card V else 0 := by
  have h1 : ∀ b : V → Bool,
      ∏ e, ((-1 : ℤ) ^ ((b (G.src e)).toNat + (b (G.dst e)).toNat)) =
        ∏ v, ((-1 : ℤ) ^ (b v).toNat) ^ degree G v := by
    intro b
    simp only [pow_add, Finset.prod_mul_distrib]
    rw [prod_comp_endpoint G.src (fun v => (-1 : ℤ) ^ (b v).toNat),
      prod_comp_endpoint G.dst (fun v => (-1 : ℤ) ^ (b v).toNat),
      ← Finset.prod_mul_distrib]
    simp only [degree, pow_add]
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun v (x : Bool) => ((-1 : ℤ) ^ x.toNat) ^ degree G v)]
  have h2 : ∀ v, ∑ x : Bool, ((-1 : ℤ) ^ x.toNat) ^ degree G v =
      if Even (degree G v) then 2 else 0 := by
    intro v
    simp only [Fintype.sum_bool, Bool.toNat_true, Bool.toNat_false, pow_one, pow_zero,
      one_pow]
    split_ifs with h
    · rw [h.neg_one_pow]; norm_num
    · rw [(Nat.not_even_iff_odd.mp h).neg_one_pow]; norm_num
  simp_rw [h2]
  split_ifs with h
  · rw [Finset.prod_congr rfl (fun v _ => ite_eq_left (h v)), Finset.prod_const,
      Finset.card_univ]
  · push Not at h
    obtain ⟨v, hv⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ v) (ite_eq_right (by simpa using hv))

/-- The colourings of `M(H)` split into shores, Hadamard indices and twin
bits. -/
def colourSplit (V : Type) (q : ℕ) :
    (V → Colour q) ≃ (V → Bool) × (V → Fin q) × (V → Bool) :=
  (Equiv.arrowProdEquivProdArrow V (fun _ => Bool) (fun _ => Fin q × Bool)).trans
    (Equiv.prodCongr (Equiv.refl _)
      (Equiv.arrowProdEquivProdArrow V (fun _ => Fin q) (fun _ => Bool)))

theorem sum_shore (G : MultiGraph V E) (H : Matrix (Fin q) (Fin q) ℤ)
    (side : V → Bool) :
    ∑ a : V → Fin q, ∑ b : V → Bool, ∏ e,
        twinnedDouble H (side (G.src e), a (G.src e), b (G.src e))
          (side (G.dst e), a (G.dst e), b (G.dst e)) =
      (if ∀ v, Even (degree G v) then 2 ^ Fintype.card V else 0) *
        (if G.ProperSide side then sidedValue G H side else 0) := by
  by_cases hside : G.ProperSide side
  · rw [ite_eq_left hside]
    have hpt : ∀ (a : V → Fin q) (b : V → Bool), ∏ e,
        twinnedDouble H (side (G.src e), a (G.src e), b (G.src e))
          (side (G.dst e), a (G.dst e), b (G.dst e)) =
        (∏ e, ((-1 : ℤ) ^ ((b (G.src e)).toNat + (b (G.dst e)).toNat))) *
          ∏ e, sidedFactor H side a (G.src e) (G.dst e) := by
      intro a b
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun e _ => ?_
      simp only [twinnedDouble, ite_eq_right (hside e), sidedFactor]
    simp_rw [hpt, ← Finset.sum_mul, sum_twin_bits, sidedValue, Finset.mul_sum]
  · rw [ite_eq_right hside, mul_zero]
    simp only [MultiGraph.ProperSide, not_forall, not_not] at hside
    obtain ⟨e, he⟩ := hside
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    refine Finset.prod_eq_zero (Finset.mem_univ e) ?_
    simp [twinnedDouble, he]

/-- `Z_{M(H)}(G) = [all degrees even] 2^n ∑_{proper shores} ∑_a ∏_e H(a_left, a_right)`. -/
theorem partitionFunction_twinnedDouble (G : MultiGraph V E)
    (H : Matrix (Fin q) (Fin q) ℤ) :
    partitionFunction G (twinnedDouble H) =
      (if ∀ v, Even (degree G v) then 2 ^ Fintype.card V else 0) *
        ∑ side : V → Bool, if G.ProperSide side then sidedValue G H side else 0 := by
  rw [partitionFunction, Fintype.sum_equiv (colourSplit V q)
    (fun σ => ∏ e, twinnedDouble H (σ (G.src e)) (σ (G.dst e)))
    (fun t => ∏ e, twinnedDouble H (t.1 (G.src e), t.2.1 (G.src e), t.2.2 (G.src e))
      (t.1 (G.dst e), t.2.1 (G.dst e), t.2.2 (G.dst e))) (fun σ => rfl)]
  simp only [Fintype.sum_prod_type, Finset.mul_sum]
  exact Finset.sum_congr rfl fun side _ => sum_shore G H side

end SymPlGH.Paper.Example
