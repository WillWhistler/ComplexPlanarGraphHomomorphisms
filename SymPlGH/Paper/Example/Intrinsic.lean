module

public import SymPlGH.Paper.Example.Value
public import SymPlGH.Paper.ZModTwo
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Algebra.Module.LocalizedModule.Submodule
public import Mathlib.LinearAlgebra.Dimension.Localization
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.Matrix.Dual

/-!
# The intrinsic value of the example: the rank of the biadjacency matrix over `𝔽₂`

For a bipartite multigraph `G` with a proper shore assignment, the biadjacency
matrix over `𝔽₂` has a row for each vertex on the shore `false`, a column for
each vertex on the shore `true`, and as entry the number of edge occurrences
joining the two, modulo `2`. Write `ρ` for its rank.

* For the Sylvester matrix of order two, the one-side sum
  `∑_a ∏_e H(a_left, a_right)` is `2^(|V| - ρ)` on every bipartite multigraph:
  it is a character sum over `𝔽₂`, which counts the kernel of the biadjacency
  matrix.
* Hence every run of the Euler reduction has `r + c = |V| - ρ`, and `ρ` does not
  depend on the proper shore assignment.
* For every real Hadamard matrix `H` of order `q` and every plane bipartite
  multigraph with all degrees even, the one-side sum is `q^(|V| - ρ)`; no twins
  are needed, nor connectedness. With the twins, `Z_{M(H)}(G) = 2^n N q^(n - ρ)`
  on every such graph, with `N` the number of proper shore assignments. On a
  connected nonempty graph `N = 2`, and `Z_{M(H)}(G) = 0` on every other
  connected nonempty plane graph.
-/

@[expose] public section

namespace SymPlGH.Paper.Example

open PlanarCounting.Statement Matrix
open SymPlGH.BooleanCurrent (bitSign bitSign_zero bitSign_one bitSign_add)

variable {V E : Type}

instance decidableJoins [DecidableEq V] (G : MultiGraph V E) (e : E) (x y : V) :
    Decidable (Joins G e x y) :=
  inferInstanceAs (Decidable (_ ∨ _))

variable [Fintype V] [DecidableEq V] [Fintype E]

/-- The biadjacency matrix over `𝔽₂` of a multigraph with a shore assignment:
rows are the vertices on the shore `false`, columns those on the shore `true`,
and the entry is the number of edge occurrences joining the two, modulo `2`. -/
def biadjacency (G : MultiGraph V E) (side : V → Bool) :
    Matrix {v // side v = false} {v // side v = true} (ZMod 2) :=
  fun l r => ((Finset.univ.filter fun e => Joins G e l.1 r.1).card : ZMod 2)

/-- Colourings by `𝔽₂` split into their restrictions to the two shores. -/
def shoreSplit (side : V → Bool) :
    (V → ZMod 2) ≃ ({v // side v = false} → ZMod 2) × ({v // side v = true} → ZMod 2) where
  toFun a := (fun l => a l.1, fun r => a r.1)
  invFun p v := if h : side v = false then p.1 ⟨v, h⟩ else p.2 ⟨v, by simpa using h⟩
  left_inv a := by
    funext v
    by_cases h : side v = false <;> simp [h]
  right_inv p := by
    obtain ⟨x, y⟩ := p
    refine Prod.ext (funext fun l => ?_) (funext fun r => ?_)
    · simp [l.2]
    · have : ¬ side r.1 = false := by simp [r.2]
      simp [this]

omit [Fintype E] in
/-- If the only pair (shore `false`, shore `true`) joined by `e` is `(l₀, r₀)`, the
edge contributes `a l₀ * a r₀` to the bilinear form of the biadjacency matrix. -/
theorem sum_joins_mul {G : MultiGraph V E} {side : V → Bool} (e : E) (a : V → ZMod 2)
    (l₀ : {v // side v = false}) (r₀ : {v // side v = true})
    (hj : ∀ l r, Joins G e l.1 r.1 ↔ l = l₀ ∧ r = r₀) :
    ∑ l : {v // side v = false}, ∑ r : {v // side v = true},
        a l.1 * ((if Joins G e l.1 r.1 then 1 else 0) * a r.1) = a l₀.1 * a r₀.1 := by
  simp only [hj, ite_and, ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
  simp

/-- For a proper shore assignment, `∑_e a(src e) a(dst e) = x · (B y)` over `𝔽₂`, with
`B` the biadjacency matrix and `x`, `y` the restrictions of `a` to the two shores. -/
theorem sum_edges_eq_dotProduct {G : MultiGraph V E} {side : V → Bool}
    (hside : G.ProperSide side) (a : V → ZMod 2) :
    ∑ e, a (G.src e) * a (G.dst e) =
      (shoreSplit side a).1 ⬝ᵥ (biadjacency G side *ᵥ (shoreSplit side a).2) := by
  have hrhs : (shoreSplit side a).1 ⬝ᵥ (biadjacency G side *ᵥ (shoreSplit side a).2) =
      ∑ e, ∑ l : {v // side v = false}, ∑ r : {v // side v = true},
        a l.1 * ((if Joins G e l.1 r.1 then 1 else 0) * a r.1) := by
    simp only [dotProduct, Matrix.mulVec, biadjacency, shoreSplit, Equiv.coe_fn_mk,
      Finset.natCast_card_filter, Finset.sum_mul, Finset.mul_sum]
    symm
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_comm
  rw [hrhs]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hne := hside e
  cases hs : side (G.src e) with
  | false =>
    have hd : side (G.dst e) = true := by
      rw [hs] at hne; simpa using hne.symm
    refine (sum_joins_mul e a ⟨_, hs⟩ ⟨_, hd⟩ fun l r => ?_).symm
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨Subtype.ext h1.symm, Subtype.ext h2.symm⟩
      · exfalso
        have := r.2
        rw [← h1, hs] at this
        exact Bool.false_ne_true this
    · rintro ⟨rfl, rfl⟩
      exact Or.inl ⟨rfl, rfl⟩
  | true =>
    have hd : side (G.dst e) = false := by
      rw [hs] at hne; simpa using hne.symm
    rw [mul_comm (a (G.src e))]
    refine (sum_joins_mul e a ⟨_, hd⟩ ⟨_, hs⟩ fun l r => ?_).symm
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exfalso
        have := l.2
        rw [← h1, hs] at this
        simp at this
      · exact ⟨Subtype.ext h2.symm, Subtype.ext h1.symm⟩
    · rintro ⟨rfl, rfl⟩
      exact Or.inr ⟨rfl, rfl⟩

theorem sylvesterTwo_eq_bitSign (i j : ZMod 2) : sylvesterTwo i j = bitSign (i * j) := by
  fin_cases i <;> fin_cases j <;> decide

omit [Fintype V] [DecidableEq V] in
theorem sidedFactor_sylvesterTwo (side : V → Bool) (a : V → ZMod 2) (x y : V) :
    sidedFactor sylvesterTwo side a x y = bitSign (a x * a y) := by
  unfold sidedFactor
  split_ifs
  · exact sylvesterTwo_eq_bitSign _ _
  · rw [sylvesterTwo_eq_bitSign, mul_comm]

/-- The number of vectors in the kernel of a matrix over `𝔽₂` is `2^(width - rank)`. -/
theorem card_filter_mulVec_eq_zero {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
    (B : Matrix m n (ZMod 2)) :
    (Finset.univ.filter fun y : n → ZMod 2 => B *ᵥ y = 0).card =
      2 ^ (Fintype.card n - B.rank) := by
  have hker : Nat.card (LinearMap.ker B.mulVecLin) = 2 ^ Module.finrank (ZMod 2)
      (LinearMap.ker B.mulVecLin) := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
  have hrn := B.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card] at hrn
  have hrank : B.rank = Module.finrank (ZMod 2) (LinearMap.range B.mulVecLin) :=
    (Matrix.finrank_range_mulVecLin B).symm
  have hcard : (Finset.univ.filter fun y : n → ZMod 2 => B *ᵥ y = 0).card =
      Nat.card (LinearMap.ker B.mulVecLin) := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun y => by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply])
  rw [hcard, hker]
  congr 1
  omega

omit [DecidableEq V] in
theorem card_shores (side : V → Bool) :
    Fintype.card {v // side v = false} + Fintype.card {v // side v = true} =
      Fintype.card V := by
  have hf : (Finset.univ.filter fun v => side v = true) =
      Finset.univ.filter fun v => ¬ side v = false :=
    Finset.filter_congr fun v _ => by simp
  rw [Fintype.card_subtype, Fintype.card_subtype, hf,
    Finset.card_filter_add_card_filter_not, Finset.card_univ]

/-- **The Sylvester matrix of order two.** On every multigraph with a proper shore
assignment, `∑_a ∏_e H(a_left, a_right) = 2^(|V| - ρ)` for `H = [[1,1],[1,-1]]`, with
`ρ` the rank over `𝔽₂` of the biadjacency matrix. Neither planarity nor even degrees
are needed. -/
theorem sidedValue_sylvesterTwo {G : MultiGraph V E} {side : V → Bool}
    (hside : G.ProperSide side) :
    sidedValue G sylvesterTwo side =
      2 ^ (Fintype.card V - (biadjacency G side).rank) := by
  set B := biadjacency G side
  have h1 : sidedValue G sylvesterTwo side =
      ∑ a : V → ZMod 2, bitSign (∑ e, a (G.src e) * a (G.dst e)) := by
    unfold sidedValue
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [bitSign_sum]
    exact Finset.prod_congr rfl fun e _ => sidedFactor_sylvesterTwo side a _ _
  rw [h1]
  simp_rw [sum_edges_eq_dotProduct hside]
  rw [Fintype.sum_equiv (shoreSplit side) _ (fun p => bitSign (p.1 ⬝ᵥ (B *ᵥ p.2)))
    fun a => rfl, Fintype.sum_prod_type_right]
  simp_rw [sum_bitSign_dotProduct]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_filter_mulVec_eq_zero,
    ← card_shores side]
  have hle : B.rank ≤ Fintype.card {v // side v = true} := Matrix.rank_le_card_width B
  rw [show Fintype.card {v // side v = false} + Fintype.card {v // side v = true} - B.rank =
      (Fintype.card {v // side v = true} - B.rank) + Fintype.card {v // side v = false} by
    omega, pow_add]
  push_cast
  ring

/-- The rank over `𝔽₂` of the biadjacency matrix does not depend on the proper shore
assignment. -/
theorem rank_biadjacency_eq {G : MultiGraph V E} {side side' : V → Bool}
    (hside : G.ProperSide side) (hside' : G.ProperSide side') :
    (biadjacency G side).rank = (biadjacency G side').rank := by
  have hs : sidedValue G sylvesterTwo side = sidedValue G sylvesterTwo side' := by
    unfold sidedValue
    refine Finset.sum_congr rfl fun a _ => Finset.prod_congr rfl fun e _ => ?_
    exact (sidedFactor_sylvesterTwo side a _ _).trans
      (sidedFactor_sylvesterTwo side' a _ _).symm
  rw [sidedValue_sylvesterTwo hside, sidedValue_sylvesterTwo hside'] at hs
  have hpow := Nat.pow_right_injective le_rfl (by exact_mod_cast hs)
  have h1 : (biadjacency G side).rank ≤ Fintype.card {v // side v = true} :=
    Matrix.rank_le_card_width _
  have h2 : (biadjacency G side').rank ≤ Fintype.card {v // side' v = true} :=
    Matrix.rank_le_card_width _
  have h3 := card_shores side
  have h4 := card_shores side'
  omega

/-- **The Euler reduction computes the rank.** For every run of the Euler reduction on
a multigraph with a proper shore assignment, the number `r` of degree-two eliminations
plus the number `c` of isolated vertices summed is `|V| - ρ`, with `ρ` the rank over
`𝔽₂` of the biadjacency matrix. -/
theorem EulerReduction.add_eq_card_sub_rank {G : MultiGraph V E} {side : V → Bool}
    (hside : G.ProperSide side) {r c : ℕ} (h : EulerReduction G r c) :
    r + c = Fintype.card V - (biadjacency G side).rank := by
  have h1 := h.sidedValue_eq isRealHadamard_sylvesterTwo side hside
  rw [sidedValue_sylvesterTwo hside] at h1
  exact (Nat.pow_right_injective le_rfl (by exact_mod_cast h1)).symm

/-- **The intrinsic value of the one-side sum.** Let `H` be a real Hadamard matrix of
order `q` and `G` a plane multigraph with all degrees even and a proper shore
assignment. Then `∑_a ∏_e H(a_left, a_right) = q^(|V| - ρ)`, with `ρ` the rank over
`𝔽₂` of the biadjacency matrix. -/
theorem sidedValue_eq_pow_card_sub_rank {q : ℕ} {H : Matrix (Fin q) (Fin q) ℤ}
    (hH : IsRealHadamard H) {G : MultiGraph V E} (hplane : G.IsPlane)
    {side : V → Bool} (hside : G.ProperSide side) (heven : ∀ v, Even (degree G v)) :
    sidedValue G H side = (q : ℤ) ^ (Fintype.card V - (biadjacency G side).rank) := by
  obtain ⟨r, c, hrun⟩ := exists_eulerReduction hplane ⟨side, hside⟩ heven
  rw [hrun.sidedValue_eq hH side hside, hrun.add_eq_card_sub_rank hside]

/-- **The twinned double on any plane graph, intrinsic form.** Let `H` be a real Hadamard
matrix of order `q` and `G` a plane multigraph with `n` vertices, all degrees even, and a
proper shore assignment `side`; `G` need not be connected. Then
`Z_{M(H)}(G) = 2^n N q^(n - ρ)`, with `N` the number of proper shore assignments (two for
each connected component) and `ρ` the rank over `𝔽₂` of the biadjacency matrix for
`side`. The biadjacency matrix is block diagonal over the components, so `n - ρ` is the
sum over the components of their own `|V| - ρ`. -/
theorem partitionFunction_twinnedDouble_eq_rank {q : ℕ} {H : Matrix (Fin q) (Fin q) ℤ}
    (hH : IsRealHadamard H) {G : MultiGraph V E} (hplane : G.IsPlane)
    {side : V → Bool} (hside : G.ProperSide side) (heven : ∀ v, Even (degree G v)) :
    partitionFunction G (twinnedDouble H) =
      2 ^ Fintype.card V * (Finset.univ.filter fun s : V → Bool => G.ProperSide s).card *
        (q : ℤ) ^ (Fintype.card V - (biadjacency G side).rank) := by
  rw [partitionFunction_twinnedDouble, ite_eq_left heven, ← Finset.sum_filter]
  have hval : ∀ s ∈ Finset.univ.filter fun s : V → Bool => G.ProperSide s,
      sidedValue G H s = (q : ℤ) ^ (Fintype.card V - (biadjacency G side).rank) := by
    intro s hs
    have hs' : G.ProperSide s := (Finset.mem_filter.mp hs).2
    rw [sidedValue_eq_pow_card_sub_rank hH hplane hs' heven, rank_biadjacency_eq hs' hside]
  rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-- A connected nonempty bipartite multigraph has exactly two proper shore assignments. -/
theorem card_properSide_of_preconnected [Nonempty V] {G : MultiGraph V E}
    (hconn : G.Preconnected) {side : V → Bool} (hside : G.ProperSide side) :
    (Finset.univ.filter fun s : V → Bool => G.ProperSide s).card = 2 := by
  have hcompl : G.ProperSide fun v => !side v := by
    intro e h
    exact hside e (by simpa using h)
  have hne : side ≠ fun v => !side v := by
    intro h
    obtain ⟨v⟩ := ‹Nonempty V›
    have := congrFun h v
    cases hv : side v <;> simp [hv] at this
  have hset : (Finset.univ.filter fun s : V → Bool => G.ProperSide s) =
      {side, fun v => !side v} := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro h
      exact hside.eq_or_compl_of_preconnected h hconn
    · rintro (rfl | rfl)
      · exact hside
      · exact hcompl
  rw [hset, Finset.card_pair hne]

/-- **The introduction's example, intrinsic form, connected case.** Let `H` be a real
Hadamard matrix of order `q` and `G` a connected nonempty plane multigraph with `n`
vertices. If `G` has a proper shore assignment `side` and all degrees even, then
`Z_{M(H)}(G) = 2^(n+1) q^(n - ρ)`, with `ρ` the rank over `𝔽₂` of the biadjacency
matrix for `side`. If `G` is not bipartite or has a vertex of odd degree, then
`Z_{M(H)}(G) = 0`. -/
theorem twinnedDouble_value_rank [Nonempty V] {q : ℕ} {H : Matrix (Fin q) (Fin q) ℤ}
    (hH : IsRealHadamard H) {G : MultiGraph V E} (hplane : G.IsPlane)
    (hconn : G.Preconnected) :
    (∀ side : V → Bool, G.ProperSide side → (∀ v, Even (degree G v)) →
      partitionFunction G (twinnedDouble H) =
        2 ^ (Fintype.card V + 1) * (q : ℤ) ^ (Fintype.card V - (biadjacency G side).rank)) ∧
    (¬ (Bipartite G ∧ ∀ v, Even (degree G v)) →
      partitionFunction G (twinnedDouble H) = 0) := by
  refine ⟨fun side hside heven => ?_, partitionFunction_twinnedDouble_eq_zero G⟩
  rw [partitionFunction_twinnedDouble_eq_rank hH hplane hside heven,
    card_properSide_of_preconnected hconn hside, pow_succ]
  push_cast
  ring

end SymPlGH.Paper.Example
