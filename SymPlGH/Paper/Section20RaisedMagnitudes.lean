module

public import SymPlGH.Paper.WithoutMagnitudesValue
public import SymPlGH.Paper.WithoutMagnitudesForm

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 20.4 with the magnitudes raised to a power

Lemma 20.4 of the paper, its sentence on `B^(a)`. For an integer `a` let `φ_a` be the
homomorphism of the group of the roots of unity times positive rationals that fixes the roots of
unity and raises the positive rationals to the power `a`; here `φ_a(z) = (z / |z|) |z|^a`
(`raise a`), defined on all of `ℂ`, multiplicative, fixing every number of modulus `1` and
raising every positive real number to the power `a`. For a purified table `B` (entries roots of
unity times positive rationals) let `B^(a)` and `B̂^(a)` be the images of `B` and of its block
without magnitudes `B̂` under `φ_a`. If the profile law holds, then for admissible
multiplicities `n_ρ`

`Z_{B^(a)}(G) = ∏_v r_a(deg v) · Z_{B̂^(a)}(G)`

on every bipartite multigraph with named sides, with `r_a` of the rows at the left vertices and
that of the columns at the right vertices, and for a symmetric table on every multigraph; here
`r_a(d) = ∑_ρ π(d)_ρ ρ^{ad} / ∑_ρ n_ρ π(d)_ρ` for the profile `π(d)` of a class that does not
vanish at `d`, and `r_a(d) = 0` if every class vanishes at `d` (`localFactorRaised`). For
`a = 1` this is the identity of Lemma 20.4 itself.

* `raise`, `raise_mul`, `raise_of_norm_eq_one`, `raise_ofReal`: the homomorphism `φ_a`.
* `bipartiteValue_raised_eq_prod`: bipartite multigraphs with named sides.
* `graphValue_raised_eq_prod`: symmetric tables, every multigraph.
-/

noncomputable section

namespace SymPlGH.Paper.Magnitudes

open SymPlGH.Structure PlanarCounting.Statement SymPlGH.Paper.Procedure
open scoped BigOperators

/-! ### The homomorphism `φ_a` -/

/-- `φ_a(z) = (z / |z|) |z|^a`. -/
def raise (a : ℕ) (z : ℂ) : ℂ := z / (‖z‖ : ℂ) * (‖z‖ : ℂ) ^ a

theorem raise_mul (a : ℕ) (z w : ℂ) : raise a (z * w) = raise a z * raise a w := by
  unfold raise
  rw [norm_mul]
  push_cast
  by_cases hz : z = 0
  · simp [hz]
  by_cases hw : w = 0
  · simp [hw]
  have hz' : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
  have hw' : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hw
  field_simp
  ring

theorem raise_of_norm_eq_one (a : ℕ) {z : ℂ} (h : ‖z‖ = 1) : raise a z = z := by
  simp [raise, h]

theorem raise_ofReal (a : ℕ) {t : ℝ} (ht : 0 < t) : raise a (t : ℂ) = (t : ℂ) ^ a := by
  unfold raise
  rw [Complex.norm_real, Real.norm_of_nonneg ht.le, div_self (by exact_mod_cast ht.ne'), one_mul]

theorem raise_one (z : ℂ) : raise 1 z = z := by
  unfold raise
  by_cases hz : z = 0
  · simp [hz]
  · have hz' : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
    rw [pow_one, div_mul_cancel₀ _ hz']

/-- The image of a table under `φ_a`. -/
def raisedTable {X Y : Type} (a : ℕ) (A : X → Y → ℂ) : X → Y → ℂ := fun x y => raise a (A x y)

/-! ### The factor `r_a(d)` -/

variable {l r : ℕ}

section Factor

variable (B : Fin l → Fin r → ℂ)

open Classical in
/-- **The factor `r_a(d)`**: `∑_ρ p(d)_ρ ρ^{ad} / ∑_ρ n_ρ p(d)_ρ` for the profile `p(d)` of a
twin class that does not vanish at `d`, and zero if every class vanishes at `d`. -/
def localFactorRaised (n : ℝ → ℕ) (a d : ℕ) : ℂ :=
  if h : ∃ x, rowProfile B x d ≠ 0 then
    (∑ L ∈ Finset.univ.image (rowLevel B),
        rowProfile B (Classical.choose h) d L * (levelMagnitude B L : ℂ) ^ (a * d)) /
      ∑ L ∈ Finset.univ.image (rowLevel B),
        (n (levelMagnitude B L) : ℂ) * rowProfile B (Classical.choose h) d L
  else 0

theorem localFactorRaised_one (n : ℝ → ℕ) (d : ℕ) : localFactorRaised B n 1 d = localFactor B n d := by
  simp [localFactorRaised, localFactor]

end Factor

section ClassSums

variable {B : Fin l → Fin r → ℂ} {n : ℝ → ℕ}

open Classical in
theorem levelSum_localFactorRaised (law : RowProfileLaw B) (adm : Admissible B n) (a d : ℕ)
    (o : Fin l) :
    (∑ L ∈ Finset.univ.image (rowLevel B),
        rowProfile B o d L * (levelMagnitude B L : ℂ) ^ (a * d)) =
      localFactorRaised B n a d *
        ∑ L ∈ Finset.univ.image (rowLevel B), (n (levelMagnitude B L) : ℂ) * rowProfile B o d L := by
  set S := Finset.univ.image (rowLevel B)
  unfold localFactorRaised
  split_ifs with h
  · set o₀ := Classical.choose h
    have act₀ : rowProfile B o₀ d ≠ 0 := Classical.choose_spec h
    have hD₀ := adm.2 o₀ d act₀
    rcases law d with zero | ⟨cv, _, hω⟩
    · exact absurd (zero o₀) act₀
    · choose ω _ hprof using hω
      have split : ∀ o (g : ℝ → ℂ), (∑ L ∈ S, rowProfile B o d L * g L) =
          ω o * ∑ L ∈ S, cv L * g L := by
        intro o g
        rw [hprof o, Finset.mul_sum]
        refine Finset.sum_congr rfl fun L _ => ?_
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      have split' : ∀ o (g : ℝ → ℂ), (∑ L ∈ S, g L * rowProfile B o d L) =
          ω o * ∑ L ∈ S, cv L * g L := by
        intro o g
        rw [← split o g]
        exact Finset.sum_congr rfl fun L _ => mul_comm _ _
      rw [split' o₀] at hD₀
      rw [split o, split o₀, split' o, split' o₀]
      have hω₀ : ω o₀ ≠ 0 := left_ne_zero_of_mul hD₀
      have hcv : (∑ L ∈ S, cv L * (n (levelMagnitude B L) : ℂ)) ≠ 0 := right_ne_zero_of_mul hD₀
      field_simp
  · have hz : rowProfile B o d = 0 := by
      by_contra hne
      exact h ⟨o, hne⟩
    simp [hz]

/-- **The sums over one twin class, magnitudes raised.** Under the profile law, for admissible
multiplicities, the sum of `(ρ(x)^a u_x)^d` over a twin class is `r_a(d)` times the sum of
`n_ρ(x) u_x^d`. -/
theorem twinSum_localFactorRaised (law : RowProfileLaw B) (adm : Admissible B n) (a : ℕ)
    (c : Fin l) (d : ℕ) :
    (∑ x, if rowRep B x = c then ((magnitude B x : ℂ) ^ a * rowPhase B x) ^ d else 0) =
      localFactorRaised B n a d *
        ∑ x, (n (magnitude B x) : ℂ) * (if rowRep B x = c then rowPhase B x ^ d else 0) := by
  classical
  by_cases hc : ∃ x₀, rowRep B x₀ = c
  · obtain ⟨x₀, rfl⟩ := hc
    have cond : ∀ x, rowRep B x = rowRep B x₀ ↔ RowsProportional B x x₀ := fun x =>
      (rowsProportional_iff_rowRep_eq B x x₀).symm
    have e1 := SymPlGH.Paper.Formula.classSum_eq_levelSum B x₀ d
      (fun L => (levelMagnitude B L : ℂ) ^ (a * d))
    have e2 := SymPlGH.Paper.Formula.classSum_eq_levelSum B x₀ d
      (fun L => (n (levelMagnitude B L) : ℂ))
    have lhs : (∑ x, if rowRep B x = rowRep B x₀ then
        ((magnitude B x : ℂ) ^ a * rowPhase B x) ^ d else 0) =
        ∑ L ∈ Finset.univ.image (rowLevel B),
          rowProfile B x₀ d L * (levelMagnitude B L : ℂ) ^ (a * d) := by
      refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) e1
      simp only [cond x, magnitude]
      split_ifs
      · rw [mul_pow, ← pow_mul]; ring
      · rfl
    have rhs : (∑ x, (n (magnitude B x) : ℂ) *
        (if rowRep B x = rowRep B x₀ then rowPhase B x ^ d else 0)) =
        ∑ L ∈ Finset.univ.image (rowLevel B), rowProfile B x₀ d L * (n (levelMagnitude B L) : ℂ) := by
      refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) e2
      simp only [cond x, magnitude]
      split_ifs <;> ring
    rw [lhs, rhs, levelSum_localFactorRaised law adm a d x₀]
    congr 1
    exact Finset.sum_congr rfl fun L _ => mul_comm _ _
  · simp only [not_exists] at hc
    simp [hc]

theorem twinSum_copiesRaised (law : RowProfileLaw B) (adm : Admissible B n) (a : ℕ) (c : Fin l)
    (d : ℕ) :
    (∑ x, if rowRep B x = c then ((magnitude B x : ℂ) ^ a * rowPhase B x) ^ d else 0) =
      localFactorRaised B n a d *
        ∑ i, if rowRep B (copyRow B n i) = c then rowPhase B (copyRow B n i) ^ d else 0 := by
  rw [twinSum_localFactorRaised law adm a c d,
    sum_copyRow B n (fun x => if rowRep B x = c then rowPhase B x ^ d else 0)]
  simp only [nsmul_eq_mul]

end ClassSums

/-! ### The entries of `B^(a)` and `B̂^(a)` -/

section Entries

variable {B : Fin l → Fin r → ℂ}

theorem norm_rowPhase (hr : 0 < r) (pure : IsPurifiedTable B) (x : Fin l) :
    ‖rowPhase B x‖ = 1 := by
  obtain ⟨k, hk, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp (rowPhase_isOfFinOrder hr pure x)
  exact Complex.norm_eq_one_of_pow_eq_one hpow hk.ne'

theorem raise_entry (a : ℕ) (hl : 0 < l) (hr : 0 < r) (pure : IsPurifiedTable B) (x : Fin l)
    (y : Fin r) :
    raisedTable a B x y = (magnitude B x : ℂ) ^ a * rowPhase B x *
      ((magnitude (transposeTable B) y : ℂ) ^ a * rowPhase (transposeTable B) y) *
        raise a (core B (rowRep B x) (rowRep (transposeTable B) y)) := by
  have live := live_of_isPurifiedTable pure
  have pure' : IsPurifiedTable (transposeTable B) := fun y x => pure x y
  unfold raisedTable
  rw [entry_eq_core hl hr live x y]
  simp only [raise_mul, raise_ofReal a (magnitude_pos hl hr live x),
    raise_of_norm_eq_one a (norm_rowPhase hr pure x),
    raise_ofReal a (magnitude_pos (B := transposeTable B) hr hl (fun y x => live x y) y),
    raise_of_norm_eq_one a (norm_rowPhase hl pure' y)]

theorem raise_withoutMagnitudes (a : ℕ) (hl : 0 < l) (hr : 0 < r) (pure : IsPurifiedTable B)
    (n n' : ℝ → ℕ) (i : Fin (Fintype.card (Copies B n)))
    (j : Fin (Fintype.card (Copies (transposeTable B) n'))) :
    raisedTable a (withoutMagnitudes B n n') i j =
      rowPhase B (copyRow B n i) * rowPhase (transposeTable B) (copyRow (transposeTable B) n' j) *
        raise a (core B (rowRep B (copyRow B n i))
          (rowRep (transposeTable B) (copyRow (transposeTable B) n' j))) := by
  have live := live_of_isPurifiedTable pure
  have pure' : IsPurifiedTable (transposeTable B) := fun y x => pure x y
  unfold raisedTable
  rw [withoutMagnitudes_apply hl hr live n n' i j]
  simp only [raise_mul, raise_of_norm_eq_one a (norm_rowPhase hr pure _),
    raise_of_norm_eq_one a (norm_rowPhase hl pure' _)]

end Entries

/-! ### The identities -/

section Identity

variable {B : Fin l → Fin r → ℂ}
variable {V W E : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [Fintype E]

/-- **Lemma 20.4 for `B^(a)`, with two sides.** For a purified table that satisfies the profile
law on both sides, admissible multiplicities `n` on the rows and `n'` on the columns and every
`a`, on every bipartite multigraph with named sides
`Z_{B^(a)}(G) = ∏_v r_a(deg v) · ∏_w r'_a(deg w) · Z_{B̂^(a)}(G)`. -/
theorem bipartiteValue_raised_eq_prod (hl : 0 < l) (hr : 0 < r) (pure : IsPurifiedTable B)
    (lawL : RowProfileLaw B) (lawR : RowProfileLaw (transposeTable B)) {n n' : ℝ → ℕ}
    (adm : Admissible B n) (adm' : Admissible (transposeTable B) n') (a : ℕ) (left : E → V)
    (right : E → W) :
    bipartiteValue (raisedTable a B) left right =
      (∏ v, localFactorRaised B n a (degree left v)) *
        (∏ w, localFactorRaised (transposeTable B) n' a (degree right w)) *
          bipartiteValue (raisedTable a (withoutMagnitudes B n n')) left right := by
  rw [bipartiteValue_eq_classes (raisedTable a B)
      (fun x => (magnitude B x : ℂ) ^ a * rowPhase B x)
      (fun y => (magnitude (transposeTable B) y : ℂ) ^ a * rowPhase (transposeTable B) y)
      (rowRep B) (rowRep (transposeTable B)) (fun c c' => raise a (core B c c'))
      (raise_entry a hl hr pure) left right,
    bipartiteValue_eq_classes (raisedTable a (withoutMagnitudes B n n'))
      (fun i => rowPhase B (copyRow B n i))
      (fun j => rowPhase (transposeTable B) (copyRow (transposeTable B) n' j))
      (fun i => rowRep B (copyRow B n i))
      (fun j => rowRep (transposeTable B) (copyRow (transposeTable B) n' j))
      (fun c c' => raise a (core B c c'))
      (raise_withoutMagnitudes a hl hr pure n n') left right]
  simp only [twinSum_copiesRaised lawL adm a, twinSum_copiesRaised lawR adm' a,
    Finset.prod_mul_distrib]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun δ _ => ?_
  ring

/-- **Lemma 20.4 for `B^(a)`, a symmetric table.** For a purified symmetric table that satisfies
the profile law, admissible multiplicities `n` on both sides and every `a`, on every multigraph
`Z_{B^(a)}(G) = ∏_v r_a(deg v) · Z_{B̂^(a)}(G)`, a loop counting twice in the degree. -/
theorem graphValue_raised_eq_prod {B : Fin l → Fin l → ℂ} (hl : 0 < l) (pure : IsPurifiedTable B)
    (symm : ∀ x y, B x y = B y x) (law : RowProfileLaw B) {n : ℝ → ℕ} (adm : Admissible B n)
    (a : ℕ) (G : MultiGraph V E) :
    graphValue (raisedTable a B) G =
      (∏ v, localFactorRaised B n a (graphDegree G v)) *
        graphValue (raisedTable a (symmetricWithoutMagnitudes B n)) G := by
  have live := live_of_isPurifiedTable pure
  have hT : transposeTable B = B := funext fun y => funext fun x => symm x y
  have decomp : ∀ x y, raisedTable a B x y = (magnitude B x : ℂ) ^ a * rowPhase B x *
      ((magnitude B y : ℂ) ^ a * rowPhase B y) * raise a (core B (rowRep B x) (rowRep B y)) := by
    intro x y
    have h := raise_entry a hl hl pure x y
    rw [hT] at h
    exact h
  have decomp' : ∀ i j, raisedTable a (symmetricWithoutMagnitudes B n) i j =
      rowPhase B (copyRow B n i) * rowPhase B (copyRow B n j) *
        raise a (core B (rowRep B (copyRow B n i)) (rowRep B (copyRow B n j))) := by
    intro i j
    unfold raisedTable
    rw [symmetricWithoutMagnitudes_apply hl live symm n i j]
    simp only [raise_mul, raise_of_norm_eq_one a (norm_rowPhase hl pure _)]
  rw [graphValue_eq_classes (raisedTable a B) (fun x => (magnitude B x : ℂ) ^ a * rowPhase B x)
      (rowRep B) (fun c c' => raise a (core B c c')) decomp G,
    graphValue_eq_classes (raisedTable a (symmetricWithoutMagnitudes B n))
      (fun i => rowPhase B (copyRow B n i)) (fun i => rowRep B (copyRow B n i))
      (fun c c' => raise a (core B c c')) decomp' G]
  simp only [twinSum_copiesRaised law adm a, Finset.prod_mul_distrib]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  ring

end Identity

end SymPlGH.Paper.Magnitudes
