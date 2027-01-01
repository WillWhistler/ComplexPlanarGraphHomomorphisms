module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.List.Pairwise
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Interval.Finset.SuccPred
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.TypeStar

/-!
# Counting edges by the pair of strands crossing there

Every edge `e` of a multigraph carries an ordered pair of strands `(b₁ e, b₂ e)`, the two
branches through its middle. For a function `q` of two strands the number of edges with
`q (b₁ e) (b₂ e) = 1` is a sum over pairs of strands, weighted by the number of edges at which
the pair crosses. When every two distinct strands cross an even number of times and `q` is
symmetric and vanishes on the diagonal, this number is even; modulo four it is twice a sum over
unordered pairs of the halved crossing numbers.

The last part is linear algebra over `𝔽₂` on the graph of strands whose weight between two
strands is half their crossing number: for three vectors in the kernel of its Laplacian the cubic
sum `∑ γ(P,P') (a_P + a_{P'}) (b_P + b_{P'}) (c_P + c_{P'})` over unordered pairs vanishes.
-/

@[expose] public section

namespace SymPlGH.Paper.OrderEight

open Finset

section Pairs

variable {E S : Type} [Fintype E] [Fintype S] (b₁ b₂ : E → S)

open Classical in
/-- The number of edges whose ordered pair of branches is `p`. -/
noncomputable def pairNumber (p : S × S) : ℕ :=
  (univ.filter fun e => (b₁ e, b₂ e) = p).card

/-- A sum over the edges of a function of the two branches is a sum over pairs of strands. -/
theorem sum_eq_sum_pairNumber {M : Type} [AddCommMonoid M] (h : S → S → M) :
    ∑ e, h (b₁ e) (b₂ e) = ∑ p : S × S, pairNumber b₁ b₂ p • h p.1 p.2 := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ (fun e => (b₁ e, b₂ e))]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => h p.1 p.2), Finset.sum_const]
  · unfold pairNumber
    congr 2
  · intro e he
    rw [Finset.mem_filter] at he
    rw [← he.2]

/-- **Even crossing numbers give even counts.** If any two distinct strands cross an even number
of times, then for a symmetric `q` vanishing on the diagonal, `∑_e q (b₁ e) (b₂ e) = 0` in
`𝔽₂`. -/
theorem sum_branches_eq_zero
    (hcr : ∀ P P' : S, P ≠ P' → Even (pairNumber b₁ b₂ (P, P') + pairNumber b₁ b₂ (P', P)))
    (q : S → S → ZMod 2) (hsymm : ∀ P P', q P P' = q P' P) (hdiag : ∀ P, q P P = 0) :
    ∑ e, q (b₁ e) (b₂ e) = 0 := by
  classical
  rw [sum_eq_sum_pairNumber]
  refine Finset.sum_involution (fun p _ => p.swap) ?_ ?_ (fun _ _ => Finset.mem_univ _)
    (fun p _ => Prod.swap_swap p)
  · rintro ⟨P, P'⟩ _
    simp only [Prod.swap_prod_mk, nsmul_eq_mul]
    rw [hsymm P' P, ← add_mul]
    by_cases h : P = P'
    · subst h
      rw [hdiag, mul_zero]
    · rw [← Nat.cast_add, (ZMod.natCast_eq_zero_iff_even).mpr (hcr P P' h), zero_mul]
  · rintro ⟨P, P'⟩ _ hne heq
    simp only [Prod.swap_prod_mk, Prod.mk.injEq] at heq
    apply hne
    rw [heq.1, hdiag, smul_zero]

/-- Half the number of crossings of two strands, modulo two. -/
noncomputable def halfCrossing (P P' : S) : ZMod 2 :=
  (((pairNumber b₁ b₂ (P, P') + pairNumber b₁ b₂ (P', P)) / 2 : ℕ) : ZMod 2)

omit [Fintype S] in
theorem halfCrossing_symm (P P' : S) : halfCrossing b₁ b₂ P P' = halfCrossing b₁ b₂ P' P := by
  unfold halfCrossing
  rw [Nat.add_comm]

section Order

variable {b₁ b₂}
variable [LinearOrder S]

/-- A sum over ordered pairs splits into the pairs `P < P'`, each taken with its swap, and the
diagonal. -/
theorem sum_pairs_split {M : Type} [AddCommMonoid M] (f : S × S → M) :
    ∑ p, f p = ∑ p ∈ univ.filter (fun p : S × S => p.1 < p.2), (f p + f p.swap) +
      ∑ P, f (P, P) := by
  classical
  have key : ∀ p : S × S, f p = ((if p.1 < p.2 then f p else 0) + (if p.2 < p.1 then f p else 0)) +
      (if p.1 = p.2 then f p else 0) := by
    intro p
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · rw [ite_eq_left h, ite_eq_right (lt_asymm h), ite_eq_right (ne_of_lt h), add_zero, add_zero]
    · rw [ite_eq_right (by rw [h]; exact lt_irrefl _), ite_eq_right (by rw [h]; exact lt_irrefl _),
        ite_eq_left h, zero_add, zero_add]
    · rw [ite_eq_right (lt_asymm h), ite_eq_left h, ite_eq_right (ne_of_gt h), zero_add, add_zero]
  have h1 : ∑ p ∈ univ.filter (fun p : S × S => p.1 < p.2), f p.swap =
      ∑ p ∈ univ.filter (fun p : S × S => p.2 < p.1), f p :=
    Finset.sum_nbij' Prod.swap Prod.swap (by simp) (by simp) (by simp) (by simp) (by simp)
  have h2 : ∑ P, f (P, P) = ∑ p ∈ univ.filter (fun p : S × S => p.1 = p.2), f p :=
    Finset.sum_nbij' (fun P => (P, P)) (fun p => p.1) (by simp) (by simp) (by simp)
      (by
        rintro ⟨a, b⟩ h
        have hab : a = b := by simpa using h
        subst hab
        rfl)
      (by simp)
  rw [Finset.sum_congr rfl fun p _ => key p, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_add_distrib, h1, h2]

variable (b₁ b₂)

theorem zmod2_indicator_cast : ∀ z : ZMod 2, (((if z = 1 then 1 else 0 : ℕ)) : ZMod 2) = z := by
  decide

/-- **Counts modulo four.** If any two distinct strands cross an even number of times, then for
a symmetric `q` vanishing on the diagonal the number of edges with `q (b₁ e) (b₂ e) = 1` is
divisible by four exactly when the sum over unordered pairs of strands of the halved crossing
number times `q` vanishes in `𝔽₂`. -/
theorem four_dvd_card_iff
    (hcr : ∀ P P' : S, P ≠ P' → Even (pairNumber b₁ b₂ (P, P') + pairNumber b₁ b₂ (P', P)))
    (q : S → S → ZMod 2) (hsymm : ∀ P P', q P P' = q P' P) (hdiag : ∀ P, q P P = 0) :
    4 ∣ (univ.filter fun e => q (b₁ e) (b₂ e) = 1).card ↔
      ∑ p ∈ univ.filter (fun p : S × S => p.1 < p.2),
        halfCrossing b₁ b₂ p.1 p.2 * q p.1 p.2 = 0 := by
  classical
  let ind : S → S → ℕ := fun P P' => if q P P' = 1 then 1 else 0
  have hc : (univ.filter fun e => q (b₁ e) (b₂ e) = 1).card = ∑ e, ind (b₁ e) (b₂ e) := by
    rw [Finset.card_filter]
  rw [hc, sum_eq_sum_pairNumber, sum_pairs_split]
  have hd : ∑ P : S, pairNumber b₁ b₂ (P, P) • ind (P, P).1 (P, P).2 = 0 :=
    Finset.sum_eq_zero fun P _ => by simp [ind, hdiag]
  rw [hd, add_zero]
  have ht : ∀ p ∈ univ.filter (fun p : S × S => p.1 < p.2),
      pairNumber b₁ b₂ p • ind p.1 p.2 + pairNumber b₁ b₂ p.swap • ind p.swap.1 p.swap.2 =
        2 * ((pairNumber b₁ b₂ p + pairNumber b₁ b₂ p.swap) / 2 * ind p.1 p.2) := by
    rintro ⟨P, P'⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [Prod.swap_prod_mk, smul_eq_mul]
    have hs : ind P' P = ind P P' := by simp only [ind, hsymm P' P]
    rw [hs, ← add_mul]
    obtain ⟨k, hk⟩ := hcr P P' (ne_of_lt hp)
    rw [hk, show (k + k) / 2 = k by omega]
    ring
  rw [Finset.sum_congr rfl ht, ← Finset.mul_sum, show (4 : ℕ) = 2 * 2 from rfl,
    Nat.mul_dvd_mul_iff_left (by norm_num), ← even_iff_two_dvd, ← ZMod.natCast_eq_zero_iff_even,
    Nat.cast_sum]
  have hcast : ∀ p ∈ univ.filter (fun p : S × S => p.1 < p.2),
      (((pairNumber b₁ b₂ p + pairNumber b₁ b₂ p.swap) / 2 * ind p.1 p.2 : ℕ) : ZMod 2) =
        halfCrossing b₁ b₂ p.1 p.2 * q p.1 p.2 := by
    intro p _
    rw [Nat.cast_mul, zmod2_indicator_cast]
    rfl
  rw [Finset.sum_congr rfl hcast]

variable (γ : S → S → ZMod 2)

/-- Over unordered pairs, a symmetric weight times a symmetrized function is the full sum. -/
theorem sum_lt_symm (hγ : ∀ P P', γ P P' = γ P' P) (f : S → S → ZMod 2) (hf : ∀ P, f P P = 0) :
    ∑ p ∈ univ.filter (fun p : S × S => p.1 < p.2), γ p.1 p.2 * (f p.1 p.2 + f p.2 p.1) =
      ∑ P, ∑ P', γ P P' * f P P' := by
  rw [← Fintype.sum_prod_type' (fun P P' => γ P P' * f P P'),
    sum_pairs_split (fun p : S × S => γ p.1 p.2 * f p.1 p.2)]
  have hz : ∑ P : S, γ P P * f P P = 0 := Finset.sum_eq_zero fun P _ => by rw [hf, mul_zero]
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [hz, add_zero]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [hγ p.2 p.1]
  ring

/-- The Laplacian over `𝔽₂` of the weighted graph on the strands. -/
def strandLaplacian (z : S → ZMod 2) (P : S) : ZMod 2 :=
  ∑ P', γ P P' * (z P + z P')

/-- Pairing with the indicator of one strand reads off a coordinate of the Laplacian. -/
theorem sum_lt_indicator (hγ : ∀ P P', γ P P' = γ P' P) (z : S → ZMod 2) (P₀ : S) :
    ∑ p ∈ univ.filter (fun p : S × S => p.1 < p.2), γ p.1 p.2 *
      (((if p.1 = P₀ then 1 else 0) + (if p.2 = P₀ then 1 else 0)) * (z p.1 + z p.2)) =
      strandLaplacian γ z P₀ := by
  let f : S → S → ZMod 2 := fun P P' => (if P = P₀ then 1 else 0) * (z P + z P')
  have hf : ∀ P, f P P = 0 := fun P => by simp only [f, CharTwo.add_self_eq_zero, mul_zero]
  have h := sum_lt_symm γ hγ f hf
  rw [Finset.sum_congr rfl (g := fun p => γ p.1 p.2 * (f p.1 p.2 + f p.2 p.1)) (fun p _ => by
    simp only [f]; ring), h]
  rw [Finset.sum_eq_single P₀]
  · unfold strandLaplacian
    simp [f]
  · intro P _ hP
    exact Finset.sum_eq_zero fun P' _ => by simp [f, hP]
  · intro h; exact absurd (Finset.mem_univ _) h

omit [LinearOrder S] in
theorem sum_weight_mul_of_laplacian (x : S → ZMod 2) (hx : ∀ P, strandLaplacian γ x P = 0)
    (P : S) : ∑ P', γ P P' * x P' = x P * ∑ P', γ P P' := by
  have h := hx P
  unfold strandLaplacian at h
  simp only [mul_add, Finset.sum_add_distrib] at h
  rw [Finset.mul_sum]
  have hc : ∑ P', γ P P' * x P = ∑ P', x P * γ P P' := Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [hc] at h
  have two : (2 : ZMod 2) = 0 := rfl
  linear_combination h - (∑ P', x P * γ P P') * two

/-- **The cubic sum vanishes on the kernel of the Laplacian.** For `a, b, c` with
`L_Γ a = L_Γ b = L_Γ c = 0`, the sum over unordered pairs of strands of
`γ(P,P') (a_P + a_{P'}) (b_P + b_{P'}) (c_P + c_{P'})` is zero in `𝔽₂`. -/
theorem sum_lt_cubic_eq_zero (hγ : ∀ P P', γ P P' = γ P' P) (a b c : S → ZMod 2)
    (ha : ∀ P, strandLaplacian γ a P = 0) (hb : ∀ P, strandLaplacian γ b P = 0)
    (hc : ∀ P, strandLaplacian γ c P = 0) :
    ∑ p ∈ univ.filter (fun p : S × S => p.1 < p.2), γ p.1 p.2 *
      ((a p.1 + a p.2) * (b p.1 + b p.2) * (c p.1 + c p.2)) = 0 := by
  let F : S → S → ZMod 2 := fun P P' =>
    a P * b P * c P + a P * b P * c P' + a P * b P' * c P + a P' * b P * c P
  have four : (4 : ZMod 2) = 0 := rfl
  have hF : ∀ P, F P P = 0 := fun P => by
    simp only [F]
    linear_combination (a P * b P * c P) * four
  rw [Finset.sum_congr rfl (g := fun p => γ p.1 p.2 * (F p.1 p.2 + F p.2 p.1)) (fun p _ => by
    simp only [F]; ring), sum_lt_symm γ hγ F hF]
  calc ∑ P, ∑ P', γ P P' * F P P' =
      ∑ P, (a P * b P * c P * ∑ P', γ P P' + a P * b P * ∑ P', γ P P' * c P' +
        a P * c P * ∑ P', γ P P' * b P' + b P * c P * ∑ P', γ P P' * a P') := by
        refine Finset.sum_congr rfl fun P _ => ?_
        simp only [F, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun P' _ => by ring
    _ = ∑ P, (4 : ZMod 2) * (a P * b P * c P * ∑ P', γ P P') := by
        refine Finset.sum_congr rfl fun P _ => ?_
        rw [sum_weight_mul_of_laplacian γ c hc, sum_weight_mul_of_laplacian γ b hb,
          sum_weight_mul_of_laplacian γ a ha]
        ring
    _ = 0 := by simp [four]

end Order

end Pairs

end SymPlGH.Paper.OrderEight
