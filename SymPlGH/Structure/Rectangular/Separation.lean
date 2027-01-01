module

public import SymPlGH.Structure.Tools.Specialization
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import SymPlGH.Util.SharedFacts

/-!
# The separating specialization of (Section 18)

Section 18, the free-coordinate map `a ↦ 2 ^ ℓ(v(a))`: for a
finite table `f` with a nontorsion ratio of two nonzero entries there
is a zero-preserving specialization to nonnegative rationals that
separates those two entries and identifies every two entries with a
torsion ratio. This is the first step of Theorem 26.1 and of the
necessity of Theorem 20.2.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Structure.Rectangular

open SymPlGH.Structure.Tools
open scoped Classical BigOperators

/- Copied from this repository,
`SymPlGH/Problem/SchurRatioSeparation.lean` (private there). -/
/-- Every element of infinite order in a finitely generated commutative group is moved by some
    integer character. -/
alias exists_integerCharacter_of_nontorsion := SymPlGH.Shared.exists_integerCharacter_of_nontorsion

/-- A torsion element of `Multiplicative ℤ` is trivial. -/
theorem multiplicativeInt_eq_one_of_isOfFinOrder {g : Multiplicative ℤ} (h : IsOfFinOrder g) :
    g = 1 := by
  obtain ⟨n, hn, pow⟩ := isOfFinOrder_iff_pow_eq_one.mp h
  have : n * Multiplicative.toAdd g = 0 := by
    have := congrArg Multiplicative.toAdd pow
    simpa [toAdd_pow] using this
  rcases mul_eq_zero.mp this with h0 | h0
  · omega
  · exact (Multiplicative.toAdd.injective (by simpa using h0))

variable {X K : Type} [Fintype X] [Field K]

/-- **The separating specialization** (Lemma 18.5): a nontorsion
ratio of two nonzero entries of a finite table is separated by a
zero-preserving specialization to nonnegative rationals, with zeros
exactly at the zeros of the table, that identifies every two nonzero
entries with a torsion ratio. -/
theorem exists_separatingSpecialization [CharZero K] (f : X → K) {i j : X}
    (hi : f i ≠ 0) (hj : f j ≠ 0) (free : ¬ IsOfFinOrder (f i / f j)) :
    ∃ v : X → ℚ, (∀ x, 0 ≤ v x) ∧ (∀ x, v x = 0 ↔ f x = 0) ∧
      IsZeroPreservingSpecialization f (fun x => (v x : K)) ∧ v i ≠ v j ∧
      ∀ x x', f x ≠ 0 → f x' ≠ 0 → IsOfFinOrder (f x / f x') → v x = v x' := by
  let unit (x : X) : Kˣ := if h : f x = 0 then 1 else Units.mk0 (f x) h
  let A := Subgroup.closure (Set.range unit)
  let : Finite (Set.range unit) := (Set.finite_range unit).to_subtype
  let : Group.FG A := Subgroup.instIsMulFGSubtypeMemClosureOfFiniteElem _
  let entry (x : X) : A := ⟨unit x, Subgroup.subset_closure ⟨x, rfl⟩⟩
  have entryRead (x : X) (h : f x ≠ 0) : ((entry x : Kˣ) : K) = f x := by
    simp [entry, unit, h]
  let read : A →* K := (Units.coeHom K).comp A.subtype
  have readInjective : Function.Injective read :=
    Units.val_injective.comp Subtype.val_injective
  have ratioRead (x x' : X) (h : f x ≠ 0) (h' : f x' ≠ 0) :
      read (entry x / entry x') = f x / f x' := by
    simp only [read, map_div, MonoidHom.coe_comp, Function.comp_apply, Subgroup.coe_subtype,
      Units.coeHom_apply]
    rw [entryRead x h, entryRead x' h']
  have torsionIff (x x' : X) (h : f x ≠ 0) (h' : f x' ≠ 0) :
      IsOfFinOrder (entry x / entry x') ↔ IsOfFinOrder (f x / f x') := by
    rw [← ratioRead x x' h h']
    exact readInjective.isOfFinOrder_iff.symm
  obtain ⟨χ, separated⟩ := exists_integerCharacter_of_nontorsion (entry i / entry j)
    (fun t => free ((torsionIff i j hi hj).mp t))
  let two : ℚˣ := Units.mk0 2 two_ne_zero
  let ψ : A →* ℚˣ := (zpowersHom ℚˣ two).comp χ
  let w (x : X) : ℚ := (ψ (entry x) : ℚ)
  have wRead (g : A) : ((ψ g : ℚˣ) : ℚ) = (2 : ℚ) ^ Multiplicative.toAdd (χ g) := by
    simp [ψ, two, Units.val_zpow_eq_zpow_val]
  have wPos (x : X) : 0 < w x := by
    simp only [w, wRead]
    positivity
  let v (x : X) : ℚ := if f x = 0 then 0 else w x
  refine ⟨v, fun x => ?_, fun x => ?_, ⟨fun x h => by simp [v, h], fun m n live same => ?_⟩, ?_,
    fun x x' h h' t => ?_⟩
  · by_cases h : f x = 0
    · simp [v, h]
    · simp only [v, h, ite_false]
      exact (wPos x).le
  · by_cases h : f x = 0
    · simp [v, h]
    · simp only [v, h, ite_false, iff_false]
      exact (wPos x).ne'
  · -- monomials: every used entry is nonzero
    have usedM (x : X) (hm : m x ≠ 0) : f x ≠ 0 := by
      intro zero
      exact live (Finset.prod_eq_zero (Finset.mem_univ x) (by rw [zero, zero_pow hm]))
    have usedN (x : X) (hn : n x ≠ 0) : f x ≠ 0 := by
      intro zero
      exact (same ▸ live) (Finset.prod_eq_zero (Finset.mem_univ x) (by rw [zero, zero_pow hn]))
    have entryPow (k : X → ℕ) (used : ∀ x, k x ≠ 0 → f x ≠ 0) :
        read (∏ x, entry x ^ k x) = ∏ x, f x ^ k x := by
      rw [map_prod]
      apply Finset.prod_congr rfl
      intro x _
      rw [map_pow]
      by_cases hk : k x = 0
      · simp [hk]
      · change ((entry x : Kˣ) : K) ^ k x = _
        rw [entryRead x (used x hk)]
    have equalEntries : (∏ x, entry x ^ m x) = ∏ x, entry x ^ n x :=
      readInjective (by rw [entryPow m usedM, entryPow n usedN, same])
    have valuePow (k : X → ℕ) (used : ∀ x, k x ≠ 0 → f x ≠ 0) :
        ∏ x, ((v x : ℚ) : K) ^ k x = (((ψ (∏ x, entry x ^ k x) : ℚˣ) : ℚ) : K) := by
      rw [map_prod, Units.coe_prod, Rat.cast_prod]
      apply Finset.prod_congr rfl
      intro x _
      rw [map_pow, Units.val_pow_eq_pow_val, Rat.cast_pow]
      by_cases hk : k x = 0
      · simp [hk]
      · simp [v, used x hk, w]
    rw [valuePow m usedM, valuePow n usedN, equalEntries]
  · intro equal
    have hv : w i = w j := by simpa [v, hi, hj] using equal
    apply separated
    have unitEq : ψ (entry i / entry j) = 1 := by
      rw [map_div, div_eq_one]
      exact Units.val_injective hv
    have exponent : Multiplicative.toAdd (χ (entry i / entry j)) = 0 := by
      have h := congrArg (fun u : ℚˣ => (u : ℚ)) unitEq
      simp only [wRead, Units.val_one] at h
      exact (zpow_right_strictMono₀ (by norm_num : (1 : ℚ) < 2)).injective (h.trans (zpow_zero _).symm)
    exact Multiplicative.toAdd.injective exponent
  · have trivial : χ (entry x / entry x') = 1 :=
      multiplicativeInt_eq_one_of_isOfFinOrder (χ.isOfFinOrder ((torsionIff x x' h h').mpr t))
    have unitEq : ψ (entry x) = ψ (entry x') := by
      rw [← div_eq_one, ← map_div]
      simp [ψ, trivial]
    simp [v, h, h', w, unitEq]

end SymPlGH.Structure.Rectangular
