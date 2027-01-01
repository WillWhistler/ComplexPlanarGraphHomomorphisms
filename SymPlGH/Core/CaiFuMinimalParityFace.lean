module

public import SymPlGH.Statement.Defs

/-!
# Cai–Fu's minimal opposite-parity support face

In the proof of Cai–Fu Lemma 3.1, a supported pair of Boolean
assignments with opposite parity is chosen at minimum Hamming
distance. Pinning every coordinate on which the pair agrees leaves a
face whose only supported assignments are the two endpoints. This is
the exact general-arity support reduction proved here. It is an
algebraic statement about ordered Boolean tables; the paper's later
planar equality contractions and adaptive oracle reduction are
separate obligations.
-/

@[expose] public section

namespace SymPlGH.Core.CaiFu

open SymPlGH.Statement

variable {n : ℕ}

/-- Hamming distance on ordered Boolean port assignments. -/
def booleanHammingDistance
    (x y : Fin n → Fin 2) : ℕ :=
  ∑ port : Fin n, if x port = y port then 0 else 1

/-- Ordinary Hamming weight of an ordered Boolean assignment. -/
def booleanHammingWeight
    (x : Fin n → Fin 2) : ℕ :=
  ∑ port : Fin n, (x port).val

/-- The Hamming distance has the parity of the sum of the weights. -/
theorem booleanHammingDistance_mod_two
    (x y : Fin n → Fin 2) :
    booleanHammingDistance x y % 2 =
      (booleanHammingWeight x + booleanHammingWeight y) % 2 := by
  have hpoint : ∀ port : Fin n,
      (if x port = y port then (0 : ℕ) else 1) % 2 =
        ((x port).val + (y port).val) % 2 := by
    intro port
    have hbit (a b : Fin 2) :
        (if a = b then (0 : ℕ) else 1) % 2 =
          (a.val + b.val) % 2 := by
      fin_cases a <;> fin_cases b <;> decide
    exact hbit (x port) (y port)
  calc
    booleanHammingDistance x y % 2 =
        (∑ port : Fin n,
          (if x port = y port then (0 : ℕ) else 1) % 2) % 2 := by
      exact Finset.sum_nat_mod Finset.univ 2 _
    _ = (∑ port : Fin n,
          ((x port).val + (y port).val) % 2) % 2 := by
      congr 1
      apply Finset.sum_congr rfl
      intro port _
      exact hpoint port
    _ = (∑ port : Fin n,
          ((x port).val + (y port).val)) % 2 := by
      exact (Finset.sum_nat_mod Finset.univ 2 _).symm
    _ = (booleanHammingWeight x + booleanHammingWeight y) % 2 := by
      simp [booleanHammingWeight, Finset.sum_add_distrib]

/-- Two Boolean words are at odd Hamming distance exactly when their weights have different
    parities. -/
theorem booleanHammingDistance_odd_iff_weight_parity_ne
    (x y : Fin n → Fin 2) :
    booleanHammingDistance x y % 2 = 1 ↔
      booleanHammingWeight x % 2 ≠
        booleanHammingWeight y % 2 := by
  rw [booleanHammingDistance_mod_two]
  omega

/-- The Hamming distance is zero exactly for equal words. -/
theorem booleanHammingDistance_eq_zero_iff
    (x y : Fin n → Fin 2) :
    booleanHammingDistance x y = 0 ↔ x = y := by
  constructor
  · intro hzero
    funext port
    have hterm :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (s := (Finset.univ : Finset (Fin n)))
        (f := fun i => if x i = y i then (0 : ℕ) else 1)
        (by simp)).mp hzero port (Finset.mem_univ port)
    by_contra hne
    simp [hne] at hterm
  · intro heq
    subst y
    simp [booleanHammingDistance]

private theorem boolean_pair_indicator_sum
    (a b c : Fin 2)
    (hfixed : a = b → c = a) :
    (if c = a then (0 : ℕ) else 1) +
      (if c = b then 0 else 1) =
        (if a = b then 0 else 1) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp_all

/-- On the coordinate face spanned by `x` and `y`, distances to the
two endpoints add to their mutual distance. -/
theorem booleanHammingDistance_face_sum
    (x y z : Fin n → Fin 2)
    (hfixed : ∀ port, x port = y port → z port = x port) :
    booleanHammingDistance z x +
      booleanHammingDistance z y =
        booleanHammingDistance x y := by
  simp only [booleanHammingDistance, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro port _
  exact boolean_pair_indicator_sum
    (x port) (y port) (z port) (hfixed port)

/-- A supported pair has opposite Boolean parity exactly when its
Hamming distance is odd. The distance formulation is stable under
pinning common coordinates. -/
def MixedParitySupport
    {K : Type} [Zero K]
    (table : (Fin n → Fin 2) → K) : Prop :=
  ∃ x y, table x ≠ 0 ∧ table y ≠ 0 ∧
    booleanHammingDistance x y % 2 = 1

/-- Mixed parity support means support words of both weight parities. -/
theorem mixedParitySupport_iff_weight_parities
    {K : Type} [Zero K]
    (table : (Fin n → Fin 2) → K) :
    MixedParitySupport table ↔
      ∃ x y, table x ≠ 0 ∧ table y ≠ 0 ∧
        booleanHammingWeight x % 2 ≠
          booleanHammingWeight y % 2 := by
  simp only [MixedParitySupport,
    booleanHammingDistance_odd_iff_weight_parity_ne]

/-- Select a closest opposite-parity supported pair. This is a
global minimum over the finite ordered Boolean table, not a
minimum relative to a previously chosen support point. -/
theorem exists_minimal_mixedParity_pair
    {K : Type} [Zero K]
    (table : (Fin n → Fin 2) → K)
    (hmixed : MixedParitySupport table) :
    ∃ x y, table x ≠ 0 ∧ table y ≠ 0 ∧
      booleanHammingDistance x y % 2 = 1 ∧
      ∀ u v, table u ≠ 0 → table v ≠ 0 →
        booleanHammingDistance u v % 2 = 1 →
          booleanHammingDistance x y ≤
            booleanHammingDistance u v := by
  classical
  let feasible : ℕ → Prop := fun distance =>
    ∃ x y, table x ≠ 0 ∧ table y ≠ 0 ∧
      booleanHammingDistance x y % 2 = 1 ∧
      booleanHammingDistance x y = distance
  have hex : ∃ distance, feasible distance := by
    obtain ⟨x, y, hx, hy, hodd⟩ := hmixed
    exact ⟨booleanHammingDistance x y,
      x, y, hx, hy, hodd, rfl⟩
  obtain ⟨x, y, hx, hy, hodd, hdistance⟩ :=
    Nat.find_spec hex
  refine ⟨x, y, hx, hy, hodd, ?_⟩
  intro u v hu hv huv
  rw [hdistance]
  exact Nat.find_min' hex ⟨u, v, hu, hv, huv, rfl⟩

/-- Minimality excludes every other supported point from the face
obtained by pinning the coordinates shared by the chosen pair. -/
theorem minimal_mixedParity_face_support
    {K : Type} [Zero K]
    (table : (Fin n → Fin 2) → K)
    (x y : Fin n → Fin 2)
    (hx : table x ≠ 0)
    (hy : table y ≠ 0)
    (hodd : booleanHammingDistance x y % 2 = 1)
    (hminimal : ∀ u v, table u ≠ 0 → table v ≠ 0 →
      booleanHammingDistance u v % 2 = 1 →
        booleanHammingDistance x y ≤
          booleanHammingDistance u v)
    (z : Fin n → Fin 2)
    (hfixed : ∀ port, x port = y port → z port = x port)
    (hzx : z ≠ x) (hzy : z ≠ y) :
    table z = 0 := by
  by_contra hz
  have hsum := booleanHammingDistance_face_sum x y z hfixed
  have hzx : booleanHammingDistance z x ≠ 0 := by
    intro hzero
    exact hzx ((booleanHammingDistance_eq_zero_iff z x).mp hzero)
  have hzy : booleanHammingDistance z y ≠ 0 := by
    intro hzero
    exact hzy ((booleanHammingDistance_eq_zero_iff z y).mp hzero)
  have hparity :
      booleanHammingDistance z x % 2 = 1 ∨
        booleanHammingDistance z y % 2 = 1 := by
    omega
  rcases hparity with hzxOdd | hzyOdd
  · have hle := hminimal z x hz hx hzxOdd
    omega
  · have hle := hminimal z y hz hy hzyOdd
    omega

end SymPlGH.Core.CaiFu
