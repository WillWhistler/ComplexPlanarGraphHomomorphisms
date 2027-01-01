module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Complex.Basic
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Regular
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Option
public import Mathlib.GroupTheory.Perm.Support.Finset.Card
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.TypeStar
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.WithTopology

/-!
# Flat matrices

Section 43 (equalities of actual matrices are checked in these
conventions) and Theorem 45.2 (adjoints, Gram matrices, projections,
products and the like are polynomial tests in real coordinates). A map between two
words is read as a matrix whose rows and columns are numbered by the
row-major order of the coordinate tuples. Such a matrix is a function
`ℕ → ℕ → ℂ` vanishing outside its box (`FM`, `Boxed`). Products, Kronecker
products, adjoints and identities are defined with explicit sizes so that
their values vanish outside the box; the identities between them
(`fmul_assoc`, `fmul_fkron`, `fkron_assoc`, `fkron_fid`, ...) then hold as
equalities of functions.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSimpArgs false

namespace SymPlGH.Decision.Compile

open Finset

/-- Flat matrices: rows and columns numbered by naturals. -/
abbrev FM := ℕ → ℕ → ℂ

/-- Vanishing outside the box of `r` rows and `c` columns. -/
def Boxed (r c : ℕ) (A : FM) : Prop := ∀ i j, ¬ (i < r ∧ j < c) → A i j = 0

/-- Restriction to a box. -/
def fbox (r c : ℕ) (A : FM) : FM := fun i j => if i < r ∧ j < c then A i j else 0

/-- The product of an `r × n` and an `n × c` matrix. -/
def fmul (r n c : ℕ) (A B : FM) : FM := fun i j =>
  if i < r ∧ j < c then ∑ k ∈ range n, A i k * B k j else 0

/-- The Kronecker product of an `r₁ × c₁` and an `r₂ × c₂` matrix. -/
def fkron (r₁ c₁ r₂ c₂ : ℕ) (A B : FM) : FM := fun i j =>
  if i < r₁ * r₂ ∧ j < c₁ * c₂ then A (i / r₂) (j / c₂) * B (i % r₂) (j % c₂) else 0

/-- The identity of size `n`. -/
def fid (n : ℕ) : FM := fun i j => if i = j ∧ i < n then 1 else 0

/-- The conjugate transpose of an `r × c` matrix. -/
def fadj (r c : ℕ) (A : FM) : FM := fun i j => if i < c ∧ j < r then star (A j i) else 0

section

variable {r c n m : ℕ} {A B C : FM}

/-- The box `fbox r c A` is boxed at `r × c`. -/
theorem boxed_fbox (r c : ℕ) (A : FM) : Boxed r c (fbox r c A) := fun i j h => by
  simp [fbox, h]

/-- Boxing a matrix already boxed at `r × c` does not change it. -/
theorem fbox_of_boxed (h : Boxed r c A) : fbox r c A = A := by
  funext i j; unfold fbox; split_ifs with hij
  · rfl
  · exact (h i j hij).symm

/-- The flat product `fmul r n c A B` is boxed at `r × c`. -/
theorem boxed_fmul (r n c : ℕ) (A B : FM) : Boxed r c (fmul r n c A B) := fun i j h => by
  simp [fmul, h]

/-- The flat Kronecker product is boxed at the products of the dimensions. -/
theorem boxed_fkron (r₁ c₁ r₂ c₂ : ℕ) (A B : FM) : Boxed (r₁ * r₂) (c₁ * c₂) (fkron r₁ c₁ r₂ c₂ A B) :=
  fun i j h => by simp [fkron, h]

/-- The flat identity `fid n` is boxed at `n × n`. -/
theorem boxed_fid (n : ℕ) : Boxed n n (fid n) := fun i j h => by
  unfold fid; split_ifs with h'
  · exact absurd ⟨h'.2, h'.1 ▸ h'.2⟩ h
  · rfl

/-- The flat adjoint `fadj r c A` is boxed at `c × r`. -/
theorem boxed_fadj (r c : ℕ) (A : FM) : Boxed c r (fadj r c A) := fun i j h => by
  simp [fadj, h]

/-- The zero matrix is boxed at every size. -/
theorem boxed_zero (r c : ℕ) : Boxed r c 0 := fun _ _ _ => rfl

/-- Matrices boxed at `r × c` are closed under addition. -/
theorem Boxed.add (ha : Boxed r c A) (hb : Boxed r c B) : Boxed r c (A + B) := fun i j h => by
  simp [ha i j h, hb i j h]

/-- Matrices boxed at `r × c` are closed under scalar multiplication. -/
theorem Boxed.smul (a : ℂ) (ha : Boxed r c A) : Boxed r c (a • A) := fun i j h => by
  simp [ha i j h]

/-- Matrices boxed at `r × c` are closed under finite sums. -/
theorem Boxed.sum {ι : Type*} (s : Finset ι) {f : ι → FM} (h : ∀ t ∈ s, Boxed r c (f t)) :
    Boxed r c (∑ t ∈ s, f t) := fun i j hij => by
  simp only [Finset.sum_apply]
  exact Finset.sum_eq_zero fun t ht => h t ht i j hij

/-- Being boxed respects equalities of the dimensions. -/
theorem Boxed.mono {r' c' : ℕ} (h : Boxed r c A) (hr : r = r') (hc : c = c') : Boxed r' c' A :=
  hr ▸ hc ▸ h

/-- Two boxed matrices agree when they agree inside the box. -/
theorem Boxed.ext (ha : Boxed r c A) (hb : Boxed r c B) (h : ∀ i < r, ∀ j < c, A i j = B i j) :
    A = B := by
  funext i j
  by_cases hij : i < r ∧ j < c
  · exact h i hij.1 j hij.2
  · rw [ha i j hij, hb i j hij]

/-- The flat product is associative. -/
theorem fmul_assoc (r m n c : ℕ) (A B C : FM) :
    fmul r n c (fmul r m n A B) C = fmul r m c A (fmul m n c B C) := by
  funext i j
  simp only [fmul]
  split_ifs with h
  · have e1 : ∀ k ∈ range n, (if i < r ∧ k < n then ∑ l ∈ range m, A i l * B l k else 0) * C k j =
        ∑ l ∈ range m, A i l * B l k * C k j := fun k hk => by
      rw [ite_eq_left ⟨h.1, mem_range.1 hk⟩, sum_mul]
    have e2 : ∀ l ∈ range m, A i l * (if l < m ∧ j < c then ∑ k ∈ range n, B l k * C k j else 0) =
        ∑ k ∈ range n, A i l * B l k * C k j := fun l hl => by
      rw [ite_eq_left ⟨mem_range.1 hl, h.2⟩, mul_sum]
      exact sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
    rw [sum_congr rfl e1, sum_congr rfl e2, sum_comm]
  · rfl

/-- The flat identity is a left unit for matrices boxed at its size. -/
theorem fmul_fid_left (h : Boxed r c A) : fmul r r c (fid r) A = A := by
  refine Boxed.ext (boxed_fmul _ _ _ _ _) h fun i hi j hj => ?_
  simp only [fmul, fid, ite_eq_left (And.intro hi hj)]
  rw [sum_eq_single i]
  · simp [hi]
  · intro k _ hk; simp [Ne.symm hk]
  · intro h'; exact absurd (mem_range.2 hi) h'

/-- The flat identity is a right unit for matrices boxed at its size. -/
theorem fmul_fid_right (h : Boxed r c A) : fmul r c c A (fid c) = A := by
  refine Boxed.ext (boxed_fmul _ _ _ _ _) h fun i hi j hj => ?_
  simp only [fmul, fid, ite_eq_left (And.intro hi hj)]
  rw [sum_eq_single j]
  · simp [hj]
  · intro k _ hk; simp [hk]
  · intro h'; exact absurd (mem_range.2 hj) h'

/-- The flat product only reads the box of its left factor. -/
theorem fmul_fbox_left (r n c : ℕ) (A B : FM) : fmul r n c (fbox r n A) B = fmul r n c A B := by
  funext i j; simp only [fmul]; split_ifs with h
  · exact sum_congr rfl fun k hk => by rw [fbox, ite_eq_left ⟨h.1, mem_range.1 hk⟩]
  · rfl

/-- The flat product only reads the box of its right factor. -/
theorem fmul_fbox_right (r n c : ℕ) (A B : FM) : fmul r n c A (fbox n c B) = fmul r n c A B := by
  funext i j; simp only [fmul]; split_ifs with h
  · exact sum_congr rfl fun k hk => by rw [fbox, ite_eq_left ⟨mem_range.1 hk, h.2⟩]
  · rfl

/-- Summing over `range (a * b)` as a double sum by quotient and remainder. -/
theorem sum_range_mul (a b : ℕ) (f : ℕ → ℂ) :
    ∑ k ∈ range (a * b), f k = ∑ x ∈ range a, ∑ y ∈ range b, f (x * b + y) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

/-- If `i < a * b` then `i / b < a`. -/
theorem div_lt_of_lt_mul' {i a b : ℕ} (h : i < a * b) : i / b < a :=
  Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at h)

/-- If `i < a * b` then `b` is positive. -/
alias pos_of_lt_mul_right := Nat.pos_of_lt_mul_left

/-- **Mixed product.** -/
theorem fmul_fkron (r₁ n₁ c₁ r₂ n₂ c₂ : ℕ) (A B C D : FM) :
    fmul (r₁ * r₂) (n₁ * n₂) (c₁ * c₂) (fkron r₁ n₁ r₂ n₂ A B) (fkron n₁ c₁ n₂ c₂ C D) =
      fkron r₁ c₁ r₂ c₂ (fmul r₁ n₁ c₁ A C) (fmul r₂ n₂ c₂ B D) := by
  funext i j
  simp only [fmul, fkron]
  by_cases h : i < r₁ * r₂ ∧ j < c₁ * c₂
  · have hi1 := div_lt_of_lt_mul' h.1
    have hj1 := div_lt_of_lt_mul' h.2
    have hr2 := pos_of_lt_mul_right h.1
    have hc2 := pos_of_lt_mul_right h.2
    rw [ite_eq_left h, ite_eq_left h, ite_eq_left ⟨hi1, hj1⟩,
      ite_eq_left ⟨Nat.mod_lt _ hr2, Nat.mod_lt _ hc2⟩, sum_mul_sum, sum_range_mul]
    refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
    have hx' := mem_range.1 hx
    have hy' := mem_range.1 hy
    have hn2 : 0 < n₂ := Nat.lt_of_le_of_lt (Nat.zero_le _) hy'
    have hk : x * n₂ + y < n₁ * n₂ := by nlinarith
    have hd : (x * n₂ + y) / n₂ = x := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn2, Nat.div_eq_of_lt hy', Nat.zero_add]
    have hm : (x * n₂ + y) % n₂ = y := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy']
    rw [ite_eq_left ⟨h.1, hk⟩, ite_eq_left ⟨hk, h.2⟩, hd, hm]
    ring
  · rw [ite_eq_right h, ite_eq_right h]

/-- **Associativity of the Kronecker product.** -/
theorem fkron_assoc (r₁ c₁ r₂ c₂ r₃ c₃ : ℕ) (A B C : FM) :
    fkron r₁ c₁ (r₂ * r₃) (c₂ * c₃) A (fkron r₂ c₂ r₃ c₃ B C) =
      fkron (r₁ * r₂) (c₁ * c₂) r₃ c₃ (fkron r₁ c₁ r₂ c₂ A B) C := by
  funext i j
  simp only [fkron]
  by_cases h : i < r₁ * (r₂ * r₃) ∧ j < c₁ * (c₂ * c₃)
  · have h' : i < r₁ * r₂ * r₃ ∧ j < c₁ * c₂ * c₃ := by rw [Nat.mul_assoc, Nat.mul_assoc]; exact h
    have hr := pos_of_lt_mul_right h.1
    have hc := pos_of_lt_mul_right h.2
    rw [ite_eq_left h, ite_eq_left h', ite_eq_left ⟨Nat.mod_lt _ hr, Nat.mod_lt _ hc⟩,
      ite_eq_left ⟨div_lt_of_lt_mul' h'.1, div_lt_of_lt_mul' h'.2⟩]
    have e1 : ∀ a b c : ℕ, a / c / b = a / (b * c) := fun a b c => by
      rw [Nat.div_div_eq_div_mul, Nat.mul_comm]
    rw [e1 i r₂ r₃, e1 j c₂ c₃, Nat.mod_mul_left_div_self, Nat.mod_mul_left_div_self,
      Nat.mod_mul_left_mod, Nat.mod_mul_left_mod]
    ring
  · have h' : ¬ (i < r₁ * r₂ * r₃ ∧ j < c₁ * c₂ * c₃) := by rw [Nat.mul_assoc, Nat.mul_assoc]; exact h
    rw [ite_eq_right h, ite_eq_right h']

/-- The flat Kronecker product of identities is the identity. -/
theorem fkron_fid (n m : ℕ) : fkron n n m m (fid n) (fid m) = fid (n * m) := by
  refine Boxed.ext (boxed_fkron _ _ _ _ _ _) (boxed_fid _) fun i hi j hj => ?_
  have hm := pos_of_lt_mul_right hi
  have e : i = j ↔ i / m = j / m ∧ i % m = j % m := by
    constructor
    · rintro rfl; exact ⟨rfl, rfl⟩
    · rintro ⟨h1, h2⟩; rw [← Nat.div_add_mod i m, ← Nat.div_add_mod j m, h1, h2]
  simp only [fkron, fid, ite_eq_left (And.intro hi hj)]
  rw [if_congr (Iff.of_eq (propext (and_iff_left (div_lt_of_lt_mul' hi)))) rfl rfl,
    if_congr (Iff.of_eq (propext (and_iff_left (Nat.mod_lt i hm)))) rfl rfl,
    if_congr (Iff.of_eq (propext (and_iff_left hi))) rfl rfl]
  by_cases h1 : i / m = j / m <;> by_cases h2 : i % m = j % m <;> simp [h1, h2, e]

/-- The flat adjoint of a product is the product of the adjoints in reverse order. -/
theorem fadj_fmul (r n c : ℕ) (A B : FM) :
    fadj r c (fmul r n c A B) = fmul c n r (fadj n c B) (fadj r n A) := by
  funext i j
  simp only [fadj, fmul]
  by_cases h : i < c ∧ j < r
  · simp only [h, h.1, h.2, and_self, ite_true, star_sum]
    refine sum_congr rfl fun k hk => ?_
    simp [mem_range.1 hk, h.1, h.2, mul_comm]
  · rw [ite_eq_right h, ite_eq_right h]

/-- The flat adjoint of a Kronecker product is the Kronecker product of the adjoints. -/
theorem fadj_fkron (r₁ c₁ r₂ c₂ : ℕ) (A B : FM) :
    fadj (r₁ * r₂) (c₁ * c₂) (fkron r₁ c₁ r₂ c₂ A B) =
      fkron c₁ r₁ c₂ r₂ (fadj r₁ c₁ A) (fadj r₂ c₂ B) := by
  funext i j
  simp only [fadj, fkron]
  by_cases h : i < c₁ * c₂ ∧ j < r₁ * r₂
  · have hc := pos_of_lt_mul_right h.1
    have hr := pos_of_lt_mul_right h.2
    simp [h.1, h.2, div_lt_of_lt_mul' h.1, div_lt_of_lt_mul' h.2, Nat.mod_lt _ hc,
      Nat.mod_lt _ hr, mul_comm]
  · rw [ite_eq_right h, ite_eq_right h]

/-- The flat adjoint of the identity is the identity. -/
theorem fadj_fid (n : ℕ) : fadj n n (fid n) = fid n := by
  funext i j
  simp only [fadj, fid]
  by_cases h : i < n ∧ j < n
  · rw [ite_eq_left h]
    by_cases e : i = j
    · subst e; simp [h.1]
    · simp [e, Ne.symm e]
  · rw [ite_eq_right h]
    by_cases e : i = j
    · subst e; simp only [true_and]; rw [ite_eq_right]; exact fun hi => h ⟨hi, hi⟩
    · simp [e]

/-- The flat adjoint is an involution on boxed matrices. -/
theorem fadj_fadj (h : Boxed r c A) : fadj c r (fadj r c A) = A := by
  refine Boxed.ext (boxed_fadj _ _ _) h fun i hi j hj => ?_
  simp [fadj, hi, hj]

/-- The flat adjoint only reads the box of its argument. -/
theorem fadj_fbox (r c : ℕ) (A : FM) : fadj r c (fbox r c A) = fadj r c A := by
  funext i j; simp only [fadj, fbox]; split_ifs <;> simp_all

/-- The flat adjoint is additive. -/
theorem fadj_add (r c : ℕ) (A B : FM) : fadj r c (A + B) = fadj r c A + fadj r c B := by
  funext i j; simp only [fadj, Pi.add_apply]; split_ifs <;> simp

/-- The flat adjoint is conjugate linear. -/
theorem fadj_smul (r c : ℕ) (a : ℂ) (A : FM) : fadj r c (a • A) = star a • fadj r c A := by
  funext i j; simp only [fadj, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp [mul_comm]

/-- The flat adjoint of zero is zero. -/
theorem fadj_zero (r c : ℕ) : fadj r c 0 = 0 := by
  funext i j; simp [fadj]

/-- The flat product is additive in its left factor. -/
theorem fmul_add_left (r n c : ℕ) (A A' B : FM) :
    fmul r n c (A + A') B = fmul r n c A B + fmul r n c A' B := by
  funext i j; simp only [fmul, Pi.add_apply]; split_ifs
  · rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ => add_mul _ _ _
  · simp

/-- The flat product is additive in its right factor. -/
theorem fmul_add_right (r n c : ℕ) (A B B' : FM) :
    fmul r n c A (B + B') = fmul r n c A B + fmul r n c A B' := by
  funext i j; simp only [fmul, Pi.add_apply]; split_ifs
  · rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ => mul_add _ _ _
  · simp

/-- The flat product is linear in its left factor under scalars. -/
theorem fmul_smul_left (r n c : ℕ) (a : ℂ) (A B : FM) :
    fmul r n c (a • A) B = a • fmul r n c A B := by
  funext i j; simp only [fmul, Pi.smul_apply, smul_eq_mul]; split_ifs
  · rw [mul_sum]; exact sum_congr rfl fun _ _ => mul_assoc _ _ _
  · simp

/-- The flat product is linear in its right factor under scalars. -/
theorem fmul_smul_right (r n c : ℕ) (a : ℂ) (A B : FM) :
    fmul r n c A (a • B) = a • fmul r n c A B := by
  funext i j; simp only [fmul, Pi.smul_apply, smul_eq_mul]; split_ifs
  · rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
  · simp

/-- The flat product with a zero left factor is zero. -/
theorem fmul_zero_left (r n c : ℕ) (B : FM) : fmul r n c 0 B = 0 := by
  funext i j; simp [fmul]

/-- The flat product with a zero right factor is zero. -/
theorem fmul_zero_right (r n c : ℕ) (A : FM) : fmul r n c A 0 = 0 := by
  funext i j; simp [fmul]

/-- The flat Kronecker product is additive in its left factor. -/
theorem fkron_add_left (r₁ c₁ r₂ c₂ : ℕ) (A A' B : FM) :
    fkron r₁ c₁ r₂ c₂ (A + A') B = fkron r₁ c₁ r₂ c₂ A B + fkron r₁ c₁ r₂ c₂ A' B := by
  funext i j; simp only [fkron, Pi.add_apply]; split_ifs <;> simp [add_mul]

/-- The flat Kronecker product is additive in its right factor. -/
theorem fkron_add_right (r₁ c₁ r₂ c₂ : ℕ) (A B B' : FM) :
    fkron r₁ c₁ r₂ c₂ A (B + B') = fkron r₁ c₁ r₂ c₂ A B + fkron r₁ c₁ r₂ c₂ A B' := by
  funext i j; simp only [fkron, Pi.add_apply]; split_ifs <;> simp [mul_add]

/-- The flat Kronecker product is linear in its left factor under scalars. -/
theorem fkron_smul_left (r₁ c₁ r₂ c₂ : ℕ) (a : ℂ) (A B : FM) :
    fkron r₁ c₁ r₂ c₂ (a • A) B = a • fkron r₁ c₁ r₂ c₂ A B := by
  funext i j; simp only [fkron, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp [mul_assoc]

/-- The flat Kronecker product is linear in its right factor under scalars. -/
theorem fkron_smul_right (r₁ c₁ r₂ c₂ : ℕ) (a : ℂ) (A B : FM) :
    fkron r₁ c₁ r₂ c₂ A (a • B) = a • fkron r₁ c₁ r₂ c₂ A B := by
  funext i j; simp only [fkron, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp [mul_left_comm]

/-- The flat Kronecker product with a zero left factor is zero. -/
theorem fkron_zero_left (r₁ c₁ r₂ c₂ : ℕ) (B : FM) : fkron r₁ c₁ r₂ c₂ 0 B = 0 := by
  funext i j; simp [fkron]

/-- The flat Kronecker product with a zero right factor is zero. -/
theorem fkron_zero_right (r₁ c₁ r₂ c₂ : ℕ) (A : FM) : fkron r₁ c₁ r₂ c₂ A 0 = 0 := by
  funext i j; simp [fkron]

/-- The flat Kronecker product only reads the box of its left factor. -/
theorem fkron_fbox_left (r₁ c₁ r₂ c₂ : ℕ) (A B : FM) :
    fkron r₁ c₁ r₂ c₂ (fbox r₁ c₁ A) B = fkron r₁ c₁ r₂ c₂ A B := by
  funext i j; simp only [fkron, fbox]
  by_cases h : i < r₁ * r₂ ∧ j < c₁ * c₂
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left ⟨div_lt_of_lt_mul' h.1, div_lt_of_lt_mul' h.2⟩]
  · rw [ite_eq_right h, ite_eq_right h]

/-- The flat Kronecker product only reads the box of its right factor. -/
theorem fkron_fbox_right (r₁ c₁ r₂ c₂ : ℕ) (A B : FM) :
    fkron r₁ c₁ r₂ c₂ A (fbox r₂ c₂ B) = fkron r₁ c₁ r₂ c₂ A B := by
  funext i j; simp only [fkron, fbox]
  by_cases h : i < r₁ * r₂ ∧ j < c₁ * c₂
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left ⟨Nat.mod_lt _ (pos_of_lt_mul_right h.1),
      Nat.mod_lt _ (pos_of_lt_mul_right h.2)⟩]
  · rw [ite_eq_right h, ite_eq_right h]

/-- The Kronecker product with the `1 × 1` identity on the left does not change a boxed matrix. -/
theorem fkron_one_left (h : Boxed r c A) : fkron 1 1 r c (fid 1) A = A := by
  refine Boxed.ext ((boxed_fkron _ _ _ _ _ _).mono (Nat.one_mul r) (Nat.one_mul c)) h
    fun i hi j hj => ?_
  simp only [fkron, Nat.one_mul, hi, hj, and_self, ite_true, Nat.div_eq_of_lt hi,
    Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj, fid]
  simp

/-- The Kronecker product with a `1 × 1` matrix is a scalar multiple. -/
theorem fkron_one_one (h : Boxed r c A) : fkron 1 1 r c C A = C 0 0 • A := by
  funext i j
  simp only [fkron, Nat.one_mul, Pi.smul_apply, smul_eq_mul]
  by_cases hij : i < r ∧ j < c
  · rw [ite_eq_left hij, Nat.div_eq_of_lt hij.1, Nat.div_eq_of_lt hij.2, Nat.mod_eq_of_lt hij.1,
      Nat.mod_eq_of_lt hij.2]
  · rw [ite_eq_right hij, h i j hij, mul_zero]

/-- The Kronecker product with the `1 × 1` identity on the right does not change a boxed matrix. -/
theorem fkron_one_right (h : Boxed r c A) : fkron r c 1 1 A (fid 1) = A := by
  refine Boxed.ext ((boxed_fkron _ _ _ _ _ _).mono (Nat.mul_one r) (Nat.mul_one c)) h
    fun i hi j hj => ?_
  simp only [fkron, Nat.mul_one, hi, hj, and_self, ite_true, Nat.div_one, Nat.mod_one, fid]
  simp

end

end SymPlGH.Decision.Compile
