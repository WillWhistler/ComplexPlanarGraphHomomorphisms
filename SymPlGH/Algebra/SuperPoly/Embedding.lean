module

public import SymPlGH.Algebra.SuperPoly.Koszul
public import SymPlGH.Algebra.SuperPoly.Model
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# The sign-twisted embedding of class-sorted tensors into the free graded-commutative algebra

See Section 15.

Let `W` be a finite set of variables, each with a class `cls w` in a linearly ordered finite set `C`
and a parity `p w`, and let `ε : C → ZMod 2` be a choice of signs on the classes. The free
graded-commutative algebra `M` on `W` with the parities `p w + ε (cls w)` is `freeModel`. A tensor of
length `n` is a function `x` of the tuples `v : Fin n → W`. A permutation `σ` of the positions acts by
moving the factor at position `a` to position `σ a`, with the Koszul sign of the parities `p`
(`permVec`). The embedding is
`Φ x = ∑_v x v · (-1)^{s(v)} · v₁ v₂ ⋯ vₙ`, the product in `M` in position order, with the twist
`s(v) = ∑_a ε(cls v_a) p(v_a) r_a`, where `r_a` is the number of earlier positions of the class of `a`
(`twistExp`).

On tensors supported on one monotone class sequence, a permutation preserving the classes acts on the
image by the character `sgn^ε` (`embed_permVec`): reordering the monomial gives the Koszul sign of
the parities `p + ε`, which differs from that of `p` by `ε` on each inversion (the character) and by
`ε (p_a + p_b)`, the coboundary of the twist.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Algebra.SuperPoly

open Equiv

variable {C : Type} [Fintype C] [LinearOrder C] {W : Type} [Fintype W] [DecidableEq W]
  (cls : W → C) (p : W → ZMod 2) (ε : C → ZMod 2)

/-- The variables with the parities `p + ε ∘ cls`. -/
abbrev tupleVars : SuperVars where
  C := C
  V := W
  deg w := p w + ε (cls w)
  cls := cls

/-- The ordered product of the variables of a tuple. -/
def tupleMono {n : ℕ} (v : Fin n → W) : FreeSuper (tupleVars cls p ε) :=
  (List.ofFn fun i => gen (tupleVars cls p ε) (v i)).prod

/-- The number, modulo 2, of positions before `i` in the class of `i`. -/
def rankZ {n : ℕ} (col : Fin n → C) (i : Fin n) : ZMod 2 :=
  ∑ j, if j < i ∧ col j = col i then 1 else 0

/-- The twist exponent `∑_a ε(cls v_a) p(v_a) r_a`. -/
def twistExp {n : ℕ} (v : Fin n → W) : ZMod 2 :=
  ∑ i, ε (cls (v i)) * p (v i) * rankZ (fun j => cls (v j)) i

/-- **The sign-twisted embedding** of tensors of length `n` into the free graded-commutative algebra. -/
def embed (n : ℕ) : ((Fin n → W) → ℂ) →ₗ[ℂ] FreeSuper (tupleVars cls p ε) where
  toFun x := ∑ v, x v • (bitSign (twistExp cls p ε v) • tupleMono cls p ε v)
  map_add' x y := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum,
    RingHom.id_apply]

/-- **The graded place permutation of tensors**: the factor at position `a` moves to `σ a`, with the
Koszul sign of the parities `p`. -/
def permVec {n : ℕ} (σ : Perm (Fin n)) : ((Fin n → W) → ℂ) →ₗ[ℂ] ((Fin n → W) → ℂ) where
  toFun x w := bitSign (invSum σ fun a => p (w (σ a))) * x (fun a => w (σ a))
  map_add' x y := by funext w; simp only [Pi.add_apply, mul_add]
  map_smul' c x := by funext w; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- The character `sgn^ε` of a permutation preserving a class sequence. -/
def classSign {n : ℕ} (col : Fin n → C) (σ : Perm (Fin n)) : ℂ :=
  bitSign (invSum σ fun a => ε (col a))

variable {cls p ε}

/-- Two generators of the tuple model commute up to the sign determined by their twisted parities. -/
theorem gen_comm_tuple (v w : W) :
    gen (tupleVars cls p ε) v * gen (tupleVars cls p ε) w =
      bitSign ((p v + ε (cls v)) * (p w + ε (cls w))) •
        (gen (tupleVars cls p ε) w * gen (tupleVars cls p ε) v) :=
  gen_comm (tupleVars cls p ε) v w

/-- Reordering the monomial of a tuple. -/
theorem tupleMono_perm {n : ℕ} (σ : Perm (Fin n)) (v : Fin n → W) :
    tupleMono cls p ε (fun i => v (σ⁻¹ i)) =
      bitSign (invSum σ fun a => p (v a) + ε (cls (v a))) • tupleMono cls p ε v :=
  prod_ofFn_perm σ (fun i => gen (tupleVars cls p ε) (v i)) (fun a => p (v a) + ε (cls (v a)))
    (fun i j _ => gen_comm_tuple (v i) (v j))

/-- The Koszul exponent of a sum of degrees. -/
theorem invSum_add {n : ℕ} (σ : Perm (Fin n)) (d d' : Fin n → ZMod 2) :
    invSum σ (fun a => d a + d' a) = invSum σ d + invSum σ d' +
      ∑ a, ∑ b, if a < b ∧ σ b < σ a then d a * d' b + d' a * d b else 0 := by
  unfold invSum
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs <;> ring

omit [Fintype C] in
/-- For a monotone class sequence and a permutation preserving it, inverted pairs lie in one class. -/
theorem col_eq_of_inv {n : ℕ} {col : Fin n → C} (hmono : Monotone col) {σ : Perm (Fin n)}
    (hσ : ∀ i, col (σ i) = col i) {a b : Fin n} (hab : a < b) (hba : σ b < σ a) : col a = col b := by
  apply le_antisymm (hmono hab.le)
  have := hmono hba.le
  rwa [hσ, hσ] at this

omit [Fintype C] in
/-- **The twist is the coboundary** of the difference of the Koszul exponents. -/
theorem twist_coboundary {n : ℕ} (col : Fin n → C) (hmono : Monotone col) (σ : Perm (Fin n))
    (hσ : ∀ i, col (σ i) = col i) (q : Fin n → ZMod 2) :
    (∑ a, ∑ b, if a < b ∧ σ b < σ a then q a * ε (col b) + ε (col a) * q b else 0) =
      ∑ a, ε (col a) * q a * (rankZ col a + rankZ col (σ a)) := by
  have hrank : ∀ a, rankZ col (σ a) = ∑ b, if σ b < σ a ∧ col b = col a then 1 else 0 := by
    intro a
    unfold rankZ
    rw [← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hσ, hσ]
  have h2 : (2 : ZMod 2) = 0 := by decide
  -- Pointwise identity for the inner sums.
  have hpt : ∀ a b, (if b < a ∧ col b = col a then (1 : ZMod 2) else 0) +
      (if σ b < σ a ∧ col b = col a then 1 else 0) =
      (if a < b ∧ σ b < σ a then 1 else 0) + (if b < a ∧ σ a < σ b then 1 else 0) := by
    intro a b
    by_cases hc : col b = col a
    · rcases lt_trichotomy a b with h | rfl | h
      · rcases lt_or_gt_of_ne (σ.injective.ne h.ne') with h' | h'
        · simp [h, h', not_lt.mpr h.le, not_lt.mpr h'.le, hc]
        · simp [h, h', not_lt.mpr h.le, not_lt.mpr h'.le, hc]
      · simp
      · rcases lt_or_gt_of_ne (σ.injective.ne h.ne) with h' | h'
        · simp [h, h', not_lt.mpr h.le, not_lt.mpr h'.le, hc]; ring_nf; rw [h2]
        · simp [h, h', not_lt.mpr h.le, not_lt.mpr h'.le, hc]
    · have n1 : ¬ (a < b ∧ σ b < σ a) := fun h => hc (col_eq_of_inv hmono hσ h.1 h.2).symm
      have n2 : ¬ (b < a ∧ σ a < σ b) := fun h => hc (col_eq_of_inv hmono hσ h.1 h.2)
      simp [hc, n1, n2]
  -- Expand the left side.
  have lhs : (∑ a, ∑ b, if a < b ∧ σ b < σ a then q a * ε (col b) + ε (col a) * q b else 0) =
      ∑ a, ε (col a) * q a * ∑ b, ((if a < b ∧ σ b < σ a then 1 else 0) +
        (if b < a ∧ σ a < σ b then 1 else 0)) := by
    have e1 : (∑ a, ∑ b, if a < b ∧ σ b < σ a then q a * ε (col b) + ε (col a) * q b else 0) =
        (∑ a, ∑ b, if a < b ∧ σ b < σ a then q a * ε (col b) else 0) +
          ∑ a, ∑ b, if a < b ∧ σ b < σ a then ε (col a) * q b else 0 := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      split_ifs <;> ring
    rw [e1, Finset.sum_comm (f := fun a b => if a < b ∧ σ b < σ a then ε (col a) * q b else 0),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases h1 : a < b ∧ σ b < σ a
    · have hc := col_eq_of_inv hmono hσ h1.1 h1.2
      have n2 : ¬ (b < a ∧ σ a < σ b) := fun h => absurd h.1 (not_lt.mpr h1.1.le)
      simp only [h1, n2, and_self, ite_true, ite_false, hc]
      ring
    · by_cases h2' : b < a ∧ σ a < σ b
      · have hc := col_eq_of_inv hmono hσ h2'.1 h2'.2
        simp only [h1, h2', and_self, ite_true, ite_false, hc]
        ring
      · simp [h1, h2']
  rw [lhs]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hrank a]
  unfold rankZ
  rw [← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun b _ => (hpt a b).symm

/-- The permuted tuple `v ∘ σ⁻¹` as an equivalence of tuples. -/
def tuplePerm {n : ℕ} (σ : Perm (Fin n)) : (Fin n → W) ≃ (Fin n → W) :=
  Equiv.arrowCongr σ (Equiv.refl W)

omit [Fintype W] [DecidableEq W] in
/-- A permutation acts on a tuple by `v (σ⁻¹ i)` at position `i`. -/
theorem tuplePerm_apply {n : ℕ} (σ : Perm (Fin n)) (v : Fin n → W) (i : Fin n) :
    tuplePerm σ v i = v (σ⁻¹ i) := rfl

/-- **Class permutations act on the embedding by the character** `sgn^ε`: for a tensor supported on
the tuples of one monotone class sequence and a permutation preserving the classes. -/
theorem embed_permVec {n : ℕ} (col : Fin n → C) (hmono : Monotone col) (σ : Perm (Fin n))
    (hσ : ∀ i, col (σ i) = col i) (x : (Fin n → W) → ℂ)
    (hx : ∀ v, x v ≠ 0 → (fun i => cls (v i)) = col) :
    embed cls p ε n (permVec p σ x) = classSign ε col σ • embed cls p ε n x := by
  simp only [embed, permVec, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← Equiv.sum_comp (tuplePerm σ), Finset.smul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hback : (fun a => tuplePerm σ v (σ a)) = v := by
    funext a; simp [tuplePerm_apply]
  simp only [hback]
  by_cases hv : x v = 0
  · simp [hv]
  have hcol := hx v hv
  have hmono' : tupleMono cls p ε (tuplePerm σ v) =
      bitSign (invSum σ fun a => p (v a) + ε (cls (v a))) • tupleMono cls p ε v :=
    tupleMono_perm σ v
  have hb2 : (fun a => p (tuplePerm σ v (σ a))) = fun a => p (v a) := by
    funext a; simp [tuplePerm_apply]
  rw [hb2, hmono', smul_smul, smul_smul, smul_smul, smul_smul]
  congr 1
  -- The scalar identity.
  have hcolv : ∀ a, cls (v a) = col a := fun a => congrFun hcol a
  have htw : twistExp cls p ε v = ∑ a, ε (col a) * p (v a) * rankZ col a := by
    unfold twistExp
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hcolv a, show (fun j => cls (v j)) = col from hcol]
  have htw' : twistExp cls p ε (tuplePerm σ v) = ∑ a, ε (col a) * p (v a) * rankZ col (σ a) := by
    unfold twistExp
    rw [← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun a _ => ?_
    have e1 : (fun j => cls (tuplePerm σ v j)) = col := by
      funext j; rw [tuplePerm_apply, hcolv, ← hσ (σ⁻¹ j)]; simp
    rw [e1, tuplePerm_apply]
    simp [hcolv]
  have hsplit := invSum_add σ (fun a => p (v a)) (fun a => ε (cls (v a)))
  have hco := twist_coboundary (ε := ε) col hmono σ hσ (fun a => p (v a))
  simp only [hcolv] at hsplit
  have key : bitSign (invSum σ fun a => p (v a)) * bitSign (twistExp cls p ε (tuplePerm σ v)) *
      bitSign (invSum σ fun a => p (v a) + ε (cls (v a))) =
      classSign ε col σ * bitSign (twistExp cls p ε v) := by
    simp only [classSign, hcolv]
    rw [← bitSign_add, ← bitSign_add, ← bitSign_add]
    congr 1
    rw [hsplit, hco, htw, htw']
    have h2 : (2 : ZMod 2) = 0 := by decide
    have hsum : (∑ a, ε (col a) * p (v a) * (rankZ col a + rankZ col (σ a))) =
        (∑ a, ε (col a) * p (v a) * rankZ col a) + ∑ a, ε (col a) * p (v a) * rankZ col (σ a) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [hsum]
    linear_combination ((invSum σ fun a => p (v a)) +
      ∑ a, ε (col a) * p (v a) * rankZ col (σ a)) * h2
  linear_combination x v * key

/-! ### Products: concatenation followed by the stable sort by classes -/

/-- The tensor product of two tensors, on the concatenated positions. -/
def tensorVec {n m : ℕ} (x : (Fin n → W) → ℂ) (y : (Fin m → W) → ℂ) : (Fin (n + m) → W) → ℂ :=
  fun u => x (fun i => u (Fin.castAdd m i)) * y (fun j => u (Fin.natAdd n j))

/-- The number of positions of a class, modulo 2. -/
def countZ {n : ℕ} (col : Fin n → C) (c : C) : ZMod 2 :=
  ∑ i, if col i = c then 1 else 0

variable (cls p) in
/-- The parity of the variables of a class in a tuple. -/
def parZ {n : ℕ} (v : Fin n → W) (c : C) : ZMod 2 :=
  ∑ i, if cls (v i) = c then p (v i) else 0

variable (ε) in
/-- The exponent of the sign relating the product of the embedding to the product of the algebra, as a
function of the class counts and class parities of the two factors. -/
def crossExp (k₁ π₁ k₂ π₂ : C → ZMod 2) : ZMod 2 :=
  (∑ c, ε c * k₁ c * π₂ c) + ∑ c, ∑ c', if c' < c then
    π₁ c * ε c' * k₂ c' + ε c * k₁ c * π₂ c' + ε c * ε c' * k₁ c * k₂ c' else 0

/-- A permutation sorting the positions by class, stably: it orders the positions lexicographically by
class and position. -/
def IsLexSort {n : ℕ} (col : Fin n → C) (σ : Perm (Fin n)) : Prop :=
  ∀ a b, σ a < σ b ↔ col a < col b ∨ (col a = col b ∧ a < b)

omit [Fintype C] in
/-- The stable sort of `Tuple.sort` is a lexicographic sort. -/
theorem isLexSort_sort {n : ℕ} (col : Fin n → C) : IsLexSort col (Tuple.sort col)⁻¹ := by
  have h := (Tuple.eq_sort_iff (f := col) (σ := Tuple.sort col)).1 rfl
  intro a b
  set τ := Tuple.sort col
  obtain ⟨i, rfl⟩ := τ.surjective a
  obtain ⟨j, rfl⟩ := τ.surjective b
  simp only [Perm.inv_def, Equiv.symm_apply_apply]
  constructor
  · intro hij
    rcases (h.1 hij.le).lt_or_eq with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, lt_of_le_of_ne (h.2 hij.le heq) (τ.injective.ne hij.ne)⟩
  · rintro (hlt | ⟨heq, hab⟩)
    · by_contra hji
      exact absurd (h.1 (not_lt.mp hji)) (not_le.mpr hlt)
    · rcases lt_trichotomy i j with hij | rfl | hji
      · exact hij
      · exact absurd hab (lt_irrefl _)
      · exact absurd (lt_of_le_of_ne (h.2 hji.le heq.symm) (τ.injective.ne hji.ne)) (not_lt.mpr hab.le)

omit [Fintype C] in
/-- The rank of a left position of an appended colouring is its rank in the left colouring. -/
theorem rankZ_append_left {n m : ℕ} (col₁ : Fin n → C) (col₂ : Fin m → C) (i : Fin n) :
    rankZ (Fin.append col₁ col₂) (Fin.castAdd m i) = rankZ col₁ i := by
  unfold rankZ
  rw [Fin.sum_univ_add]
  have h1 : ∀ j : Fin n, (if Fin.castAdd m j < Fin.castAdd m i ∧
      Fin.append col₁ col₂ (Fin.castAdd m j) = Fin.append col₁ col₂ (Fin.castAdd m i)
      then (1 : ZMod 2) else 0) = if j < i ∧ col₁ j = col₁ i then 1 else 0 := by
    intro j
    simp only [Fin.append_left, Fin.lt_def, Fin.val_castAdd]
  have h2 : ∀ j : Fin m, (if Fin.natAdd n j < Fin.castAdd m i ∧
      Fin.append col₁ col₂ (Fin.natAdd n j) = Fin.append col₁ col₂ (Fin.castAdd m i)
      then (1 : ZMod 2) else 0) = 0 := by
    intro j
    have : ¬ Fin.natAdd n j < Fin.castAdd m i := by
      simp only [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd]; omega
    simp [this]
  rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_congr rfl fun j _ => h2 j,
    Finset.sum_const_zero, add_zero]

omit [Fintype C] in
/-- The rank of a right position of an appended colouring is its rank in the right colouring plus
    the number of positions of the same class in the left colouring. -/
theorem rankZ_append_right {n m : ℕ} (col₁ : Fin n → C) (col₂ : Fin m → C) (j : Fin m) :
    rankZ (Fin.append col₁ col₂) (Fin.natAdd n j) = countZ col₁ (col₂ j) + rankZ col₂ j := by
  unfold rankZ countZ
  rw [Fin.sum_univ_add]
  have h1 : ∀ i : Fin n, (if Fin.castAdd m i < Fin.natAdd n j ∧
      Fin.append col₁ col₂ (Fin.castAdd m i) = Fin.append col₁ col₂ (Fin.natAdd n j)
      then (1 : ZMod 2) else 0) = if col₁ i = col₂ j then 1 else 0 := by
    intro i
    have : Fin.castAdd m i < Fin.natAdd n j := by
      simp only [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd]; omega
    simp only [Fin.append_left, Fin.append_right, this, true_and]
  have h2 : ∀ i : Fin m, (if Fin.natAdd n i < Fin.natAdd n j ∧
      Fin.append col₁ col₂ (Fin.natAdd n i) = Fin.append col₁ col₂ (Fin.natAdd n j)
      then (1 : ZMod 2) else 0) = if i < j ∧ col₂ i = col₂ j then 1 else 0 := by
    intro i
    simp only [Fin.append_right, Fin.lt_def, Fin.val_natAdd, add_lt_add_iff_left]
  rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_congr rfl fun i _ => h2 i]

omit [Fintype C] in
/-- Grouping a double sum over two positions by the classes of the positions. -/
theorem sum_pairs_by_class {n m : ℕ} (col₁ : Fin n → C) (col₂ : Fin m → C) [Fintype C]
    (H : C → C → ZMod 2) (A : Fin n → ZMod 2) (B : Fin m → ZMod 2) :
    (∑ i, ∑ j, H (col₁ i) (col₂ j) * A i * B j) =
      ∑ c, ∑ c', H c c' * (∑ i, if col₁ i = c then A i else 0) *
        (∑ j, if col₂ j = c' then B j else 0) := by
  have e : ∀ c c', H c c' * (∑ i, if col₁ i = c then A i else 0) *
      (∑ j, if col₂ j = c' then B j else 0) =
      ∑ i, ∑ j, if col₁ i = c ∧ col₂ j = c' then H (col₁ i) (col₂ j) * A i * B j else 0 := by
    intro c c'
    rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h1 : col₁ i = c <;> by_cases h2 : col₂ j = c' <;> simp [h1, h2, mul_assoc]
  simp only [e]
  calc (∑ i, ∑ j, H (col₁ i) (col₂ j) * A i * B j)
      = ∑ ij : Fin n × Fin m, H (col₁ ij.1) (col₂ ij.2) * A ij.1 * B ij.2 :=
        (Fintype.sum_prod_type' (fun i j => H (col₁ i) (col₂ j) * A i * B j)).symm
    _ = ∑ ij : Fin n × Fin m, ∑ cc : C × C, if col₁ ij.1 = cc.1 ∧ col₂ ij.2 = cc.2 then
          H (col₁ ij.1) (col₂ ij.2) * A ij.1 * B ij.2 else 0 := by
        refine Finset.sum_congr rfl fun ij _ => ?_
        rw [Finset.sum_eq_single (col₁ ij.1, col₂ ij.2)]
        · simp
        · intro cc _ hcc
          refine ite_eq_right_iff.mpr fun h => absurd ?_ hcc
          exact Prod.ext h.1.symm h.2.symm
        · simp
    _ = ∑ cc : C × C, ∑ ij : Fin n × Fin m, if col₁ ij.1 = cc.1 ∧ col₂ ij.2 = cc.2 then
          H (col₁ ij.1) (col₂ ij.2) * A ij.1 * B ij.2 else 0 := Finset.sum_comm
    _ = ∑ c, ∑ c', ∑ i, ∑ j, if col₁ i = c ∧ col₂ j = c' then
          H (col₁ i) (col₂ j) * A i * B j else 0 := by
        simp only [Fintype.sum_prod_type]

/-- The monomial of an appended tuple is the product of the monomials of the two parts. -/
theorem tupleMono_append {n m : ℕ} (v : Fin n → W) (w : Fin m → W) :
    tupleMono cls p ε (Fin.append v w) = tupleMono cls p ε v * tupleMono cls p ε w := by
  unfold tupleMono
  have : (fun i => gen (tupleVars cls p ε) (Fin.append v w i)) =
      Fin.append (fun i => gen (tupleVars cls p ε) (v i)) (fun j => gen (tupleVars cls p ε) (w j)) := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · rw [Fin.append_left, Fin.append_left]
    · rw [Fin.append_right, Fin.append_right]
  rw [this, List.ofFn_fin_append, List.prod_append]

omit [Fintype C] [LinearOrder C] [Fintype W] [DecidableEq W] in
/-- The class sequence of an appended tuple is the append of the class sequences. -/
theorem cls_append {n m : ℕ} (v : Fin n → W) (w : Fin m → W) :
    (fun j => cls (Fin.append v w j)) = Fin.append (fun i => cls (v i)) (fun j => cls (w j)) := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp

omit [Fintype W] [DecidableEq W] in
/-- The twist of a concatenation. -/
theorem twistExp_append {n m : ℕ} (v : Fin n → W) (w : Fin m → W) :
    twistExp cls p ε (Fin.append v w) = twistExp cls p ε v + twistExp cls p ε w +
      ∑ c, ε c * countZ (fun i => cls (v i)) c * parZ cls p w c := by
  unfold twistExp
  rw [cls_append, Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, rankZ_append_left, rankZ_append_right]
  have hfib : (∑ c, ε c * countZ (fun i => cls (v i)) c * parZ cls p w c) =
      ∑ j, ε (cls (w j)) * p (w j) * countZ (fun i => cls (v i)) (cls (w j)) := by
    unfold parZ
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single (cls (w j))]
    · simp only [ite_true]; ring
    · intro c _ hc; simp [Ne.symm hc]
    · simp
  rw [hfib, add_assoc]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

omit [Fintype C] [Fintype W] [DecidableEq W] in
/-- The stable sort by classes keeps the ranks, hence the twist. -/
theorem twistExp_lexSort {n : ℕ} (u : Fin n → W) (σ : Perm (Fin n))
    (hσ : IsLexSort (fun i => cls (u i)) σ) : twistExp cls p ε (tuplePerm σ u) = twistExp cls p ε u := by
  unfold twistExp
  rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [tuplePerm_apply, Perm.inv_def, Equiv.symm_apply_apply]
  congr 1
  unfold rankZ
  rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Equiv.symm_apply_apply]
  have : (σ b < σ a ∧ cls (u b) = cls (u a)) ↔ (b < a ∧ cls (u b) = cls (u a)) := by
    rw [hσ]
    constructor
    · rintro ⟨h | h, hc⟩
      · exact absurd hc h.ne
      · exact ⟨h.2, hc⟩
    · rintro ⟨h, hc⟩
      exact ⟨Or.inr ⟨hc, h⟩, hc⟩
  simp only [this]

omit [Fintype C] in
/-- The inversions of the stable sort of a concatenation of two monotone class sequences are the
pairs of a position of the first and a position of the second of smaller class. -/
theorem invSum_lex_append {n m : ℕ} (col₁ : Fin n → C) (col₂ : Fin m → C) (h₁ : Monotone col₁)
    (h₂ : Monotone col₂) (σ : Perm (Fin (n + m))) (hσ : IsLexSort (Fin.append col₁ col₂) σ)
    (F : Fin (n + m) → Fin (n + m) → ZMod 2) :
    (∑ a, ∑ b, if a < b ∧ σ b < σ a then F a b else 0) =
      ∑ i, ∑ j, if col₂ j < col₁ i then F (Fin.castAdd m i) (Fin.natAdd n j) else 0 := by
  have hcond : ∀ a b, (a < b ∧ σ b < σ a) ↔ (a < b ∧ Fin.append col₁ col₂ b < Fin.append col₁ col₂ a) := by
    intro a b
    rw [hσ]
    constructor
    · rintro ⟨hab, h | h⟩
      · exact ⟨hab, h⟩
      · exact absurd h.2 (not_lt.mpr hab.le)
    · rintro ⟨hab, h⟩
      exact ⟨hab, Or.inl h⟩
  simp only [hcond]
  rw [Fin.sum_univ_add]
  simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right]
  have z1 : ∀ i i' : Fin n, (if Fin.castAdd m i < Fin.castAdd m i' ∧ col₁ i' < col₁ i then
      F (Fin.castAdd m i) (Fin.castAdd m i') else 0) = 0 := by
    intro i i'
    refine ite_eq_right_iff.mpr fun h => absurd h.2 (not_lt.mpr (h₁ ?_))
    have := h.1
    simp only [Fin.lt_def, Fin.val_castAdd] at this
    exact Fin.le_def.mpr this.le
  have z2 : ∀ (j : Fin m) (i : Fin n), (if Fin.natAdd n j < Fin.castAdd m i ∧ col₁ i < col₂ j then
      F (Fin.natAdd n j) (Fin.castAdd m i) else 0) = 0 := by
    intro j i
    refine ite_eq_right_iff.mpr fun h => absurd h.1 ?_
    simp only [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd]; omega
  have z3 : ∀ j j' : Fin m, (if Fin.natAdd n j < Fin.natAdd n j' ∧ col₂ j' < col₂ j then
      F (Fin.natAdd n j) (Fin.natAdd n j') else 0) = 0 := by
    intro j j'
    refine ite_eq_right_iff.mpr fun h => absurd h.2 (not_lt.mpr (h₂ ?_))
    have := h.1
    simp only [Fin.lt_def, Fin.val_natAdd] at this
    exact Fin.le_def.mpr (by omega)
  have o1 : ∀ (i : Fin n) (j : Fin m), (if Fin.castAdd m i < Fin.natAdd n j ∧ col₂ j < col₁ i then
      F (Fin.castAdd m i) (Fin.natAdd n j) else 0) =
      if col₂ j < col₁ i then F (Fin.castAdd m i) (Fin.natAdd n j) else 0 := by
    intro i j
    have : Fin.castAdd m i < Fin.natAdd n j := by
      simp only [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd]; omega
    simp only [this, true_and]
  simp only [z1, z2, z3, o1, Finset.sum_const_zero, add_zero, zero_add]

omit [Fintype W] [DecidableEq W] in
/-- The exponent identity behind `embed_lexSort_tensor`: the Koszul exponents of the stable sort of a
concatenation of two monotone class sequences, with the twist of the concatenation, depend only on the
class counts and class parities of the two factors. -/
theorem sortExp_append {n m : ℕ} (col₁ : Fin n → C) (col₂ : Fin m → C) (h₁ : Monotone col₁)
    (h₂ : Monotone col₂) (σ : Perm (Fin (n + m))) (hσ : IsLexSort (Fin.append col₁ col₂) σ)
    (v : Fin n → W) (w : Fin m → W) (hv : (fun i => cls (v i)) = col₁)
    (hw : (fun j => cls (w j)) = col₂) :
    (∑ a, ∑ b, if a < b ∧ σ b < σ a then
        ε (cls (Fin.append v w a)) * ε (cls (Fin.append v w b)) +
        (p (Fin.append v w a) * ε (cls (Fin.append v w b)) +
          ε (cls (Fin.append v w a)) * p (Fin.append v w b)) else 0) =
      ∑ c, ∑ c', if c' < c then parZ cls p v c * ε c' * countZ col₂ c' +
        ε c * countZ col₁ c * parZ cls p w c' + ε c * ε c' * countZ col₁ c * countZ col₂ c' else 0 := by
  rw [invSum_lex_append col₁ col₂ h₁ h₂ σ hσ]
  simp only [Fin.append_left, Fin.append_right]
  have hv' : ∀ i, cls (v i) = col₁ i := fun i => congrFun hv i
  have hw' : ∀ j, cls (w j) = col₂ j := fun j => congrFun hw j
  simp only [hv', hw']
  have split : ∀ i j, (if col₂ j < col₁ i then ε (col₁ i) * ε (col₂ j) +
      (p (v i) * ε (col₂ j) + ε (col₁ i) * p (w j)) else 0) =
      (if col₂ j < col₁ i then ε (col₁ i) * ε (col₂ j) else 0) * 1 * 1 +
      (if col₂ j < col₁ i then ε (col₂ j) else 0) * p (v i) * 1 +
      (if col₂ j < col₁ i then ε (col₁ i) else 0) * 1 * p (w j) := by
    intro i j
    split_ifs <;> ring
  simp only [split, Finset.sum_add_distrib]
  rw [sum_pairs_by_class col₁ col₂ (fun c c' => if c' < c then ε c * ε c' else 0) (fun _ => 1)
      (fun _ => 1),
    sum_pairs_by_class col₁ col₂ (fun c c' => if c' < c then ε c' else 0) (fun i => p (v i))
      (fun _ => 1),
    sum_pairs_by_class col₁ col₂ (fun c c' => if c' < c then ε c else 0) (fun _ => 1)
      (fun j => p (w j))]
  have hpv : ∀ c, (∑ i, if col₁ i = c then p (v i) else 0) = parZ cls p v c := by
    intro c; unfold parZ; simp only [hv']
  have hpw : ∀ c, (∑ j, if col₂ j = c then p (w j) else 0) = parZ cls p w c := by
    intro c; unfold parZ; simp only [hw']
  simp only [hpv, hpw, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => ?_
  unfold countZ
  split_ifs <;> ring

/-- **The product rule of the embedding**: for tensors supported on two monotone class sequences, with
fixed class parities, the embedding of their concatenation sorted stably by classes is the product of
their embeddings, times a sign depending only on the class counts and class parities. -/
theorem embed_lexSort_tensor {n m : ℕ} (col₁ : Fin n → C) (col₂ : Fin m → C) (h₁ : Monotone col₁)
    (h₂ : Monotone col₂) (σ : Perm (Fin (n + m))) (hσ : IsLexSort (Fin.append col₁ col₂) σ)
    (x : (Fin n → W) → ℂ) (y : (Fin m → W) → ℂ) (π₁ π₂ : C → ZMod 2)
    (hx : ∀ v, x v ≠ 0 → (fun i => cls (v i)) = col₁ ∧ parZ cls p v = π₁)
    (hy : ∀ w, y w ≠ 0 → (fun j => cls (w j)) = col₂ ∧ parZ cls p w = π₂) :
    embed cls p ε (n + m) (permVec p σ (tensorVec x y)) =
      bitSign (crossExp ε (countZ col₁) π₁ (countZ col₂) π₂) •
        (embed cls p ε n x * embed cls p ε m y) := by
  simp only [embed, permVec, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← Equiv.sum_comp (tuplePerm σ), ← Equiv.sum_comp (Fin.appendEquiv n m),
    Fintype.sum_prod_type, Finset.sum_mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [show (Fin.appendEquiv n m) (v, w) = Fin.append v w from rfl]
  have hback : (fun a => tuplePerm σ (Fin.append v w) (σ a)) = Fin.append v w := by
    funext a; simp [tuplePerm_apply]
  have hback2 : (fun a => p (tuplePerm σ (Fin.append v w) (σ a))) = fun a => p (Fin.append v w a) := by
    funext a; simp [tuplePerm_apply]
  have hT : tensorVec x y (Fin.append v w) = x v * y w := by
    unfold tensorVec
    congr 1 <;> congr 1 <;> funext i <;> simp
  rw [hback2, hback, hT]
  by_cases hxv : x v = 0
  · simp [hxv]
  by_cases hyw : y w = 0
  · simp [hyw]
  obtain ⟨hcol₁, hpar₁⟩ := hx v hxv
  obtain ⟨hcol₂, hpar₂⟩ := hy w hyw
  have hcolu : (fun j => cls (Fin.append v w j)) = Fin.append col₁ col₂ := by
    rw [cls_append, hcol₁, hcol₂]
  rw [show tuplePerm σ (Fin.append v w) = fun i => Fin.append v w (σ⁻¹ i) from rfl,
    tupleMono_perm, tupleMono_append,
    show (fun i => Fin.append v w (σ⁻¹ i)) = tuplePerm σ (Fin.append v w) from rfl,
    twistExp_lexSort (Fin.append v w) σ (hcolu ▸ hσ), twistExp_append]
  rw [smul_smul, smul_smul, smul_mul_smul_comm, smul_mul_smul_comm, smul_smul, smul_smul]
  congr 1
  have hsplit := invSum_add σ (fun a => p (Fin.append v w a)) (fun a => ε (cls (Fin.append v w a)))
  have hX := sortExp_append (p := p) (ε := ε) col₁ col₂ h₁ h₂ σ hσ v w hcol₁ hcol₂
  have hinv : (invSum σ fun a => ε (cls (Fin.append v w a))) +
      (∑ a, ∑ b, if a < b ∧ σ b < σ a then
        p (Fin.append v w a) * ε (cls (Fin.append v w b)) +
          ε (cls (Fin.append v w a)) * p (Fin.append v w b) else 0) =
      ∑ c, ∑ c', if c' < c then parZ cls p v c * ε c' * countZ col₂ c' +
        ε c * countZ col₁ c * parZ cls p w c' + ε c * ε c' * countZ col₁ c * countZ col₂ c' else 0 := by
    rw [← hX]
    unfold invSum
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> ring
  have hcnt : countZ (fun i => cls (v i)) = countZ col₁ := by rw [hcol₁]
  have key : bitSign (invSum σ fun a => p (Fin.append v w a)) *
      bitSign (twistExp cls p ε v + twistExp cls p ε w +
        ∑ c, ε c * countZ (fun i => cls (v i)) c * parZ cls p w c) *
      bitSign (invSum σ fun a => p (Fin.append v w a) + ε (cls (Fin.append v w a))) =
      bitSign (crossExp ε (countZ col₁) π₁ (countZ col₂) π₂) *
        (bitSign (twistExp cls p ε v) * bitSign (twistExp cls p ε w)) := by
    rw [← bitSign_add, ← bitSign_add, ← bitSign_add, ← bitSign_add]
    congr 1
    rw [hsplit, hcnt, ← hpar₁, ← hpar₂]
    unfold crossExp
    have h2 : (2 : ZMod 2) = 0 := by decide
    linear_combination (invSum σ fun a => p (Fin.append v w a)) * h2 + hinv
  linear_combination (x v * y w) * key

end SymPlGH.Algebra.SuperPoly
