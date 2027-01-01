module

public import SymPlGH.Algebra.SuperPoly.ProductRule

/-!
# Sorted products of tensors and their reordering

See Section 15.

* `tupleMono_comm`, `embed_comm`: homogeneous elements of the free graded-commutative algebra
  supercommute.
* `parProj π`: the part of a tensor of class parities `π`; it is a combination of the class parity
  signs `classParitySign T` (`parProj_eq_sum`), and the part of a tensor product is the sum of the
  products of parts (`parProj_tensorVec`).
* `crossExp_swap`: exchanging two factors of class counts `k, l` and class parities `π, π'` changes the
  sign of the product rule by `(Σπ)(Σπ') + Σ_c ε_c k_c l_c`, after the supercommutation sign.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Algebra.SuperPoly

open Equiv

variable {C : Type} [Fintype C] [LinearOrder C] {W : Type} [Fintype W] [DecidableEq W]
  {cls : W → C} {p : W → ZMod 2} {ε : C → ZMod 2}

/-! ### Supercommutation -/

variable (cls p ε) in
/-- The parity of a tuple in the free graded-commutative algebra. -/
def tupleDeg {n : ℕ} (v : Fin n → W) : ZMod 2 := ∑ i, (p (v i) + ε (cls (v i)))

/-- The twisted degree of a tuple with head `a` is the twisted parity of `a` plus that of the tail. -/
theorem tupleDeg_cons {n : ℕ} (a : W) (t : Fin n → W) :
    tupleDeg cls p ε (Fin.cons a t : Fin (n + 1) → W) = (p a + ε (cls a)) + tupleDeg cls p ε t := by
  simp [tupleDeg, Fin.sum_univ_succ]

/-- The monomial of a tuple with head `a` is the generator of `a` times the monomial of the tail. -/
theorem tupleMono_cons {n : ℕ} (a : W) (t : Fin n → W) :
    tupleMono cls p ε (Fin.cons a t : Fin (n + 1) → W) =
      gen (tupleVars cls p ε) a * tupleMono cls p ε t :=
  prodGen_cons (X := tupleVars cls p ε) a t

/-- Multiplying a tuple monomial on the left by a generator gives a signed monomial. -/
theorem gen_mul_tupleMono (a : W) : ∀ {n : ℕ} (w : Fin n → W),
    gen (tupleVars cls p ε) a * tupleMono cls p ε w =
      bitSign ((p a + ε (cls a)) * tupleDeg cls p ε w) •
        (tupleMono cls p ε w * gen (tupleVars cls p ε) a)
  | 0, w => by simp [tupleMono, tupleDeg]
  | n + 1, w => by
    rw [← Fin.cons_self_tail w, tupleMono_cons, tupleDeg_cons, ← mul_assoc,
      gen_comm (tupleVars cls p ε) a (w 0), smul_mul_assoc, mul_assoc,
      gen_mul_tupleMono a (Fin.tail w), mul_smul_comm, smul_smul, ← bitSign_add, ← mul_assoc]
    congr 2
    · show (p a + ε (cls a)) * (p (w 0) + ε (cls (w 0))) +
        (p a + ε (cls a)) * tupleDeg cls p ε (Fin.tail w) = _
      ring

/-- **Monomials supercommute.** -/
theorem tupleMono_comm : ∀ {n m : ℕ} (v : Fin n → W) (w : Fin m → W),
    tupleMono cls p ε v * tupleMono cls p ε w =
      bitSign (tupleDeg cls p ε v * tupleDeg cls p ε w) • (tupleMono cls p ε w * tupleMono cls p ε v)
  | 0, m, v, w => by simp [tupleMono, tupleDeg]
  | n + 1, m, v, w => by
    rw [← Fin.cons_self_tail v, tupleMono_cons, tupleDeg_cons, mul_assoc,
      tupleMono_comm (Fin.tail v) w, mul_smul_comm, ← mul_assoc, gen_mul_tupleMono, smul_mul_assoc,
      smul_smul, ← bitSign_add, mul_assoc]
    congr 2
    ring

/-- **Homogeneous elements supercommute.** -/
theorem embed_comm {n m : ℕ} (x : (Fin n → W) → ℂ) (y : (Fin m → W) → ℂ) (d d' : ZMod 2)
    (hx : ∀ v, x v ≠ 0 → tupleDeg cls p ε v = d) (hy : ∀ w, y w ≠ 0 → tupleDeg cls p ε w = d') :
    embed cls p ε n x * embed cls p ε m y = bitSign (d * d') • (embed cls p ε m y * embed cls p ε n x) := by
  simp only [embed, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul_sum, Finset.smul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
  by_cases hxv : x v = 0
  · simp [hxv]
  by_cases hyw : y w = 0
  · simp [hyw]
  have e1 : (x v • bitSign (twistExp cls p ε v) • tupleMono cls p ε v) *
      (y w • bitSign (twistExp cls p ε w) • tupleMono cls p ε w) =
      (x v * y w * (bitSign (twistExp cls p ε v) * bitSign (twistExp cls p ε w))) •
        (tupleMono cls p ε v * tupleMono cls p ε w) := by
    rw [smul_mul_smul_comm, smul_mul_smul_comm, smul_smul]
  have e2 : (y w • bitSign (twistExp cls p ε w) • tupleMono cls p ε w) *
      (x v • bitSign (twistExp cls p ε v) • tupleMono cls p ε v) =
      (y w * x v * (bitSign (twistExp cls p ε w) * bitSign (twistExp cls p ε v))) •
        (tupleMono cls p ε w * tupleMono cls p ε v) := by
    rw [smul_mul_smul_comm, smul_mul_smul_comm, smul_smul]
  rw [e1, e2, tupleMono_comm, hx v hxv, hy w hyw, smul_smul, smul_smul]
  congr 1
  ring

/-! ### Parts of fixed class parities -/

variable (cls p) in
/-- The part of a tensor of class parities `π`. -/
def parProj {n : ℕ} (π : C → ZMod 2) (x : (Fin n → W) → ℂ) : (Fin n → W) → ℂ :=
  fun v => if parZ cls p v = π then x v else 0

/-- The parity projections of a tensor, over all class parities `π`, sum to the tensor. -/
theorem sum_parProj {n : ℕ} (x : (Fin n → W) → ℂ) : ∑ π, parProj cls p π x = x := by
  funext v
  simp [parProj, Finset.sum_apply]

/-- Parity projections are additive. -/
theorem parProj_add {n : ℕ} (π : C → ZMod 2) (x y : (Fin n → W) → ℂ) :
    parProj cls p π (x + y) = parProj cls p π x + parProj cls p π y := by
  funext v; simp only [parProj, Pi.add_apply]; split_ifs <;> simp

/-- Parity projections are linear over `ℂ`. -/
theorem parProj_smul {n : ℕ} (π : C → ZMod 2) (c : ℂ) (x : (Fin n → W) → ℂ) :
    parProj cls p π (c • x) = c • parProj cls p π x := by
  funext v; simp only [parProj, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp

/-- The parity projection of a tensor supported on `col` is nonzero only at words of class sequence
    `col` and class parity `π`. -/
theorem parProj_support {n : ℕ} {col : Fin n → C} (π : C → ZMod 2) {x : (Fin n → W) → ℂ}
    (hx : Supported cls col x) :
    ∀ v, parProj cls p π x v ≠ 0 → (fun i => cls (v i)) = col ∧ parZ cls p v = π := by
  intro v hv
  simp only [parProj] at hv
  split_ifs at hv with h
  · exact ⟨hx v hv, h⟩
  · exact absurd rfl hv

/-- The colour parity count of a concatenated tuple is the sum of the counts of the parts. -/
theorem parZ_append {n m : ℕ} (v : Fin n → W) (w : Fin m → W) (c : C) :
    parZ cls p (Fin.append v w) c = parZ cls p v c + parZ cls p w c := by
  simp [parZ, Fin.sum_univ_add]

/-- **The parts of a tensor product.** -/
theorem parProj_tensorVec {n m : ℕ} (π : C → ZMod 2) (x : (Fin n → W) → ℂ)
    (y : (Fin m → W) → ℂ) :
    parProj cls p π (tensorVec x y) =
      ∑ π₁, tensorVec (parProj cls p π₁ x) (parProj cls p (π - π₁) y) := by
  funext u
  simp only [parProj, tensorVec, Finset.sum_apply]
  set v : Fin n → W := fun i => u (Fin.castAdd m i)
  set w : Fin m → W := fun j => u (Fin.natAdd n j)
  have hu : u = Fin.append v w := by
    funext a; refine Fin.addCases (fun i => ?_) (fun j => ?_) a <;> simp [v, w]
  have hpar : parZ cls p u = parZ cls p v + parZ cls p w := by
    funext c; rw [hu, parZ_append]; rfl
  rw [Finset.sum_eq_single (parZ cls p v)]
  · simp only [ite_true, hpar]
    by_cases h : parZ cls p v + parZ cls p w = π
    · have h' : parZ cls p w = π - parZ cls p v := by rw [← h]; ring
      simp [h']
    · have h' : ¬ parZ cls p w = π - parZ cls p v := fun e => h (by rw [e]; ring)
      simp [h, h']
  · intro π₁ _ hπ; simp [Ne.symm hπ]
  · simp

/-- The parity sign of a finite sum is the product of the parity signs. -/
theorem bitSign_sum {ι : Type} (s : Finset ι) (a : ι → ZMod 2) :
    bitSign (∑ i ∈ s, a i) = ∏ i ∈ s, bitSign (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, bitSign_add, ih]

variable (cls p) in
/-- The sign of the class parities of a set of classes. -/
def classParitySign {n : ℕ} (T : Finset C) (x : (Fin n → W) → ℂ) : (Fin n → W) → ℂ :=
  fun v => bitSign (∑ c ∈ T, parZ cls p v c) * x v

/-- **The parts of fixed class parities are combinations of class parity signs.** -/
theorem parProj_eq_sum {n : ℕ} (π : C → ZMod 2) (x : (Fin n → W) → ℂ) :
    parProj cls p π x = ((2 : ℂ) ^ Fintype.card C)⁻¹ •
      ∑ T ∈ (Finset.univ : Finset C).powerset,
        bitSign (∑ c ∈ T, π c) • classParitySign cls p T x := by
  funext v
  simp only [parProj, classParitySign, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  have key : (∑ T ∈ (Finset.univ : Finset C).powerset,
      bitSign (∑ c ∈ T, π c) * bitSign (∑ c ∈ T, parZ cls p v c)) =
      if parZ cls p v = π then (2 : ℂ) ^ Fintype.card C else 0 := by
    have e : ∀ T : Finset C, bitSign (∑ c ∈ T, π c) * bitSign (∑ c ∈ T, parZ cls p v c) =
        ∏ c ∈ T, bitSign (π c + parZ cls p v c) := by
      intro T
      rw [← bitSign_add, ← Finset.sum_add_distrib, bitSign_sum]
    simp only [e]
    rw [← Finset.prod_one_add]
    have e2 : ∀ c, (1 : ℂ) + bitSign (π c + parZ cls p v c) =
        if parZ cls p v c = π c then 2 else 0 := by
      intro c
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rcases zmod2_cases (π c) with h1 | h1 <;> rcases zmod2_cases (parZ cls p v c) with h2 | h2 <;>
        rw [h1, h2] <;> simp [h11] <;> norm_num
    simp only [e2]
    rw [Finset.prod_ite_zero]
    simp only [Finset.mem_univ, true_implies, Finset.prod_const, Finset.card_univ]
    congr 1
    exact propext ⟨fun h => funext h, fun h c => congrFun h c⟩
  have : (∑ T ∈ (Finset.univ : Finset C).powerset,
      bitSign (∑ c ∈ T, π c) * (bitSign (∑ c ∈ T, parZ cls p v c) * x v)) =
      (if parZ cls p v = π then (2 : ℂ) ^ Fintype.card C else 0) * x v := by
    rw [← key, Finset.sum_mul]
    exact Finset.sum_congr rfl fun T _ => by ring
  rw [this]
  split_ifs
  · field_simp
  · simp

/-! ### The sign of the product rule -/

/-- The cross exponent is additive in its right pair of arguments. -/
theorem crossExp_add_right (k π k₂ π₂ k₃ π₃ : C → ZMod 2) :
    crossExp ε k π (k₂ + k₃) (π₂ + π₃) = crossExp ε k π k₂ π₂ + crossExp ε k π k₃ π₃ := by
  unfold crossExp
  simp only [Pi.add_apply]
  have e1 : (∑ c, ε c * k c * (π₂ c + π₃ c)) = (∑ c, ε c * k c * π₂ c) + ∑ c, ε c * k c * π₃ c := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun c _ => by ring
  have e2 : (∑ c, ∑ c', if c' < c then π c * ε c' * (k₂ c' + k₃ c') + ε c * k c * (π₂ c' + π₃ c') +
      ε c * ε c' * k c * (k₂ c' + k₃ c') else 0) =
      (∑ c, ∑ c', if c' < c then π c * ε c' * k₂ c' + ε c * k c * π₂ c' + ε c * ε c' * k c * k₂ c'
        else 0) +
      ∑ c, ∑ c', if c' < c then π c * ε c' * k₃ c' + ε c * k c * π₃ c' + ε c * ε c' * k c * k₃ c'
        else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c' _ => ?_
    split_ifs <;> ring
  rw [e1, e2]
  ring

/-- The cross exponent is additive in its left pair of arguments. -/
theorem crossExp_add_left (k₂ π₂ k₃ π₃ k π : C → ZMod 2) :
    crossExp ε (k₂ + k₃) (π₂ + π₃) k π = crossExp ε k₂ π₂ k π + crossExp ε k₃ π₃ k π := by
  unfold crossExp
  simp only [Pi.add_apply]
  have e1 : (∑ c, ε c * (k₂ c + k₃ c) * π c) = (∑ c, ε c * k₂ c * π c) + ∑ c, ε c * k₃ c * π c := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun c _ => by ring
  have e2 : (∑ c, ∑ c', if c' < c then (π₂ c + π₃ c) * ε c' * k c' + ε c * (k₂ c + k₃ c) * π c' +
      ε c * ε c' * (k₂ c + k₃ c) * k c' else 0) =
      (∑ c, ∑ c', if c' < c then π₂ c * ε c' * k c' + ε c * k₂ c * π c' + ε c * ε c' * k₂ c * k c'
        else 0) +
      ∑ c, ∑ c', if c' < c then π₃ c * ε c' * k c' + ε c * k₃ c * π c' + ε c * ε c' * k₃ c * k c'
        else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c' _ => ?_
    split_ifs <;> ring
  rw [e1, e2]
  ring

omit [Fintype W] [DecidableEq W] in
/-- A double sum is the sum of its parts below, above and on the diagonal. -/
theorem sum_lower_upper {R : Type} [CommRing R] (f : C → C → R) :
    (∑ c, ∑ c', f c c') = (∑ c, ∑ c', if c' < c then f c c' else 0) +
      (∑ c, ∑ c', if c' < c then f c' c else 0) + ∑ c, f c c := by
  have h1 : (∑ c, ∑ c', if c' < c then f c' c else 0) = ∑ c, ∑ c', if c < c' then f c c' else 0 := by
    rw [Finset.sum_comm]
  have h2 : (∑ c, f c c) = ∑ c, ∑ c', if c' = c then f c c' else 0 := by
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_ite_eq']
    simp
  rw [h1, h2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c' _ => ?_
  rcases lt_trichotomy c' c with h | rfl | h
  · simp [h, not_lt.mpr h.le, h.ne]
  · simp
  · simp [h, not_lt.mpr h.le, h.ne']

/-- Every element of `ZMod 2` is idempotent. -/
theorem zmod2_mul_self (a : ZMod 2) : a * a = a := by
  rcases zmod2_cases a with h | h <;> rw [h] <;> decide

/-- **Exchanging two factors in the product rule**: the two signs and the supercommutation sign add
up to `(Σπ)(Σπ') + Σ_c ε_c k_c l_c`. -/
theorem crossExp_swap (k π l π' : C → ZMod 2) :
    crossExp ε k π l π' + crossExp ε l π' k π +
      (∑ c, (π c + ε c * k c)) * (∑ c, (π' c + ε c * l c)) =
      (∑ c, π c) * (∑ c, π' c) + ∑ c, ε c * k c * l c := by
  unfold crossExp
  set g : C → C → ZMod 2 := fun c c' => π c * ε c' * l c' + ε c * k c * π' c' + ε c * ε c' * k c * l c'
  have hg2 : (∑ c, ∑ c', if c' < c then π' c * ε c' * k c' + ε c * l c * π c' +
      ε c * ε c' * l c * k c' else 0) = ∑ c, ∑ c', if c' < c then g c' c else 0 := by
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => ?_
    split_ifs
    · simp only [g]; ring
    · rfl
  rw [hg2]
  have hsplit := sum_lower_upper g
  have hfull : (∑ c, ∑ c', g c c') = (∑ c, π c) * (∑ c, ε c * l c) +
      (∑ c, ε c * k c) * (∑ c, π' c) + (∑ c, ε c * k c) * (∑ c, ε c * l c) := by
    simp only [g, Finset.sum_add_distrib, Finset.sum_mul_sum]
    congr 1
    · congr 1
      all_goals refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => by ring
    · refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => by ring
  have hdiag : (∑ c, g c c) = (∑ c, π c * ε c * l c) + (∑ c, ε c * k c * π' c) +
      ∑ c, ε c * k c * l c := by
    simp only [g, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [show ε c * ε c * k c * l c = (ε c * ε c) * k c * l c by ring, zmod2_mul_self]
  have hD : (∑ c, (π c + ε c * k c)) * (∑ c, (π' c + ε c * l c)) =
      (∑ c, π c) * (∑ c, π' c) + (∑ c, π c) * (∑ c, ε c * l c) +
        (∑ c, ε c * k c) * (∑ c, π' c) + (∑ c, ε c * k c) * (∑ c, ε c * l c) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]; ring
  have hlπ : (∑ c, ε c * l c * π c) = ∑ c, π c * ε c * l c :=
    Finset.sum_congr rfl fun c _ => by ring
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [hD, hlπ]
  linear_combination hsplit.symm + hfull - hdiag +
    (∑ c, ε c * k c * l c + (∑ c, π c) * (∑ c, ε c * l c) + (∑ c, ε c * k c) * (∑ c, π' c) +
      (∑ c, ε c * k c) * (∑ c, ε c * l c) - 2 * ∑ c, ε c * k c * l c) * h2

end SymPlGH.Algebra.SuperPoly
