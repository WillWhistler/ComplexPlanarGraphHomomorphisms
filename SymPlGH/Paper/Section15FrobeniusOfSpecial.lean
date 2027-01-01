module

public import SymPlGH.Core.SupportedFrobeniusProduct
public import SymPlGH.Evaluation.Frames.Projections

@[expose] public section

/-!
# Section 15.12, Lemmas 15.63 to 15.67: a special unital associative product is a special dagger Frobenius algebra

On a finite wire `H`, a product `m : H ⊗ H → H` that is associative, has a two-sided unit `u` and is special,
`m m^* = 1`, satisfies the Frobenius law `m^* m = (m ⊗ 1)(1 ⊗ m^*)`. With `Δ = m^*`, the map
`E = (m ⊗ 1)(1 ⊗ Δ)` is idempotent by associativity and specialness; it is `B^* A` for the two isometries
`A = 1 ⊗ Δ` and `B = Δ ⊗ 1`, so the Gram of `A E - B E` vanishes and `E` is self-adjoint; and the right unit then
gives `E = Δ m`.

* `specialDaggerFrobenius_of_assoc_unit_special`: **the statement**.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.CopyPartition
open scoped Kronecker ComplexOrder

variable {X : Type} [Fintype X] [DecidableEq X]

section Entries

variable (m : Matrix X (X × X) ℂ)

/-- The map `E = (m ⊗ 1)(1 ⊗ Δ)`. -/
def frobE : Matrix (X × X) (X × X) ℂ := multiplyFirstPair m * ((1 : Matrix X X ℂ) ⊗ₖ m)ᴴ

/-- `A = 1 ⊗ Δ`. -/
def frobA : Matrix (X × (X × X)) (X × X) ℂ := ((1 : Matrix X X ℂ) ⊗ₖ m)ᴴ

/-- `B = Δ ⊗ 1`. -/
def frobB : Matrix (X × (X × X)) (X × X) ℂ := (multiplyFirstPair m)ᴴ

theorem frobB_adj_A : (frobB m)ᴴ * frobA m = frobE m := by
  rw [frobB, frobA, frobE, Matrix.conjTranspose_conjTranspose]

/-- `E_{ij,ab} = Σ_q m^i_{aq} conj m^b_{qj}`. -/
theorem frobE_apply (i j a b : X) : frobE m (i, j) (a, b) = ∑ q, m i (a, q) * star (m b (q, j)) := by
  rw [frobE, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_eq_single j]
    · simp [multiplyFirstPair, kroneckerMap_apply, Matrix.conjTranspose_apply]
    · intro r _ hr
      simp [multiplyFirstPair, kroneckerMap_apply, Matrix.one_apply, Ne.symm hr]
    · intro h; exact absurd (Finset.mem_univ j) h
  · intro k _ hk
    refine Fintype.sum_eq_zero _ fun p => ?_
    simp [kroneckerMap_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Ne.symm hk]
  · intro h; exact absurd (Finset.mem_univ a) h

variable {m}

theorem frobA_iso (hs : m * mᴴ = 1) : (frobA m)ᴴ * frobA m = 1 := by
  rw [frobA, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, hs, Matrix.one_kronecker_one]

theorem frobB_iso (hs : m * mᴴ = 1) : (frobB m)ᴴ * frobB m = 1 := by
  rw [frobB, Matrix.conjTranspose_conjTranspose, multiplyFirstPair, Matrix.conjTranspose_submatrix,
    ← Matrix.submatrix_mul _ _ _ _ _ (Equiv.prodAssoc X X X).symm.bijective, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hs, Matrix.one_kronecker_one,
    Matrix.submatrix_id_id]

omit [DecidableEq X] in
/-- Exchange of the two pairs of a fourfold sum. -/
theorem frob_sum4_swap (F : X → X → X → X → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ e, F a b c e = ∑ c, ∑ e, ∑ a, ∑ b, F a b c e := by
  calc ∑ a, ∑ b, ∑ c, ∑ e, F a b c e = ∑ a, ∑ c, ∑ b, ∑ e, F a b c e :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a, ∑ c, ∑ e, ∑ b, F a b c e :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ e, ∑ b, F a b c e := Finset.sum_comm
    _ = ∑ c, ∑ e, ∑ a, ∑ b, F a b c e := Finset.sum_congr rfl fun c _ => Finset.sum_comm

omit [DecidableEq X] in
/-- Rotation of a threefold sum. -/
theorem frob_sum3_rot (F : X → X → X → ℂ) : ∑ a, ∑ b, ∑ c, F a b c = ∑ b, ∑ c, ∑ a, F a b c := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_comm

theorem frob_mul_firstPair_apply (i a b c : X) :
    (m * multiplyFirstPair m) i (a, (b, c)) = ∑ t, m i (t, c) * m t (a, b) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_eq_single c]
  · simp [multiplyFirstPair, kroneckerMap_apply]
  · intro k _ hk
    simp [multiplyFirstPair, kroneckerMap_apply, hk]
  · intro h; exact absurd (Finset.mem_univ c) h

theorem frob_mul_oneKron_apply (i a b c : X) :
    (m * ((1 : Matrix X X ℂ) ⊗ₖ m)) i (a, (b, c)) = ∑ t, m i (a, t) * m t (b, c) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a]
  · simp [kroneckerMap_apply]
  · intro k _ hk
    refine Finset.sum_eq_zero fun t _ => ?_
    simp [kroneckerMap_apply, hk]
  · intro h; exact absurd (Finset.mem_univ a) h

/-- Associativity in entries: `Σ_t m^i_{tc} m^t_{ab} = Σ_t m^i_{at} m^t_{bc}`. -/
theorem frob_assoc_entries (ha : m * multiplyFirstPair m = m * ((1 : Matrix X X ℂ) ⊗ₖ m)) (i a b c : X) :
    ∑ t, m i (t, c) * m t (a, b) = ∑ t, m i (a, t) * m t (b, c) := by
  rw [← frob_mul_firstPair_apply, ← frob_mul_oneKron_apply, ha]

/-- Specialness in entries. -/
theorem frob_special_entries (hs : m * mᴴ = 1) (r s : X) :
    ∑ l, ∑ k, m r (l, k) * star (m s (l, k)) = if r = s then 1 else 0 := by
  have e := congrFun (congrFun hs r) s
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, Matrix.one_apply] at e
  exact e

theorem frobE_idem (ha : m * multiplyFirstPair m = m * ((1 : Matrix X X ℂ) ⊗ₖ m)) (hs : m * mᴴ = 1) :
    frobE m * frobE m = frobE m := by
  ext ⟨i, j⟩ ⟨a, b⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [frobE_apply]
  calc ∑ k, ∑ l, (∑ q, m i (k, q) * star (m l (q, j))) * ∑ p, m k (a, p) * star (m b (p, l))
      = ∑ q, ∑ p, (∑ k, m i (k, q) * m k (a, p)) * star (∑ l, m b (p, l) * m l (q, j)) := by
        simp only [Finset.sum_mul, Finset.mul_sum, star_sum, star_mul']
        refine (frob_sum4_swap _).trans ?_
        refine Finset.sum_comm.trans ?_
        refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
        refine Finset.sum_comm.trans ?_
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
        ring
    _ = ∑ q, ∑ p, (∑ t, m i (a, t) * m t (p, q)) * star (∑ z, m b (z, j) * m z (p, q)) := by
        refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
        rw [frob_assoc_entries ha i a p q, ← frob_assoc_entries ha b p q j]
    _ = ∑ t, ∑ z, m i (a, t) * star (m b (z, j)) * ∑ p, ∑ q, m t (p, q) * star (m z (p, q)) := by
        simp only [Finset.sum_mul, Finset.mul_sum, star_sum, star_mul']
        refine (frob_sum4_swap _).trans ?_
        refine Finset.sum_comm.trans ?_
        refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun z _ => ?_
        refine Finset.sum_comm.trans ?_
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        ring
    _ = ∑ t, m i (a, t) * star (m b (t, j)) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        simp only [frob_special_entries hs, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem frobE_herm (ha : m * multiplyFirstPair m = m * ((1 : Matrix X X ℂ) ⊗ₖ m)) (hs : m * mᴴ = 1) :
    (frobE m)ᴴ = frobE m := by
  set E := frobE m
  set A := frobA m
  set B := frobB m
  have hE : Bᴴ * A = E := frobB_adj_A m
  have hA := frobA_iso hs
  have hB := frobB_iso hs
  have hEE := frobE_idem ha hs
  have hAB : Aᴴ * B = Eᴴ := by rw [← hE, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  set Dm := A * E - B * E
  have hg : Dmᴴ * Dm = 0 := by
    have e1 : Dmᴴ * Dm = Eᴴ * (Aᴴ * A) * E - Eᴴ * (Aᴴ * B) * E - Eᴴ * (Bᴴ * A) * E + Eᴴ * (Bᴴ * B) * E := by
      simp only [Dm, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.mul_assoc]
      abel
    have t2 : Eᴴ * Eᴴ * E = Eᴴ * E := by rw [← Matrix.conjTranspose_mul, hEE]
    have t3 : Eᴴ * E * E = Eᴴ * E := by rw [Matrix.mul_assoc, hEE]
    rw [e1, hA, hB, hAB, hE, Matrix.mul_one, t2, t3]
    abel
  have hD : A * E = B * E := sub_eq_zero.mp (Matrix.conjTranspose_mul_self_eq_zero.mp hg)
  have h2 : E = Eᴴ * E := by
    calc E = (Aᴴ * A) * E := by rw [hA, Matrix.one_mul]
      _ = Aᴴ * (B * E) := by rw [Matrix.mul_assoc, hD]
      _ = Eᴴ * E := by rw [← Matrix.mul_assoc, hAB]
  calc Eᴴ = (Eᴴ * E)ᴴ := by rw [← h2]
    _ = Eᴴ * E := by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    _ = E := h2.symm

end Entries

/-- **A special unital associative product is a special dagger Frobenius algebra**: if `m` is associative, `η` is a
two-sided unit and `m m^* = 1`, the Frobenius law `m^* m = (m ⊗ 1)(1 ⊗ m^*)` holds. -/
theorem specialDaggerFrobenius_of_assoc_unit_special (m : Matrix X (X × X) ℂ) (η : Matrix X Unit ℂ)
    (hl : m * insertLeftUnit η = 1) (hr : m * insertRightUnit η = 1)
    (ha : m * multiplyFirstPair m = m * ((1 : Matrix X X ℂ) ⊗ₖ m)) (hs : m * mᴴ = 1) :
    SpecialDaggerFrobeniusMatrix m η 1 := by
  refine ⟨hl, hr, ha, hs, ?_⟩
  have hE := frobE_herm ha hs
  -- the right unit in entries: Σ_l m^j_{ql} η_l = [j = q]
  have hru : ∀ j q : X, ∑ l, m j (q, l) * η l () = if j = q then 1 else 0 := fun j q => by
    have e := congrFun (congrFun hr j) q
    simp only [insertRightUnit, Matrix.mul_apply, Matrix.submatrix_apply, kroneckerMap_apply, Matrix.one_apply,
      Fintype.sum_prod_type, id] at e
    simp only [mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul] at e
    rw [Finset.sum_eq_single q (fun x _ hx => Finset.sum_eq_zero fun _ _ => if_neg hx)
      (fun h => absurd (Finset.mem_univ q) h)] at e
    simpa using e
  -- [*]: Σ_l Σ_q m^i_{aq} conj m^l_{qj} η_l = conj m^a_{ij}, from E = Eᴴ on a right-unit column
  have star_ : ∀ i j a : X, ∑ l, (∑ q, m i (a, q) * star (m l (q, j))) * η l () = star (m a (i, j)) := by
    intro i j a
    have e : ∀ l, frobE m (i, j) (a, l) = star (frobE m (a, l) (i, j)) := fun l => by
      have := congrFun (congrFun hE (i, j)) (a, l)
      rw [Matrix.conjTranspose_apply] at this
      exact this.symm
    have e2 : ∀ l, (∑ q, m i (a, q) * star (m l (q, j))) = ∑ q, star (m a (i, q)) * m j (q, l) := fun l => by
      have := e l
      rw [frobE_apply, frobE_apply, star_sum] at this
      rw [this]
      exact Finset.sum_congr rfl fun q _ => by rw [star_mul', star_star, mul_comm]
    simp only [e2, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_assoc, ← Finset.mul_sum, hru, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
  ext ⟨i, j⟩ ⟨a, b⟩
  rw [show (multiplyFirstPair m * ((1 : Matrix X X ℂ) ⊗ₖ m)ᴴ) (i, j) (a, b) = frobE m (i, j) (a, b) from rfl,
    frobE_apply, Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply]
  calc ∑ t, star (m t (i, j)) * m t (a, b)
      = ∑ t, m t (a, b) * ∑ l, (∑ q, m i (t, q) * star (m l (q, j))) * η l () := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [star_ i j t, mul_comm]
    _ = ∑ l, ∑ q, (∑ t, m i (t, q) * m t (a, b)) * star (m l (q, j)) * η l () := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        refine (frob_sum3_rot _).trans ?_
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun t _ => ?_
        ring
    _ = ∑ l, ∑ q, (∑ s, m i (a, s) * m s (b, q)) * star (m l (q, j)) * η l () := by
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun q _ => ?_
        rw [frob_assoc_entries ha]
    _ = ∑ s, m i (a, s) * ∑ l, (∑ q, m s (b, q) * star (m l (q, j))) * η l () := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        refine Eq.trans ?_ (frob_sum3_rot _).symm
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun t _ => ?_
        ring
    _ = ∑ s, m i (a, s) * star (m b (s, j)) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [star_ s j b]

end SymPlGH.Paper.Section15Steps
