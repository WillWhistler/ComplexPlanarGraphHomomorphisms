module

public import SymPlGH.Problem.OppositeDiamondClassProjector
public import SymPlGH.Problem.HadamardUniformDualSaturation
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The projected square: an exact swap on the outer code

Section 32, with form of
Lemma 32.3, in colour coordinates. Let `H` be a complex
Hadamard matrix, `X` an equivalence with classes of `a` colours and
`E = D(X)` (`hadamardColumnDual`) with classes of `e` colours, `a e = q`.

* `blockOrthogonal`: a matrix with unit entries and orthogonal columns,
  whose rows are parallel within the classes of a partition into classes
  of `s` rows, with as many classes as columns, has orthogonal rows in
  different classes (the square matrix of class representatives is a
  multiple of a unitary).
* `sum_outerClass`: summing `H(v, z) H̄(v', z)` over an `E`-class gives
  zero unless `v ~X v'`, and then `e` times the common value (the
  projected vertex of Section 32).
* `sum_baseClass`: summing `H̄(v, z) H(v, z')` over an `X`-class gives zero
  for `z`, `z'` in different `E`-classes.
* `projectedSquare_sum`: the alternating four-cycle `H, H̄, H, H̄` with its
  four vertices summed over `E`-classes `k₁, …, k₄` has value
  `e² q [k₁ = k₃][k₂ = k₄]`: an exact swap on the outer code.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Outer

open Matrix SymPlGH.TwoSorted SymPlGH.Core
open scoped BigOperators Matrix ComplexConjugate Classical

section Block

variable {R Z : Type} [Fintype R] [Fintype Z]

omit [Fintype R] in
private theorem unit_mul_conj {x : ℂ} (h : x * conj x = 1) : conj x * x = 1 := by
  rw [mul_comm]; exact h

/-- **Rows parallel within classes are orthogonal across classes.** Let
`A` have unit entries and orthogonal columns of squared norm `card R`,
let the rows be parallel within the classes of `S`, every class having
`s` rows, and let `card R = s * card Z`. Then rows in different classes
are orthogonal. -/
theorem blockOrthogonal (A : R → Z → ℂ) (unit : ∀ r z, A r z * conj (A r z) = 1)
    (columns : ∀ z z', ∑ r, conj (A r z) * A r z' = if z = z' then (Fintype.card R : ℂ) else 0)
    (S : Setoid R) (s : ℕ) (size : ∀ r, (Finset.univ.filter (S.r r)).card = s)
    (parallel : ∀ r r', S.r r r' → ∀ z z', A r z * conj (A r' z) = A r z' * conj (A r' z'))
    (count : Fintype.card R = s * Fintype.card Z)
    (r r' : R) (different : ¬ S.r r r') :
    ∑ z, A r z * conj (A r' z) = 0 := by
  classical
  rcases isEmpty_or_nonempty Z with hZ | ⟨⟨z0⟩⟩
  · simp
  let Q := Quotient S
  let rep : Q → R := Quotient.out
  have repRel (x : R) : S.r x (rep (Quotient.mk S x)) := Setoid.symm (Quotient.mk_out x)
  let W : Q → Z → ℂ := fun c z => A (rep c) z
  let m : R → ℂ := fun x => A x z0 * conj (W (Quotient.mk S x) z0)
  have mUnit (x : R) : m x * conj (m x) = 1 := by
    have h1 := unit x z0
    have h2 := unit (rep (Quotient.mk S x)) z0
    calc m x * conj (m x)
        = (A x z0 * conj (A x z0)) * (conj (W (Quotient.mk S x) z0) * W (Quotient.mk S x) z0) := by
          simp only [m, map_mul, Complex.conj_conj]; ring
      _ = 1 := by rw [h1, unit_mul_conj h2, one_mul]
  have mRead (x : R) (z : Z) : A x z = m x * W (Quotient.mk S x) z := by
    have par := parallel x (rep (Quotient.mk S x)) (repRel x) z0 z
    have h2 := unit (rep (Quotient.mk S x)) z
    calc A x z = A x z * (conj (W (Quotient.mk S x) z) * W (Quotient.mk S x) z) := by
          rw [unit_mul_conj h2, mul_one]
      _ = (A x z * conj (A (rep (Quotient.mk S x)) z)) * W (Quotient.mk S x) z := by ring
      _ = _ := by rw [← par]
  -- fibres of the quotient map
  have fibre (c : Q) : (Finset.univ.filter fun x : R => Quotient.mk S x = c).card = s := by
    induction c using Quotient.inductionOn with
    | h r0 =>
      rw [← size r0]
      congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => Setoid.symm (Quotient.exact h), fun h => Quotient.sound (Setoid.symm h)⟩
  have sumFibre (g : Q → ℂ) : ∑ x : R, g (Quotient.mk S x) = (s : ℂ) * ∑ c, g c := by
    rw [← Finset.sum_fiberwise Finset.univ (fun x : R => Quotient.mk S x) (fun x => g (Quotient.mk S x)),
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    rw [Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2]), Finset.sum_const, fibre c]
    simp
  have sPos : 0 < s := by
    rw [← size r]
    exact Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Setoid.refl r⟩⟩
  have cardQ : Fintype.card Q = Fintype.card Z := by
    have total : (Fintype.card R : ℂ) = (s : ℂ) * Fintype.card Q := by
      have h := sumFibre (fun _ => 1)
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
      exact h
    rw [count] at total
    push_cast at total
    have sne : (s : ℂ) ≠ 0 := by exact_mod_cast sPos.ne'
    exact_mod_cast (mul_left_cancel₀ sne total).symm
  -- the Gram matrix of the representatives
  have gram (z z' : Z) : ∑ c, conj (W c z) * W c z' = if z = z' then (Fintype.card Z : ℂ) else 0 := by
    have h := columns z z'
    have read : ∀ x, conj (A x z) * A x z' = conj (W (Quotient.mk S x) z) * W (Quotient.mk S x) z' := by
      intro x
      rw [mRead x z, mRead x z']
      have hm := unit_mul_conj (mUnit x)
      calc conj (m x * W (Quotient.mk S x) z) * (m x * W (Quotient.mk S x) z')
          = (conj (m x) * m x) * (conj (W (Quotient.mk S x) z) * W (Quotient.mk S x) z') := by
            simp only [map_mul]; ring
        _ = _ := by rw [hm, one_mul]
    simp only [read] at h
    rw [sumFibre (fun c => conj (W c z) * W c z'), count] at h
    have sne : (s : ℂ) ≠ 0 := by exact_mod_cast sPos.ne'
    push_cast at h
    split_ifs at h ⊢ with hz
    · exact mul_left_cancel₀ sne h
    · exact (mul_eq_zero.mp h).resolve_left sne
  let e : Q ≃ Z := Fintype.equivOfCardEq cardQ
  obtain ⟨V, hV⟩ : ∃ V : Matrix Z Z ℂ, ∀ a b, V a b = W (e.symm a) b := ⟨fun a b => W (e.symm a) b,
    fun _ _ => rfl⟩
  have cardNe : (Fintype.card Z : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨z0⟩).ne'
  have left : ((Fintype.card Z : ℂ)⁻¹ • Vᴴ) * V = 1 := by
    ext z z'
    rw [Matrix.smul_mul, Matrix.smul_apply, Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply, hV, Complex.star_def, smul_eq_mul]
    rw [show (∑ x : Z, conj (W (e.symm x) z) * W (e.symm x) z') = ∑ c, conj (W c z) * W c z' from
      Fintype.sum_equiv e.symm (fun x => conj (W (e.symm x) z) * W (e.symm x) z')
        (fun c => conj (W c z) * W c z') (fun _ => rfl)]
    rw [gram, Matrix.one_apply]
    split_ifs <;> simp [cardNe]
  have right := mul_eq_one_comm.mp left
  have rows (c c' : Q) (ne : c ≠ c') : ∑ z, W c z * conj (W c' z) = 0 := by
    have h := congrFun (congrFun right (e c)) (e c')
    rw [Matrix.mul_smul, Matrix.smul_apply, Matrix.mul_apply, Matrix.one_apply,
      ite_eq_right (fun eq => ne (e.injective eq))] at h
    simp only [Matrix.conjTranspose_apply, hV, Complex.star_def, Equiv.symm_apply_apply,
      smul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero cardNe)
  have neq : Quotient.mk S r ≠ Quotient.mk S r' := fun eq => different (Quotient.exact eq)
  calc ∑ z, A r z * conj (A r' z)
      = m r * conj (m r') * ∑ z, W (Quotient.mk S r) z * conj (W (Quotient.mk S r') z) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro z _
        rw [mRead r z, mRead r' z]
        simp only [map_mul]; ring
    _ = 0 := by rw [rows _ _ neq, mul_zero]

end Block

section Hadamard

variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ} (hH : H.IsHadamard)
  (X : Setoid ι)

include hH in
/-- Every entry of `H` has unit modulus. -/
theorem entry_unit (v z : ι) : H v z * conj (H v z) = 1 :=
  Unitary.mul_star_self_of_mem (hH.apply_mem v z)

include hH in
/-- The columns of a complex Hadamard matrix are orthogonal with squared norm its order. -/
theorem columns_orth (z z' : ι) :
    ∑ v, conj (H v z) * H v z' = if z = z' then (Fintype.card ι : ℂ) else 0 := by
  have h := congrFun (congrFun hH.conjTranspose_mul z) z'
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] at h
  simp only [Matrix.conjTranspose_apply, Complex.star_def] at h
  rw [h]
  split_ifs <;> simp

include hH in
/-- The rows of a complex Hadamard matrix are orthogonal with squared norm its order. -/
theorem rows_orth (v v' : ι) :
    ∑ z, conj (H v z) * H v' z = if v = v' then (Fintype.card ι : ℂ) else 0 := by
  have h := congrFun (congrFun hH.mul_conjTranspose v') v
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] at h
  simp only [Matrix.conjTranspose_apply, Complex.star_def] at h
  rw [show (∑ z, conj (H v z) * H v' z) = ∑ z, H v' z * conj (H v z) from
    Finset.sum_congr rfl (fun _ _ => mul_comm _ _), h]
  by_cases e : v = v'
  · subst e; simp
  · simp [e, Ne.symm e]

/-- Rows of an `X`-pair have the same ratio on two columns of one
`E`-class (the definition of `E = D(X)`, read on rows). -/
theorem row_parallel {v v' z z' : ι} (hv : X.r v v')
    (hz : (hadamardColumnDual H hH X).r z z') :
    H v z * conj (H v' z) = H v z' * conj (H v' z') := by
  have h : H v z' * conj (H v z) = H v' z' * conj (H v' z) := hz v v' hv
  have u1 := entry_unit hH v z
  have u2 := entry_unit hH v' z'
  calc H v z * conj (H v' z)
      = H v z * conj (H v' z) * (H v' z' * conj (H v' z')) := by rw [u2, mul_one]
    _ = (H v' z' * conj (H v' z)) * H v z * conj (H v' z') := by ring
    _ = (H v z' * conj (H v z)) * H v z * conj (H v' z') := by rw [← h]
    _ = H v z' * conj (H v' z') * (H v z * conj (H v z)) := by ring
    _ = _ := by rw [u1, mul_one]

/-- Columns of an `E`-pair have the same ratio on two rows of one
`X`-class. -/
theorem column_parallel {v v' z z' : ι} (hv : X.r v v')
    (hz : (hadamardColumnDual H hH X).r z' z) :
    H v z * conj (H v z') = H v' z * conj (H v' z') := by
  exact hz v v' hv

/-- **The projected vertex** (Lemma 32.3): summing `H(v, z) H̄(v', z)`
over the `E`-class of `k` gives `e H(v, k) H̄(v', k)` when `v ~X v'`, and
zero otherwise. -/
theorem sum_outerClass (a e : ℕ) (wX : ClassAverageWidth X a)
    (wE : ClassAverageWidth (hadamardColumnDual H hH X) e) (sat : a * e = Fintype.card ι)
    (k v v' : ι) :
    ∑ z, (if (hadamardColumnDual H hH X).r k z then H v z * conj (H v' z) else 0) =
      if X.r v v' then (e : ℂ) * (H v k * conj (H v' k)) else 0 := by
  let E := hadamardColumnDual H hH X
  rw [← Finset.sum_filter]
  split_ifs with hv
  · rw [Finset.sum_congr rfl (fun z hz => row_parallel hH X hv
      (E.symm (Finset.mem_filter.mp hz).2)), Finset.sum_const]
    have card : (Finset.univ.filter (E.r k)).card = e := by
      have := wE k
      unfold matrixAverageClass at this
      convert this
    rw [card, nsmul_eq_mul]
  · let Z := {z // E.r k z}
    have block := blockOrthogonal (R := ι) (Z := Z) (fun r z => H r z.val)
      (fun r z => entry_unit hH r z.val)
      (fun z z' => by
        rw [columns_orth hH z.val z'.val]
        by_cases same : z = z'
        · subst same; simp
        · have ne : z.val ≠ z'.val := fun eq => same (Subtype.ext eq)
          simp [same, ne])
      X a (fun r => by have := wX r; unfold matrixAverageClass at this; convert this)
      (fun r r' hr z z' => row_parallel hH X hr (E.trans (E.symm z.property) z'.property))
      (by
        rw [← sat, Fintype.card_subtype]
        congr 1
        have := wE k
        unfold matrixAverageClass at this
        convert this.symm)
      v v' hv
    rw [← block]
    exact Finset.sum_subtype (p := fun z => E.r k z) (Finset.univ.filter (E.r k))
      (fun z => by simp) (fun z => H v z * conj (H v' z))

/-- **Columns of different `E`-classes are orthogonal on an `X`-class.** -/
theorem sum_baseClass (a e : ℕ) (wX : ClassAverageWidth X a)
    (wE : ClassAverageWidth (hadamardColumnDual H hH X) e) (sat : a * e = Fintype.card ι)
    (v₀ z z' : ι) :
    ∑ v, (if X.r v₀ v then conj (H v z) * H v z' else 0) =
      if (hadamardColumnDual H hH X).r z z' then (a : ℂ) * (conj (H v₀ z) * H v₀ z') else 0 := by
  let E := hadamardColumnDual H hH X
  rw [← Finset.sum_filter]
  have card : (Finset.univ.filter (X.r v₀)).card = a := by
    have := wX v₀
    unfold matrixAverageClass at this
    convert this
  split_ifs with hz
  · rw [Finset.sum_congr rfl (fun v hv => by
      have hrel := (Finset.mem_filter.mp hv).2
      have h : H v z * conj (H v z') = H v₀ z * conj (H v₀ z') :=
        column_parallel hH X (X.symm hrel) (E.symm hz)
      calc conj (H v z) * H v z' = conj (H v z * conj (H v z')) := by simp [mul_comm]
        _ = conj (H v₀ z * conj (H v₀ z')) := by rw [← h]
        _ = conj (H v₀ z) * H v₀ z' := by simp [mul_comm]), Finset.sum_const, card, nsmul_eq_mul]
  · let Zt := {v // X.r v₀ v}
    have block := blockOrthogonal (R := ι) (Z := Zt) (fun r v => H v.val r)
      (fun r v => entry_unit hH v.val r)
      (fun v v' => by
        rw [rows_orth hH v.val v'.val]
        by_cases same : v = v'
        · subst same; simp
        · have ne : v.val ≠ v'.val := fun eq => same (Subtype.ext eq)
          simp [same, ne])
      E e (fun r => by have := wE r; unfold matrixAverageClass at this; convert this)
      (fun r r' hr v w => (column_parallel hH X (X.trans (X.symm v.property) w.property)
        (E.symm hr)).symm ▸ rfl)
      (by
        rw [← sat, Fintype.card_subtype, mul_comm]
        congr 1
        exact card.symm)
      z z' hz
    have flip : ∑ v : Zt, conj (H v.val z) * H v.val z' = conj (∑ v : Zt, H v.val z * conj (H v.val z')) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro v _
      simp [mul_comm]
    rw [Finset.sum_subtype (p := fun v => X.r v₀ v) (Finset.univ.filter (X.r v₀))
      (fun v => by simp) (fun v => conj (H v z) * H v z'), flip, block, map_zero]

/-- The alternating four-cycle `H, H̄, H, H̄` with its vertices summed over
the classes of `E` of the four ports. -/
def projectedSquare (H : Matrix ι ι ℂ) (E : Setoid ι) (z₁ z₂ z₃ z₄ : ι) : ℂ :=
  ∑ v₁, ∑ v₃, ∑ v₂, ∑ v₄,
    if E.r z₁ v₁ ∧ E.r z₃ v₃ ∧ E.r z₂ v₂ ∧ E.r z₄ v₄ then
      H v₁ v₂ * conj (H v₃ v₂) * (H v₃ v₄ * conj (H v₁ v₄)) else 0

/-- **The projected square is an exact swap on the outer code**
(Lemma 32.4): its value is `e² · a · e = e² q` when the opposite
ports lie in common `E`-classes, and zero otherwise. -/
theorem projectedSquare_eq (a e : ℕ) (wX : ClassAverageWidth X a)
    (wE : ClassAverageWidth (hadamardColumnDual H hH X) e) (sat : a * e = Fintype.card ι)
    (incl : X ≤ hadamardColumnDual H hH X) (z₁ z₂ z₃ z₄ : ι) :
    projectedSquare H (hadamardColumnDual H hH X) z₁ z₂ z₃ z₄ =
      if (hadamardColumnDual H hH X).r z₁ z₃ ∧ (hadamardColumnDual H hH X).r z₂ z₄ then
        (e : ℂ) ^ 2 * a * e else 0 := by
  let E := hadamardColumnDual H hH X
  have factor (v₁ v₃ : ι) :
      (∑ v₂, ∑ v₄, if E.r z₁ v₁ ∧ E.r z₃ v₃ ∧ E.r z₂ v₂ ∧ E.r z₄ v₄ then
        H v₁ v₂ * conj (H v₃ v₂) * (H v₃ v₄ * conj (H v₁ v₄)) else 0) =
      if E.r z₁ v₁ ∧ E.r z₃ v₃ ∧ X.r v₁ v₃ then
        (e : ℂ) ^ 2 * (H v₁ z₂ * conj (H v₃ z₂) * (H v₃ z₄ * conj (H v₁ z₄))) else 0 := by
    by_cases outer : E.r z₁ v₁ ∧ E.r z₃ v₃
    · have split : (∑ v₂, ∑ v₄, if E.r z₁ v₁ ∧ E.r z₃ v₃ ∧ E.r z₂ v₂ ∧ E.r z₄ v₄ then
          H v₁ v₂ * conj (H v₃ v₂) * (H v₃ v₄ * conj (H v₁ v₄)) else 0) =
          (∑ v₂, if E.r z₂ v₂ then H v₁ v₂ * conj (H v₃ v₂) else 0) *
            (∑ v₄, if E.r z₄ v₄ then H v₃ v₄ * conj (H v₁ v₄) else 0) := by
        rw [Finset.sum_mul_sum]
        apply Finset.sum_congr rfl; intro v₂ _
        apply Finset.sum_congr rfl; intro v₄ _
        by_cases h2 : E.r z₂ v₂ <;> by_cases h4 : E.r z₄ v₄ <;> simp [outer, h2, h4]
      rw [split, sum_outerClass hH X a e wX wE sat z₂ v₁ v₃,
        sum_outerClass hH X a e wX wE sat z₄ v₃ v₁]
      by_cases hx : X.r v₁ v₃
      · simp only [hx, X.symm hx, ite_true, outer, and_self]
        ring
      · have hx' : ¬ X.r v₃ v₁ := fun h => hx (X.symm h)
        simp [hx, hx', outer]
    · have zero : ∀ v₂ v₄, ¬ (E.r z₁ v₁ ∧ E.r z₃ v₃ ∧ E.r z₂ v₂ ∧ E.r z₄ v₄) :=
        fun v₂ v₄ h => outer ⟨h.1, h.2.1⟩
      simp only [zero, ite_false, Finset.sum_const_zero]
      rw [ite_eq_right (fun h => outer ⟨h.1, h.2.1⟩)]
  have inner (v₁ : ι) (h₁ : E.r z₁ v₁) :
      (∑ v₃, if E.r z₁ v₁ ∧ E.r z₃ v₃ ∧ X.r v₁ v₃ then
        (e : ℂ) ^ 2 * (H v₁ z₂ * conj (H v₃ z₂) * (H v₃ z₄ * conj (H v₁ z₄))) else 0) =
      if E.r z₁ z₃ ∧ E.r z₂ z₄ then (e : ℂ) ^ 2 * a else 0 := by
    have cond : ∀ v₃, (E.r z₁ v₁ ∧ E.r z₃ v₃ ∧ X.r v₁ v₃) ↔ (E.r z₁ z₃ ∧ X.r v₁ v₃) := by
      intro v₃
      constructor
      · rintro ⟨-, h3, hx⟩
        exact ⟨E.trans (E.trans h₁ (incl hx)) (E.symm h3), hx⟩
      · rintro ⟨h13, hx⟩
        exact ⟨h₁, E.trans (E.symm h13) (E.trans h₁ (incl hx)), hx⟩
    simp only [cond]
    by_cases h13 : E.r z₁ z₃
    · have rearr : ∀ v₃, (if E.r z₁ z₃ ∧ X.r v₁ v₃ then
          (e : ℂ) ^ 2 * (H v₁ z₂ * conj (H v₃ z₂) * (H v₃ z₄ * conj (H v₁ z₄))) else 0) =
          (e : ℂ) ^ 2 * (H v₁ z₂ * conj (H v₁ z₄)) *
            (if X.r v₁ v₃ then conj (H v₃ z₂) * H v₃ z₄ else 0) := by
        intro v₃
        by_cases hx : X.r v₁ v₃ <;> simp [h13, hx]
        ring
      rw [Finset.sum_congr rfl (fun v₃ _ => rearr v₃), ← Finset.mul_sum,
        sum_baseClass hH X a e wX wE sat v₁ z₂ z₄]
      by_cases h24 : E.r z₂ z₄
      · simp only [h24, ite_true, h13, and_self]
        have u2 := entry_unit hH v₁ z₂
        have u4 := entry_unit hH v₁ z₄
        calc (e : ℂ) ^ 2 * (H v₁ z₂ * conj (H v₁ z₄)) * (a * (conj (H v₁ z₂) * H v₁ z₄))
            = (e : ℂ) ^ 2 * a * ((H v₁ z₂ * conj (H v₁ z₂)) * (conj (H v₁ z₄) * H v₁ z₄)) := by ring
          _ = _ := by rw [u2, unit_mul_conj u4, mul_one, mul_one]
      · simp [h24, h13]
    · simp [h13]
  unfold projectedSquare
  simp only [factor]
  rw [Finset.sum_congr rfl (fun v₁ _ => show (∑ v₃, if E.r z₁ v₁ ∧ E.r z₃ v₃ ∧ X.r v₁ v₃ then
      (e : ℂ) ^ 2 * (H v₁ z₂ * conj (H v₃ z₂) * (H v₃ z₄ * conj (H v₁ z₄))) else 0) =
      if E.r z₁ v₁ then (if E.r z₁ z₃ ∧ E.r z₂ z₄ then (e : ℂ) ^ 2 * a else 0) else 0 from by
    by_cases h₁ : E.r z₁ v₁
    · rw [inner v₁ h₁, ite_eq_left h₁]
    · rw [ite_eq_right h₁]
      exact Finset.sum_eq_zero (fun v₃ _ => ite_eq_right (fun h => h₁ h.1)))]
  rw [← Finset.sum_filter, Finset.sum_const]
  have card : (Finset.univ.filter (E.r z₁)).card = e := by
    have := wE z₁
    unfold matrixAverageClass at this
    convert this
  rw [card, nsmul_eq_mul]
  split_ifs <;> ring

/-- The alternating four-cycle with the vertices `1, 3` summed over
`X`-classes (base) and `2, 4` over `E`-classes (outer). -/
def baseOuterSquare (H : Matrix ι ι ℂ) (X E : Setoid ι) (b₁ k₂ b₃ k₄ : ι) : ℂ :=
  ∑ v₁, ∑ v₃, ∑ v₂, ∑ v₄,
    if X.r b₁ v₁ ∧ X.r b₃ v₃ ∧ E.r k₂ v₂ ∧ E.r k₄ v₄ then
      H v₁ v₂ * conj (H v₃ v₂) * (H v₃ v₄ * conj (H v₁ v₄)) else 0

/-- **The base/outer crossing** (Lemma 32.4): with the base vertices
summed over `X`-classes and the outer ones over `E`-classes, the
alternating four-cycle is `e² a² [b₁ ~X b₃][k₂ ~E k₄]`. -/
theorem baseOuterSquare_eq (a e : ℕ) (wX : ClassAverageWidth X a)
    (wE : ClassAverageWidth (hadamardColumnDual H hH X) e) (sat : a * e = Fintype.card ι)
    (b₁ k₂ b₃ k₄ : ι) :
    baseOuterSquare H X (hadamardColumnDual H hH X) b₁ k₂ b₃ k₄ =
      if X.r b₁ b₃ ∧ (hadamardColumnDual H hH X).r k₂ k₄ then (e : ℂ) ^ 2 * a * a else 0 := by
  let E := hadamardColumnDual H hH X
  have factor (v₁ v₃ : ι) :
      (∑ v₂, ∑ v₄, if X.r b₁ v₁ ∧ X.r b₃ v₃ ∧ E.r k₂ v₂ ∧ E.r k₄ v₄ then
        H v₁ v₂ * conj (H v₃ v₂) * (H v₃ v₄ * conj (H v₁ v₄)) else 0) =
      if X.r b₁ v₁ ∧ X.r b₃ v₃ ∧ X.r v₁ v₃ then
        (e : ℂ) ^ 2 * (H v₁ k₂ * conj (H v₃ k₂) * (H v₃ k₄ * conj (H v₁ k₄))) else 0 := by
    by_cases outer : X.r b₁ v₁ ∧ X.r b₃ v₃
    · have split : (∑ v₂, ∑ v₄, if X.r b₁ v₁ ∧ X.r b₃ v₃ ∧ E.r k₂ v₂ ∧ E.r k₄ v₄ then
          H v₁ v₂ * conj (H v₃ v₂) * (H v₃ v₄ * conj (H v₁ v₄)) else 0) =
          (∑ v₂, if E.r k₂ v₂ then H v₁ v₂ * conj (H v₃ v₂) else 0) *
            (∑ v₄, if E.r k₄ v₄ then H v₃ v₄ * conj (H v₁ v₄) else 0) := by
        rw [Finset.sum_mul_sum]
        apply Finset.sum_congr rfl; intro v₂ _
        apply Finset.sum_congr rfl; intro v₄ _
        by_cases h2 : E.r k₂ v₂ <;> by_cases h4 : E.r k₄ v₄ <;> simp [outer, h2, h4]
      rw [split, sum_outerClass hH X a e wX wE sat k₂ v₁ v₃,
        sum_outerClass hH X a e wX wE sat k₄ v₃ v₁]
      by_cases hx : X.r v₁ v₃
      · simp only [hx, X.symm hx, ite_true, outer, and_self]
        ring
      · have hx' : ¬ X.r v₃ v₁ := fun h => hx (X.symm h)
        simp [hx, hx', outer]
    · have zero : ∀ v₂ v₄, ¬ (X.r b₁ v₁ ∧ X.r b₃ v₃ ∧ E.r k₂ v₂ ∧ E.r k₄ v₄) :=
        fun v₂ v₄ h => outer ⟨h.1, h.2.1⟩
      simp only [zero, ite_false, Finset.sum_const_zero]
      rw [ite_eq_right (fun h => outer ⟨h.1, h.2.1⟩)]
  have inner (v₁ : ι) (h₁ : X.r b₁ v₁) :
      (∑ v₃, if X.r b₁ v₁ ∧ X.r b₃ v₃ ∧ X.r v₁ v₃ then
        (e : ℂ) ^ 2 * (H v₁ k₂ * conj (H v₃ k₂) * (H v₃ k₄ * conj (H v₁ k₄))) else 0) =
      if X.r b₁ b₃ ∧ E.r k₂ k₄ then (e : ℂ) ^ 2 * a else 0 := by
    have cond : ∀ v₃, (X.r b₁ v₁ ∧ X.r b₃ v₃ ∧ X.r v₁ v₃) ↔ (X.r b₁ b₃ ∧ X.r v₁ v₃) := by
      intro v₃
      constructor
      · rintro ⟨-, h3, hx⟩
        exact ⟨X.trans (X.trans h₁ hx) (X.symm h3), hx⟩
      · rintro ⟨h13, hx⟩
        exact ⟨h₁, X.trans (X.symm h13) (X.trans h₁ hx), hx⟩
    simp only [cond]
    by_cases h13 : X.r b₁ b₃
    · have rearr : ∀ v₃, (if X.r b₁ b₃ ∧ X.r v₁ v₃ then
          (e : ℂ) ^ 2 * (H v₁ k₂ * conj (H v₃ k₂) * (H v₃ k₄ * conj (H v₁ k₄))) else 0) =
          (e : ℂ) ^ 2 * (H v₁ k₂ * conj (H v₁ k₄)) *
            (if X.r v₁ v₃ then conj (H v₃ k₂) * H v₃ k₄ else 0) := by
        intro v₃
        by_cases hx : X.r v₁ v₃ <;> simp [h13, hx]
        ring
      rw [Finset.sum_congr rfl (fun v₃ _ => rearr v₃), ← Finset.mul_sum,
        sum_baseClass hH X a e wX wE sat v₁ k₂ k₄]
      by_cases h24 : E.r k₂ k₄
      · simp only [h24, ite_true, h13, and_self]
        have u2 := entry_unit hH v₁ k₂
        have u4 := entry_unit hH v₁ k₄
        calc (e : ℂ) ^ 2 * (H v₁ k₂ * conj (H v₁ k₄)) * (a * (conj (H v₁ k₂) * H v₁ k₄))
            = (e : ℂ) ^ 2 * a * ((H v₁ k₂ * conj (H v₁ k₂)) * (conj (H v₁ k₄) * H v₁ k₄)) := by ring
          _ = _ := by rw [u2, unit_mul_conj u4, mul_one, mul_one]
      · simp [h24, h13]
    · simp [h13]
  unfold baseOuterSquare
  simp only [factor]
  rw [Finset.sum_congr rfl (fun v₁ _ => show (∑ v₃, if X.r b₁ v₁ ∧ X.r b₃ v₃ ∧ X.r v₁ v₃ then
      (e : ℂ) ^ 2 * (H v₁ k₂ * conj (H v₃ k₂) * (H v₃ k₄ * conj (H v₁ k₄))) else 0) =
      if X.r b₁ v₁ then (if X.r b₁ b₃ ∧ E.r k₂ k₄ then (e : ℂ) ^ 2 * a else 0) else 0 from by
    by_cases h₁ : X.r b₁ v₁
    · rw [inner v₁ h₁, ite_eq_left h₁]
    · rw [ite_eq_right h₁]
      exact Finset.sum_eq_zero (fun v₃ _ => ite_eq_right (fun h => h₁ h.1)))]
  rw [← Finset.sum_filter, Finset.sum_const]
  have card : (Finset.univ.filter (X.r b₁)).card = a := by
    have := wX b₁
    unfold matrixAverageClass at this
    convert this
  rw [card, nsmul_eq_mul]
  split_ifs <;> ring

end Hadamard

end SymPlGH.Hardness.Ordinary.Outer
