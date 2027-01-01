module

public import SymPlGH.Evaluation.Odd.Record.Datum
public import SymPlGH.Evaluation.Odd.Record.TermRight

/-!
# The central expectation of a record datum

Section 13 (the regular summand is a special Frobenius algebra), Lemma 13.28 (every central character reads
the whole value of a numerical table), Theorem 15.1.

For a record datum `R` with its laws, in coordinates of the regular summand:

* the product `R.prod` is associative (`prod_assoc`), with the coordinate vectors `ev`;
* the copairing `copair = m^*(1)` satisfies `m^*(a) = (a ⊗ 1) m^*(1) = m^*(1) (1 ⊗ a)`
  (`copair_left`, `copair_right`, from the Frobenius law and its mirror);
* **the central expectation** `E x = Σ_i a_i x b_i` (`m^*(1) = Σ_i a_i ⊗ b_i`) is central
  (`centralExpect_central`);
* central elements commute with every element, and products, sums, scalar multiples of central
  elements and the unit are central.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

variable {L : ExactFieldPresentation}

namespace RecordDatum

variable (R : RecordDatum L)

/-- The conjugation of the record field is an involution. -/
private alias conj_invol := SymPlGH.Evaluation.Odd.Record.RecordDatum.conj_conj

/-- **The central expectation** `E x = Σ_i a_i x b_i`, `m^*(1) = Σ_i a_i ⊗ b_i`, in coordinates:
`(E x)_k = Σ_{a,b,c,t} (m^* η)_{(a,b)} m_{k,(t,b)} m_{t,(a,c)} x_c`. -/
def centralExpect (x : R.Reg → L.K) : R.Reg → L.K := fun k =>
  ∑ a, ∑ b, (R.comul *ᵥ R.unit) (a, b) * ∑ t, R.mul k (t, b) * ∑ c, R.mul t (a, c) * x c

/-- The coordinate vector at `y`. -/
def ev (y : R.Reg) : R.Reg → L.K := fun i => if i = y then 1 else 0

/-- The product of two basis vectors is a column of the multiplication. -/
theorem prod_ev_ev (y a : R.Reg) : R.prod (R.ev y) (R.ev a) = fun i => R.mul i (y, a) := by
  funext i
  simp [prod, RecordDatum.ev]

/-- Every vector is the combination of the basis vectors. -/
theorem vec_expand (z : R.Reg → L.K) : z = ∑ a, z a • R.ev a := by
  funext i
  simp [RecordDatum.ev, Finset.sum_apply]

/-- The product is additive over finite sums in the left factor. -/
theorem prod_sum_left {ι : Type} (s : Finset ι) (f : ι → R.Reg → L.K) (v : R.Reg → L.K) :
    R.prod (∑ i ∈ s, f i) v = ∑ i ∈ s, R.prod (f i) v := by
  funext k
  simp only [prod, Finset.sum_apply]
  simp only [Finset.mul_sum, Finset.sum_mul]
  conv_lhs => arg 2; ext y; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

/-- The product is additive over finite sums in the right factor. -/
theorem prod_sum_right {ι : Type} (s : Finset ι) (u : R.Reg → L.K) (f : ι → R.Reg → L.K) :
    R.prod u (∑ i ∈ s, f i) = ∑ i ∈ s, R.prod u (f i) := by
  funext k
  simp only [prod, Finset.sum_apply]
  simp only [Finset.mul_sum]
  conv_lhs => arg 2; ext y; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

/-- The product is homogeneous in the left factor. -/
theorem prod_smul_left (c : L.K) (u v : R.Reg → L.K) : R.prod (c • u) v = c • R.prod u v := by
  funext k
  simp only [prod, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- The product is homogeneous in the right factor. -/
theorem prod_smul_right (c : L.K) (u v : R.Reg → L.K) : R.prod u (c • v) = c • R.prod u v := by
  funext k
  simp only [prod, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- The product of the basis vector at `b` with `z` at `i` is `∑ x, m_i(b, x) z x`. -/
theorem prod_ev_left (b : R.Reg) (z : R.Reg → L.K) (i : R.Reg) :
    R.prod (R.ev b) z i = ∑ x, R.mul i (b, x) * z x := by
  simp [prod, RecordDatum.ev]

/-- The product of `z` with the basis vector at `b` at `i` is `∑ a, m_i(a, b) z a`. -/
theorem prod_ev_right (b : R.Reg) (z : R.Reg → L.K) (i : R.Reg) :
    R.prod z (R.ev b) i = ∑ a, R.mul i (a, b) * z a := by
  simp only [prod, RecordDatum.ev, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]

/-- The product is associative on basis vectors. -/
theorem prod_assoc_ev (laws : R.Laws) (a b c : R.Reg) :
    R.prod (R.prod (R.ev a) (R.ev b)) (R.ev c) = R.prod (R.ev a) (R.prod (R.ev b) (R.ev c)) := by
  funext i
  rw [R.prod_ev_right, R.prod_ev_left, R.prod_ev_ev, R.prod_ev_ev]
  simp only
  rw [laws.mul_assoc i a b c]

/-- The product is associative. -/
theorem prod_assoc (laws : R.Laws) (u v w : R.Reg → L.K) :
    R.prod (R.prod u v) w = R.prod u (R.prod v w) := by
  rw [R.vec_expand u, R.vec_expand v, R.vec_expand w]
  simp only [R.prod_sum_left, R.prod_sum_right, R.prod_smul_left, R.prod_smul_right]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => ?_
  rw [R.prod_assoc_ev laws]

/-- The copairing `m^*(1)`. -/
def copair : R.Reg × R.Reg → L.K := R.comul *ᵥ R.unit

/-- The central expectation of `x` is the copairing-weighted sum of `ev p · x · ev q`. -/
theorem centralExpect_eq (x : R.Reg → L.K) :
    R.centralExpect x = ∑ p, ∑ q, R.copair (p, q) • R.prod (R.prod (R.ev p) x) (R.ev q) := by
  funext k
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, R.prod_ev_right, R.prod_ev_left]
  rfl

/-- `m^*(a) = (a ⊗ 1) m^*(1)`. -/
theorem copair_left (laws : R.Laws) (i j a : R.Reg) :
    ∑ t, R.mul i (a, t) * R.copair (t, j) = R.comul (i, j) a := by
  have h := fun b => laws.frobenius i j a b
  simp only [copair, mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  have : ∀ b, ∑ t, R.mul i (a, t) * (R.comul (t, j) b * R.unit b) =
      R.unit b * ∑ t, R.comul (i, j) t * R.mul t (a, b) := by
    intro b
    rw [← h b, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by ring
  simp only [this, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hu : ∀ t, ∑ b, R.unit b * (R.comul (i, j) t * R.mul t (a, b)) =
      R.comul (i, j) t * (if t = a then 1 else 0) := by
    intro t
    rw [← laws.mul_unit t a, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  simp only [hu, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The mirrored Frobenius law, the adjoint of `frobenius`. -/
theorem frobenius_mirror (laws : R.Laws) (a b i j : R.Reg) :
    ∑ t, R.comul (a, t) i * R.mul b (t, j) = ∑ t, R.comul (a, b) t * R.mul t (i, j) := by
  have h := congrArg R.conj (laws.frobenius i j a b)
  simp only [map_sum, map_mul, comul, adj, Matrix.transpose_apply, Matrix.map_apply,
    R.conj_invol laws] at h
  simp only [comul, adj, Matrix.transpose_apply, Matrix.map_apply]
  rw [h]
  exact Finset.sum_congr rfl fun t _ => mul_comm _ _

/-- `m^*(a) = m^*(1) (1 ⊗ a)`. -/
theorem copair_right (laws : R.Laws) (i j a : R.Reg) :
    ∑ t, R.copair (i, t) * R.mul j (t, a) = R.comul (i, j) a := by
  simp only [copair, mulVec, dotProduct, Finset.sum_mul]
  rw [Finset.sum_comm]
  have : ∀ u, ∑ t, R.comul (i, t) u * R.unit u * R.mul j (t, a) =
      R.unit u * ∑ t, R.comul (i, j) t * R.mul t (u, a) := by
    intro u
    rw [← R.frobenius_mirror laws i j u a, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by ring
  simp only [this, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hu : ∀ t, ∑ u, R.unit u * (R.comul (i, j) t * R.mul t (u, a)) =
      R.comul (i, j) t * (if t = a then 1 else 0) := by
    intro t
    rw [← laws.unit_mul t a, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ => by ring
  simp only [hu, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **The central expectation is central** (Frobenius). -/
theorem centralExpect_central (laws : R.Laws) (x : R.Reg → L.K) :
    R.IsCentral (R.centralExpect x) := by
  set E := R.centralExpect x with hE
  have hEexp : E = ∑ p, ∑ q, R.copair (p, q) • R.prod (R.prod (R.ev p) x) (R.ev q) := by
    rw [hE]
    exact R.centralExpect_eq x
  have hleft : ∀ y, R.prod (R.ev y) E = R.prod E (R.ev y) := by
    intro y
    have h1 : R.prod (R.ev y) E = ∑ a', ∑ q, R.comul (a', q) y • R.prod (R.prod (R.ev a') x) (R.ev q) := by
      rw [hEexp, R.prod_sum_right]
      simp only [R.prod_sum_right, R.prod_smul_right]
      have hassoc : ∀ p q, R.prod (R.ev y) (R.prod (R.prod (R.ev p) x) (R.ev q)) =
          ∑ a', R.mul a' (y, p) • R.prod (R.prod (R.ev a') x) (R.ev q) := by
        intro p q
        rw [← R.prod_assoc laws, ← R.prod_assoc laws, R.prod_ev_ev, R.vec_expand
          (fun i => R.mul i (y, p)), R.prod_sum_left, R.prod_sum_left]
        simp only [R.prod_smul_left]
      simp only [hassoc, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      conv_lhs => enter [2, q]; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun q _ => ?_
      rw [← Finset.sum_smul, ← R.copair_left laws a' q y]
      first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
      exact Finset.sum_congr rfl fun p _ => mul_comm _ _
    have h2 : R.prod E (R.ev y) = ∑ a', ∑ q, R.comul (a', q) y • R.prod (R.prod (R.ev a') x) (R.ev q) := by
      rw [hEexp, R.prod_sum_left]
      simp only [R.prod_sum_left, R.prod_smul_left]
      have hassoc : ∀ p q, R.prod (R.prod (R.prod (R.ev p) x) (R.ev q)) (R.ev y) =
          ∑ b, R.mul b (q, y) • R.prod (R.prod (R.ev p) x) (R.ev b) := by
        intro p q
        rw [R.prod_assoc laws, R.prod_ev_ev, R.vec_expand (fun i => R.mul i (q, y)),
          R.prod_sum_right]
        simp only [R.prod_smul_right]
      simp only [hassoc, Finset.smul_sum, smul_smul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.sum_smul, ← R.copair_right laws p b y]
    rw [h1, h2]
  unfold IsCentral leftMul rightMul
  ext i b
  simp only [of_apply]
  have := congrFun (hleft b) i
  rw [R.prod_ev_left, R.prod_ev_right] at this
  rw [← this]

/-- An element commuting with every basis vector is central. -/
theorem isCentral_of_ev {z : R.Reg → L.K} (h : ∀ y, R.prod (R.ev y) z = R.prod z (R.ev y)) :
    R.IsCentral z := by
  unfold IsCentral leftMul rightMul
  ext i b
  simp only [of_apply]
  have := congrFun (h b) i
  rw [R.prod_ev_left, R.prod_ev_right] at this
  rw [← this]

/-- A central element commutes with every element. -/
theorem IsCentral.prod_comm {z : R.Reg → L.K} (hz : R.IsCentral z) (x : R.Reg → L.K) :
    R.prod z x = R.prod x z := by
  funext i
  have h : ∀ c, ∑ a, R.mul i (a, c) * z a = ∑ b, R.mul i (c, b) * z b := fun c => by
    have := congrFun (congrFun hz i) c
    simpa [leftMul, rightMul] using this
  calc R.prod z x i = ∑ c, (∑ a, R.mul i (a, c) * z a) * x c := by
        simp only [prod, Finset.sum_mul]
        rw [Finset.sum_comm]
    _ = ∑ c, (∑ b, R.mul i (c, b) * z b) * x c := by simp only [h]
    _ = R.prod x z i := by
        simp only [prod, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

variable {R} in
/-- Products of central elements are central. -/
theorem isCentral_prod (laws : R.Laws) {z z' : R.Reg → L.K} (hz : R.IsCentral z)
    (hz' : R.IsCentral z') : R.IsCentral (R.prod z z') := by
  refine R.isCentral_of_ev fun y => ?_
  calc R.prod (R.ev y) (R.prod z z') = R.prod (R.prod (R.ev y) z) z' := (R.prod_assoc laws _ _ _).symm
    _ = R.prod (R.prod z (R.ev y)) z' := by rw [RecordDatum.IsCentral.prod_comm R hz]
    _ = R.prod z (R.prod (R.ev y) z') := R.prod_assoc laws _ _ _
    _ = R.prod z (R.prod z' (R.ev y)) := by rw [RecordDatum.IsCentral.prod_comm R hz']
    _ = R.prod (R.prod z z') (R.ev y) := (R.prod_assoc laws _ _ _).symm

/-- Sums of central elements are central. -/
theorem isCentral_sum {ι : Type} (s : Finset ι) (f : ι → R.Reg → L.K) (h : ∀ i ∈ s, R.IsCentral (f i)) :
    R.IsCentral (∑ i ∈ s, f i) := by
  refine R.isCentral_of_ev fun y => ?_
  rw [R.prod_sum_right, R.prod_sum_left]
  exact Finset.sum_congr rfl fun i hi => (RecordDatum.IsCentral.prod_comm R (h i hi) (R.ev y)).symm

variable {R} in
/-- The unit is central. -/
theorem isCentral_unit (laws : R.Laws) : R.IsCentral R.unit := by
  refine R.isCentral_of_ev fun y => funext fun i => ?_
  rw [R.prod_ev_left, R.prod_ev_right]
  calc ∑ x, R.mul i (y, x) * R.unit x = ∑ x, R.unit x * R.mul i (y, x) :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ = ∑ a, R.unit a * R.mul i (a, y) := (laws.mul_unit i y).trans (laws.unit_mul i y).symm
    _ = ∑ a, R.mul i (a, y) * R.unit a := Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- Scalar multiples of central elements are central. -/
theorem isCentral_smul (c : L.K) {z : R.Reg → L.K} (hz : R.IsCentral z) : R.IsCentral (c • z) := by
  refine R.isCentral_of_ev fun y => ?_
  rw [R.prod_smul_right, R.prod_smul_left, RecordDatum.IsCentral.prod_comm R hz]

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
