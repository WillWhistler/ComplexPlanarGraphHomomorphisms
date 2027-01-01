module

public import SymPlGH.FiniteType.Neutral
public import SymPlGH.Assembly.Sheet

/-!
# The period of a periodic lift and the ordinary phase factorization

Section 6 (at distinct marked
vertices the physical tensor is the class tensor pulled back to the
physical colours, multiplied by `∏_v ξ_{x_v}^{deg v}`).

* `PeriodicLift.period`: a full period `h`, even and positive, killing
  every phase and every core entry.
* `ordinary_phase_factorization`: the complex image of an ordinary
  boundary value of a sheet is `c^{|E|}` times the terminal phases to
  the mark degrees times a class tensor of the class labels of the
  marks.
* The edge, its `h`-th power and the two-step path `M ∘ M^{h-1}` of a
  sheet, read through the embedding.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Assembly

open scoped BigOperators

variable {l r : ℕ} {D : Fin l → Fin r → ℂ}

/-- A full period of a periodic lift (Section 6: any even common
period `h` of `K` and all the `ξ`). -/
def PeriodicLift.period (P : PeriodicLift D) : ℕ :=
  match P.fullPeriod with
  | some n => n.1
  | none => 2 * ((∏ x, orderOf (P.rowPhase x)) * (∏ y, orderOf (P.colPhase y)) *
        ∏ a, ∏ b, orderOf (P.core a b))

private theorem orderOf_pos_of_torsion {z : ℂ} (hz : ∃ n, 0 < n ∧ z ^ n = 1) :
    0 < orderOf z :=
  (isOfFinOrder_iff_pow_eq_one.mpr hz).orderOf_pos

private theorem PeriodicLift.factor_pos (P : PeriodicLift D) :
    0 < (∏ x, orderOf (P.rowPhase x)) * (∏ y, orderOf (P.colPhase y)) *
      ∏ a, ∏ b, orderOf (P.core a b) := by
  refine Nat.mul_pos (Nat.mul_pos ?_ ?_) ?_
  · exact Finset.prod_pos fun x _ => orderOf_pos_of_torsion (P.rowPhase_torsion x)
  · exact Finset.prod_pos fun y _ => orderOf_pos_of_torsion (P.colPhase_torsion y)
  · exact Finset.prod_pos fun a _ => Finset.prod_pos fun b _ =>
      orderOf_pos_of_torsion (P.core_torsion a b)

/-- Every chosen period is even. -/
theorem PeriodicLift.period_even (P : PeriodicLift D) : Even P.period := by
  unfold PeriodicLift.period
  cases P.fullPeriod with
  | none => exact even_two_mul _
  | some n => exact n.2.2.1

/-- The period of a periodic lift is positive. -/
theorem PeriodicLift.period_pos (P : PeriodicLift D) : 0 < P.period := by
  unfold PeriodicLift.period
  cases P.fullPeriod with
  | none => exact Nat.mul_pos (by norm_num) P.factor_pos
  | some n => exact lt_of_lt_of_le (by decide : 0 < 2) n.2.1

/-- The period of a periodic lift is at least two. -/
theorem PeriodicLift.two_le_period (P : PeriodicLift D) : 2 ≤ P.period := by
  unfold PeriodicLift.period
  cases P.fullPeriod with
  | none => exact Nat.le_mul_of_pos_right 2 P.factor_pos
  | some n => exact n.2.1

/-- Each row phase of a periodic lift is a root of unity of the period. -/
theorem PeriodicLift.rowPhase_pow_period (P : PeriodicLift D) (x : Fin l) :
    P.rowPhase x ^ P.period = 1 := by
  unfold PeriodicLift.period
  cases P.fullPeriod with
  | some n => exact n.2.2.2.1 x
  | none =>
      apply orderOf_dvd_iff_pow_eq_one.mp
      exact Dvd.dvd.mul_left (Dvd.dvd.mul_right (Dvd.dvd.mul_right
        (Finset.dvd_prod_of_mem (fun x => orderOf (P.rowPhase x)) (Finset.mem_univ x)) _) _) _

/-- Each column phase of a periodic lift is a root of unity of the period. -/
theorem PeriodicLift.colPhase_pow_period (P : PeriodicLift D) (y : Fin r) :
    P.colPhase y ^ P.period = 1 := by
  unfold PeriodicLift.period
  cases P.fullPeriod with
  | some n => exact n.2.2.2.2.1 y
  | none =>
      apply orderOf_dvd_iff_pow_eq_one.mp
      exact Dvd.dvd.mul_left (Dvd.dvd.mul_right (Dvd.dvd.mul_left
        (Finset.dvd_prod_of_mem (fun y => orderOf (P.colPhase y)) (Finset.mem_univ y)) _) _) _

/-- Each core entry of a periodic lift is a root of unity of the period. -/
theorem PeriodicLift.core_pow_period (P : PeriodicLift D) (a b : Fin P.order) :
    P.core a b ^ P.period = 1 := by
  unfold PeriodicLift.period
  cases P.fullPeriod with
  | some n => exact n.2.2.2.2.2 a b
  | none =>
      apply orderOf_dvd_iff_pow_eq_one.mp
      exact Dvd.dvd.mul_left (Dvd.dvd.mul_left
        ((Finset.dvd_prod_of_mem (fun b => orderOf (P.core a b)) (Finset.mem_univ b)).trans
          (Finset.dvd_prod_of_mem (fun a => ∏ b, orderOf (P.core a b)) (Finset.mem_univ a))) _) _

/-- Each row phase is killed by every multiple of the period. -/
theorem PeriodicLift.period_dvd_rowPhase (P : PeriodicLift D) (x : Fin l) {n : ℕ}
    (hn : P.period ∣ n) : P.rowPhase x ^ n = 1 := by
  obtain ⟨k, rfl⟩ := hn
  rw [pow_mul, P.rowPhase_pow_period, one_pow]

/-- Torsion values have modulus one. -/
theorem norm_eq_one_of_torsion {z : ℂ} {n : ℕ} (hn : 0 < n) (hz : z ^ n = 1) : ‖z‖ = 1 := by
  have h : ‖z‖ ^ n = 1 := by rw [← norm_pow, hz, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) hn.ne').mp h

/-- A complex root of unity has modulus one. -/
theorem star_mul_self_of_torsion {z : ℂ} {n : ℕ} (hn : 0 < n) (hz : z ^ n = 1) :
    star z * z = 1 := by
  have h := norm_eq_one_of_torsion hn hz
  rw [mul_comm]
  change z * (starRingEnd ℂ) z = 1
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h]
  norm_num

/-- The conjugate of a torsion value is its power one below the order. -/
theorem star_eq_pow_pred_of_torsion {z : ℂ} {n : ℕ} (hn : 0 < n) (hz : z ^ n = 1) :
    star z = z ^ (n - 1) := by
  have h1 := star_mul_self_of_torsion hn hz
  have h2 : z ^ (n - 1) * z = 1 := by rw [← pow_succ, Nat.sub_add_cancel hn, hz]
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.ne'] at hz
    exact zero_ne_one hz
  exact mul_right_cancel₀ hz0 (h1.trans h2.symm)

/-- A complex root of unity is nonzero. -/
theorem ne_zero_of_torsion {z : ℂ} {n : ℕ} (hn : 0 < n) (hz : z ^ n = 1) : z ≠ 0 := by
  rintro rfl
  rw [zero_pow hn.ne'] at hz
  exact zero_ne_one hz

/-- Summing a function of the class over the colours of one shore. -/
theorem PeriodicLift.sum_rowClass (P : PeriodicLift D) {M : Type*} [AddCommMonoid M]
    (g : Fin P.order → M) : ∑ x, g (P.rowClass x) = P.rowSize • ∑ a, g a := by
  rw [← Finset.sum_fiberwise Finset.univ P.rowClass, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2], Finset.sum_const]
  congr 1
  rw [← P.row_card a, Fintype.card_subtype]

/-- Summing `g` of the column class over all columns gives the column size times the sum of `g`
    over the classes. -/
theorem PeriodicLift.sum_colClass (P : PeriodicLift D) {M : Type*} [AddCommMonoid M]
    (g : Fin P.order → M) : ∑ y, g (P.colClass y) = P.colSize • ∑ b, g b := by
  rw [← Finset.sum_fiberwise Finset.univ P.colClass, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2], Finset.sum_const]
  congr 1
  rw [← P.col_card a, Fintype.card_subtype]

/-- Row orthogonality of the core: `∑_b H a b * conj (H a' b) = order` at
`a = a'` and zero otherwise. -/
theorem PeriodicLift.core_orthogonal (P : PeriodicLift D) (a a' : Fin P.order) :
    ∑ b, P.core a b * star (P.core a' b) = if a = a' then (P.order : ℂ) else 0 := by
  have h := congrFun (congrFun P.hadamard a) a'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at h
  exact h

/-- Column orthogonality of the core (a complex Hadamard matrix is
invertible, so `H^* H = order • 1` as well). -/
theorem PeriodicLift.core_orthogonal_col (P : PeriodicLift D) (b b' : Fin P.order) :
    ∑ a, star (P.core a b) * P.core a b' = if b = b' then (P.order : ℂ) else 0 := by
  have hn : (P.order : ℂ) ≠ 0 := by exact_mod_cast P.order_pos.ne'
  have hinv : P.core.conjTranspose * P.core = (P.order : ℂ) • 1 := by
    have h1 : P.core * ((P.order : ℂ)⁻¹ • P.core.conjTranspose) = 1 := by
      rw [Matrix.mul_smul, P.hadamard, smul_smul, inv_mul_cancel₀ hn, one_smul]
    have h2 := mul_eq_one_comm.mp h1
    rw [Matrix.smul_mul] at h2
    calc P.core.conjTranspose * P.core
        = (P.order : ℂ) • ((P.order : ℂ)⁻¹ • (P.core.conjTranspose * P.core)) := by
          rw [smul_smul, mul_inv_cancel₀ hn, one_smul]
      _ = _ := by rw [h2]
  have h := congrFun (congrFun hinv b) b'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at h
  exact h

section Ordinary

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y))

/-- The entries of an ordinary sheet in row data only. -/
theorem OrdinaryLift.entry' (x y : Fin q) :
    ι (M x y) = L.scale * L.rowPhase x * L.rowPhase y * L.core (L.rowClass x) (L.rowClass y) := by
  have h := L.entry x y
  rw [← L.class_eq, ← L.phase_eq] at h
  exact h

/-- Each row phase of an ordinary lift is a root of unity of the period. -/
theorem OrdinaryLift.rowPhase_torsion' (x : Fin q) :
    L.rowPhase x ^ L.period = 1 := L.toPeriodicLift.rowPhase_pow_period x

/-- Each core entry of an ordinary lift is a root of unity of the period. -/
theorem OrdinaryLift.core_torsion' (a b : Fin L.order) :
    L.core a b ^ L.period = 1 := L.toPeriodicLift.core_pow_period a b

/-- Each row phase of an ordinary lift is nonzero. -/
theorem OrdinaryLift.rowPhase_ne_zero (x : Fin q) : L.rowPhase x ≠ 0 :=
  ne_zero_of_torsion L.period_pos (L.rowPhase_torsion' x)

/-- Each core entry of an ordinary lift is nonzero. -/
theorem OrdinaryLift.core_ne_zero (a b : Fin L.order) : L.core a b ≠ 0 :=
  ne_zero_of_torsion L.period_pos (L.core_torsion' a b)

include L in
/-- Every entry of a matrix with an ordinary lift is nonzero. -/
theorem OrdinaryLift.entry_ne_zero (x y : Fin q) : ι (M x y) ≠ 0 := by
  rw [L.entry']
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero L.scale_ne_zero (L.rowPhase_ne_zero x))
    (L.rowPhase_ne_zero y)) (L.core_ne_zero _ _)

/-- The `h`-th power of every entry is the `h`-th power of the scalar. -/
theorem OrdinaryLift.entry_pow_period (x y : Fin q) :
    ι (M x y) ^ L.period = L.scale ^ L.period := by
  rw [L.entry', mul_pow, mul_pow, mul_pow, L.rowPhase_torsion', L.rowPhase_torsion',
    L.core_torsion']
  ring

/-- The two-step path with one edge at the first end and `h-1` parallel
edges at the second end identifies classes with the phases of its ends. -/
theorem OrdinaryLift.path_value (y x : Fin q) :
    ι (∑ m, M y m * M m x ^ (L.period - 1)) =
      L.scale ^ L.period * (L.colSize * L.order : ℂ) * L.rowPhase y *
        L.rowPhase x ^ (L.period - 1) * if L.rowClass y = L.rowClass x then 1 else 0 := by
  have hp := L.period_pos
  have hstar : ∀ z : ℂ, z ^ L.period = 1 → z ^ (L.period - 1) = star z := fun z hz =>
    (star_eq_pow_pred_of_torsion hp hz).symm
  have hsym : ∀ a b, L.core b a = L.core a b := fun a b => by
    have := congrFun (congrFun L.core_symmetric a) b
    simpa [Matrix.transpose_apply] using this
  have hterm : ∀ m, ι (M y m * M m x ^ (L.period - 1)) =
      L.scale ^ L.period * L.rowPhase y * L.rowPhase x ^ (L.period - 1) *
        (L.core (L.rowClass y) (L.rowClass m) * star (L.core (L.rowClass x) (L.rowClass m))) := by
    intro m
    rw [map_mul, map_pow, L.entry', L.entry', mul_pow, mul_pow, mul_pow,
      hstar _ (L.core_torsion' _ _), hsym (L.rowClass x) (L.rowClass m)]
    have hs : L.scale ^ L.period = L.scale * L.scale ^ (L.period - 1) := by
      rw [← pow_succ']; congr 1; omega
    have hm : L.rowPhase m * L.rowPhase m ^ (L.period - 1) = 1 := by
      rw [← pow_succ', Nat.sub_add_cancel hp, L.rowPhase_torsion']
    rw [hs]
    linear_combination (L.scale * L.rowPhase y * L.core (L.rowClass y) (L.rowClass m) *
      (L.scale ^ (L.period - 1) * L.rowPhase x ^ (L.period - 1) *
        star (L.core (L.rowClass x) (L.rowClass m)))) * hm
  rw [map_sum, Finset.sum_congr rfl fun m _ => hterm m, ← Finset.mul_sum]
  have hcls := L.toPeriodicLift.sum_colClass
    (fun b => L.core (L.rowClass y) b * star (L.core (L.rowClass x) b))
  rw [← L.class_eq] at hcls
  rw [hcls, L.toPeriodicLift.core_orthogonal, nsmul_eq_mul]
  split_ifs
  · simp only [mul_one]; ring
  · simp



end Ordinary

end SymPlGH.Assembly

namespace SymPlGH.FiniteType

open PlanarHom SymPlGH SymPlGH.Assembly
open scoped BigOperators Classical

section Ordinary

variable {q : ℕ} {K : Type} [Field K] (ι : K →+* ℂ) {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y))

/-- The class tensor of an ordinary boundary graph: an internal sum over
physical colours with phases to the vertex degrees and core entries on
the classes, the marks carrying the given class labels. -/
def ordinaryClassValue {n : ℕ} {V E : Type} [Fintype V] [Fintype E]
    (G : MultiGraph (Fin n ⊕ V) E) (a : Fin n → Fin L.order) : ℂ :=
  ∑ col : V → Fin q, (∏ v, L.rowPhase (col v) ^ G.degree (.inr v)) *
    ∏ e, L.core (Sum.elim a (L.rowClass ∘ col) (G.src e))
      (Sum.elim a (L.rowClass ∘ col) (G.dst e))

/-- **Phase factorization** (Lemma 6.1): the physical value is the
class tensor pulled back to the physical colours, times the terminal
phases to the mark degrees and the scalar to the number of edges. -/
theorem ordinary_phase_factorization {n : ℕ} {V E : Type} [Fintype V] [Fintype E]
    (G : MultiGraph (Fin n ⊕ V) E) (x : Fin n → Fin q) :
    ι (boundaryGraphValue G (fun _ => M) (fun _ => 1) x) =
      L.scale ^ Fintype.card E * (∏ i, L.rowPhase (x i) ^ G.degree (.inl i)) *
        ordinaryClassValue ι L G (L.rowClass ∘ x) := by
  unfold boundaryGraphValue ordinaryClassValue
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun col _ => ?_
  simp only [Finset.prod_const_one, one_mul, map_prod, OrdinaryLift.entry' L]
  have hdeg := MultiGraph.prod_pow_degree G (fun u => L.rowPhase (Sum.elim x col u))
  rw [Fintype.prod_sum_type] at hdeg
  simp only [Sum.elim_inl, Sum.elim_inr] at hdeg
  have hcl : ∀ u, L.rowClass (Sum.elim x col u) = Sum.elim (L.rowClass ∘ x) (L.rowClass ∘ col) u := by
    rintro (i | v) <;> rfl
  simp only [hcl]
  have split : ∀ e, L.scale * L.rowPhase (Sum.elim x col (G.src e)) *
      L.rowPhase (Sum.elim x col (G.dst e)) *
      L.core (Sum.elim (L.rowClass ∘ x) (L.rowClass ∘ col) (G.src e))
        (Sum.elim (L.rowClass ∘ x) (L.rowClass ∘ col) (G.dst e)) =
      L.scale * (L.rowPhase (Sum.elim x col (G.src e)) * L.rowPhase (Sum.elim x col (G.dst e))) *
      L.core (Sum.elim (L.rowClass ∘ x) (L.rowClass ∘ col) (G.src e))
        (Sum.elim (L.rowClass ∘ x) (L.rowClass ∘ col) (G.dst e)) := fun e => by ring
  simp only [split, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← hdeg]
  ring

/-- The physical colour of a mark may change inside its class at the
cost of the phase ratio to the mark degree (twin covariance). -/
theorem ordinary_twin {n : ℕ} {V E : Type} [Fintype V] [Fintype E]
    (G : MultiGraph (Fin n ⊕ V) E) (x x' : Fin n → Fin q)
    (hx : ∀ i, L.rowClass (x i) = L.rowClass (x' i)) :
    ι (boundaryGraphValue G (fun _ => M) (fun _ => 1) x) *
        ∏ i, L.rowPhase (x' i) ^ G.degree (.inl i) =
      ι (boundaryGraphValue G (fun _ => M) (fun _ => 1) x') *
        ∏ i, L.rowPhase (x i) ^ G.degree (.inl i) := by
  rw [ordinary_phase_factorization ι L, ordinary_phase_factorization ι L]
  have : L.rowClass ∘ x = L.rowClass ∘ x' := funext hx
  rw [this]
  ring

end Ordinary

end SymPlGH.FiniteType
