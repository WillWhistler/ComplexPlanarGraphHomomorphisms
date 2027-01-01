module

public import SymPlGH.Hardness.Ordinary.MomentModulusGadget

/-!
# The physical reader pair

See Section 37. Two copies of the shift of Lemma 35.11, the second the
conjugate reflection of the first, with their field corners `y_u`, `y_v`
inner and joined by a chord bundle of `k = n % 2` edges, and `l`, `l'`
loops at the field corners (`rpGadget`). The six marks are, in boundary
order, `(l₁ᵛ, v, l₂ᵛ, l₂ᵘ, u, l₁ᵘ)`: the output corners `u`, `v` and the two
outer legs of each passage. Every mark has degree `0` modulo the period, so
the gadget is an ordinary marked tensor (`rpGadget_mem`); the field corners
have degrees `n` and `-n` modulo the period. Its class reading is a nonzero
constant times `rpClass` (`rpClass_actual`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open SymPlGH.Assembly SymPlGH.FiniteType PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
  PlanarHom PlanarHom.MultiGraph Fisher
open scoped BigOperators ComplexConjugate

variable {q : ℕ} (P : Presentation q) (L : OrdLift P)

/-- Ordinary marked tensors are stable under casting the arity. -/
theorem omt_cast {m m' : ℕ} (e : m = m') {f : (Fin m → Fin q) → P.field.K}
    (hf : f ∈ ordinaryMarkedTensors (edge P) m) :
    (fun x : Fin m' → Fin q => f (x ∘ Fin.cast e)) ∈ ordinaryMarkedTensors (edge P) m' := by
  subst e
  simpa using hf

/-- Summing the first mark into an inner vertex. -/
theorem omt_sumFirst {n : ℕ} {f : (Fin (n + 1) → Fin q) → P.field.K}
    (hf : f ∈ ordinaryMarkedTensors (edge P) (n + 1)) :
    (fun x : Fin n → Fin q => ∑ c, f (Fin.cons c x)) ∈ ordinaryMarkedTensors (edge P) n := by
  have h1 := omt_cast P (show n + 2 = 2 + n by omega) (prependBarePort_actual _ _ hf)
  have h2 := capInitialTensor_actual (b := n) _ h1
  refine (congrArg (· ∈ ordinaryMarkedTensors (edge P) n) (funext fun x => ?_)).mp h2
  unfold capInitialTensor
  refine Finset.sum_congr rfl fun c _ => ?_
  beta_reduce
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Function.comp_apply, Fin.cons_zero]
    have : (Fin.cast (show n + 2 = 2 + n by omega) (Fin.succ 0) : Fin (2 + n)) = Fin.castAdd n 1 := by
      ext; simp
    rw [this, Fin.append_left]
  · simp only [Function.comp_apply, Fin.cons_succ]
    have : (Fin.cast (show n + 2 = 2 + n by omega) (Fin.succ (Fin.succ j)) : Fin (2 + n)) =
        Fin.natAdd 2 j := by
      ext; simp [Fin.val_succ]; omega
    rw [this, Fin.append_right]

/-- A four-cycle with edge multiplicities on its four sides. -/
def cyclePow (a₀ a₁ a₂ a₃ : ℕ) (z : Fin 4 → Fin q) : P.field.K :=
  (q : P.field.K) * edge P (z 0) (z 1) ^ a₀ * edge P (z 1) (z 2) ^ a₁ * edge P (z 2) (z 3) ^ a₂ *
    edge P (z 3) (z 0) ^ a₃

/-- A four-cycle with powers of the edge is an ordinary marked tensor. -/
theorem cyclePow_mem (a₀ a₁ a₂ a₃ : ℕ) : cyclePow P a₀ a₁ a₂ a₃ ∈ ordinaryMarkedTensors (edge P) 4 := by
  have h0 := starPow_mem P (fun _ : Fin 4 => 0)
  have h1 := adjacent_pow_mem P h0 (0 : Fin 3) a₀
  have h2 := adjacent_pow_mem P h1 (1 : Fin 3) a₁
  have h3 := adjacent_pow_mem P h2 (2 : Fin 3) a₂
  have h4 := rotateBoundaryTensor_actual (a := 2) _ h3
  have h5 := adjacent_pow_mem P h4 (0 : Fin 3) a₃
  have h6 := rotateBoundaryTensor_actual (a := 2) _ (rotateBoundaryTensor_actual (a := 2) _
    (rotateBoundaryTensor_actual (a := 2) _ h5))
  refine (congrArg (· ∈ ordinaryMarkedTensors (edge P) 4) (funext fun x => ?_)).mp h6
  simp only [starPow, pow_zero, Finset.prod_const_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, cyclePow]
  rfl

/-- **The physical reader pair.** -/
def rpGadget (n : ℕ) (x : Fin 6 → Fin q) : P.field.K :=
  ∑ c', ∑ c, cyclePow P 1 (L.period - 1) 1 (L.period - 1) ![x 3, x 4, x 5, c] *
    cyclePow P (L.period - 1) 1 (L.period - 1) 1 ![c', x 0, x 1, x 2] * edge P c c' ^ (n % 2) *
    edge P c c ^ ((n % L.period - n % 2) / 2) * edge P c' c' ^ ((L.period - n % L.period - n % 2) / 2)

/-- **The reader pair is an ordinary marked tensor.** -/
theorem rpGadget_mem (n : ℕ) : rpGadget P L n ∈ ordinaryMarkedTensors (edge P) 6 := by
  have h1 : _ ∈ ordinaryMarkedTensors (edge P) (4 + 4) := juxtaposeBoundaryTensors_actual _
    (cyclePow_mem P 1 (L.period - 1) 1 (L.period - 1)) (cyclePow_mem P (L.period - 1) 1 (L.period - 1) 1)
  have h2 := adjacent_pow_mem P h1 (3 : Fin 7) (n % 2)
  have h3 := loop_pow_mem P h2 3 ((n % L.period - n % 2) / 2)
  have h4 := loop_pow_mem P h3 4 ((L.period - n % L.period - n % 2) / 2)
  have h5 := rotateBlockBoundaryTensor_actual (a := 3) (b := 5) _ h4
  have h6 := omt_sumFirst P (n := 6) (omt_sumFirst P (n := 7) h5)
  refine (congrArg (· ∈ ordinaryMarkedTensors (edge P) 6) (funext fun x => ?_)).mp h6
  simp only [juxtaposeBoundaryTensors, rpGadget]
  refine Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun c _ => ?_
  rfl

/-! ### The class reading -/

/-- A sum over physical colours of a class function times phase powers is a sum of class moments. -/
theorem sum_colour_moment (g : Fin L.order → ℂ) (d : ℕ) :
    ∑ x, g (L.rowClass x) * L.rowPhase x ^ d = ∑ a, g a * classMoment L d a := by
  simp only [classMoment_eq_sum, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_ite_eq]
  simp

/-- The class summand of the reader pair at inner classes `a` (field corner
of the first passage) and `b` (of the second), without the fields. -/
def rpCore (k : ℕ) (c : Fin 6 → Fin L.order) (a b : Fin L.order) : ℂ :=
  (L.core (c 3) (c 4) * star (L.core (c 4) (c 5)) * L.core (c 5) a * star (L.core a (c 3))) *
    (star (L.core b (c 0)) * L.core (c 0) (c 1) * star (L.core (c 1) (c 2)) * L.core (c 2) b) *
    L.core a b ^ k

/-- The class tensor of the reader pair. -/
def rpClass (n : ℕ) (c : Fin 6 → Fin L.order) : ℂ :=
  ∑ b, ∑ a, rpCore P L (n % 2) c a b * classMoment L n a * star (classMoment L n b)

/-- With unit core diagonal, the embedded term of the reader-pair gadget at `x, c, c'` is `q ^ 2
    scale ^ (4 p + k + l + l')` times the reader-pair core at the row classes, times `phase c ^ (k
    + 2 l) · phase c' ^ (k + 2 l')`. -/
theorem rpGadget_term (hdiag : ∀ a, L.core a a = 1) (k l l' : ℕ) (x : Fin 6 → Fin q) (c c' : Fin q) :
    P.field.complexEmbedding (cyclePow P 1 (L.period - 1) 1 (L.period - 1) ![x 3, x 4, x 5, c] *
      cyclePow P (L.period - 1) 1 (L.period - 1) 1 ![c', x 0, x 1, x 2] * edge P c c' ^ k *
      edge P c c ^ l * edge P c' c' ^ l') =
      ((q : ℂ) ^ 2 * L.scale ^ (4 * L.period) * L.scale ^ k * L.scale ^ l * L.scale ^ l') *
        (rpCore P L k (fun t => L.rowClass (x t)) (L.rowClass c) (L.rowClass c') *
          L.rowPhase c ^ (k + 2 * l) * L.rowPhase c' ^ (k + 2 * l')) := by
  have hentry : ∀ y y', P.field.complexEmbedding (edge P y y') =
      L.scale * L.rowPhase y * L.rowPhase y' * L.core (L.rowClass y) (L.rowClass y') :=
    fun y y' => L.entry' y y'
  unfold cyclePow rpCore
  simp only [map_mul, map_pow, map_natCast, edge_bar_read, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, pow_one]
  simp only [hentry, hdiag, mul_one]
  have hp := L.period_pos
  obtain ⟨m, hm⟩ : ∃ m, L.period = m + 1 := ⟨L.period - 1, by omega⟩
  rw [show L.period - 1 = m by omega, hm]
  have key : ∀ A B : ℂ, A = B * ((L.rowPhase c * (L.rowPhase c)⁻¹) * (L.rowPhase c' * (L.rowPhase c')⁻¹) *
      (L.rowPhase (x 0) * (L.rowPhase (x 0))⁻¹) * (L.rowPhase (x 1) * (L.rowPhase (x 1))⁻¹) *
      (L.rowPhase (x 2) * (L.rowPhase (x 2))⁻¹) * (L.rowPhase (x 3) * (L.rowPhase (x 3))⁻¹) *
      (L.rowPhase (x 4) * (L.rowPhase (x 4))⁻¹) * (L.rowPhase (x 5) * (L.rowPhase (x 5))⁻¹)) → A = B := by
    intro A B h
    simp only [mul_inv_cancel₀ (L.rowPhase_ne_zero _), mul_one] at h
    exact h
  apply key
  ring

/-- **The reading of the reader pair**: a nonzero constant times `rpClass`. -/
theorem rpGadget_read (hdiag : ∀ a, L.core a a = 1) (n : ℕ) :
    ∃ κ : ℂ, κ ≠ 0 ∧ ∀ x : Fin 6 → Fin q,
      P.field.complexEmbedding (rpGadget P L n x) = κ * rpClass P L n (fun t => L.rowClass (x t)) := by
  have hs := L.scale_ne_zero
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast (ordinary_sheet_pos P L).ne'
  have hp := L.period_pos
  have hpe := period_mod_two P L
  have hlt := Nat.mod_lt n hp
  have hmod2 : n % L.period % 2 = n % 2 := Nat.mod_mod_of_dvd n (Nat.dvd_of_mod_eq_zero hpe)
  have e1 : n % 2 + 2 * ((n % L.period - n % 2) / 2) = n % L.period := by
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> omega
  have e2 : n % 2 + 2 * ((L.period - n % L.period - n % 2) / 2) = L.period - n % L.period := by
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> omega
  refine ⟨(q : ℂ) ^ 2 * L.scale ^ (4 * L.period) * L.scale ^ (n % 2) *
    L.scale ^ ((n % L.period - n % 2) / 2) * L.scale ^ ((L.period - n % L.period - n % 2) / 2),
    by positivity, fun x => ?_⟩
  set κ : ℂ := (q : ℂ) ^ 2 * L.scale ^ (4 * L.period) * L.scale ^ (n % 2) *
    L.scale ^ ((n % L.period - n % 2) / 2) * L.scale ^ ((L.period - n % L.period - n % 2) / 2)
  set R := rpCore P L (n % 2) (fun t => L.rowClass (x t))
  unfold rpGadget rpClass
  rw [map_sum]
  have hterm : ∀ c' c : Fin q, P.field.complexEmbedding
      (cyclePow P 1 (L.period - 1) 1 (L.period - 1) ![x 3, x 4, x 5, c] *
        cyclePow P (L.period - 1) 1 (L.period - 1) 1 ![c', x 0, x 1, x 2] * edge P c c' ^ (n % 2) *
        edge P c c ^ ((n % L.period - n % 2) / 2) *
        edge P c' c' ^ ((L.period - n % L.period - n % 2) / 2)) =
      (fun a => κ * R a (L.rowClass c') * L.rowPhase c' ^ (L.period - n % L.period)) (L.rowClass c) *
        L.rowPhase c ^ (n % L.period) := by
    intro c' c
    rw [rpGadget_term P L hdiag, e1, e2]
    ring
  have inner : ∀ c' : Fin q, P.field.complexEmbedding (∑ c, cyclePow P 1 (L.period - 1) 1 (L.period - 1)
        ![x 3, x 4, x 5, c] * cyclePow P (L.period - 1) 1 (L.period - 1) 1 ![c', x 0, x 1, x 2] *
        edge P c c' ^ (n % 2) * edge P c c ^ ((n % L.period - n % 2) / 2) *
        edge P c' c' ^ ((L.period - n % L.period - n % 2) / 2)) =
      (fun b => ∑ a, κ * R a b * classMoment L n a) (L.rowClass c') *
        L.rowPhase c' ^ (L.period - n % L.period) := by
    intro c'
    rw [map_sum, Finset.sum_congr rfl fun c _ => hterm c' c,
      sum_colour_moment P L (fun a => κ * R a (L.rowClass c') * L.rowPhase c' ^ (L.period - n % L.period))
        (n % L.period), Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [classMoment_mod]
    ring
  rw [Finset.sum_congr rfl fun c' _ => inner c',
    sum_colour_moment P L (fun b => ∑ a, κ * R a b * classMoment L n a) (L.period - n % L.period),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [classMoment_conj, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

/-- The class tensor of the reader pair is actual. -/
theorem rpClass_actual (hdiag : ∀ a, L.core a a = 1) (n : ℕ) : rpClass P L n ∈ ActualClass P L 6 := by
  obtain ⟨κ, hκ, read⟩ := rpGadget_read P L hdiag n
  exact ⟨rpGadget P L n, rpGadget_mem P L n, κ, hκ, read⟩

/-- The class tensor of the reader pair is approximable even. -/
theorem rpClass_approxEven (hdiag : ∀ a, L.core a a = 1) (n : ℕ) :
    rpClass P L n ∈ ApproxEven P L 6 := by
  rw [approxEven_eq_closure]
  exact subset_closure ⟨1, _, rpClass_actual P L hdiag n, by funext x; simp⟩

end SymPlGH.Hardness.Ordinary
