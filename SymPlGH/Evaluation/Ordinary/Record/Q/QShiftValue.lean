module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QSystemPrints

/-!
# The value of a closed expression of a type Q record with an offset of the twists

See Lemma 17.27.

When the matrix parts vanish off the twists `t ∘ pathOf + c`, with a fixed offset `c` of the occurrences (`hvan`):

* the bit value at any twist is the phase sum with the twist of every occurrence entering through its attachment form
  and its fixed exponent (`bitValue_of_localPhase_twist`);
* at the twist `t ∘ pathOf + c` it is the phase sum of the phase shifted by the offset occurrences, the paths entering
  with the fixed exponents of the offset occurrences negated (`bitValue_offset`, from `val_add_mul`);
* the value is the phase sum times a fixed fourth root times the value of the expression coded at every occurrence by
  its code, negated at the offset occurrences (`value_offset`, `prod_qWeight_offset`, `value_qCodes_offset`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp

open SymPlGH.Core SymPlGH.Evaluation.Odd.Record Matrix
open scoped BigOperators Kronecker

/-! ## Arithmetic of the offset -/

/-- The fixed exponent of an occurrence at an offset: negated at the offset `1`. -/
def shiftK (c : Fin 2) (κ : ZMod 4) : ZMod 4 := if c = 1 then -κ else κ

/-- **The exponent of an offset twist** (Lemma 17.27, Clifford summands:
$[c'+t]=[c']+[t]-2[c'][t]$): the offset part plus the twist
times the attachment term and the fixed exponent at the offset. -/
theorem val_add_mul (t c : Fin 2) (m : ZMod 2) (κ : ZMod 4) :
    (((t + c).val : ℕ) : ZMod 4) * (evenLift m + κ) =
      ((c.val : ℕ) : ZMod 4) * (evenLift m + κ) + ((t.val : ℕ) : ZMod 4) * (evenLift m + shiftK c κ) := by
  have hm2 : evenLift m * 2 = 0 := by revert m; decide
  fin_cases t <;> fin_cases c <;> simp [shiftK]
  linear_combination (-1 : ZMod 4) * hm2

/-- The even lift is additive. -/
theorem evenLift_add' (a b : ZMod 2) : evenLift (a + b) = evenLift a + evenLift b := by revert a b; decide

variable {n : ℕ} {A : Type} {inp out : A → List (Fin n)} {μ : Fin n → ℕ} {K : Type} [CommRing K] {ι : K}
  {P V W : Type} [Fintype P] [DecidableEq P] [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
  [AddCommGroup W] [Module (ZMod 2) W] [DecidableEq W]

open Classical in
/-- **The bit value at any twist from the local phase forms** (Lemma 17.27, Clifford summands): the phase sum over the
solutions with the twist of every occurrence entering through its attachment form and its fixed exponent. -/
theorem bitValue_of_localPhase_twist (hι : ι ^ 2 = -1)
    (Bt : ∀ a, Fin 2 → Matrix (WordIdx μ (out a)) (WordIdx μ (inp a)) K)
    (LP : QLocalPhase ι Bt) (e : PExpr A inp out [] []) (E : PWires μ e ≃ V) (L : V →ₗ[ZMod 2] W) (b : W)
    (hsol : ∀ x, (PExpr.idInd (K := K) μ e x () () = 1 ∧ ∀ k, PExpr.occVal μ LP.rows e k x () ()) ↔ L (E x) = b)
    (Q : V → ZMod 4) (hQ : ∀ x, L (E x) = b →
      ∑ k, PExpr.occVal μ LP.phase e k x () () = Q (E x))
    (m : POcc e → V →ₗ[ZMod 2] ZMod 2) (hm : ∀ x k, L (E x) = b →
      PExpr.occVal μ LP.att e k x () () = m k (E x))
    (τ : POcc e → Fin 2) :
    PExpr.valueT μ Bt e τ () () = ∑ d ∈ Finset.univ.filter (fun d => L d = b), fourthPhase ι (Q d +
      ∑ k, (((τ k).val : ℕ) : ZMod 4) * (evenLift (m k d) + LP.κ (PExpr.atomOf e k))) := by
  rw [valueT_eq_sum_wireWtT, Finset.sum_filter, ← Fintype.sum_equiv E _ _ fun _ => rfl]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [wireWtT_eq_prod]
  have hloc : ∀ k, PExpr.occVal μ (fun a o i => Bt a (τ k) o i) e k x () () =
      if PExpr.occVal μ LP.rows e k x () () then fourthPhase ι (PExpr.occVal μ LP.phase e k x () () +
        ((τ k).val : ZMod 4) * (evenLift (PExpr.occVal μ LP.att e k x () ()) +
          LP.κ (PExpr.atomOf e k))) else 0 := fun k => by
    rw [← occVal_comb (fun a r ph aa => if r then fourthPhase ι (ph + ((τ k).val : ZMod 4) *
      (evenLift aa + LP.κ a)) else 0) LP.rows LP.phase LP.att e k x () ()]
    congr 1
    funext a o i
    exact LP.form a _ o i
  simp only [hloc]
  rw [Finset.prod_ite_zero]
  by_cases hx : L (E x) = b
  · have h := (hsol x).2 hx
    have hall : ∀ k ∈ Finset.univ, PExpr.occVal μ LP.rows e k x () () := fun k _ => h.2 k
    simp only [eq_true hall, eq_true hx, ite_true, h.1, one_mul]
    rw [← fourthPhase_sum ι hι, Finset.sum_add_distrib, hQ x hx]
    congr 2
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hm x k hx]
  · simp only [eq_false hx, ite_false]
    rcases idInd_eq_zero_or_one (K := K) e x () () with h1 | h1
    · rw [h1, zero_mul]
    · have h2 : ¬ ∀ k ∈ Finset.univ, PExpr.occVal μ LP.rows e k x () () :=
        fun h => hx ((hsol x).1 ⟨h1, fun k => h k (Finset.mem_univ k)⟩)
      simp only [eq_false h2, ite_false, mul_zero]

/-- **The twist exponents at an offset twist regrouped by the paths.** -/
theorem sum_offset_paths {e : PExpr A inp out [] []} (pathOf : POcc e → P) (m : POcc e → V →ₗ[ZMod 2] ZMod 2)
    (κ : POcc e → ZMod 4)
    (c : POcc e → Fin 2) (t : P → Fin 2) (d : V) :
    ∑ k, (((t (pathOf k) + c k).val : ℕ) : ZMod 4) * (evenLift (m k d) + κ k) =
      ∑ k, (((c k).val : ℕ) : ZMod 4) * (evenLift (m k d) + κ k) + ∑ p, (((t p).val : ℕ) : ZMod 4) *
        (evenLift (pathAtt pathOf m p d) + pathKappa pathOf (fun k => shiftK (c k) (κ k)) p) := by
  simp only [val_add_mul, Finset.sum_add_distrib]
  congr 1
  rw [← Finset.sum_fiberwise Finset.univ pathOf]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [pathAtt, pathKappa, LinearMap.sum_apply, evenLift_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [(Finset.mem_filter.1 hk).2]

/-! ## The value at an offset -/

section Value

variable {O : Type} [Fintype O] [DecidableEq O]

/-- **The choices collapse to one per path at an offset**: when the terms vanish off the choices `t ∘ pathOf + c`,
the sum over all choices is the sum over these. -/
theorem sum_choices_collapse_offset {M : Type} [AddCommMonoid M] (pathOf : O → P)
    (hsurj : Function.Surjective pathOf) (c : O → Fin 2) (F : (O → Fin 2) → M)
    (hvan : ∀ τ : O → Fin 2, (∀ t : P → Fin 2, τ ≠ fun k => t (pathOf k) + c k) → F τ = 0) :
    ∑ τ : O → Fin 2, F τ = ∑ t : P → Fin 2, F (fun k => t (pathOf k) + c k) := by
  rw [← Fintype.sum_equiv (Equiv.addRight c) (fun τ => F (τ + c)) F fun _ => rfl]
  refine sum_choices_collapse pathOf hsurj (fun τ => F (τ + c)) fun τ hτ => hvan _ fun t ht => hτ t ?_
  funext k
  have := congrFun ht k
  simp only [Pi.add_apply] at this
  have h2 : ∀ a b d : Fin 2, a + b = d + b → a = d := by decide
  exact h2 _ _ _ this

variable {dim dim₀ : Fin n → ℕ} (sp : ∀ x, Fin (dim x) ≃ Fin (dim₀ x) × Fin (μ x)) {Wc : Type}

/-- **The weight of an occurrence at an offset** (Lemma 17.27, Clifford summands):
its weight at the twist is a fixed root times its weight, with the code negated at the offset `1`, at the offset
twist. -/
theorem qWeight_offset (hι : ι ^ 2 = -1) (k : ZMod 4) (t c : Fin 2) :
    qWeight ι k t = fourthPhase ι (((c.val : ℕ) : ZMod 4) * k) * qWeight ι (shiftK c k) (t + c) := by
  simp only [qWeight, ← fourthPhase_add ι hι]
  congr 1
  fin_cases t <;> fin_cases c <;> simp [shiftK]

variable {Vx : Type} [AddCommGroup Vx] [Module (ZMod 2) Vx]

/-- **The weights of the occurrences at an offset multiply to the weights of the paths** up to a fixed root. -/
theorem prod_qWeight_offset (hι : ι ^ 2 = -1) (pathOf : O → P) (m : O → Vx →ₗ[ZMod 2] ZMod 2) (κ : O → ZMod 4)
    (x₀ : Vx) (c : O → Fin 2) (t : P → Fin 2) :
    ∏ p, qWeight ι (pathCode pathOf m κ x₀ p) (t p) =
      fourthPhase ι (∑ o, ((c o).val : ZMod 4) * qCode m κ x₀ o) *
        ∏ o, qWeight ι (shiftK (c o) (qCode m κ x₀ o)) (t (pathOf o) + c o) := by
  rw [← prod_qWeight_paths pathOf m κ hι x₀ t, fourthPhase_sum ι hι, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun o _ => qWeight_offset hι _ _ _

end Value

end SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp
