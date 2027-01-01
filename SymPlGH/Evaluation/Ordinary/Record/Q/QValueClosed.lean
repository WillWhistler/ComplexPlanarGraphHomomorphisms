module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QShiftPrint

/-!
# The value of a type Q record with the twists free on the closed paths only

See Lemma 17.27.

The twists of the open paths are fixed by the offsets: the matrix parts vanish off the twists `t ∘ pathOf + c` with `t`
zero on the open paths (`hvan`). Then the bit value is needed at these twists only (`value_offset_adm`), the kernel
condition on the closed paths only (`bitValue_pathWeights_closed`), and the value is the phase sum times a fixed root
times the value of the coded expression (`value_qCodes_offset_closed`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp

open SymPlGH.Core SymPlGH.Evaluation.Odd.Record Matrix
open scoped BigOperators Kronecker

variable {n : ℕ} {A : Type} {inp out : A → List (Fin n)} {μ : Fin n → ℕ} {K : Type} [CommRing K] {ι : K}
  {P V W : Type} [Fintype P] [DecidableEq P] [AddCommGroup V] [Module (ZMod 2) V]
  [AddCommGroup W] [Module (ZMod 2) W] (closed : P → Prop) [DecidablePred closed]

/-- **The admissible twists**: zero on the open paths. -/
def AdmTwist (t : P → Fin 2) : Prop := ∀ p, ¬ closed p → t p = 0

section Paths

variable {O : Type} [Fintype O] (pathOf : O → P) (m : O → V →ₗ[ZMod 2] ZMod 2) (κ : O → ZMod 4)
  (L : V →ₗ[ZMod 2] W) (b : W)

/-- The weight at twist zero is `1`. -/
theorem qWeight_zero_twist (k : ZMod 4) : qWeight ι k 0 = 1 := by
  simp [qWeight, fourthPhase]

/-- **The bit value at an admissible twist** (Lemma 17.27, Clifford summands) factors through the path weights when
the attachment forms of the closed paths vanish on the kernel of the bit system. -/
theorem bitValue_pathWeights_closed (hι : ι ^ 2 = -1)
    (hker : ∀ p, closed p → ∀ δ, L δ = 0 → pathAtt pathOf m p δ = 0)
    (Q : V → ZMod 4) (sol : Finset V) (hsol : ∀ d ∈ sol, L d = b) (x₀ : V) (hx₀ : sol.Nonempty → L x₀ = b)
    (bv : (P → Fin 2) → K)
    (hbit : ∀ t, AdmTwist closed t → bv t = ∑ d ∈ sol, fourthPhase ι (Q d + ∑ p, ((t p).val : ZMod 4) *
      (evenLift (pathAtt pathOf m p d) + pathKappa pathOf κ p))) (t : P → Fin 2) (ht : AdmTwist closed t) :
    bv t = (∑ d ∈ sol, fourthPhase ι (Q d)) * ∏ p, qWeight ι (pathCode pathOf m κ x₀ p) (t p) := by
  rw [hbit t ht, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d hd => ?_
  have h₀ := hx₀ ⟨d, hd⟩
  rw [fourthPhase_add ι hι, fourthPhase_sum ι hι]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  refine Finset.prod_congr rfl fun p _ => ?_
  by_cases hp : closed p
  · have hc : pathCode pathOf m κ d p = pathCode pathOf m κ x₀ p := by
      have h : pathAtt pathOf m p (d - x₀) = 0 := hker p hp _ (by rw [map_sub, hsol d hd, h₀, sub_self])
      rw [pathCode, pathCode, ← sub_add_cancel d x₀, map_add, h, zero_add]
    rw [qWeight, ← hc]
    rfl
  · rw [ht p hp, qWeight_zero_twist]
    simp [fourthPhase]

end Paths

section Value

variable {O : Type} [Fintype O] [DecidableEq O] {dim dim₀ : Fin n → ℕ}
  (sp : ∀ x, Fin (dim x) ≃ Fin (dim₀ x) × Fin (μ x)) {Wc : Type}

/-- **The value at an offset with the twists free on the closed paths only** (Lemma 17.27, Clifford summands): when
the matrix parts vanish off the twists `t ∘ pathOf + c` with `t` admissible, the bit value and the weights are needed
at the admissible twists only. -/
theorem value_offset_adm (M₀ : ∀ a, Fin 2 → Matrix (WordIdx dim₀ (out a)) (WordIdx dim₀ (inp a)) K)
    (Bt : ∀ a, Fin 2 → Matrix (WordIdx μ (out a)) (WordIdx μ (inp a)) K)
    (mat : ∀ a, Matrix (WordIdx dim (out a)) (WordIdx dim (inp a)) K)
    (hmat : ∀ a, mat a = ∑ τ, krW sp (M₀ a τ) (Bt a τ)) (e : PExpr A inp out [] []) (pathOf : POcc e → P)
    (hsurj : Function.Surjective pathOf) (c : POcc e → Fin 2)
    (hvan : ∀ τ : POcc e → Fin 2, (∀ t : P → Fin 2, AdmTwist closed t → τ ≠ fun k => t (pathOf k) + c k) →
      PExpr.valueT dim₀ M₀ e τ () () = 0)
    (B₀ : K) (sgn : P → Fin 2 → K)
    (hB : ∀ t : P → Fin 2, AdmTwist closed t →
      PExpr.valueT μ Bt e (fun k => t (pathOf k) + c k) () () = B₀ * ∏ p, sgn p (t p))
    (g : Wc → Fin 2 → K) (f : POcc e → Wc) (C : K)
    (hf : ∀ t : P → Fin 2, AdmTwist closed t → ∏ p, sgn p (t p) = C * ∏ o, g (f o) (t (pathOf o) + c o)) :
    PExpr.value dim mat e () () =
      B₀ * C * PExpr.value dim₀ (fun aw => ∑ τ, g aw.2 τ • M₀ aw.1 τ) (PExpr.retag e f) () () := by
  classical
  have hm : mat = fun a => ∑ τ, krW sp (M₀ a τ) (Bt a τ) := funext hmat
  have hk : ∀ τ, PExpr.valueT dim (fun a τ => krW sp (M₀ a τ) (Bt a τ)) e τ () () =
      PExpr.valueT dim₀ M₀ e τ () () * PExpr.valueT μ Bt e τ () () := by
    intro τ
    rw [valueT_kron sp _ M₀ Bt (fun _ _ => rfl) e τ]
    rfl
  have hinj : ∀ t t' : P → Fin 2, ((fun k => t (pathOf k) + c k) = fun k => t' (pathOf k) + c k) → t = t' := by
    intro t t' h
    funext p
    obtain ⟨o, rfl⟩ := hsurj p
    have h2 : ∀ a a' d : Fin 2, a + d = a' + d → a = a' := by decide
    exact h2 _ _ _ (congrFun h o)
  have hvan' : ∀ t : P → Fin 2, ¬ AdmTwist closed t →
      PExpr.valueT dim₀ M₀ e (fun k => t (pathOf k) + c k) () () = 0 := fun t ht =>
    hvan _ fun t' ht' h => ht (by rw [hinj t t' h]; exact ht')
  rw [hm, value_eq_sum_occ dim (fun a τ => krW sp (M₀ a τ) (Bt a τ)) e, Matrix.sum_apply,
    value_retag dim₀ M₀ g e f, Matrix.sum_apply]
  refine (Finset.sum_congr rfl fun τ _ => hk τ).trans ?_
  rw [sum_choices_collapse_offset pathOf hsurj c _ fun τ hτ => by
      rw [hvan τ fun t _ => hτ t, zero_mul],
    sum_choices_collapse_offset pathOf hsurj c _ fun τ hτ => by
      rw [Matrix.smul_apply, hvan τ fun t _ => hτ t, smul_zero],
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases ht : AdmTwist closed t
  · rw [hB t ht, hf t ht, Matrix.smul_apply, smul_eq_mul]
    ring
  · rw [hvan' t ht, zero_mul, Matrix.smul_apply, hvan' t ht, smul_zero, mul_zero]

variable [Fintype V] [DecidableEq W]

/-- **The value from one solution of the bit system with the twists free on the closed paths** (Lemma 17.27, Clifford
summands). -/
theorem value_qCodes_offset_closed (hι : ι ^ 2 = -1)
    (M₀ : ∀ a, Fin 2 → Matrix (WordIdx dim₀ (out a)) (WordIdx dim₀ (inp a)) K)
    (Bt : ∀ a, Fin 2 → Matrix (WordIdx μ (out a)) (WordIdx μ (inp a)) K)
    (mat : ∀ a, Matrix (WordIdx dim (out a)) (WordIdx dim (inp a)) K)
    (hmat : ∀ a, mat a = ∑ τ, krW sp (M₀ a τ) (Bt a τ)) (e : PExpr A inp out [] []) (pathOf : POcc e → P)
    (hsurj : Function.Surjective pathOf) (c : POcc e → Fin 2)
    (hvan : ∀ τ : POcc e → Fin 2, (∀ t : P → Fin 2, AdmTwist closed t → τ ≠ fun k => t (pathOf k) + c k) →
      PExpr.valueT dim₀ M₀ e τ () () = 0)
    (m : POcc e → V →ₗ[ZMod 2] ZMod 2) (κ : POcc e → ZMod 4) (L : V →ₗ[ZMod 2] W) (b : W)
    (hker : ∀ p, closed p → ∀ δ, L δ = 0 → pathAtt pathOf m p δ = 0) (Q : V → ZMod 4) (sol : Finset V)
    (hsol : ∀ d ∈ sol, L d = b) (x₀ : V) (hx₀ : sol.Nonempty → L x₀ = b)
    (hbit : ∀ t : P → Fin 2, AdmTwist closed t → PExpr.valueT μ Bt e (fun k => t (pathOf k) + c k) () () =
      ∑ d ∈ sol, fourthPhase ι (Q d + ∑ p, ((t p).val : ZMod 4) *
        (evenLift (pathAtt pathOf m p d) + pathKappa pathOf κ p))) :
    PExpr.value dim mat e () () = (∑ d ∈ sol, fourthPhase ι (Q d)) *
      fourthPhase ι (∑ o, ((c o).val : ZMod 4) * qCode m κ x₀ o) *
      PExpr.value dim₀ (fun aw => ∑ τ, qWeight ι aw.2 τ • M₀ aw.1 τ)
        (PExpr.retag e (fun o => shiftK (c o) (qCode m κ x₀ o))) () () :=
  value_offset_adm closed sp M₀ Bt mat hmat e pathOf hsurj c hvan _
    (fun p τ => qWeight ι (pathCode pathOf m κ x₀ p) τ)
    (fun t ht => bitValue_pathWeights_closed closed pathOf m κ L b hι hker Q sol hsol x₀ hx₀
      (fun t => PExpr.valueT μ Bt e (fun k => t (pathOf k) + c k) () ()) hbit t ht)
    (qWeight ι) _ _ (fun t _ => prod_qWeight_offset hι pathOf m κ x₀ c t)

end Value

end SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp
