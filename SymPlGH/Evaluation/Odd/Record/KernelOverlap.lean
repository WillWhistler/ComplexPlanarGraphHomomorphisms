module

public import SymPlGH.Evaluation.Odd.Record.KernelTerm

/-!
# The overlap of the kernel test computes the kernel

Theorem 15.22.

The overlap of the kernel test on the twisted spinors is the constant sign of the degrees times the sum, over the free
letters `t` of the first word and `t'` of the second, of the squared moduli of the pairings `kernelK t t'` of the two
fibre states (`overlap_kernel`). With `fibreKernelC_eq_kernelQ` the overlap vanishes exactly when the kernel of the two
fibre states on the window vanishes (`overlap_ne_zero_iff`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

namespace KernelLists

open SymPlGH.Evaluation.Odd.Overlap Koszul KernelSign Twist Tests Doubling
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

variable {L' : ExactFieldPresentation} {S : SiteAlphabet}

/-! ### Rearranging the sums -/

/-- A sum over valid letter lists of a word is a sum over the valid letter lists of its three classes, the free class
outermost. -/
theorem sum_three' {cls : ℕ → Fin 3} {n : ℕ} {M : Type} [AddCommMonoid M] {u : List (Fin S.types)}
    (hu : u.length = n) (F : List ℕ → M) :
    ∑ y ∈ Factor.validLists u, F y =
      ∑ a₂ ∈ Factor.validLists (selW cls n 2 u), ∑ a₁ ∈ Factor.validLists (selW cls n 1 u),
        ∑ a₀ ∈ Factor.validLists (selW cls n 0 u), F (mrgL cls n ![a₀, a₁, a₂]) := by
  rw [sum_three (cls := cls) hu F]
  calc _ = ∑ a₀ ∈ Factor.validLists (selW cls n 0 u), ∑ a₂ ∈ Factor.validLists (selW cls n 2 u),
        ∑ a₁ ∈ Factor.validLists (selW cls n 1 u), F (mrgL cls n ![a₀, a₁, a₂]) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a₂ ∈ Factor.validLists (selW cls n 2 u), ∑ a₀ ∈ Factor.validLists (selW cls n 0 u),
        ∑ a₁ ∈ Factor.validLists (selW cls n 1 u), F (mrgL cls n ![a₀, a₁, a₂]) := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- A double sum of a product `a · b x₄ · c x₃ · d` factors as `(a Σ b) · (Σ c · d)`. -/
theorem four_split {α : Type} (s₃ s₄ : Finset α) (a d : ℂ) (b c : α → ℂ) :
    ∑ x₃ ∈ s₃, ∑ x₄ ∈ s₄, a * b x₄ * c x₃ * d = (a * ∑ x₄ ∈ s₄, b x₄) * ((∑ x₃ ∈ s₃, c x₃) * d) := by
  have e1 : a * ∑ x₄ ∈ s₄, b x₄ = ∑ x₄ ∈ s₄, a * b x₄ := Finset.mul_sum _ _ _
  have e2 : (∑ x₃ ∈ s₃, c x₃) * d = ∑ x₃ ∈ s₃, c x₃ * d := Finset.sum_mul _ _ _
  rw [e1, e2, Finset.sum_mul_sum, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The sum over the letters of the two words, cut into their free letters `t`, `t'`, their windows and their
covered letters, as a sum over `t`, `t'` of products. -/
theorem kernel_rearrange {α : Type} (T₁ Y₁ C₁ T₂ Y₂ C₂ : Finset α) (f g : α → α → α → α → ℂ) :
    ∑ t ∈ T₁, ∑ y ∈ Y₁, ∑ c₁ ∈ C₁, ∑ t' ∈ T₂, ∑ y' ∈ Y₂, ∑ c₂ ∈ C₂, f t t' y c₁ * g t t' y' c₂ =
      ∑ t ∈ T₁, ∑ t' ∈ T₂, (∑ y ∈ Y₁, ∑ c₁ ∈ C₁, f t t' y c₁) * (∑ y' ∈ Y₂, ∑ c₂ ∈ C₂, g t t' y' c₂) := by
  refine Finset.sum_congr rfl fun t _ => ?_
  have e : ∀ y ∈ Y₁, (∑ c₁ ∈ C₁, ∑ t' ∈ T₂, ∑ y' ∈ Y₂, ∑ c₂ ∈ C₂, f t t' y c₁ * g t t' y' c₂) =
      ∑ t' ∈ T₂, ∑ c₁ ∈ C₁, ∑ y' ∈ Y₂, ∑ c₂ ∈ C₂, f t t' y c₁ * g t t' y' c₂ := fun _ _ => Finset.sum_comm
  rw [Finset.sum_congr rfl e, Finset.sum_comm]
  refine Finset.sum_congr rfl fun t' _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun c₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y' _ => ?_
  rw [Finset.mul_sum]

/-! ### The overlap of the kernel test -/

variable {sp : SpinorList L' S} {raw raw' : RawProductPair S sp.size} {Y : List ℕ}

namespace KernelHyp

set_option quotPrecheck false in
local notation "N" => raw.1.length
set_option quotPrecheck false in
local notation "C" => kcls (positions raw.2.2) Y

variable (h : KernelHyp sp raw raw' Y)
include h

/-- **The overlap of the kernel test computes the kernel** (Theorem 15.22): it is the constant sign of the degrees times
the sum over the free letters of the squared moduli of the pairings of the two fibre states. -/
theorem overlap_kernel (cf : Fin sp.size → List ℕ → ℂ) (deg : Fin sp.size → ZMod 2)
    (hom : ∀ k ℓ, ValidLetters (sp.sites k) ℓ → cf k ℓ ≠ 0 → (letterParities S (sp.sites k) ℓ).sum = deg k) :
    overlapValueC (twistCoeffC sp cf) (kernelRaw sp C raw raw') =
      sgn ℂ (kernelConst (blDeg deg raw.2.2) (blDeg deg raw'.2.2) (blDeg deg raw.2.1) (blDeg deg raw'.2.1)) *
        ∑ t ∈ Factor.validLists (selW C N 2 raw.1), ∑ t' ∈ Factor.validLists (selW C N 2 raw'.1),
          kernelK cf (positions raw.2.2) Y (n := N) raw raw' t t' *
            star (kernelK cf (positions raw.2.2) Y (n := N) raw raw' t t') := by
  rw [overlapValueC_eq_L, show Factor.validLists (kernelRaw sp C raw raw').1 =
    Factor.validLists (raw.1 ++ raw'.1 ++ selW C N 0 raw.1 ++ selW C N 0 raw'.1) from rfl,
    sum_validLists_append, sum_validLists_append, sum_validLists_append]
  refine (Finset.sum_congr rfl fun x₁ hx₁ => Finset.sum_congr rfl fun x₂ hx₂ => Finset.sum_congr rfl fun x₃ hx₃ =>
    Finset.sum_congr rfl fun x₄ hx₄ => h.kernel_term cf deg hom hx₁ hx₂ hx₃ hx₄).trans ?_
  simp only [← Finset.mul_sum]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
  simp only [four_split]
  rw [sum_three' (cls := C) (rfl : raw.1.length = N)]
  simp only [sum_three' (cls := C) h.len]
  refine Eq.trans ?_ ((kernel_rearrange (Factor.validLists (selW C N 2 raw.1)) (Factor.validLists (selW C N 1 raw.1))
    (Factor.validLists (selW C N 0 raw.1)) (Factor.validLists (selW C N 2 raw'.1))
    (Factor.validLists (selW C N 1 raw'.1)) (Factor.validLists (selW C N 0 raw'.1))
    (fun t t' y c₁ => gL cf raw (mrgL C N ![c₁, y, t]) *
      ∑ x₄ ∈ Factor.validLists (selW C N 0 raw'.1), star (gL cf raw' (mrgL C N ![x₄, y, t'])))
    (fun t t' y' c₂ => (∑ x₃ ∈ Factor.validLists (selW C N 0 raw.1), star (gL cf raw (mrgL C N ![x₃, y', t]))) *
      gL cf raw' (mrgL C N ![c₂, y', t']))).trans ?_)
  · refine Finset.sum_congr rfl fun t ht => Finset.sum_congr rfl fun y hy => Finset.sum_congr rfl fun c₁ _ =>
      Finset.sum_congr rfl fun t' ht' => Finset.sum_congr rfl fun y' hy' => Finset.sum_congr rfl fun c₂ _ => ?_
    have e1 : selL C N 1 (mrgL C N ![c₁, y, t]) = y := selL_mrgL _ 1 (length_of_mem_validLists rfl hy)
    have e2 : selL C N 2 (mrgL C N ![c₁, y, t]) = t := selL_mrgL _ 2 (length_of_mem_validLists rfl ht)
    have e1' : selL C N 1 (mrgL C N ![c₂, y', t']) = y' := selL_mrgL _ 1 (length_of_mem_validLists h.len hy')
    have e2' : selL C N 2 (mrgL C N ![c₂, y', t']) = t' := selL_mrgL _ 2 (length_of_mem_validLists h.len ht')
    rw [e1, e2, e1', e2']
  · refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => ?_
    unfold kernelK
    congr 1
    · exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun c₁ _ => Finset.mul_sum _ _ _
    · simp only [star_sum, star_mul', star_star]
      rw [h.selW_one]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun c₂ _ => Finset.sum_mul _ _ _

/-- **The overlap of the kernel test vanishes exactly when the kernel of the two fibre states on the window
vanishes.** -/
theorem overlap_ne_zero_iff (cf : Fin sp.size → List ℕ → ℂ) (deg : Fin sp.size → ZMod 2)
    (hom : ∀ k ℓ, ValidLetters (sp.sites k) ℓ → cf k ℓ ≠ 0 → (letterParities S (sp.sites k) ℓ).sum = deg k) :
    overlapValueC (twistCoeffC sp cf) (kernelRaw sp C raw raw') ≠ 0 ↔ fibreKernelC cf raw raw' Y ≠ 0 := by
  rw [h.overlap_kernel cf deg hom, fibreKernelC_eq_kernelQ raw raw' rfl h.len (fun _ => Iff.rfl) h.cov' h.winLt
    h.winCov h.selW_one, mul_ne_zero_iff, mul_ne_zero_iff]
  have hs : ∀ e : ZMod 2, sgn ℂ e ≠ 0 := fun e => by
    unfold sgn
    split_ifs <;> norm_num
  refine ⟨fun hne => ⟨?_, hne.2⟩, fun hne => ⟨hs _, hne.2⟩⟩
  obtain ⟨t, -, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne.2
  obtain ⟨t', -, ht'⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht
  have hK : kernelK cf (positions raw.2.2) Y (n := N) raw raw' t t' ≠ 0 := fun h0 => ht' (by rw [h0, zero_mul])
  unfold kernelK at hK
  obtain ⟨y, hy, hK₁⟩ := Finset.exists_ne_zero_of_sum_ne_zero hK
  obtain ⟨c₁, hc₁, hK₂⟩ := Finset.exists_ne_zero_of_sum_ne_zero hK₁
  obtain ⟨c₄, hc₄, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hK₂
  have hy' : y ∈ Factor.validLists (selW C N 1 raw'.1) := by
    rw [h.selW_one]
    exact hy
  have hc : kernelCount (positions raw.2.2) Y (n := N) raw.1 raw'.1 ≠ 0 := by
    unfold kernelCount
    exact Nat.mul_ne_zero (Nat.mul_ne_zero (Finset.card_ne_zero_of_mem hc₁) (Finset.card_ne_zero_of_mem hy))
      (Nat.mul_ne_zero (Finset.card_ne_zero_of_mem hc₄) (Finset.card_ne_zero_of_mem hy'))
  exact Nat.cast_ne_zero.mpr hc

end KernelHyp

end KernelLists

end SymPlGH.Evaluation.Odd.Record
