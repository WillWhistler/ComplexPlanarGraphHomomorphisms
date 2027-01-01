module

public import SymPlGH.Problem.Marked.MarkedBinaryPower
public import SymPlGH.Problem.ResidueParallelPowerRays
public import SymPlGH.Core.MixedProbeCablePoint

/-!
# The marked anchor cap fixes the carrier

Positive powers of an actual binary cap calibrate its nonzero
entries against the anchor. Unit row sums and a live diagonal
then identify the cap. The isometry relation makes the other
outgoing blocks of that code point vanish.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.ResidueBoundaryGadget

open scoped Classical Matrix ComplexOrder

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {word : Fin 2 → Bool} {X : Type} [Fintype X] [DecidableEq X]

/-- A nonnegative cap with unit row sums and one normalized
anchor entry is the identity whenever its diagonal is live. -/
theorem anchoredTable_eq_one (B : ResidueBoundaryGadget R word)
    (finite : (rays R word).Finite)
    (pins : X → X → Fin 2 → Fin l ⊕ Fin r) (D : Matrix X X ℝ)
    (scale : ℂ) (live : scale ≠ 0)
    (placed : ∀ a b, P.field.complexEmbedding (B.tensor (pins a b)) = scale * (D a b : ℂ))
    (nonneg : ∀ a b, 0 ≤ D a b) (rows : ∀ a, ∑ b, D a b = 1)
    (diag : ∀ a, D a a ≠ 0) (anchor : X) (normalized : D anchor anchor = 1) : D = 1 := by
  let read := P.field.complexEmbedding
  have slotLive (a b : X) (h : D a b ≠ 0) : B.tensor (pins a b) ≠ 0 :=
    (map_ne_zero read).mp (by rw [placed]; exact mul_ne_zero live (Complex.ofReal_ne_zero.mpr h))
  have normRead (a b : X) : ‖P.field.complexEmbedding (B.tensor (pins a b))‖ = ‖scale‖ * D a b := by
    rw [placed a b,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (nonneg a b)]
  have calibrated (a b : X) (h : D a b ≠ 0) : D a b = 1 := by
    have magnitude := B.equal_nonzero_moduli_of_finite_power_rays read finite B.exists_tensor_power
      (slotLive a b h) (slotLive anchor anchor (diag anchor))
    rw [normRead a b,normRead anchor anchor,normalized] at magnitude
    exact mul_left_cancel₀ (norm_ne_zero_iff.mpr live) magnitude
  have diagonal (a : X) := calibrated a a (diag a)
  ext a b
  by_cases same : a = b
  · subst b
    rw [Matrix.one_apply_eq,diagonal]
  · rw [Matrix.one_apply_ne same]
    have rest := Finset.sum_erase_add Finset.univ (fun x => D a x) (Finset.mem_univ a)
    rw [diagonal, rows, add_eq_right] at rest
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => nonneg a j)).mp rest b
      (Finset.mem_erase.mpr ⟨Ne.symm same,Finset.mem_univ b⟩)

end SymPlGH.TwoSorted.ResidueBoundaryGadget

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical Matrix ComplexOrder

variable {X D : Type} [Fintype X] [Fintype D] [DecidableEq X] [DecidableEq D]

/-- If the diagonal cap at an isometric passage is the identity,
its incoming anchor code vector passes to that same code vector. -/
theorem transparent_of_anchorCap (T : Matrix (X × D) (D × X) ℂ)
    (isometry : Tᴴ * T = 1) (anchor : D) (fixed : passageBlock T anchor anchor = 1) (j : D) :
    passageBlock T j anchor = if j = anchor then 1 else 0 := by
  by_cases same : j = anchor
  · subst j
    simpa only [ite_true] using fixed
  rw [ite_eq_right same]
  let M (k : D) := passageBlock T k anchor
  have total : (∑ k, (M k)ᴴ * M k) = 1 := by
    ext a b
    have column := congrFun (congrFun isometry (anchor,a)) (anchor,b)
    simp only [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.conjTranspose_apply,Matrix.one_apply,
      Prod.mk.injEq,true_and] at column
    rw [Finset.sum_comm] at column
    simpa only [M,Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,passageBlock,Matrix.one_apply]
      using column
  have cap : (M anchor)ᴴ * M anchor = 1 := by
    change (passageBlock T anchor anchor)ᴴ * passageBlock T anchor anchor = 1
    rw [fixed,Matrix.conjTranspose_one,Matrix.one_mul]
  have rest := Finset.sum_erase_add Finset.univ (fun k => (M k)ᴴ * M k) (Finset.mem_univ anchor)
  rw [cap,total,add_eq_right] at rest
  have traces := congrArg Matrix.trace rest
  rw [Matrix.trace_sum,Matrix.trace_zero] at traces
  have vanished := (Finset.sum_eq_zero_iff_of_nonneg
    (fun k _ => (Matrix.posSemidef_conjTranspose_mul_self (M k)).trace_nonneg)).mp traces j
      (Finset.mem_erase.mpr ⟨same,Finset.mem_univ j⟩)
  exact Matrix.conjTranspose_mul_self_eq_zero.mp
    ((Matrix.posSemidef_conjTranspose_mul_self (M j)).trace_eq_zero_iff.mp vanished)

end SymPlGH.CopyPartition
