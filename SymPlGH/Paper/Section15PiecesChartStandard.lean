module

public import SymPlGH.Paper.Section15Lemma1567Printed
public import SymPlGH.Evaluation.Odd.Codes.FrobSlotFrame
public import SymPlGH.Evaluation.Odd.Fine.RegularCutAlgebra
public import SymPlGH.Evaluation.Odd.Structure.FrobeniusRanks

/-!
# Standard trace on the numbering algebra

The standard-form argument for the chain of a sum family applies to
every frame resolution. The slot permutations act freely and transitively
on the regular points, and their orthogonal summands resolve the tensor
square. Hence the compressed unit has squared norm equal to the dimension.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Codes
  SymPlGH.Evaluation.Odd.Record
open scoped Matrix

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ}
  {C : F.Coords} {k : ℕ} (R : C.FrameResolution k)

private lemma chart_card_regular (C : F.Coords) :
    Fintype.card {u // Regular C.X C.frameWord u} = Fintype.card C.SlotPerm := by
  obtain ⟨x, hx⟩ : ∃ x, Regular C.X C.frameWord x := ⟨_, C.regular_framePoint⟩
  have hreg (g : C.SlotPerm) : Regular C.X C.frameWord (C.slotEquiv g x) :=
    (regular_permEquiv C.X _ _ _ _ x).mpr hx
  symm
  refine Fintype.card_congr (Equiv.ofBijective (fun g => ⟨C.slotEquiv g x, hreg g⟩) ⟨?_, ?_⟩)
  · intro g h he
    have e : C.slotEquiv g x = C.slotEquiv h x := congrArg Subtype.val he
    have hh : C.slotEquiv (h⁻¹ * g) x = x := by
      rw [C.slotEquiv_mul, Equiv.trans_apply, e, ← Equiv.trans_apply, ← C.slotEquiv_mul,
        inv_mul_cancel, C.slotEquiv_one, Equiv.refl_apply]
    exact (inv_mul_eq_one.mp (C.eq_one_of_slotEquiv_eq hx hh)).symm
  · rintro ⟨y, hy⟩
    obtain ⟨g, hg⟩ := C.exists_slotEquiv_eq hx hy
    exact ⟨g, Subtype.ext hg⟩

include R in
private lemma chart_card_slotPerm (hk : k ≠ 0) : Fintype.card C.SlotPerm = k := by
  have ht := congrArg Matrix.trace R.sum_conjTranspose_slotPi_mul_slotPi
  rw [Matrix.trace_sum, Matrix.trace_one, Fintype.card_prod, Fintype.card_fin] at ht
  have hg (g : C.SlotPerm) : ((R.slotPi g)ᴴ * R.slotPi g).trace = k := by
    rw [Matrix.trace_mul_comm, R.slotPi_mul_conjTranspose_slotPi g g]
    simp
  simp only [hg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_mul] at ht
  have hn : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  exact_mod_cast mul_right_cancel₀ hn ht

/-- The unit column of a resolution has squared norm the dimension of the frame. -/
theorem chart_compUnit_norm :
    ((C.compUnit R.ι)ᴴ * C.compUnit R.ι) () () = Fintype.card (Fin k) := by
  by_cases hk : k = 0
  · subst k
    simp [Matrix.mul_apply]
  rw [FrobCodeFamily.Coords.compUnit, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc, ← Matrix.mul_assoc R.ι, R.range, C.frameCode.supp.unitSupport,
    C.frameCode_unit_norm.1, chart_card_regular C, chart_card_slotPerm R hk, Fintype.card_fin]

/-- The counit equals the trace of the left regular representation. -/
theorem chart_compUnit_std (a : Matrix (Fin k) Unit ℂ) :
    ((C.compUnit R.ι)ᴴ * a) () () = (frobeniusLeftAction (C.compMul R.ι) a).trace :=
  Fine.std_of_unitNorm R.frobenius (chart_compUnit_norm R) a

/-- The trace of left multiplication, in the coordinates of the numbering algebra. -/
theorem chart_trace_leftMul (z : Fin k → ℂ) :
    (leftMulR (frobRegAlg R) z).trace = ∑ i, star ((frobRegAlg R).unit i) * z i := by
  let a : Matrix (Fin k) Unit ℂ := Matrix.of fun i _ => z i
  have h : leftMulR (frobRegAlg R) z = frobeniusLeftAction (C.compMul R.ι) a := by
    ext i j
    rw [Structure.frobeniusLeftAction_apply]
    rfl
  rw [h, ← chart_compUnit_std]
  rfl

end SymPlGH.Paper.Section15Steps
