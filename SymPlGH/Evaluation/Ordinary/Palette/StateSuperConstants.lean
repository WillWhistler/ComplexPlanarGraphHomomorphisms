module

public import SymPlGH.Evaluation.Ordinary.Palette.StateRecordZTagsB
public import SymPlGH.Evaluation.Ordinary.Palette.StateCentreConstants

/-!
# The constants of the records assembly at the graded blocks

See Lemmas 17.27 and 17.19. At graded blocks of one dimension `Dk`
read at points with an algebraic scale `s`, the constants of the record (the copy constant, the norms of the grade
and odd readers and the vacuum constant) are algebraic (`superNorms_mem_algNum`); in particular for `s` the square
root of a natural number (`superNorms_mem_algNum_sqrt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.Palette

open SymPlGH.Evaluation.Odd.Overlap.ShiftClock (algNum star_mem_algNum)
open SymPlGH.Evaluation.Ordinary.TypedRecord (natCast_mem_algNum)

/-- **The constants of the records assembly at graded blocks are algebraic**: for algebraic `cg c a s` and natural
`Dk r`, with `cb = s √Dk`, `cC = (√Dk)⁻¹ (s̄)⁻¹` and `cZ = star (s̄ (√Dk)⁻¹ Dk)`, the copy constant `(cC cC)⁻¹`, the
norms `readBNorm cg cb`, `readXNorm c a cb` and the vacuum constant `(cZ cZ r²)⁻¹` are algebraic. -/
theorem superNorms_mem_algNum {cg c a s : ℂ} (hcg : cg ∈ algNum) (hc : c ∈ algNum) (ha : a ∈ algNum)
    (hs : s ∈ algNum) (Dk r : ℕ) :
    (((((Real.sqrt Dk : ℝ) : ℂ)⁻¹) * (star s)⁻¹) * ((((Real.sqrt Dk : ℝ) : ℂ)⁻¹) * (star s)⁻¹))⁻¹ ∈ algNum ∧
      readBNorm cg (s * ((Real.sqrt Dk : ℝ) : ℂ)) ∈ algNum ∧
      readXNorm c a (s * ((Real.sqrt Dk : ℝ) : ℂ)) ∈ algNum ∧
      (star (star s * ((((Real.sqrt Dk : ℝ) : ℂ)⁻¹) * (Dk : ℂ))) *
        star (star s * ((((Real.sqrt Dk : ℝ) : ℂ)⁻¹) * (Dk : ℂ))) * ((r : ℂ) * r))⁻¹ ∈ algNum := by
  have hD := sqrtNat_mem_algNum Dk
  have hs' := star_mem_algNum hs
  have hC : (((Real.sqrt Dk : ℝ) : ℂ)⁻¹) * (star s)⁻¹ ∈ algNum := mul_mem (inv_mem hD) (inv_mem hs')
  have hb : star (s * ((Real.sqrt Dk : ℝ) : ℂ)) ∈ algNum := star_mem_algNum (mul_mem hs hD)
  have hZ : star (star s * ((((Real.sqrt Dk : ℝ) : ℂ)⁻¹) * (Dk : ℂ))) ∈ algNum :=
    star_mem_algNum (mul_mem hs' (mul_mem (inv_mem hD) (natCast_mem_algNum Dk)))
  refine ⟨inv_mem (mul_mem hC hC), ?_, ?_, ?_⟩
  · exact mul_mem (mul_mem hcg hb) hb
  · exact mul_mem (mul_mem (inv_mem (mul_mem hc (_root_.pow_mem ha 2))) hb) hb
  · exact inv_mem (mul_mem (mul_mem hZ hZ) (mul_mem (natCast_mem_algNum r) (natCast_mem_algNum r)))

end SymPlGH.Evaluation.Ordinary.Palette
