module

public import SymPlGH.Core.RestrictedMixedProbeCable
public import SymPlGH.Problem.Native.NativeSaturatedTwoSidedReader
public import SymPlGH.Core.LeftKrausHostTransport

/-!
# One chart for the saturated reader and all its passages

Left multiplication by the same unitary used by the actual
reader sends the common atom chart onto the physical current.
All probe crossings restricted through that chart act on the
same numbered atoms, even for different probe types.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeUniformCodeModel

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.ChannelProjection (entries)
open scoped Matrix Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I : Type} [Fintype I] [DecidableEq I] {side : Bool}
  {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  (C : NativeUniformCodeModel R side colour embed)

local notation "Atom" => Fin C.split.blockCount
local notation "P₀" => C.split.codeAtom

/-- The normalized chart on the actual carried atoms. -/
def carriedAtomProbeChart (W : Matrix I I ℂ) (vacuum : Atom) : Matrix (I×I) Atom ℂ :=
  leftHostMultiplier W * C.codeAtomProbeChart vacuum

/-- The verification unitary of the reader supplies an isometric
chart in the same atom numbering. -/
theorem carriedAtomProbeChart_isometry (W : Matrix I I ℂ) (iso : Wᴴ*W=1) (coiso : W*Wᴴ=1)
    (vacuum : Atom) : (C.carriedAtomProbeChart W vacuum)ᴴ * C.carriedAtomProbeChart W vacuum = 1 := by
  let L := leftHostMultiplier W
  let B := C.codeAtomProbeChart vacuum
  change (L*B)ᴴ*(L*B)=1
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc Bᴴ,← Matrix.mul_assoc Lᴴ,
    (leftHostMultiplier_unitary W iso coiso).1,Matrix.one_mul,C.codeAtomProbeChart_isometry vacuum]

private theorem carriedAtomProbeChart_read (W : Matrix I I ℂ) (vacuum : Atom) (c : Atom → ℂ) :
    C.carriedAtomProbeChart W vacuum *ᵥ c =
      entries (∑ a, ((C.codeAtomLength vacuum)⁻¹*c a) • (W*P₀ a)) := by
  have inner : C.codeAtomProbeChart vacuum *ᵥ c =
      entries (∑ a, ((C.codeAtomLength vacuum)⁻¹*c a) • P₀ a) := by
    funext ⟨i,j⟩
    simp only [Matrix.mulVec,dotProduct,codeAtomProbeChart,Matrix.smul_apply,smul_eq_mul,codeAtomMatrix,
      Matrix.of_apply,entries,Matrix.sum_apply,mul_assoc,mul_comm (P₀ _ _ _) (c _)]
  rw [carriedAtomProbeChart,← Matrix.mulVec_mulVec,inner,leftHostMultiplier_mulVec,Matrix.mul_sum]
  simp only [Matrix.mul_smul]

/-- The physical probe current is exactly the range of the chart
of carried atoms, with no choice of a second basis. -/
theorem carriedAtomProbeChart_range (W : Matrix I I ℂ) (vacuum : Atom) (S : Submodule ℂ ((I×I) → ℂ))
    (span : ∀ X : Matrix I I ℂ, entries X ∈ S ↔ ∃ c : Atom → ℂ, X = ∑ a, c a • (W*P₀ a))
    (v : I×I → ℂ) : v ∈ S ↔ ∃ w : Atom → ℂ, C.carriedAtomProbeChart W vacuum *ᵥ w = v := by
  let X : Matrix I I ℂ := Matrix.of fun i j => v (i,j)
  let α := C.codeAtomLength vacuum
  have live : α ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by exact_mod_cast C.split.size_pos vacuum)).ne'
  change entries X ∈ S ↔ _
  rw [span]
  constructor
  · rintro ⟨c,hc⟩
    refine ⟨fun a => α*c a,?_⟩
    rw [C.carriedAtomProbeChart_read]
    change entries (∑ a, (α⁻¹*(α*c a)) • (W*P₀ a)) = entries X
    simp only [← mul_assoc,inv_mul_cancel₀ live,one_mul,← hc]
  · rintro ⟨w,hw⟩
    rw [C.carriedAtomProbeChart_read] at hw
    refine ⟨fun a => α⁻¹*w a,?_⟩
    ext i j
    exact (congrFun hw (i,j)).symm

end SymPlGH.TwoSorted.NativeUniformCodeModel
