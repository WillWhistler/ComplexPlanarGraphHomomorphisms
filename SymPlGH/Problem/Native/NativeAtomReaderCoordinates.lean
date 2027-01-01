module

public import SymPlGH.Problem.Native.NativeSaturatedHalfBraid
public import SymPlGH.Core.ProbeCopyBlocks

/-!
# Exact coordinates of both carried atom readers

In the normalized occupied charts, the right action is the
coordinate COPY product. The left action uses the same line
permuted by the verification unitary. The native scales stay
visible alongside the common norm of the atom basis.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.ChannelProjection (entries)
open scoped Matrix Classical Kronecker

variable {A : Type} [DecidableEq A]

/-- Read the input matching the permuted carried line. The input
is the left code label followed by the carried atom label. -/
def permutedAtomProduct (σ : Equiv.Perm A) : Matrix A (A×A) ℂ :=
  Matrix.of fun out p => if p.1 = σ p.2 ∧ out = p.2 then 1 else 0

/-- The permuted atom product for the identity permutation is the adjoint of the coordinate copy. -/
theorem permutedAtomProduct_refl :
    permutedAtomProduct (Equiv.refl A) = (coordinateCopy (C := A))ᴴ := by
  ext i ⟨a,b⟩
  by_cases same : a = b
  · subst b
    simp [permutedAtomProduct,coordinateCopy,eq_comm]
  · simp [permutedAtomProduct,coordinateCopy,same,show ¬ (a = i ∧ b = i) from
      fun h => same (h.1.trans h.2.symm)]

variable [Fintype A]

variable {I : Type} [Fintype I] [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
private theorem scaled_pair_entries
    (X Y : Matrix I I ℂ) (α : ℂ) (u v : I×I → ℂ)
    (hx : entries X = α • u) (hy : entries Y = α • v) :
    matrixHostPairEntries X Y = α^2 • (fun p : (I×I)×(I×I) => u p.1 * v p.2) := by
  funext ⟨i,j⟩
  have left := congrFun hx i
  have right := congrFun hy j
  change (entries X i) * (entries Y j) = _
  rw [left,right]
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

omit [DecidableEq I] in
private theorem normalized_atom_pair_action
    (T : Matrix (I×I) ((I×I)×(I×I)) ℂ)
    (L R O : Matrix (I×I) A ℂ) (X Y Z : A → Matrix I I ℂ)
    (α c : ℂ) (live : α ≠ 0) (σ : Equiv.Perm A)
    (left : ∀ a, entries (X a) = α • L.col a)
    (right : ∀ b, entries (Y b) = α • R.col b)
    (output : ∀ b, entries (Z b) = α • O.col b)
    (read : ∀ a b, T *ᵥ matrixHostPairEntries (X a) (Y b) =
      if a = σ b then c • entries (Z b) else 0) :
    T*(L ⊗ₖ R) = (c/α) • (O*permutedAtomProduct σ) := by
  have scale : α^2 * (c/α) = c*α := by
    field_simp
  have normalized (a b : A) : (T*(L ⊗ₖ R)).col (a,b) = if a = σ b then (c/α) • O.col b else 0 := by
    have h := read a b
    rw [scaled_pair_entries _ _ α _ _ (left a) (right b), Matrix.mulVec_smul] at h
    have pair : (L ⊗ₖ R).col (a,b) = fun p : (I×I)×(I×I) => L.col a p.1 * R.col b p.2 := rfl
    rw [Matrix.col_mul_eq_mulVec_col,pair]
    apply smul_right_injective (M := ((I×I) → ℂ)) (pow_ne_zero 2 live)
    by_cases matched : a = σ b
    · rw [ite_eq_left matched,output,smul_smul] at h
      simpa only [ite_eq_left matched,smul_smul,scale] using h
    · rw [ite_eq_right matched] at h
      simpa only [ite_eq_right matched,smul_zero] using h
  ext i ⟨a,b⟩
  have h := congrFun (normalized a b) i
  simp only [Matrix.col_apply] at h
  rw [h,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply]
  by_cases same : a = σ b
  · simp [permutedAtomProduct,same,mul_ite]
  · simp [permutedAtomProduct,same]

namespace NativeUniformCodeModel

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {side : Bool} {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  (C : NativeUniformCodeModel R side colour embed)

local notation "Atom" => Fin C.split.blockCount
local notation "P₀" => C.split.codeAtom

/-- The carried columns use the same positive norm as the
original common atoms. -/
theorem carriedAtomProbeChart_scaled (W : Matrix I I ℂ) (vacuum a : Atom) :
    entries (W*P₀ a) = C.codeAtomLength vacuum • (C.carriedAtomProbeChart W vacuum).col a := by
  rw [carriedAtomProbeChart,Matrix.col_mul_eq_mulVec_col,← Matrix.mulVec_smul,
    ← C.codeAtomProbeChart_scaled,leftHostMultiplier_mulVec]

/-- The code atom length of the vacuum is nonzero. -/
theorem atomChartLength_live (vacuum : Atom) : C.codeAtomLength vacuum ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by exact_mod_cast C.split.size_pos vacuum)).ne'

/-- The exact numbered right reader on the occupied input chart
is the coordinate product, with its explicit verification scale. -/
theorem rightAtomReader_coordinates (W : Matrix I I ℂ) (vacuum : Atom)
    (T : Matrix (I×I) ((I×I)×(I×I)) ℂ) (s : P.field.K)
    (read : ∀ a b : Atom, T *ᵥ matrixHostPairEntries (W*P₀ a) (P₀ b) =
      if a = b then embed s • entries (W*P₀ a) else 0) :
    T*(C.carriedAtomProbeChart W vacuum ⊗ₖ C.codeAtomProbeChart vacuum) =
      (embed s / C.codeAtomLength vacuum) •
        (C.carriedAtomProbeChart W vacuum * (coordinateCopy (C := Atom))ᴴ) := by
  rw [← permutedAtomProduct_refl]
  apply normalized_atom_pair_action T _ _ _ (fun a => W*P₀ a) P₀ (fun b => W*P₀ b)
    _ (embed s) (C.atomChartLength_live vacuum) (Equiv.refl Atom)
    (C.carriedAtomProbeChart_scaled W vacuum) (C.codeAtomProbeChart_scaled vacuum)
    (C.carriedAtomProbeChart_scaled W vacuum)
  intro a b
  by_cases same : a = b
  · subst b
    simpa only [Equiv.refl_apply,ite_true] using read a a
  · simpa only [Equiv.refl_apply,same,ite_false] using read a b

/-- The exact numbered left reader on the occupied input chart
uses the same carried lines, permuted by the same unitary. -/
theorem leftAtomReader_coordinates (W : Matrix I I ℂ) (vacuum : Atom) (σ : Equiv.Perm Atom)
    (T : Matrix (I×I) ((I×I)×(I×I)) ℂ) (s : P.field.K)
    (read : ∀ a b : Atom, T *ᵥ matrixHostPairEntries (P₀ a) (W*P₀ b) =
      if a = σ b then embed s • entries (W*P₀ b) else 0) :
    T*(C.codeAtomProbeChart vacuum ⊗ₖ C.carriedAtomProbeChart W vacuum) =
      (embed s / C.codeAtomLength vacuum) •
        (C.carriedAtomProbeChart W vacuum * permutedAtomProduct σ) :=
  normalized_atom_pair_action T _ _ _ P₀ (fun a => W*P₀ a) (fun b => W*P₀ b) _ (embed s)
    (C.atomChartLength_live vacuum) σ (C.codeAtomProbeChart_scaled vacuum)
    (C.carriedAtomProbeChart_scaled W vacuum) (C.carriedAtomProbeChart_scaled W vacuum) read

end NativeUniformCodeModel
end SymPlGH.TwoSorted
