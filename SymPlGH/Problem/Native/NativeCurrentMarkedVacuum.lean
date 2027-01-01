module

public import SymPlGH.Problem.Native.NativeCarriedCurrentCharts

/-!
# The fixed vacuum of a placed current

Project the two physical unit legs onto the current. In the
carried coordinates the result has only its fixed atom, with a
positive common scale determined by the physical dimension.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeUniformCodeModel

open SymPlGH
open scoped Matrix Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I : Type} [Fintype I] [DecidableEq I] {side : Bool}
  {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  (C : NativeUniformCodeModel R side colour embed)

local notation "Atom" => Fin C.split.blockCount

/-- The marked atom has constant row sum and the other atoms
have zero row sum in the original host coordinates. -/
theorem carriedCurrent_rowSum
    (root : Atom) (W : Matrix I I ℂ) (unital : W *ᵥ (1 : I → ℂ) = 1)
    (line : ∀ a, C.split.codeAtom a *ᵥ (1 : I → ℂ) = if a = root then 1 else 0)
    (a : Atom) (i : I) :
    (∑ j, C.carriedAtomProbeChart W root (i,j) a) =
      if a = root then (C.codeAtomLength root)⁻¹ else 0 := by
  have component : (W * C.split.codeAtom a) *ᵥ (1 : I → ℂ) =
      if a = root then 1 else 0 := by
    rw [← Matrix.mulVec_mulVec, line]
    split_ifs <;> simp [unital]
  have row : (∑ j, (W * C.split.codeAtom a) i j) =
      ((W * C.split.codeAtom a) *ᵥ (1 : I → ℂ)) i := by
    simp [Matrix.mulVec, dotProduct]
  simp only [C.carriedAtomProbeChart_entry, ← Finset.mul_sum, row, component]
  by_cases same : a = root <;> simp [same]

/-- The original uniform two-rail input reads the marked atom
and the exact scalar in the transported current coordinates. -/
theorem carriedCurrent_vacuumCoordinates
    (root : Atom) (W : Matrix I I ℂ) (unital : W *ᵥ (1 : I → ℂ) = 1)
    (line : ∀ a, C.split.codeAtom a *ᵥ (1 : I → ℂ) = if a = root then 1 else 0) :
    (C.carriedAtomProbeChart W root)ᴴ *ᵥ (1 : I × I → ℂ) =
      ((Fintype.card I : ℂ) / C.codeAtomLength root) • Pi.single root 1 := by
  let α := C.codeAtomLength root
  let J := C.carriedAtomProbeChart W root
  have columnSum (a : Atom) : ∑ p : I × I, J p a =
      if a = root then (Fintype.card I : ℂ) / α else 0 := by
    rw [Fintype.sum_prod_type]
    change (∑ i, ∑ j, C.carriedAtomProbeChart W root (i,j) a) = _
    simp only [C.carriedCurrent_rowSum root W unital line]
    by_cases same : a = root
    · simp [same, α, div_eq_mul_inv]
    · simp [same]
  have real : star α = α := Complex.conj_ofReal _
  funext a
  change (Jᴴ *ᵥ (1 : I × I → ℂ)) a =
    (((Fintype.card I : ℂ) / α) • Pi.single root 1 : Atom → ℂ) a
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Pi.one_apply, mul_one]
  have starSum : (∑ i : I × I, star (J i a)) = star (∑ i : I × I, J i a) :=
    (map_sum (starRingEnd ℂ) (fun i : I × I => J i a) Finset.univ).symm
  rw [starSum, columnSum]
  by_cases same : a = root
  · subst a
    simp only [ite_true, star_div₀, star_natCast, real, Pi.smul_apply,
      Pi.single_eq_same, smul_eq_mul, mul_one]
  · simp [same]

/-- The actual projection hits the original vacuum with the
same known positive scale. -/
theorem carriedCurrent_projectedVacuum
    (root : Atom) (W : Matrix I I ℂ) (unital : W *ᵥ (1 : I → ℂ) = 1)
    (line : ∀ a, C.split.codeAtom a *ᵥ (1 : I → ℂ) = if a = root then 1 else 0) :
    let J := C.carriedAtomProbeChart W root
    (J * Jᴴ) *ᵥ (1 : I × I → ℂ) =
      ((Fintype.card I : ℂ) / C.codeAtomLength root) • J.col root := by
  dsimp only
  rw [← Matrix.mulVec_mulVec, C.carriedCurrent_vacuumCoordinates root W unital line,
    Matrix.mulVec_smul, Matrix.mulVec_single_one]

end SymPlGH.TwoSorted.NativeUniformCodeModel
