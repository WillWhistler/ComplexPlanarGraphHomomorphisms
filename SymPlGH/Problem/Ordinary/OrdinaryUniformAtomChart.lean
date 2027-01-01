module

public import SymPlGH.Core.UniformSplitAtomChart
public import SymPlGH.Problem.Ordinary.OrdinaryUniformCodeModel
public import SymPlGH.Problem.Ordinary.OrdinaryCodeStates

/-!
# The common ordinary code in its numbered atom chart

The normalized columns are the physical block projections.
They are orthonormal and their projection is the original
placed common commutant. The uniform vector selects one atom.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.PlacedUniformCodeModel

open SymPlGH Matrix
open SymPlGH.ChannelProjection (entries)
open scoped Matrix Classical

variable {C K : Type} [Fintype C] [DecidableEq C] [Field K]
  {L : OrderedTensorLibrary C K} {embed : K →+* ℂ}
  (S : PlacedUniformCodeModel L embed)

local notation "D" => S.split
local notation "Atom" => Fin S.split.blockCount
local notation "α[" a "]" => ordinaryCodeAtomLength D a

private def atomMatrix : Matrix (C × C) Atom ℂ :=
  Matrix.of fun p a => (D).codeAtom a p.1 p.2

private def atomChart (a₀ : Atom) : Matrix (C × C) Atom ℂ :=
  (α[a₀])⁻¹ • S.atomMatrix

private theorem atomChart_isometry (a₀ : Atom) : (S.atomChart a₀)ᴴ * S.atomChart a₀ = 1 :=
  S.split.uniformAtomChart_isometry a₀ S.oneMultiplicity (fun a => S.uniformSize a a₀)

/-- The atom columns stay orthonormal in the actual numbered
physical word. -/
theorem chart_isometry (a₀ : Atom) :
    (ordinaryCodeAtomChart D a₀)ᴴ * ordinaryCodeAtomChart D a₀ = 1 := by
  let e := finTwoArrowEquiv C
  let B := S.atomChart a₀
  change (B.submatrix e id)ᴴ * B.submatrix e id = 1
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, S.atomChart_isometry]
  rfl

private theorem atomChart_projection (a₀ : Atom) :
    S.atomChart a₀ * (S.atomChart a₀)ᴴ = (D).commutantChannel :=
  S.split.uniformAtomChart_projection a₀ S.oneMultiplicity (fun a => S.uniformSize a a₀)

/-- The common projector has an actual graph value in the
normalized atom basis, with its exact coefficient-field scale. -/
theorem exists_chartProjection (a₀ : Atom) :
    let J := ordinaryCodeAtomChart D a₀
    ∃ P : Matrix (Fin 2 → C) (Fin 2 → C) K, L.Rectangular P ∧
      ∃ s : K, s ≠ 0 ∧ P.map embed = embed s • (J * Jᴴ) := by
  intro J
  obtain ⟨P, actual, s, live, h⟩ := S.codePlacement
  refine ⟨P, actual, s, live, ?_⟩
  rw [h, ← S.atomChart_projection a₀]
  rfl

/-- Exactly one original atom fixes the nonzero uniform vector.
Every other atom annihilates that same vector. -/
theorem existsUnique_uniformAtom [Nonempty C] :
    ∃! a₀ : Atom, ∀ a, (D).codeAtom a *ᵥ (1 : C → ℂ) = if a = a₀ then 1 else 0 := by
  let eta : C → ℂ := 1
  let J : Matrix C C ℂ := fun _ _ => 1
  let i₀ : C := Classical.choice ‹Nonempty C›
  let u (a : Atom) : ℂ := ∑ i, (D).codeAtom a i i₀
  have live : eta ≠ 0 := fun zero => one_ne_zero (congrFun zero i₀)
  have fixed : S.expectation *ᵥ entries J = entries J := S.member.1.uniform
  have eigen (a : Atom) : (D).codeAtom a *ᵥ eta = u a • eta := by
    have moved := ((D).codeAtom_commutes_of_expectationFixed J fixed a).eq
    funext i
    have read := congrArg (fun M : Matrix C C ℂ => M i i₀) moved
    change (∑ j, 1 * (D).codeAtom a j i₀) =
      ∑ j, (D).codeAtom a i j * 1 at read
    simpa [Matrix.mulVec, dotProduct, eta, u] using read.symm
  have value (a : Atom) : u a = 0 ∨ u a = 1 := by
    have idempotent : u a • (u a • eta) = u a • eta := by
      calc
        _ = (D).codeAtom a *ᵥ ((D).codeAtom a *ᵥ eta) := by rw [eigen a, Matrix.mulVec_smul, eigen a]
        _ = _ := by rw [Matrix.mulVec_mulVec, (D).codeAtom_mul, ite_eq_left rfl, eigen a]
    have scalar : u a * u a = u a := by
      simpa only [Pi.smul_apply, smul_eq_mul, eta, Pi.one_apply, mul_one] using congrFun idempotent i₀
    have equation : u a * (u a - 1) = 0 := by rw [mul_sub, mul_one, scalar, sub_self]
    exact (mul_eq_zero.mp equation).imp id sub_eq_zero.mp
  obtain ⟨a₀, atA₀⟩ : ∃ a : Atom, u a = 1 := by
    by_contra! none
    have zero (a : Atom) : u a = 0 := (value a).resolve_right (none a)
    have resolve := congrArg (fun M : Matrix C C ℂ => M *ᵥ eta) (D).codeAtom_sum
    simp only [Matrix.sum_mulVec, eigen, zero, zero_smul, Finset.sum_const_zero, Matrix.one_mulVec] at resolve
    exact live resolve.symm
  have line (a : Atom) : (D).codeAtom a *ᵥ eta = if a = a₀ then eta else 0 := by
    by_cases equal : a = a₀
    · subst a
      rw [ite_eq_left rfl, eigen a₀, atA₀, one_smul]
    · have zero : u a = 0 := (value a).resolve_right fun one => by
        have repeated : ((D).codeAtom a * (D).codeAtom a₀) *ᵥ eta = eta := by
          rw [← Matrix.mulVec_mulVec, eigen a₀, atA₀, one_smul, eigen a, one, one_smul]
        rw [(D).codeAtom_mul, ite_eq_right equal, Matrix.zero_mulVec] at repeated
        exact live repeated.symm
      rw [ite_eq_right equal, eigen a, zero, zero_smul]
  refine ⟨a₀, line, fun a atA => ?_⟩
  by_contra different
  have claimed := atA a
  rw [ite_eq_left rfl] at claimed
  have other := line a
  rw [ite_eq_right different] at other
  exact live (claimed.symm.trans other)

end SymPlGH.PlacedUniformCodeModel

namespace SymPlGH.OrdinaryUniformCodeModel

open SymPlGH Matrix
open scoped Matrix Classical

variable {C K : Type} [Fintype C] [DecidableEq C] [Field K]
  {tables : Set (Matrix C C K)} {embed : K →+* ℂ}
  (S : OrdinaryUniformCodeModel tables embed)

/-- The ordinary code atom chart is an isometry. -/
theorem chart_isometry (a₀ : Fin S.split.blockCount) :
    (ordinaryCodeAtomChart S.split a₀)ᴴ * ordinaryCodeAtomChart S.split a₀ = 1 :=
  PlacedUniformCodeModel.chart_isometry S a₀

/-- For every atom there is a rectangular value that embeds as a nonzero multiple of the range
    projection of the atom chart. -/
theorem exists_chartProjection (a₀ : Fin S.split.blockCount) :
    let J := ordinaryCodeAtomChart S.split a₀
    ∃ P : Matrix (Fin 2 → C) (Fin 2 → C) K, IsOrdinaryRectangularValue tables P ∧
      ∃ s : K, s ≠ 0 ∧ P.map embed = embed s • (J * Jᴴ) :=
  PlacedUniformCodeModel.exists_chartProjection S a₀

/-- Exactly one code atom fixes the all-ones vector, and all other code atoms annihilate it. -/
theorem existsUnique_uniformAtom [Nonempty C] :
    ∃! a₀ : Fin S.split.blockCount, ∀ a,
      S.split.codeAtom a *ᵥ (1 : C → ℂ) = if a = a₀ then 1 else 0 :=
  PlacedUniformCodeModel.existsUnique_uniformAtom S

end SymPlGH.OrdinaryUniformCodeModel
