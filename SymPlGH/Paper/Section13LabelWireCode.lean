module

public import SymPlGH.Problem.SupportedFineUniformCode
public import SymPlGH.Core.SplitExpectationCodeAtoms

@[expose] public section

attribute [local simp] Function.swap

/-!
# The labels of a label wire: transpose and the atom of the vector `1`

For a label wire on a single leg of the degree class `0` whose basis vectors are real functions
(an isometric real chart `J`), the library gives the least realisable expectation `E` on the
matrices of the wire, with a split model of multiplicity one and one block size, and the realisable
projection onto the commutant (`exists_supportedFineUniformCode`).

This file adds the two remaining clauses of the theorem on the labels of a wire for the label wire:
`E` is equal to its transpose, and exactly one minimal projection of the commutant of its range
fixes the vector `1` of the equality structure, the others killing it
(`exists_supportedFineUniformCode_labels`). The second clause holds for every split model of an
expectation that fixes the all-ones matrix (`SplitExpectationModel.existsUnique_atom_fixing_ones`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.SplitExpectationModel

open Matrix
open SymPlGH.ChannelProjection (entries)
open scoped Matrix Classical

variable {I : Type*} [Fintype I] [DecidableEq I] {T : Matrix (I × I) (I × I) ℂ}
  (D : SplitExpectationModel I T)

/-- **Exactly one atom fixes the vector `1`.** If the expectation of a split model fixes the
all-ones matrix, then exactly one of the minimal projections of the commutant of its range fixes
the all-ones vector, and every other one kills it. -/
theorem existsUnique_atom_fixing_ones [Nonempty I] (uniform : T *ᵥ (fun _ => 1) = fun _ => 1) :
    ∃! a₀ : Fin D.blockCount, ∀ a, D.codeAtom a *ᵥ (1 : I → ℂ) = if a = a₀ then 1 else 0 := by
  let eta : I → ℂ := 1
  let K : Matrix I I ℂ := fun _ _ => 1
  let i₀ : I := Classical.choice ‹Nonempty I›
  let u (a : Fin D.blockCount) : ℂ := ∑ i, D.codeAtom a i i₀
  have live : eta ≠ 0 := fun zero => one_ne_zero (congrFun zero i₀)
  have fixed : T *ᵥ entries K = entries K := uniform
  have eigen (a : Fin D.blockCount) : D.codeAtom a *ᵥ eta = u a • eta := by
    have moved := (D.codeAtom_commutes_of_expectationFixed K fixed a).eq
    funext i
    have read := congrArg (fun M : Matrix I I ℂ => M i i₀) moved
    change (∑ j, 1 * D.codeAtom a j i₀) = ∑ j, D.codeAtom a i j * 1 at read
    simpa [Matrix.mulVec, dotProduct, eta, u] using read.symm
  have value (a : Fin D.blockCount) : u a = 0 ∨ u a = 1 := by
    have idempotent : u a • (u a • eta) = u a • eta := by
      calc
        _ = D.codeAtom a *ᵥ (D.codeAtom a *ᵥ eta) := by rw [eigen a, Matrix.mulVec_smul, eigen a]
        _ = _ := by rw [Matrix.mulVec_mulVec, D.codeAtom_mul, ite_eq_left rfl, eigen a]
    have scalar : u a * u a = u a := by
      simpa only [Pi.smul_apply, smul_eq_mul, eta, Pi.one_apply, mul_one] using
        congrFun idempotent i₀
    have equation : u a * (u a - 1) = 0 := by rw [mul_sub, mul_one, scalar, sub_self]
    exact (mul_eq_zero.mp equation).imp id sub_eq_zero.mp
  obtain ⟨a₀, atA₀⟩ : ∃ a : Fin D.blockCount, u a = 1 := by
    by_contra! none
    have zero (a : Fin D.blockCount) : u a = 0 := (value a).resolve_right (none a)
    have resolve := congrArg (fun M : Matrix I I ℂ => M *ᵥ eta) D.codeAtom_sum
    simp only [Matrix.sum_mulVec, eigen, zero, zero_smul, Finset.sum_const_zero,
      Matrix.one_mulVec] at resolve
    exact live resolve.symm
  have line (a : Fin D.blockCount) : D.codeAtom a *ᵥ eta = if a = a₀ then eta else 0 := by
    by_cases equal : a = a₀
    · subst a
      rw [ite_eq_left rfl, eigen a₀, atA₀, one_smul]
    · have zero : u a = 0 := (value a).resolve_right fun one => by
        have repeated : (D.codeAtom a * D.codeAtom a₀) *ᵥ eta = eta := by
          rw [← Matrix.mulVec_mulVec, eigen a₀, atA₀, one_smul, eigen a, one, one_smul]
        rw [D.codeAtom_mul, ite_eq_right equal, Matrix.zero_mulVec] at repeated
        exact live repeated.symm
      rw [ite_eq_right equal, eigen a, zero, zero_smul]
  refine ⟨a₀, line, fun a atA => ?_⟩
  by_contra different
  have claimed := atA a
  rw [ite_eq_left rfl] at claimed
  have other := line a
  rw [ite_eq_right different] at other
  exact live (claimed.symm.trans other)

end SymPlGH.SplitExpectationModel

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.CopyPartition Matrix SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I : Type} [Fintype I] [DecidableEq I] {side : Bool}
  (J : Matrix (Fin 1 → Fin l ⊕ Fin r) I ℂ)

local notation "pair" => (orderedProductChart J J)
local notation "word" => neutralChannelWord side
local notation "bank" => R.currentCodeMapBank word word 0 0 pair pair

/-- **The labels of a label wire.** Let the label wire be given by an isometric chart `J` on a
single leg of the degree class `0` whose basis vectors are real functions, suppose finitely many
lines at the boundary of four legs of the wire, and suppose a realisable expectation exists. Then
there is a least realisable expectation `E` (`E * A = E = A * E` for every other one); it is equal
to its transpose; in split coordinates its range is a direct sum of full matrix algebras with
multiplicity one and one block size; the projection onto the commutant of its range is realisable;
and exactly one minimal projection of that commutant fixes the vector `1` of the equality structure,
every other one killing it. -/
theorem exists_supportedFineUniformCode_labels (iso : Jᴴ * J = 1)
    (inhabited : Nonempty I) (real : ∀ x u, star (J x u) = J x u)
    (finite : (ResidueBoundaryGadget.rays R (operatorContour word word)).Finite)
    (seed : ∃ A, SupportedAnchoredExpectation (I := I) R word 0 pair A) :
    ∃ E, SupportedAnchoredExpectation (I := I) R word 0 pair E ∧
      (∀ A, SupportedAnchoredExpectation (I := I) R word 0 pair A → E * A = E ∧ A * E = E) ∧
      Eᵀ = E ∧
      ∃ D : SplitExpectationModel I E,
        (∀ a, D.multiplicity a = 1) ∧ (∀ a b, D.size a = D.size b) ∧ D.commutantChannel ∈ bank ∧
        ∃! a₀ : Fin D.blockCount, ∀ a, D.codeAtom a *ᵥ (1 : I → ℂ) = if a = a₀ then 1 else 0 := by
  obtain ⟨E, actual, common, D, one, size, placed⟩ :=
    exists_supportedFineUniformCode J iso inhabited real finite seed
  have realE := SupportedAnchoredExpectation.real_of_common J real actual
    (fun A hA => (common A hA).1)
  have transpose : Eᵀ = E := by
    ext i j
    calc Eᵀ i j = star (E i j) := by
          simpa only [Matrix.transpose_apply, Matrix.conjTranspose_apply] using
            (congrFun (congrFun actual.hermitian.eq j) i).symm
      _ = E i j := congrFun (congrFun realE i) j
  have := inhabited
  exact ⟨E, actual, common, transpose, D, one, size, placed,
    D.existsUnique_atom_fixing_ones actual.uniform⟩

end SymPlGH.TwoSorted
