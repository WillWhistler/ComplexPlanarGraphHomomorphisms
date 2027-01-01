module

public import SymPlGH.Problem.Ordinary.OrdinaryCodeExchange
public import SymPlGH.Core.Code.CodeDiagramCoordinateFilters

/-!
# The ordinary literal code generators in one atom chart

The original Hadamard palette places the normalized product,
unit, selected vacuum and supported paired exchange. Every
generator carries its actual numbered graph table and scalar.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open SymPlGH CopyPartition
open SymPlGH.TwoSorted (codePairInclusion codePairInclusion_one)
open scoped Matrix Classical Kronecker

variable {C K I : Type} [Fintype C] [Field K] [Fintype I] [DecidableEq I]

/-- A normalized code matrix on the original two-slot chart at
both ends, including two slots for every successive code wire. -/
abbrev OrdinaryCodePlaced (tables : Set (Matrix C C K)) (embed : K →+* ℂ)
    (J : Matrix (Fin 2 → C) I ℂ) {a b : ℕ} (F : CodeWordMatrix I a b) :=
  OrdinaryScaledPlacement tables embed (codePairInclusion J b * F * (codePairInclusion J a)ᴴ)

/-- The actual ordinary graph representatives of the literal
generators, in the same isometric atom chart. -/
structure OrdinaryCodeDiagramPlacement (tables : Set (Matrix C C K)) (embed : K →+* ℂ)
    (J : Matrix (Fin 2 → C) I ℂ) (S : CodeDiagramSeed I) where
  isometric : Jᴴ * J = 1
  projector : OrdinaryCodePlaced tables embed J (1 : CodeWordMatrix I 1 1)
  mul : OrdinaryCodePlaced tables embed J S.mul
  unit : OrdinaryCodePlaced tables embed J S.unit
  vacuum : OrdinaryCodePlaced tables embed J S.vacuum
  exchange : OrdinaryCodePlaced tables embed J S.exchange

variable [DecidableEq C]

local notation "Pair" => C × C
local notation "Wire" => Matrix (Fin 1 → C) (Fin 1 → C) ℂ

namespace OrdinaryUniformCodeModel

variable [Nonempty C] {tables : Set (Matrix C C K)} {embed : K →+* ℂ}
  (D : OrdinaryUniformCodeModel tables embed)

local notation "Atom" => Fin D.split.blockCount
local notation "J[" a "]" => ordinaryCodeAtomChart D.split a

end OrdinaryUniformCodeModel

omit [Fintype C] [Field K] in
/-- The distinguished ordinary code tables, with the exchange
in its read order rather than any prespecified swap table. -/
def ordinaryCodeSeed (point : I) (exchange : Matrix (I × I) (I × I) ℂ) : CodeDiagramSeed I :=
  { coordinateCopySeed point with
    exchange := exchange.submatrix (finTwoArrowEquiv I) (finTwoArrowEquiv I) }

omit [Fintype I] [DecidableEq I] in
private theorem oneWord_eq {a b : CodeWordIndex I 1} : a = b ↔ a 0 = b 0 :=
  (Equiv.funUnique (Fin 1) I).injective.eq_iff.symm

/-- The ordinary code seed reads the COPY. -/
theorem ordinaryCodeSeed_copyRead (point : I) (exchange : Matrix (I × I) _ ℂ) :
    CodeDiagramWord.CopyRead (ordinaryCodeSeed point exchange) := by
  intro a b x
  change (if a 0 = b 0 ∧ x 0 = a 0 then (1 : ℂ) else 0) =
    if a = x ∧ b = x then 1 else 0
  simp only [oneWord_eq]
  apply if_congr ?_ rfl rfl
  constructor
  · rintro ⟨same, fix⟩
    exact ⟨fix.symm, (fix.trans same).symm⟩
  · rintro ⟨left, right⟩
    exact ⟨left.trans right.symm, left.symm⟩

/-- The ordinary code seed reads the unit. -/
theorem ordinaryCodeSeed_unitRead (point : I) (exchange : Matrix (I × I) _ ℂ) :
    CodeDiagramWord.UnitRead (ordinaryCodeSeed point exchange) := by
  intro x u
  rfl

/-- The ordinary code seed reads the vacuum. -/
theorem ordinaryCodeSeed_vacuumRead (point : I) (exchange : Matrix (I × I) _ ℂ) :
    CodeDiagramWord.VacuumRead (ordinaryCodeSeed point exchange) (fun _ => point) := by
  intro x u
  change (if x 0 = point then (1 : ℂ) else 0) = if x = (fun _ => point) then 1 else 0
  simp only [oneWord_eq]

end SymPlGH
