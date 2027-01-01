module

public import SymPlGH.Core.Code.CodeDiagramWordMonoidal
public import SymPlGH.Literature.TensorFrobeniusTransport
public import Mathlib.CategoryTheory.Monoidal.Mon

/-!
# The normalized COPY algebra on the code word

The three physical reads are the COPY table, its all-ones unit, and a
basis vacuum. The faithful ordered matrix read gives the algebra,
Frobenius, and vacuum equations on the actual diagram morphisms.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CodeDiagramWord

open CategoryTheory MonoidalCategory
open scoped Matrix

variable {I : Type} (S : CodeDiagramSeed I) [Fintype I] [DecidableEq I]

local notation "G" => generator S
local notation "W" => CodeDiagramWord.mk (S := S)
local notation "K" => CodeWordIndex I
local notation "M" => CodeWordMatrix I
local notation "app" => Fin.append

/-- The normalized multiplication table in the ordered code basis. -/
abbrev CopyRead : Prop :=
  ∀ a b x : K 1, S.mul x (app a b) = if a = x ∧ b = x then 1 else 0

/-- The normalized code unit has every coordinate equal to one. -/
abbrev UnitRead : Prop := ∀ x : K 1, ∀ u : K 0, S.unit x u = 1

/-- The vacuum state is the distinguished single basis vector. -/
abbrev VacuumRead (point : K 1) : Prop :=
  ∀ x : K 1, ∀ u : K 0, S.vacuum x u = if x = point then 1 else 0

variable (copyRead : CopyRead S) (unitRead : UnitRead S)

omit [Fintype I] [DecidableEq I] in
private theorem append_eq {a b : ℕ} (x x' : K a) (y y' : K b) :
    app x y = app x' y' ↔ x = x' ∧ y = y' := by
  change (Fin.appendEquiv a b) (x, y) = (Fin.appendEquiv a b) (x', y') ↔ _
  rw [(Fin.appendEquiv a b).injective.eq_iff, Prod.mk.injEq]

omit [Fintype I] [DecidableEq I] in
theorem triple_append (a b c : K 1) :
    app (app a b) c = app a (app b c) := by
  exact Fin.append_assoc a b c

omit [Fintype I] [DecidableEq I] in
theorem CodeDiagramWordCopyAlgebra.empty_append (a : K 1) (u : K 0) : app u a = a := by
  have eq : u = Fin.elim0 := funext fun i => i.elim0
  subst u
  exact Fin.elim0_append a
open CodeDiagramWordCopyAlgebra

omit [Fintype I] [DecidableEq I] in
theorem CodeDiagramWordCopyAlgebra.append_empty (a : K 1) (u : K 0) : app a u = a := by
  have eq : u = Fin.elim0 := funext fun i => i.elim0
  subst u
  exact Fin.append_elim0 a

omit [Fintype I] in
include copyRead in
private theorem copy_selector (x : K 1) (u : K 2) :
    S.mul x u = if u = app x x then 1 else 0 := by
  obtain ⟨⟨a, b⟩, rfl⟩ := (Fin.appendEquiv 1 1).surjective u
  change S.mul x (app a b) = (if app a b = app x x then 1 else 0)
  rw [copyRead a b x]
  simp only [append_eq]

include copyRead in
theorem mul_copy_apply {J : Type*} (R : Matrix (K 2) J ℂ)
    (x : K 1) (j : J) : (S.mul * R) x j = R (app x x) j := by
  simp [Matrix.mul_apply, copy_selector S copyRead, ite_mul]

/-- The actual multiplication and unit form a monoid object on the
single code word. -/
@[instance_reducible]
def copyMonObj (copyRead : CopyRead S) (unitRead : UnitRead S) : MonObj G where
  one := unit S
  mul := mul S
  one_mul := by
    apply matrixRead_injective S _ _
    change S.mul * codeWordKronecker S.unit (1 : M 1 1) = (1 : M 1 1)
    ext x a
    calc
      _ = codeWordKronecker S.unit (1 : M 1 1) (app x x) a := mul_copy_apply S copyRead _ _ _
      _ = _ := by
        conv_lhs => rw [← empty_append a (Fin.elim0 : K 0), codeWordKronecker_append]
        rw [unitRead, one_mul]
  mul_one := by
    apply matrixRead_injective S _ _
    change S.mul * codeWordKronecker (1 : M 1 1) S.unit = (1 : M 1 1)
    ext x a
    calc
      _ = codeWordKronecker (1 : M 1 1) S.unit (app x x) a := mul_copy_apply S copyRead _ _ _
      _ = _ := by
        conv_lhs => rw [← append_empty a (Fin.elim0 : K 0), codeWordKronecker_append]
        rw [unitRead, mul_one]
  mul_assoc := by
    apply matrixRead_injective S _ _
    change S.mul * codeWordKronecker S.mul (1 : M 1 1) =
      (S.mul * codeWordKronecker (1 : M 1 1) S.mul) * (1 : M 3 3)
    rw [Matrix.mul_one]
    ext x inp
    obtain ⟨⟨u, c⟩, rfl⟩ := (Fin.appendEquiv 2 1).surjective inp
    obtain ⟨⟨a, b⟩, rfl⟩ := (Fin.appendEquiv 1 1).surjective u
    let abc : K 3 := app (app a b) c
    change (S.mul * codeWordKronecker S.mul (1 : M 1 1)) x abc =
      (S.mul * codeWordKronecker (1 : M 1 1) S.mul) x abc
    rw [mul_copy_apply S copyRead, mul_copy_apply S copyRead]
    have left_input : abc = app (app a b) c := rfl
    have right_input : abc = app a (app b c) := triple_append a b c
    conv_lhs => rw [left_input, codeWordKronecker_append]
    conv_rhs => rw [right_input, codeWordKronecker_append]
    rw [copyRead a b x, copyRead b c x]
    simp only [Matrix.one_apply]
    by_cases ha : a = x <;> by_cases hb : b = x <;> by_cases hc : c = x <;>
      simp [ha, hb, hc, eq_comm] <;> (first | exact Ne.symm ha | exact Ne.symm hc)

end SymPlGH.CodeDiagramWord
