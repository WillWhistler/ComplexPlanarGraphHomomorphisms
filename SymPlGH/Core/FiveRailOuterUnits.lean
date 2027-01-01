module

public import SymPlGH.Core.FiveRailNestedCup
public import SymPlGH.Core.FiveRailExchangeLaws

/-!
# Insert or close the two exterior unit rails

The unit maps leave the host and the other pair of probes
in order. The unit and counit flips say exactly how these
maps pass the two exterior crossings.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open scoped Matrix Classical Kronecker

variable {P Q X : Type*} [DecidableEq P] [DecidableEq Q] [DecidableEq X]

/-- Append the two unit vectors to the original three strands. -/
def fiveRailUnitInput : Matrix (FiveRail P Q X) ((P×Q)×X) ℂ :=
  Matrix.of fun a b => if (a.1,a.2.1) = b then 1 else 0

/-- Close the first two probe labels with their counits. -/
def fiveRailUnitOutput : Matrix (X×(Q×P)) (FiveRail P Q X) ℂ :=
  Matrix.of fun a b => if a = b.2 then 1 else 0

variable [Fintype P] [Fintype Q] [Fintype X]

/-- Inserting the exterior units sums the last pair of columns. -/
theorem mul_fiveRailUnitInput_apply {Y : Type*} (M : Matrix Y (FiveRail P Q X) ℂ)
    (a : Y) (b : (P×Q)×X) :
    (M * fiveRailUnitInput (P := P) (Q := Q) (X := X)) a b = ∑ t : Q×P, M a (b.1,(b.2,t)) := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_eq_single b.1]
  · rw [Fintype.sum_prod_type,Finset.sum_eq_single b.2]
    · simp [fiveRailUnitInput]
    · intro x _ off
      have different : (b.1,x) ≠ b := fun same => off (congrArg Prod.snd same)
      simp [fiveRailUnitInput,different]
    · simp
  · intro p _ off
    apply Finset.sum_eq_zero
    rintro ⟨x,t⟩ _
    have different : (p,x) ≠ b := fun same => off (congrArg Prod.fst same)
    simp [fiveRailUnitInput,different]
  · simp

/-- The two exterior counits sum the first pair of rows. -/
theorem fiveRailUnitOutput_mul_apply {Y : Type*} (M : Matrix (FiveRail P Q X) Y ℂ)
    (a : X×(Q×P)) (b : Y) :
    (fiveRailUnitOutput (P := P) (Q := Q) (X := X) * M) a b = ∑ t : P×Q, M (t,a) b := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.sum_eq_single a]
  · simp [fiveRailUnitOutput]
  · intro v _ off
    simp [fiveRailUnitOutput,Ne.symm off]
  · simp

/-- Viewed before an exterior input, a rectangular operator
reads the original three labels. -/
theorem fiveRailUnitInput_mul_apply {Y : Type*} (M : Matrix ((P×Q)×X) Y ℂ)
    (a : FiveRail P Q X) (b : Y) :
    (fiveRailUnitInput (P := P) (Q := Q) (X := X) * M) a b = M (a.1,a.2.1) b := by
  rw [Matrix.mul_apply,Finset.sum_eq_single (a.1,a.2.1)]
  · simp [fiveRailUnitInput]
  · intro u _ off
    simp [fiveRailUnitInput,Ne.symm off]
  · simp

/-- Viewed after an exterior output, a rectangular operator
reads the untouched final three labels. -/
theorem mul_fiveRailUnitOutput_apply {Y : Type*} (M : Matrix Y (X×(Q×P)) ℂ)
    (a : Y) (b : FiveRail P Q X) :
    (M * fiveRailUnitOutput (P := P) (Q := Q) (X := X)) a b = M a b.2 := by
  rw [Matrix.mul_apply,Finset.sum_eq_single b.2]
  · simp [fiveRailUnitOutput]
  · intro t _ off
    simp [fiveRailUnitOutput,off]
  · simp

/-- Passing the exterior input units leaves only the crossing
of the two initial probe labels. -/
theorem fiveRailSwitch_mul_unitInput (C : Matrix (Q×P) (P×Q) ℂ)
    (unit : ProbeExchangeUnits C)
    (reflect : ∀ (p : Q×P) (q : P×Q), C p q = C q.swap p.swap) :
    (fiveRailSwitch (X := X) C) * fiveRailUnitInput (P := P) (Q := Q) (X := X) =
      fiveRailUnitInput (P := Q) (Q := P) (X := X) * (C ⊗ₖ (1 : Matrix X X ℂ)) := by
  ext ⟨q,x,r⟩ ⟨p,y⟩
  rw [mul_fiveRailUnitInput_apply,fiveRailUnitInput_mul_apply]
  simp only [fiveRailSwitch,Matrix.kronecker_apply,← Finset.mul_sum,
    (unit.adjoint reflect).sum_input,mul_one]

/-- Closing the exterior output leaves only the adjoint crossing
of the final probe labels. -/
theorem fiveRailUnitOutput_mul_switch (C : Matrix (Q×P) (P×Q) ℂ)
    (unit : ProbeExchangeUnits C)
    (reflect : ∀ (p : Q×P) (q : P×Q), C p q = C q.swap p.swap) :
    fiveRailUnitOutput (P := Q) (Q := P) (X := X) * (fiveRailSwitch (X := X) C) =
      ((1 : Matrix X X ℂ) ⊗ₖ Cᴴ) * fiveRailUnitOutput (P := P) (Q := Q) (X := X) := by
  ext ⟨x,r⟩ ⟨p,y,s⟩
  rw [fiveRailUnitOutput_mul_apply,mul_fiveRailUnitOutput_apply]
  simp only [fiveRailSwitch,Matrix.kronecker_apply,← Finset.sum_mul,
    unit.sum_output reflect,one_mul]

end SymPlGH.CopyPartition
