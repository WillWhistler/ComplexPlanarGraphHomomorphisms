module

public import SymPlGH.Problem.CommonMomentFactorProgram
public import PlanarHom.RadialPottsMachinePrimitives
public import PlanarHom.RankOneEvaluationMachine
public import PlanarHom.FixedFieldPolynomialMachines

/-!
# Exact local program for finite residue moment profiles

For fixed residue count, field coefficients and exponential bases, the
local scalar at degree `e` is a finite exponential sum whose coefficient
row is selected by `e % h`. The selector and every row are compiled to
standard polynomial-time machines. These are fixed exact data; this
module does not extract them from a GH matrix.
-/

@[expose] public section

namespace SymPlGH.GHStatement

open PlanarHom.Complexity
open PlanarHom.RadialPotts.Numeric
open scoped BigOperators

variable {K : Type} [Field K] [Algebra ℚ K]
variable {d n : ℕ}

/-- The residue moment profile scalar of a given degree. -/
noncomputable def residueProfileScalar
    (h : ℕ) (hh : 0 < h)
    (a : Fin n → K) (c : Fin h → Fin n → K)
    (degree : ℕ) : K :=
  PlanarHom.RankOneEvaluationMachine.factor a
    (c ⟨degree % h, Nat.mod_lt _ hh⟩) degree

/-- Fixed finite residue data and fixed algebraic bases give an exact
unary-degree polynomial-time program for the local scalar. -/
theorem residueProfileScalar_polytime
    (basis : Module.Basis (Fin d) ℚ K)
    (h : ℕ) (hh : 0 < h)
    (a : Fin n → K) (c : Fin h → Fin n → K) :
    FP BitEncoding.unaryNat (numberFieldEncoding basis)
      (residueProfileScalar h hh a c) := by
  let e := numberFieldEncoding basis
  have hinput : FP BitEncoding.unaryNat BitEncoding.nat id :=
    PlanarHom.UnaryNatConversionMachine.fp_conversion
  have hmod : FP BitEncoding.unaryNat BitEncoding.nat
      (fun degree => degree % h) :=
    fp_mod hinput (fp_const _ _ h)
  have hrow (r : Fin h) : FP BitEncoding.unaryNat e
      (fun degree => if degree % h = r.val then
        PlanarHom.RankOneEvaluationMachine.factor a (c r) degree
      else 0) := by
    have htest : FP BitEncoding.unaryNat BitEncoding.bool
        (fun degree => decide (degree % h = r.val)) :=
      fp_eq hmod (fp_const _ _ r.val)
    exact htest.ite
      (PlanarHom.RankOneEvaluationMachine.fp_factor basis a (c r))
      (fp_const _ _ (0 : K))
  have hsum : FP BitEncoding.unaryNat e
      (fun degree => ∑ r : Fin h,
        if degree % h = r.val then
          PlanarHom.RankOneEvaluationMachine.factor a (c r) degree
        else 0) :=
    PlanarHom.FixedFieldPolynomialMachines.fp_sum basis
      BitEncoding.unaryNat Finset.univ _
      (by intro r _; exact hrow r)
  apply hsum.congr
  intro degree
  let r : Fin h := ⟨degree % h, Nat.mod_lt _ hh⟩
  have hsingle :
      (∑ i : Fin h, if degree % h = i.val then
        PlanarHom.RankOneEvaluationMachine.factor a (c i) degree
        else 0) =
        PlanarHom.RankOneEvaluationMachine.factor a (c r) degree := by
    calc
      _ = if degree % h = r.val then
            PlanarHom.RankOneEvaluationMachine.factor a (c r) degree
          else 0 := by
        apply Finset.sum_eq_single r
        · intro i _ hir
          have hne : degree % h ≠ i.val := by
            intro heq
            exact hir (Fin.ext heq.symm)
          simp [hne]
        · simp
      _ = _ := by simp [r]
  simpa only [residueProfileScalar] using hsingle

end SymPlGH.GHStatement
