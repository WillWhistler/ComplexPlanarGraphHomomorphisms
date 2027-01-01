module

public import SymPlGH.Bridge.BooleanCSPCaiFuOrdered.BooleanCSPCaiFuOrderedGraphMatchgateLowArity
public import SymPlGH.Algorithm.Pfaffian.FinFour
public import SymPlGH.Core.GaussianBorderedChart
public import SymPlGH.Algorithm.Pfaffian.PivotClearClosedForm
public import SymPlGH.Algorithm.Pfaffian.BlockDiagonalProduct
public import SymPlGH.Algorithm.Pfaffian.GeneralRowAddition
/-!
# Complete ordered ternary parity-to-bordered-chart conversion

At three Boolean ports, every parity-supported table is a pure
spinor, including zero-vacuum and top-only cases. The first
nontrivial matchgate identities arise at four ports. We retain the
literal port order and use the checked ordered Pfaffian signs of the
one- and two-auxiliary coefficient lemmas.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Core.CaiFu
open SymPlGH.Core.Gaussian
open SymPlGH.Algorithm.Pfaffian
open scoped Classical BigOperators

/-- The ordered skew matrix with the three pair coordinates. -/
def ternarySkew {K : Type} [Field K]
    (q01 q02 q12 : K) : Matrix (Fin 3) (Fin 3) K :=
  fun i j =>
    (![![0,q01,q02],![-q01,0,q12],![-q02,-q12,0]] i) j

@[simp] theorem ternarySkew_zero_one
    {K : Type} [Field K] (q01 q02 q12 : K) :
    ternarySkew q01 q02 q12 0 1 = q01 := by
  simp [ternarySkew]

@[simp] theorem ternarySkew_zero_two
    {K : Type} [Field K] (q01 q02 q12 : K) :
    ternarySkew q01 q02 q12 0 2 = q02 := by
  simp [ternarySkew]

@[simp] theorem ternarySkew_one_two
    {K : Type} [Field K] (q01 q02 q12 : K) :
    ternarySkew q01 q02 q12 1 2 = q12 := by
  simp [ternarySkew]

/-- The zero-auxiliary coefficient of any ordered occupied pair is
the scalar times its skew entry. -/
theorem borderedGaussianCoefficient_zeroAux_pair
    {K : Type} [Field K] [CharZero K] {n : ℕ}
    (scalar : K)
    (Q : Matrix (Fin n) (Fin n) K)
    (hQ : ∀ a b, Q b a = -Q a b)
    (i j : Fin n) (hij : i < j) :
    borderedGaussianCoefficient scalar Q
      (fun (_ : Fin n) (aux : Fin 0) => aux.elim0)
      ({i,j} : Finset (Fin n)) = scalar * Q i j := by
  rw [borderedGaussianCoefficient_zeroAux_eq_regular]
  let support : Finset (Fin n) := {i,j}
  have hcard : support.card = 2 := by
    simp [support, hij.ne]
  have hmem0 :
      support.orderEmbOfFin hcard 0 = i ∨
      support.orderEmbOfFin hcard 0 = j := by
    have hmem := Finset.orderEmbOfFin_mem support hcard (0 : Fin 2)
    simpa only [support, Finset.mem_insert,
      Finset.mem_singleton] using hmem
  have hmem1 :
      support.orderEmbOfFin hcard 1 = i ∨
      support.orderEmbOfFin hcard 1 = j := by
    have hmem := Finset.orderEmbOfFin_mem support hcard (1 : Fin 2)
    simpa only [support, Finset.mem_insert,
      Finset.mem_singleton] using hmem
  have hlt : support.orderEmbOfFin hcard 0 <
      support.orderEmbOfFin hcard 1 :=
    (support.orderEmbOfFin hcard).strictMono (by decide)
  have h0 : support.orderEmbOfFin hcard 0 = i := by omega
  have h1 : support.orderEmbOfFin hcard 1 = j := by omega
  have hpf := pfaffian_fin_two
    (fun a b : Fin 2 =>
      occupiedQuadratic Q support
        (Fin.cast hcard.symm a)
        (Fin.cast hcard.symm b))
    (by
      intro a b
      exact occupiedQuadratic_skew Q hQ support
        (Fin.cast hcard.symm a)
        (Fin.cast hcard.symm b))
  rw [pfaffian_fin_cast hcard] at hpf
  have hcast (a : Fin 2) :
      support.orderEmbOfFin rfl (Fin.cast hcard.symm a) =
        support.orderEmbOfFin hcard a := by
    rw [Finset.orderEmbOfFin_apply,
      Finset.orderEmbOfFin_apply]
    simp
  change pfaffian (occupiedQuadratic Q support) =
    Q (support.orderEmbOfFin rfl (Fin.cast hcard.symm 0))
      (support.orderEmbOfFin rfl (Fin.cast hcard.symm 1)) at hpf
  rw [hcast 0, hcast 1, h0, h1] at hpf
  have heven : support.card % 2 ≠ 1 := by omega
  change (if support.card % 2 = 1 then 0
    else scalar * pfaffian (occupiedQuadratic Q support)) =
    scalar * Q i j
  simp [heven, hpf]

end SymPlGH.Bridge
