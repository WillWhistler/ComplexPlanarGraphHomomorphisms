module

public import SymPlGH.Statement.LinearFactorCoefficientSize
public import SymPlGH.Statement.FieldListSumProgram
public import Mathlib.Tactic

/-!
# Finite coefficient rows for linear-factor products

The polynomial coefficient recurrence is expressed as an ordinary list
operation. One new node produces a new constant coefficient and then one
successor coefficient for each old row entry. The row length is exactly
one more than the number of processed nodes.
-/

@[expose] public section

namespace SymPlGH.Statement

open scoped Classical
open Polynomial
open SymPlGH.Complexity.Structured

/-- Coefficients of a product of linear factors, from degree zero up to
its maximum possible degree. -/
noncomputable def Presentation.linearFactorCoefficientRow {d : ℕ}
    (P : Presentation d) (nodes : List P.K) : List P.K :=
  List.ofFn fun k : Fin (nodes.length + 1) =>
    (P.linearFactorProduct nodes).coeff k.val

/-- The coefficient row of a product of linear factors has one more entry than there are nodes. -/
@[simp] theorem Presentation.linearFactorCoefficientRow_length {d : ℕ}
    (P : Presentation d) (nodes : List P.K) :
    (P.linearFactorCoefficientRow nodes).length =
      nodes.length + 1 := by
  simp [Presentation.linearFactorCoefficientRow]

/-- The one-node coefficient update on an arbitrary finite row.
An absent next entry is read as zero. -/
def linearFactorCoefficientStep {K : Type*} [Ring K]
    (node : K) (row : List K) : List K :=
  (0 - node * row[0]?.getD 0) ::
    row.mapIdx (fun k entry =>
      entry - node * row[k + 1]?.getD 0)

/-- One multiplication step adds one coefficient. -/
@[simp] theorem linearFactorCoefficientStep_length
    {K : Type*} [Ring K] (node : K) (row : List K) :
    (linearFactorCoefficientStep node row).length =
      row.length + 1 := by
  simp [linearFactorCoefficientStep]

/-- One list update computes exactly the coefficient row of the
extended linear-factor product. -/
theorem Presentation.linearFactorCoefficientStep_row {d : ℕ}
    (P : Presentation d) (node : P.K) (nodes : List P.K) :
    linearFactorCoefficientStep node
        (P.linearFactorCoefficientRow nodes) =
      P.linearFactorCoefficientRow (node :: nodes) := by
  let p := P.linearFactorProduct nodes
  let old := P.linearFactorCoefficientRow nodes
  have hget (k : ℕ) (hk : k < nodes.length + 1) :
      old[k]?.getD 0 = p.coeff k := by
    change (List.ofFn (fun i : Fin (nodes.length + 1) =>
      p.coeff i.val))[k]?.getD 0 = p.coeff k
    rw [List.getElem?_eq_getElem (by simpa using hk)]
    simp only [List.getElem_ofFn, Option.getD_some]
  have hlast :
      old[nodes.length + 1]?.getD 0 =
        p.coeff (nodes.length + 1) := by
    have hleft : old[nodes.length + 1]?.getD 0 = 0 := by
      simp [old]
    rw [hleft]
    exact (P.linearFactorProduct_coeff_eq_zero
      nodes (nodes.length + 1) (by omega)).symm
  have hnext (k : Fin (nodes.length + 1)) :
      old[k.val + 1]?.getD 0 = p.coeff (k.val + 1) := by
    by_cases hk : k.val + 1 < nodes.length + 1
    · exact hget (k.val + 1) hk
    · have heq : k.val + 1 = nodes.length + 1 := by
        have hk' := k.isLt
        omega
      simpa only [heq] using hlast
  unfold linearFactorCoefficientStep
  rw [List.mapIdx_eq_ofFn]
  change
    (0 - node * old[0]?.getD 0) ::
      List.ofFn (fun k : Fin old.length =>
        old.get k - node * old[k.val + 1]?.getD 0) =
      P.linearFactorCoefficientRow (node :: nodes)
  have hlen : old.length = nodes.length + 1 :=
    P.linearFactorCoefficientRow_length nodes
  simp only [old, Presentation.linearFactorCoefficientRow,
    List.length_ofFn] at ⊢
  conv_rhs => rw [List.ofFn_succ]
  congr 1
  · simp only [List.getElem?_ofFn, zero_sub]
    rw [show P.linearFactorProduct (node :: nodes) =
        (X - C node) * p by rfl]
    simp [sub_mul, p]
  · apply List.ofFn_inj.mpr
    funext k
    simp only [List.get_ofFn]
    have hkNext := hnext k
    change p.coeff k.val -
        node * (P.linearFactorCoefficientRow nodes)[k.val + 1]?.getD 0 =
      ((X - C node) * p).coeff (k.val + 1)
    rw [hkNext, Polynomial.coeff_X_sub_C_mul]

end SymPlGH.Statement
