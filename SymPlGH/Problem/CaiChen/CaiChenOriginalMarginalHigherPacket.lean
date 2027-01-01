module

public import SymPlGH.Problem.CaiChen.CaiChenSuppliedRayClassLabelOracle
public import SymPlGH.Problem.CaiChen.CaiChenOriginalMarginalUnaryRayFrame
public import SymPlGH.Problem.CaiChen.CaiChenLocalHigherRowPacket
public import SymPlGH.Problem.Nonplanar.NonplanarCSPMarginalTypedRayRegistry

/-!
# Higher original-marginal row packet from a physical ray table

The row packet uses the complete physical table already supplied at
this marginal split. Its class name is the costed first-ray index on
supported rows and `none` on zero rows. Every selected nonzero row is
a nonzero scalar multiple of its physical representative. No lower
marginal or lower frame enters this construction.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- A full-width coordinate view of the physical representative at
a numeric class name. Names absent from the table read the zero row. -/
noncomputable def physicalRayVector
    {d : ℕ} (P : Presentation d)
    (rows : List (List P.K)) (classId colour : Fin d) : P.K :=
  (rows.getD classId.val (List.replicate d 0)).getD
    colour.val 0

/-- A complete physical table stores full-width rows. The padded
coordinate view reproduces its selected physical row exactly. -/
theorem physicalRayVector_ofFn_source
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (source : OriginalRaySource P L)
    (classId : Fin d) :
    List.ofFn (physicalRayVector P source.val.2 classId) =
      source.val.2.getD classId.val
        (List.replicate d 0) := by
  obtain ⟨representatives, hphysical, _, _⟩ :=
    source.property
  rw [hphysical]
  change List.ofFn (fun colour : Fin d =>
      ((representatives.map List.ofFn).getD classId.val
        (List.replicate d 0)).getD colour.val 0) =
    (representatives.map List.ofFn).getD classId.val
      (List.replicate d 0)
  by_cases hindex : classId.val < representatives.length
  · have hmap : classId.val <
        (representatives.map List.ofFn).length := by
      simpa using hindex
    rw [List.getD_eq_getElem
      (representatives.map List.ofFn)
      (List.replicate d 0) hmap]
    simp
  · have hmap :
        (representatives.map List.ofFn).length ≤
          classId.val := by
      simpa using Nat.le_of_not_gt hindex
    rw [List.getD_eq_default
      (representatives.map List.ofFn)
      (List.replicate d 0) hmap]
    simp [List.ofFn_const]

end SymPlGH.Problem.CaiChen
