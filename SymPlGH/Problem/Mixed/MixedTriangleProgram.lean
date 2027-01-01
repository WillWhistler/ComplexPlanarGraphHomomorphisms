module

public import SymPlGH.Problem.Mixed.MixedTriangleCode
public import PlanarHom.ListFlattenMachines
public import PlanarHom.ListMapMachines
public import PlanarHom.ListMutationMachines

/-!
# Polynomial-time writer for cyclic triangle instances

The writer copies the unary vertex count and the original binary
list. A finite label lookup supplies each side label, and each
triangle expands to three explicitly encoded edges.
-/

@[expose] public section

namespace SymPlGH.MixedTriangles.Code

open PlanarHom.Complexity PlanarHom.Complexity.PairProjectionMachines
open PlanarHom.ListMutationMachines

private theorem fp_trianglePortIndex (i : Fin 3) :
    FP triangleWordEncoding BitEncoding.nat (fun term => trianglePortIndex term i) := by
  let n := BitEncoding.nat
  let tail := fp_snd n edgeWordEncoding
  fin_cases i
  · exact fp_fst n edgeWordEncoding
  · exact tail.comp (fp_fst n (n.prod n))
  · exact tail.comp ((fp_snd n (n.prod n)).comp (fp_fst n n))

private theorem fp_triangleLabel : FP triangleWordEncoding BitEncoding.nat triangleLabel := by
  let n := BitEncoding.nat
  exact (fp_snd n edgeWordEncoding).comp ((fp_snd n (n.prod n)).comp (fp_snd n n))

variable {b t : ℕ} (labels : Fin t → Fin 3 → Fin b)

private theorem fp_expandedSide (i : Fin 3) :
    FP triangleWordEncoding edgeWordEncoding (fun term => expandedSide labels term i) :=
  (fp_trianglePortIndex i).pair ((fp_trianglePortIndex (finRotate 3 i)).pair
    (fp_triangleLabel.comp (PlanarHom.FiniteLabelLookupMachines.fp_lookup (sideTable labels i))))

private theorem fp_expandedWord :
    FP triangleWordEncoding edgeWordEncoding.list (expandedWord labels) := by
  let empty := fp_const triangleWordEncoding edgeWordEncoding.list ([] : List EdgeWord)
  have last := ((fp_expandedSide labels 2).pair empty).comp (fp_cons edgeWordEncoding)
  have tail := ((fp_expandedSide labels 1).pair last).comp (fp_cons edgeWordEncoding)
  exact (((fp_expandedSide labels 0).pair tail).comp (fp_cons edgeWordEncoding)).congr
    (by intro term; rfl)

/-- There is one fixed polynomial-time TM2 writer for every
fixed family of triangle label words. -/
theorem fp_expand : FP encoding MixedCode.encoding (expand labels) := by
  let n := BitEncoding.unaryNat
  let fields := edgeWordEncoding.list.prod triangleWordEncoding.list
  let payload (g : Code) := (g.vertices,g.binary,g.triangles)
  have vertices : FP encoding n Code.vertices :=
    (fp_fst n fields).transportInput payload (fun _ => rfl)
  have binary : FP encoding edgeWordEncoding.list Code.binary :=
    ((fp_snd n fields).comp (fp_fst edgeWordEncoding.list triangleWordEncoding.list)).transportInput
      payload (fun _ => rfl)
  have triangles : FP encoding triangleWordEncoding.list Code.triangles :=
    ((fp_snd n fields).comp (fp_snd edgeWordEncoding.list triangleWordEncoding.list)).transportInput
      payload (fun _ => rfl)
  have last := triangles.comp (PlanarHom.ListMapMachines.fp_map
    triangleWordEncoding edgeWordEncoding.list (expandedWord labels) (fp_expandedWord labels))
  have expanded := last.comp (PlanarHom.ListFlattenMachines.fp_flatten edgeWordEncoding)
  have edges := (binary.pair expanded).comp (fp_append edgeWordEncoding)
  exact (vertices.pair (edges.pair (fp_const encoding (BitEncoding.nat.prod BitEncoding.nat).list
    ([] : List (ℕ × ℕ))))).transportOutput (fun _ => rfl)

end SymPlGH.MixedTriangles.Code
