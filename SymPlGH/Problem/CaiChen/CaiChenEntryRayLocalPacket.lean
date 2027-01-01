module

public import SymPlGH.Problem.CaiChen.CaiChenEntryRayClassFrame
public import SymPlGH.Problem.CaiChen.CaiChenOriginalMarginalHigherPacket
public import SymPlGH.Problem.CaiChenSplit.CaiChenSplitLocalSelectedRepresentative

/-!
# Exact row packets of a certified entry table

An occupied numeric class reads the physical representative in its
slot. The row writer and the certified comparison recover a
nonzero scalar between that representative and each member of the
class. The mathematical packet adds no encoded data.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Problem.CaiChen

open SymPlGH.Core SymPlGH.Statement SymPlGH.Complexity.Structured

variable {Context : Type} {d : ℕ} (P : Presentation d) (contextBits : BitEncoding Context)
variable (fallback : Fin d) (operation : Fin d → Fin d → Fin d → Fin d)
variable (writer : Program (Context × List (Fin d)) (List P.K)
  (prodBitEncoding contextBits (listBitEncoding (finBitEncoding d))) (listBitEncoding P.bitEncoding))
variable (arity : Context → ℕ) (f : (context : Context) → (Fin (arity context + 1) → Fin d) → P.K)
variable (table : EntryRayCertifiedTable P arity f)
variable (exactRow : ∀ pre, nonplanarRowVector (f table.val.1) pre ≠ 0 →
  writer.run (table.val.1, List.ofFn pre) = List.ofFn (nonplanarRowVector (f table.val.1) pre))

local notation "Active" => fun context tuple => nonplanarRowVector (f context) tuple ≠ 0
local notation "Rows" => fun context tuple => nonplanarRowVector (f context) tuple
local notation "label" => suppliedRayClassLabel P contextBits writer fallback table

/-- The selected physical row has fixed width, including the
zero padding for an unused class name. -/
theorem physicalRayVector_ofFn_certifiedEntryTable (classId : Fin d) :
    List.ofFn (physicalRayVector P table.val.2 classId) =
      table.val.2.getD classId.val (List.replicate d 0) := by
  obtain ⟨representatives, physical, _, _⟩ := table.property
  rw [physical]
  unfold physicalRayVector
  by_cases present : classId.val < (representatives.map List.ofFn).length
  · rw [List.getD_eq_getElem _ _ present]
    simp
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt present)]
    simp [List.ofFn_const]

/-- The mathematical packet for a certified dynamic split. Its slot
vector is exactly the physical field row; a supported row uses that
vector at the name returned by the exact label oracle. -/
def entryRayLocalHigherPacket : LocalHigherRowPacket P (f table.val.1) := by
  classical
  let active := (Active) table.val.1
  let recover (pre) (h : active pre) := suppliedRayClassLabel_selected_physical_scale_at
    P contextBits arity (Active) (Rows) writer fallback table exactRow pre h
  refine ⟨fun pre => if active pre then some (label pre) else none,
    physicalRayVector P table.val.2,
    fun pre => if h : active pre then Classical.choose (recover pre h) else 0, ?_, ?_⟩
  · intro pre absent colour
    by_cases supported : active pre
    · simp [supported] at absent
    · change ¬ (nonplanarRowVector (f table.val.1) pre ≠ 0) at supported
      exact congrFun (not_ne_iff.mp supported) colour
  · intro pre classId selected
    by_cases supported : active pre
    · have equality : label pre = classId := by simpa [supported] using selected
      have factors := Classical.choose_spec (recover pre supported)
      exact ⟨by simpa only [dite_eq_left supported] using factors.1,
        fun colour => by
          simpa only [nonplanarRowVector, dite_eq_left supported, physicalRayVector, ← equality] using
            factors.2 colour⟩
    · simp [supported] at selected

/-- The local higher packet labels a prefix with `classId` exactly when the prefix lies in the
    labelled class fibre of `classId`. -/
theorem entryRayLocalHigherPacket_label_iff (pre : Fin (arity table.val.1) → Fin d) (classId : Fin d) :
    (entryRayLocalHigherPacket P contextBits fallback writer arity f table exactRow).label pre = some classId ↔
      LabelledClassFiber ((Active) table.val.1) (label) classId pre := by
  classical
  by_cases active : (Active) table.val.1 pre
  · simp [entryRayLocalHigherPacket, LabelledClassFiber, active]
  · simp [entryRayLocalHigherPacket, LabelledClassFiber, active]

/-- The numeric fibre of a supported row is closed under the common
operation because it equals the ray fibre of any of its members. -/
theorem entryRayLocalHigherPacket_fiber_preserved (malTsev : IsMalTsev operation)
    (preservesPairs : PreservesRelation operation (NonplanarNonzeroRowRayRelation P (f table.val.1)))
    (classId : Fin d) :
    PreservesRelation operation
      (fun pre => (entryRayLocalHigherPacket P contextBits fallback writer arity f table exactRow).label pre =
        some classId) := by
  let packet := entryRayLocalHigherPacket P contextBits fallback writer arity f table exactRow
  let active := (Active) table.val.1
  let fibre := LabelledClassFiber active (label) classId
  have nameEq : ∀ a b, active a → active b →
      ((label) a = (label) b ↔
        projectiveRay P.K ((Rows) table.val.1 a) = projectiveRay P.K ((Rows) table.val.1 b)) :=
    suppliedRayClassLabel_eq_iff_ray_eq_at P contextBits arity (Active) (Rows)
      writer fallback table exactRow
  have labels : (fun pre => packet.label pre = some classId) = fibre := by
    funext pre
    exact propext (entryRayLocalHigherPacket_label_iff P contextBits fallback writer arity f table exactRow pre classId)
  rw [labels]
  by_cases occupied : ∃ representative, fibre representative
  · obtain ⟨representative, live, assigned⟩ := occupied
    have same : fibre = (fun pre => active pre ∧
        projectiveRay P.K ((Rows) table.val.1 pre) = projectiveRay P.K ((Rows) table.val.1 representative)) := by
      funext pre
      apply propext
      exact ⟨fun h => ⟨h.1, (nameEq pre representative h.1 live).mp (h.2.trans assigned.symm)⟩,
        fun h => ⟨h.1, ((nameEq pre representative h.1 live).mpr h.2).trans assigned⟩⟩
    rw [same]
    exact preserves_nonzeroRowRayFiber P (f table.val.1) operation malTsev preservesPairs representative
  · intro first second third impossible _ _
    exact False.elim (occupied ⟨first, impossible⟩)

/-- The vector of a local higher packet is nonzero. -/
theorem entryRayLocalHigherPacket_vector_ne_zero
    (pre : Fin (arity table.val.1) → Fin d) (classId : Fin d)
    (selected : (entryRayLocalHigherPacket P contextBits fallback writer arity f table exactRow).label pre =
      some classId) :
    (entryRayLocalHigherPacket P contextBits fallback writer arity f table exactRow).vector classId ≠ 0 := by
  let packet := entryRayLocalHigherPacket P contextBits fallback writer arity f table exactRow
  have active := ((entryRayLocalHigherPacket_label_iff P contextBits fallback writer arity f table exactRow pre classId).mp selected).1
  intro zero
  apply active
  funext c
  rw [show nonplanarRowVector (f table.val.1) pre c = packet.scale pre * packet.vector classId c from
    (packet.row_some pre classId selected).2 c]
  rw [congrFun zero c, Pi.zero_apply, mul_zero]

end SymPlGH.Problem.CaiChen
