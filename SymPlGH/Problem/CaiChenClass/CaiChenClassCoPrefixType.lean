module

public import SymPlGH.Problem.CaiChen.CaiChenPinnedChildTypes
public import SymPlGH.Core.MalTsevCoPrefixTransport

/-!
# A class type query is a co-prefix group test

For one class anchor, membership of its label in a child prefix type
identifies exactly the coordinate values connected to the anchor by
the class relation's co-prefix equivalence. The converse requires
Mal'tsev transport to the *chosen* anchor prefix; it is false for a
general relation. Type Partition is not needed for this semantic
identity, but is needed by the costed type-cache lookup.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Complexity.Structured

/-- The supported tuples of one actual class label. -/
def LabelledClassFiber
    {d n : ℕ}
    (support : (Fin n → Fin d) → Prop)
    (label : (Fin n → Fin d) → Fin d)
    (classId : Fin d) :
    (Fin n → Fin d) → Prop :=
  fun tuple => support tuple ∧ label tuple = classId

private theorem prefixType_classFiber_iff
    {d n : ℕ}
    (support : (Fin n → Fin d) → Prop)
    (label : (Fin n → Fin d) → Fin d)
    (classId : Fin d) (pre : List (Fin d)) :
    classId ∈ prefixType support label pre ↔
      ∃ other : Fin d,
        other ∈ prefixType
          (LabelledClassFiber support label classId)
          (fun _ => classId) pre := by
  constructor
  · intro hmember
    obtain ⟨tuple, hsupport, hpre, hlabel⟩ :=
      (mem_prefixType_iff support label pre classId).mp
        hmember
    refine ⟨classId, (mem_prefixType_iff
      (LabelledClassFiber support label classId)
      (fun _ => classId) pre classId).mpr ?_⟩
    exact ⟨tuple, ⟨hsupport, hlabel⟩,
      hpre, rfl⟩
  · rintro ⟨other, hmember⟩
    obtain ⟨tuple, ⟨hsupport, hlabel⟩,
      hpre, _⟩ :=
      (mem_prefixType_iff
        (LabelledClassFiber support label classId)
        (fun _ => classId) pre other).mp hmember
    exact (mem_prefixType_iff support label pre
      classId).mpr ⟨tuple, hsupport, hpre, hlabel⟩

/-- Cai–Chen's equivalence-class test for one chosen class anchor.
The reverse direction transports a co-prefix witness pair to the
anchor's earlier coordinates with the supplied Mal'tsev operation. -/
theorem classId_mem_childPrefixType_iff_coPrefixAt
    {d n : ℕ}
    (support : (Fin n → Fin d) → Prop)
    (label : (Fin n → Fin d) → Fin d)
    (classId : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (hpreserves : PreservesRelation operation
      (LabelledClassFiber support label classId))
    (anchor : Fin n → Fin d)
    (hanchor : LabelledClassFiber support label classId anchor)
    (index : Fin n) (value : Fin d) :
    classId ∈ prefixType support label
      ((List.ofFn anchor).take index.val ++ [value]) ↔
      CoPrefixAt
        (LabelledClassFiber support label classId)
        index (anchor index) value := by
  let fiber := LabelledClassFiber support label classId
  let child := (List.ofFn anchor).take index.val ++ [value]
  calc
    classId ∈ prefixType support label child ↔
        ∃ other : Fin d,
          other ∈ prefixType fiber
            (fun _ => classId) child :=
      prefixType_classFiber_iff support label classId child
    _ ↔ ∃ tuple : Fin n → Fin d,
        MalTsevPinnedPrefix fiber anchor index.val tuple ∧
          tuple index = value :=
      (pinnedNext_iff_childType_nonempty fiber
        (fun _ => classId) anchor index value).symm
    _ ↔ CoPrefixAt fiber index
        (anchor index) value := by
      constructor
      · rintro ⟨tuple, ⟨htuple, hfixed⟩,
          hvalue⟩
        exact ⟨anchor, tuple, hanchor, htuple,
          rfl, hvalue, by
            intro earlier hearier
            exact (hfixed earlier
              (Fin.lt_def.mp hearier)).symm⟩
      · intro hpair
        obtain ⟨tuple, htuple, hvalue,
          hfixed⟩ :=
          coPrefixAt_transport operation hmalTsev
            fiber hpreserves index (anchor index)
            value anchor hanchor rfl hpair
        exact ⟨tuple, ⟨htuple, by
          intro earlier hearier
          exact hfixed earlier
            (Fin.lt_def.mpr hearier)⟩,
          hvalue⟩

end SymPlGH.Problem.CaiChen
