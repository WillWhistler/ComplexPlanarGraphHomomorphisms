module

public import SymPlGH.Core.MalTsevFrameGeneration
public import SymPlGH.Complexity.Structured.FramedListCartesian
public import SymPlGH.Encoding.Table

/-!
# Frames on consecutive independent occurrence lists

The product of two frames uses their concatenated occurrence
order. At a coordinate of one operand the other operand can
supply a fixed witness, so the shared-prefix witnesses survive.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Core SymPlGH.Complexity.Structured

/-- The relation on two consecutive lists of independent occurrences. -/
def AppendRecordRelation {D : Type*} {n m : ℕ}
    (left : (Fin n → D) → Prop) (right : (Fin m → D) → Prop)
    (a : Fin (n+m) → D) : Prop :=
  left (a ∘ Fin.castAdd m) ∧ right (a ∘ Fin.natAdd n)

/-- An operation preserving two relations preserves their product relation. -/
theorem appendRecordRelation_preserves {D : Type*} {n m : ℕ}
    {left : (Fin n → D) → Prop} {right : (Fin m → D) → Prop} {op : D → D → D → D}
    (leftClosed : PreservesRelation op left) (rightClosed : PreservesRelation op right) :
    PreservesRelation op (AppendRecordRelation left right) := by
  intro a b c ha hb hc
  exact ⟨leftClosed _ _ _ ha.1 hb.1 hc.1,rightClosed _ _ _ ha.2 hb.2 hc.2⟩

variable {D : Type*} {n m : ℕ}
variable {left leftFrame : (Fin n → D) → Prop} {right rightFrame : (Fin m → D) → Prop}

/-- Product framing requires no new extension oracle for the
independent left and right occurrences. -/
theorem appendRecordRelation_isFrame (leftGood : MalTsevFrame left leftFrame)
    (rightGood : MalTsevFrame right rightFrame) :
    MalTsevFrame (AppendRecordRelation left right) (AppendRecordRelation leftFrame rightFrame) := by
  have combined (a : Fin n → D) (b : Fin m → D) (l : leftFrame a) (r : rightFrame b) :
      AppendRecordRelation leftFrame rightFrame (Fin.append a b) := by
    refine ⟨?_,?_⟩
    · simpa only [Function.comp_def,Fin.append_left] using l
    · simpa only [Function.comp_def,Fin.append_right] using r
  refine ⟨?_,?_,?_⟩
  · intro a ha
    exact ⟨leftGood.subset _ ha.1,rightGood.subset _ ha.2⟩
  · intro a ha
    obtain ⟨l,hl⟩ := leftGood.nonempty_of_nonempty _ ha.1
    obtain ⟨r,hr⟩ := rightGood.nonempty_of_nonempty _ ha.2
    exact ⟨Fin.append l r,combined l r hl hr⟩
  · intro index a b ha hb agree
    cases index using Fin.addCases with
    | left i =>
      obtain ⟨l₁,l₂,h₁,h₂,at₁,at₂,same⟩ := leftGood.commonPrefix i _ _ ha.1 hb.1
        (fun j hj => agree (Fin.castAdd m j) hj)
      obtain ⟨r,hr⟩ := rightGood.nonempty_of_nonempty _ ha.2
      refine ⟨Fin.append l₁ r,Fin.append l₂ r,combined _ _ h₁ hr,combined _ _ h₂ hr,
        by simpa only [Fin.append_left,Function.comp_apply] using at₁,
        by simpa only [Fin.append_left,Function.comp_apply] using at₂,?_⟩
      intro j earlier
      cases j using Fin.addCases with
      | left k => simpa only [Fin.append_left] using same k earlier
      | right k => simp only [Fin.append_right]
    | right i =>
      obtain ⟨r₁,r₂,h₁,h₂,at₁,at₂,same⟩ := rightGood.commonPrefix i _ _ ha.2 hb.2 (by
        intro j hj
        apply agree (Fin.natAdd n j)
        change n+j.val < n+i.val
        omega)
      obtain ⟨l,hl⟩ := leftGood.nonempty_of_nonempty _ ha.1
      refine ⟨Fin.append l r₁,Fin.append l r₂,combined _ _ hl h₁,combined _ _ hl h₂,
        by simpa only [Fin.append_right,Function.comp_apply] using at₁,
        by simpa only [Fin.append_right,Function.comp_apply] using at₂,?_⟩
      intro j earlier
      cases j using Fin.addCases with
      | left k => simp only [Fin.append_left]
      | right k =>
        have less : k.val < i.val := by
          change n+k.val < n+i.val at earlier
          omega
        simpa only [Fin.append_right] using same k less

/-- Physical marker and full-row lists for one relation. -/
abbrev RecordFrameCode (d : ℕ) := List Unit × List (List (Fin d))

/-- The same framed representation used by the support evaluator. -/
abbrev recordFrameCodeBits (d : ℕ) : BitEncoding (RecordFrameCode d) :=
  prodBitEncoding (listBitEncoding unitBitEncoding) (listBitEncoding (listBitEncoding (finBitEncoding d)))

/-- Print the independently joined frame on the original ordered
occurrences. The Cartesian product is of witness rows only. -/
def appendRecordFrameProgram (d : ℕ) : Program (RecordFrameCode d × RecordFrameCode d) (RecordFrameCode d)
    (prodBitEncoding (recordFrameCodeBits d) (recordFrameCodeBits d)) (recordFrameCodeBits d) := by
  let markers := listBitEncoding unitBitEncoding
  let row := listBitEncoding (finBitEncoding d)
  let rows := listBitEncoding row
  let first := projectFirst (recordFrameCodeBits d) (recordFrameCodeBits d)
  let second := projectSecond (recordFrameCodeBits d) (recordFrameCodeBits d)
  let shape := (appendFramedList unitBitEncoding).comp
    (((projectFirst markers rows).comp first).fanout ((projectFirst markers rows).comp second))
  let candidates := (cartesianFramedList row row).comp
    (((projectSecond markers rows).comp first).fanout ((projectSecond markers rows).comp second))
  exact shape.fanout ((mapFramedList (appendFramedList (finBitEncoding d))).comp candidates)

/-- Running `appendRecordFrameProgram` on `(a,b)` returns `(a.1 ++ b.1,a.2.flatMap (fun left =>
    b.2.map (fun right => left ++ right)))`. -/
@[simp] theorem appendRecordFrameProgram_run {d : ℕ} (a b : RecordFrameCode d) :
    (appendRecordFrameProgram d).run (a,b) =
      (a.1 ++ b.1,a.2.flatMap (fun left => b.2.map (fun right => left ++ right))) := by
  simp [appendRecordFrameProgram,List.map_flatMap,List.map_map,Function.comp_def]

/-- Printed row arity and the frame property on that same arity. -/
structure RecordFrameFor {d n : ℕ} (relation : (Fin n → Fin d) → Prop) (code : RecordFrameCode d) : Prop where
  markers : code.1.length = n
  rowLength : ∀ row ∈ code.2, row.length = n
  frame : MalTsevFrame relation (fun a => List.ofFn a ∈ code.2)

/-- The costed independent product delivers a correctly numbered
frame even when either operand has arity zero or empty support. -/
theorem appendRecordFrameProgram_for {d : ℕ}
    {l : (Fin n → Fin d) → Prop} {r : (Fin m → Fin d) → Prop}
    {a b : RecordFrameCode d} (leftGood : RecordFrameFor l a) (rightGood : RecordFrameFor r b) :
    RecordFrameFor (AppendRecordRelation l r) ((appendRecordFrameProgram d).run (a,b)) := by
  rw [appendRecordFrameProgram_run]
  refine ⟨by simp [leftGood.markers,rightGood.markers],?_,?_⟩
  · intro row member
    obtain ⟨left,hl,tail⟩ := List.mem_flatMap.mp member
    obtain ⟨right,hr,rfl⟩ := List.mem_map.mp tail
    rw [List.length_append,leftGood.rowLength left hl,rightGood.rowLength right hr]
  · have eq : (fun x : Fin (n+m) → Fin d =>
        List.ofFn x ∈ (a.2.flatMap (fun left => b.2.map (fun right => left ++ right)))) =
        AppendRecordRelation (fun x => List.ofFn x ∈ a.2) (fun x => List.ofFn x ∈ b.2) := by
      funext x
      apply propext
      rw [Encoding.Table.ofFn_addSegments x, List.mem_flatMap, AppendRecordRelation]
      constructor
      · rintro ⟨left,hl,h⟩
        obtain ⟨right,hr,split⟩ := List.mem_map.mp h
        obtain ⟨first,second⟩ := List.append_inj split (by simp [leftGood.rowLength left hl])
        exact ⟨first ▸ hl,second ▸ hr⟩
      · rintro ⟨hl,hr⟩
        exact ⟨_,hl,List.mem_map.mpr ⟨_,hr,rfl⟩⟩
    change MalTsevFrame (AppendRecordRelation l r) (fun x => List.ofFn x ∈ _)
    rw [eq]
    exact appendRecordRelation_isFrame leftGood.frame rightGood.frame

end SymPlGH.Record
