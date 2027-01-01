module

public import SymPlGH.Problem.Degree.DegreeTwoCornerStripReplay
public import SymPlGH.Problem.Fielded.FieldedChronologicalDegreeTwo
public import SymPlGH.Core.Native.NativeWordAppendTrace

/-!
# Typed physical strip addresses at the original degree-two fan

The contour of the printed move gives distinct original corners.
The changed addresses read concatenations of the marked middle
word and the old corner handles in their placed orders.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.MapCode
open SymPlGH.Algorithm.Pfaffian SymPlGH.Complexity.Structured SymPlGH.TwoSorted

private def appendCornerCats {n : ℕ} {d : WordDag ℕ n} (start : WordDag.Extension d)
    (operands : List (Fin n × Fin n)) : WordDag.Extension d :=
  operands.foldl (fun prior pair => prior.push (.cat (pair.1.castLE prior.grows) (pair.2.castLE prior.grows))) start

private theorem appendCornerCats_table {n : ℕ} {d : WordDag ℕ n} (start : WordDag.Extension d)
    (operands : List (Fin n × Fin n)) :
    (appendCornerCats start operands).dag.addressedWord = start.dag.addressedWord ++
      operands.map (fun p => (WordNode.cat p.1.val p.2.val : WordNode ℕ ℕ).addressedRow) := by
  induction operands generalizing start with
  | nil => simp only [appendCornerCats,List.foldl_nil,List.map_nil,List.append_nil]
  | cons pair rest ih =>
    let next := start.push (.cat (pair.1.castLE start.grows) (pair.2.castLE start.grows))
    change (appendCornerCats next rest).dag.addressedWord = _
    simp only [ih,next,WordDag.Extension.push,WordDag.addressedWord_push,WordNode.map,Fin.val_castLE,
      List.map_cons,List.append_assoc,List.singleton_append]

private theorem printed_cat {n : ℕ} (d : WordDag ℕ n) (root left right : Fin n)
    (written : d.addressedWord[root.val]? = some ((WordNode.cat left.val right.val : WordNode ℕ ℕ).addressedRow)) :
    d.node root = .cat left right := by
  unfold WordDag.addressedWord at written
  rw [List.getElem?_map,d.code_at,Option.map_some,Option.some.injEq] at written
  cases localNode : d.node root <;>
    simp_all [WordNode.map,WordNode.addressedRow,Fin.ext_iff]

/-- The corner directory and the word table grow together at the
printed step. Old words and untouched directory entries keep their
addresses. Each new row reads exactly the two declared old handles. -/
theorem cornerFanStripReplayProgram_typed {n births cuts : ℕ} (d : WordDag ℕ n)
    (prior : WordDag.EditTrace ℕ d births cuts) (old fan : List ℕ)
    (middle : Fin n) (oldFirst : List Bool)
    (fit : ∀ a ∈ old, a < n)
    (present : ∀ flag ∈ fan, flag < old.length)
    (distinct : fan.Nodup) :
    let out := cornerFanStripReplayProgram.run ((d.addressedWord,old),fan,middle.val,oldFirst)
    ∃ extension : WordDag.Extension d,
      out.1 = extension.dag.addressedWord ∧ extension.size = n+fan.length ∧ d.addressedWord <+: out.1 ∧
      out.2.length = old.length ∧ (∀ flag, flag ∉ fan → out.2[flag]? = old[flag]?) ∧
      Nonempty (WordDag.EditTrace ℕ extension.dag (births+fan.length) cuts) ∧
      ∀ j : Fin fan.length, let flag := fan.get j
        ∃ (handle : Fin extension.size) (previous : Fin n),
          handle.val = n+j.val ∧ old[flag]? = some previous.val ∧ out.2[flag]? = some handle.val ∧
          extension.dag.node handle = if oldFirst[flag]?.getD false then
            .cat (previous.castLE extension.grows) (middle.castLE extension.grows)
          else .cat (middle.castLE extension.grows) (previous.castLE extension.grows) := by
  intro out
  let live (j : Fin fan.length) : fan.get j < old.length := present _ (List.get_mem fan j)
  let previous (j : Fin fan.length) : Fin n :=
    ⟨old[fan.get j]'(live j),fit _ (List.getElem_mem (live j))⟩
  let operands (j : Fin fan.length) := if oldFirst[fan.get j]?.getD false then (previous j, middle) else (middle,
      previous j)
  let cats := List.ofFn operands
  let extension := appendCornerCats (WordDag.Extension.initial d) cats
  have previousRead (j : Fin fan.length) : old[fan.get j]? = some (previous j).val :=
    List.getElem?_eq_getElem (live j)
  have leftRight (j : Fin fan.length) :
      ((operands j).1.val,(operands j).2.val) = degreeTwoCornerStripOperands old middle.val oldFirst (fan.get j) := by
    cases order : oldFirst[fan.get j]?.getD false <;>
      simp only [operands,order,Bool.false_eq_true,ite_false,ite_true,degreeTwoCornerStripOperands,
        previousRead,Option.getD_some]
  let row (p : ℕ × ℕ) := (WordNode.cat p.1 p.2 : WordNode ℕ ℕ).addressedRow
  have catsRead : cats.map (fun p => row (p.1.val,p.2.val)) =
      fan.map (fun flag => row (degreeTwoCornerStripOperands old middle.val oldFirst flag)) := by
    apply List.ext_getElem
    · simp only [cats,List.length_map,List.length_ofFn]
    · intro index atCats atFan
      simp only [cats,List.getElem_map,List.getElem_ofFn]
      exact congrArg row (leftRight ⟨index,by simpa only [List.length_map] using atFan⟩)
  have table : out.1 = extension.dag.addressedWord := by
    change (cornerFanStripReplayProgram.run ((d.addressedWord,old),fan,middle.val,oldFirst)).1 = _
    rw [cornerFanStripReplayProgram_run]
    change d.addressedWord ++ fan.map _ = _
    rw [show extension.dag.addressedWord = d.addressedWord ++ cats.map (fun p => row (p.1.val,p.2.val)) from
      appendCornerCats_table _ _,catsRead]
  obtain ⟨retainedPrefix,width,aligned,unchanged,chosen⟩ :=
    cornerFanStripReplayProgram_addresses d.addressedWord old fan middle.val oldFirst
  change d.addressedWord <+: out.1 at retainedPrefix
  change out.1.length = d.addressedWord.length+fan.length at width
  rw [table,WordDag.addressedWord_length,WordDag.addressedWord_length] at width
  have edit : Nonempty (WordDag.EditTrace ℕ extension.dag (births+fan.length) cuts) := by
    simpa only [width,Nat.add_sub_cancel_left] using prior.extend_addressed_prefix extension.dag (table ▸ retainedPrefix)
  refine ⟨extension,table,width,retainedPrefix,aligned,unchanged,edit,?_⟩
  intro j flag
  let handle : Fin extension.size := ⟨n+j.val,by rw [width]; exact Nat.add_lt_add_left j.isLt n⟩
  have atFlag : flag ∈ fan := List.get_mem fan j
  have atIndex : fan.idxOf flag = j.val := distinct.idxOf_getElem _ _
  have readHandle : out.2[flag]? = some handle.val := by
    have lookup := chosen flag atFlag (live j)
    change out.2[flag]? = some (d.addressedWord.length+fan.idxOf flag) at lookup
    rwa [WordDag.addressedWord_length,atIndex] at lookup
  have written : extension.dag.addressedWord[handle.val]? =
      some (row ((operands j).1.val,(operands j).2.val)) := by
    rw [show extension.dag.addressedWord = d.addressedWord ++ cats.map (fun p => row (p.1.val,p.2.val)) from
      appendCornerCats_table _ _,List.getElem?_append_right (by simp [handle]),WordDag.addressedWord_length]
    rw [show handle.val - n = j.val by simp [handle],List.getElem?_map]
    have listed : j.val < cats.length := by simpa only [cats,List.length_ofFn] using j.isLt
    rw [List.getElem?_eq_getElem listed,Option.map_some]
    simp only [cats,List.getElem_ofFn]
  have typed : extension.dag.node handle = .cat ((operands j).1.castLE extension.grows)
      ((operands j).2.castLE extension.grows) := printed_cat _ _ _ _ written
  refine ⟨handle,previous j,rfl,previousRead j,readHandle,?_⟩
  change extension.dag.node handle = if oldFirst[fan.get j]?.getD false then _ else _
  rw [typed]
  cases order : oldFirst[fan.get j]?.getD false <;> simp only [operands,order,Bool.false_eq_true,ite_false,ite_true]

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

private abbrev Input := FieldedEvenEdgefulInput R
private abbrev source (x : Input R) := publicBlockFaceMap x.val.val.graph
private abbrev trace (x : Input R) := (fieldedEvenCheckerboardTraceProgram R).run x

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram
  degreeTwoStepCornerProgram

end SymPlGH.Record
