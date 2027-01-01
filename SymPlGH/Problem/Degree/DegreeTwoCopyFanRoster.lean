module

public import SymPlGH.Problem.Fielded.FieldedCheckerboardDegreeTwoControlPorts
public import SymPlGH.Source.Map.MapNumericOrbitPortTour
public import SymPlGH.Source.Map.MapOrbitPortListLast
public import SymPlGH.Source.Map.MapOrbitPortListSuccessor
public import SymPlGH.Complexity.Structured.FramedListDropPrefix
public import SymPlGH.Complexity.Structured.RetainedWordRow

/-!
# The original contour of the opposite degree-two root

Start the pre-move rotation tour at the deleted connector. Its
remaining entries are the retained contour flags in order. All their
labels and the retained final counit come from the original crosswalk.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Algorithm.Pfaffian
open SymPlGH.Complexity.Structured Equiv Equiv.Perm SymPlGH.Source.Permutation

local notation "N" => natBitEncoding
local notation "L" => listBitEncoding N
local notation "S" => prodBitEncoding (prodBitEncoding L L) N

/-- The pre-move rotation array, original-address array and deleted
COPY leg suffice to print all other visits in cyclic order. -/
def degreeTwoContourProgram :
    Program ((List ℕ × List ℕ) × ℕ) (List ℕ) S L := by
  let rows := projectFirst (prodBitEncoding L L) N
  let seed := projectSecond (prodBitEncoding L L) N
  let rotate := (projectFirst L L).comp rows
  let origin := (projectSecond L L).comp rows
  let tour := (dropFirstFramedList N).comp (numericOrbitTourProgram.comp (rotate.fanout seed))
  let label := (selectFramedListGetD N 0).comp (swapProduct L N)
  exact (retainedWordRow label).comp (origin.fanout tour)

/-- For a well-formed map, the contour of an incoming dart is the rotation orbit from that dart
    with its first entry dropped, mapped to the original darts. -/
theorem degreeTwoContourProgram_exact {source current : MapCode} (valid : current.WellFormed)
    (origin : Fin current.dartCount → Fin source.dartCount) (incoming : Fin current.dartCount) :
    degreeTwoContourProgram.run
        ((numericSuccessorTable current.rotation,List.ofFn (Fin.val ∘ origin)),incoming.val) =
      ((orbitPortList (current.rotationPermutation valid) incoming).drop 1).map (Fin.val ∘ origin) := by
  simp only [degreeTwoContourProgram,Program.comp_run,Program.fanout_run,projectFirst_run,projectSecond_run,
    dropFirstFramedList_run,numericOrbitTourProgram_run,retainedWordRow_run,swapProduct_run,selectFramedListGetD_run]
  change ((numericOrbitTour (numericSuccessorTable (current.rotationPermutation valid)) incoming.val).drop 1).map
    (fun i => (List.ofFn (Fin.val ∘ origin))[i]?.getD 0) = _
  rw [numericOrbitTour_permutation_orbitPortList,← List.map_drop,List.map_map]
  apply List.map_congr_left
  intro d _
  simp only [Function.comp_apply,List.getElem?_ofFn,d.isLt,↓reduceDIte,Option.getD_some]

private theorem drop_anchor_orbitPortList {n : ℕ} (q : Equiv.Perm (Fin n)) (b : Fin n) :
    orbitPortList q b = b :: (orbitPortList q b).drop 1 := by
  have nonempty : orbitPortList q b ≠ [] :=
    List.ne_nil_of_length_pos (orbitPortList_nonempty q b)
  simpa only [List.drop_one,orbitPortList_head] using (List.cons_head_tail nonempty).symm

/-- The tour exhausts the remaining original contour flags
at this owner, with no repetition. -/
theorem degreeTwoContour_nodup_mem {n : ℕ} (q : Equiv.Perm (Fin n)) (b : Fin n) :
    let fan := (orbitPortList q b).drop 1
    fan.Nodup ∧ ∀ d, d ∈ fan ↔ q.SameCycle b d ∧ d ≠ b := by
  let fan := (orbitPortList q b).drop 1
  have split : orbitPortList q b = b :: fan := drop_anchor_orbitPortList q b
  have distinct := orbitPortList_nodup q b
  rw [split,List.nodup_cons] at distinct
  refine ⟨distinct.2,fun d => ?_⟩
  rw [← mem_orbitPortList_iff_sameCycle q b d,split,List.mem_cons]
  constructor
  · intro live
    exact ⟨Or.inr live,fun same => distinct.1 (same ▸ live)⟩
  · rintro ⟨named,away⟩
    exact named.resolve_left away

private theorem orbit_last_after_drop {n : ℕ} (q : Equiv.Perm (Fin n)) (b : Fin n)
    (other : q b ≠ b) :
    ∃ (h : (orbitPortList q b).drop 1 ≠ []),
      ((orbitPortList q b).drop 1).getLast h = q.symm b := by
  let word := orbitPortList q b
  let fan := word.drop 1
  have split : word = b :: fan := drop_anchor_orbitPortList q b
  have active : q b ∈ fan :=
    ((degreeTwoContour_nodup_mem q b).2 (q b)).mpr
      ⟨SymPlGH.Source.Permutation.TwoDartCycle.sameCycle_next,other⟩
  have nonempty : fan ≠ [] := List.ne_nil_of_mem active
  have rootWord : word ≠ [] := List.ne_nil_of_length_pos (orbitPortList_nonempty q b)
  have last : word.getLast rootWord = fan.getLast nonempty := by
    have same := congrArg List.getLast? split
    rw [List.getLast?_cons_of_ne_nil nonempty,List.getLast?_eq_some_getLast rootWord,
      List.getLast?_eq_some_getLast nonempty] at same
    exact Option.some.inj same
  have exactLast :
      q (word.getLast rootWord) = b := by
    calc
      _ = word.next (word.getLast rootWord) (List.getLast_mem rootWord) :=
        (orbitPortList_next_eq_rotation q b _ (List.getLast_mem rootWord)).symm
      _ = word.head rootWord := List.next_getLast_eq_head word rootWord (orbitPortList_nodup q b)
      _ = b := orbitPortList_head q b
  refine ⟨nonempty,q.injective ?_⟩
  rw [← last,exactLast,q.apply_symm_apply]

/-- At the selected degree-two redex, the opposite COPY fan ends
at the original last flag at the retained counit. Travelling between successive
visits uses the original pre-move vertex contour routes. -/
theorem degreeTwoContour_lastFlag {source current : MapCode}
    {well : source.WellFormed} {valid : current.WellFormed}
    {state : NumericCheckerboardScheduleState} {origin : Fin current.dartCount → Fin source.dartCount}
    (read : source.CheckerboardForestRead well state current valid origin)
    (colour : (current.componentPermutationSystem valid).CheckerboardColouring)
    (z : Fin current.dartCount) (black : colour.faceColour z = true) :
    let q := current.rotationPermutation valid
    let f := q * current.pairingPermutation valid
    let b := f.symm z
    let a := f.symm b
    let fan := (orbitPortList q b).drop 1
    let run := degreeTwoContourProgram.run
      ((numericSuccessorTable current.rotation,List.ofFn (Fin.val ∘ origin)),b.val)
    run = fan.map (Fin.val ∘ origin) ∧
      (∃ live : fan ≠ [], fan.getLast live = current.pairing a) ∧
      (∀ (i : Fin fan.length) (next : i.val+1 < fan.length),
        let currentFlag := fan.get i
        let v : OrbitQuotient q := ⟦currentFlag⟧
        Nonempty (CheckerboardContourRoute well (source.rotationPermutation well)
          (checkerboardLiveVertexEdges (well := well) (valid := valid) origin state.2 v)
          (checkerboardLiveVertexPorts well valid origin state.2 v)
          (origin currentFlag) (origin (fan.get ⟨i.val+1,next⟩)))) := by
  let q := current.rotationPermutation valid
  let f := q * current.pairingPermutation valid
  let b := f.symm z
  let a := f.symm b
  let row := orbitPortList q b
  let fan := row.drop 1
  have liveB : colour.faceColour b = true := by
    have eq := colour.colourAtFace b
    change colour.faceColour (f b) = colour.faceColour b at eq
    rw [show f b = z from f.apply_symm_apply z,black] at eq
    exact eq.symm
  have moved : q b ≠ b := by
    intro equal
    have flip := colour.colour_at_next_vertex b
    change colour.faceColour (q b) = !colour.faceColour b at flip
    rw [equal,liveB] at flip
    cases flip
  obtain ⟨nonempty,last⟩ := orbit_last_after_drop q b moved
  have same : current.pairing a = q.symm b := q.injective (by
    change f (f.symm b) = q (q.symm b)
    rw [f.apply_symm_apply,q.apply_symm_apply])
  refine ⟨degreeTwoContourProgram_exact valid origin b,⟨nonempty,last.trans same.symm⟩,?_⟩
  intro i next
  have len : fan.length = row.length-1 := List.length_drop
  change i.val+1 < fan.length at next
  have succToRow : i.val+1 < row.length := by omega
  let j : Fin row.length := ⟨i.val+1,succToRow⟩
  have nextToRow : j.val+1 < row.length := by
    change i.val+1+1 < row.length
    omega
  have step := orbitPortList_get_rotate q b j
  have advance : ((finRotate row.length) j).val = j.val+1 := by
    rw [finRotate_apply]
    simp [Fin.val_add,Nat.mod_eq_of_lt nextToRow]
  have original : row.get j = fan.get i := by
    simp only [List.get_eq_getElem,fan,List.getElem_drop,j,Nat.add_comm]
  have successor : row.get ((finRotate row.length) j) = fan.get ⟨i.val+1,next⟩ := by
    simp only [List.get_eq_getElem,fan,List.getElem_drop,advance,j, Nat.add_comm,Nat.add_left_comm]
  change row.get ((finRotate row.length) j) = q (row.get j) at step
  rw [original,successor] at step
  have nextFlag : current.rotation (fan.get i) = fan.get ⟨i.val+1,next⟩ := step.symm
  let currentFlag := fan.get i
  let v : OrbitQuotient q := ⟦currentFlag⟧
  change Nonempty (CheckerboardContourRoute well (source.rotationPermutation well)
    (checkerboardLiveVertexEdges (well := well) (valid := valid) origin state.2 v)
    (checkerboardLiveVertexPorts well valid origin state.2 v) (origin currentFlag)
    (origin (fan.get ⟨i.val+1,next⟩)))
  rw [← nextFlag]
  exact read.exists_liveVertexRoute currentFlag

end SymPlGH.Record
