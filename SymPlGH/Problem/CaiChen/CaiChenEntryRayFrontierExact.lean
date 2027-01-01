module

public import SymPlGH.Problem.CaiChen.CaiChenEntryRayFrontierStep

/-!
# Exact coverage in a marginal ray search round

The kept prefixes attain the same union of rays as the preceding
frontier. Discarding an empty type or a repeated sampled key loses
no rays. All distinct sampled keys fit in the domain-size bound.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Problem.CaiChen

open SymPlGH.Core SymPlGH.Statement SymPlGH.Complexity.Structured

variable {Context : Type} {d t : ℕ} (P : Presentation d) (contextBits : BitEncoding Context)
variable (fallback : Fin d) (operation : Fin d → Fin d → Fin d → Fin d)
variable (writer : Program (Context × List (Fin d)) (List P.K)
  (prodBitEncoding contextBits (listBitEncoding (finBitEncoding d))) (listBitEncoding P.bitEncoding))
variable (f : (Fin (t + 1) → Fin d) → P.K) (source : EntryRaySource Context d)

local notation "RowValue" => nonplanarRowVector f
local notation "ray" => fun pre => projectiveRay P.K (nonplanarRowVector f pre)
local notation "supported" => fun pre => nonplanarRowVector f pre ≠ 0
local notation "Types" => prefixStructuralClasses (supported) (ray)
local notation "keyOf" => fun tuple =>
  Program.run (normalizedFieldRowPacketProgram P fallback) (List.ofFn (nonplanarRowVector f tuple))
local notation "probe" => Program.run (entryRayProbeProgram P contextBits fallback operation writer)
local notation "children" => Program.run
  (entryRayChildSamplesProgram P contextBits fallback operation writer)
local notation "distinct" => Program.run
  (entryRayDistinctChildrenProgram P contextBits fallback operation writer)

/-- Exactness data for a printed support frame and the associated
fixed-field entry reader at a single split. -/
structure IsEntryRaySourceAt {Context : Type} {d t : ℕ}
    (P : Presentation d) (contextBits : BitEncoding Context)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (writer : Program (Context × List (Fin d)) (List P.K)
      (prodBitEncoding contextBits (listBitEncoding (finBitEncoding d))) (listBitEncoding P.bitEncoding))
    (f : (Fin (t + 1) → Fin d) → P.K) (source : EntryRaySource Context d) : Prop where
  arity : source.2.1.length = t
  rowArity : ∀ row ∈ source.2.2, row.length = t
  preserves : PreservesRelation operation (fun tuple => nonplanarRowVector f tuple ≠ 0)
  frame : MalTsevFrame (fun tuple => nonplanarRowVector f tuple ≠ 0)
    (fun tuple => List.ofFn tuple ∈ source.2.2)
  exactRow : ∀ tuple, nonplanarRowVector f tuple ≠ 0 →
    writer.run (source.1, List.ofFn tuple) = List.ofFn (nonplanarRowVector f tuple)

variable (malTsev : IsMalTsev operation)
variable (valid : IsEntryRaySourceAt P contextBits operation writer f source)

include malTsev valid in
/-- The entry ray probe is exact at a source prefix. -/
theorem entryRayProbe_exact_of_sourceAt (pre : List (Fin d)) (length : pre.length ≤ t) :
    match (probe) (source, pre) with
    | none => Types pre = ∅
    | some key => ∃ tuple, RowValue tuple ≠ 0 ∧ (List.ofFn tuple).take pre.length = pre ∧
        (keyOf) tuple = some key :=
  entryRayProbeProgram_exact P contextBits fallback operation writer f malTsev source
    valid.arity valid.rowArity valid.preserves valid.frame valid.exactRow pre length

/-- The union of the rays attainable from the listed prefixes. -/
def frontierRowRays (Q : Presentation d) (f : (Fin (t + 1) → Fin d) → Q.K)
    (frontier : List (List (Fin d))) : Set (Submodule Q.K (Fin d → Q.K)) :=
  {r | ∃ pre ∈ frontier, r ∈ prefixStructuralClasses (fun tuple => nonplanarRowVector f tuple ≠ 0)
    (fun tuple => projectiveRay Q.K (nonplanarRowVector f tuple)) pre}

variable (frontier : List (List (Fin d))) (level : ℕ)
variable (sameLevel : ∀ pre ∈ frontier, pre.length = level) (next : level < t)

include malTsev valid sameLevel next in
private theorem child_sample_exact (key : EntryRayKey P) (pre : List (Fin d))
    (member : (key, pre) ∈ (children) (source, frontier)) :
    pre.length = level + 1 ∧
      ∃ tuple, RowValue tuple ≠ 0 ∧ (List.ofFn tuple).take pre.length = pre ∧ (keyOf) tuple = some key := by
  obtain ⟨⟨parent, present, colour, extension⟩, sampled⟩ :=
    (entryRayChildSamplesProgram_mem_iff P contextBits fallback operation writer
      source frontier key pre).mp member
  have length : pre.length = level + 1 := by simp [extension, sameLevel parent present]
  refine ⟨length, ?_⟩
  have exact := entryRayProbe_exact_of_sourceAt P contextBits fallback operation writer f source
    malTsev valid pre (by omega)
  rw [sampled] at exact
  exact exact

include malTsev valid sameLevel next in
/-- There are at most `d` distinct children. -/
theorem entryRayDistinctChildrenProgram_length_le
    (capacity : (nonplanarNonzeroRowRaySet P f).card ≤ d) :
    ((distinct) (source, frontier)).length ≤ d := by
  classical
  let kept := (distinct) (source, frontier)
  let rays := nonplanarNonzeroRowRaySet P f
  let Ray := {r : Submodule P.K (Fin d → P.K) // r ∈ rays}
  have chosen (i : Fin kept.length) :
      ∃ tuple, RowValue tuple ≠ 0 ∧ (keyOf) tuple = some (kept.get i).1 := by
    have sample := child_sample_exact P contextBits fallback operation writer f source
      malTsev valid frontier level sameLevel next (kept.get i).1 (kept.get i).2
      (entryRayDistinctChildrenProgram_mem P contextBits fallback operation writer source frontier
        (kept.get i) (List.get_mem kept i))
    obtain ⟨tuple, live, _, key⟩ := sample.2
    exact ⟨tuple, live, key⟩
  let repr (i : Fin kept.length) := Classical.choose (chosen i)
  have reprLive (i : Fin kept.length) : RowValue (repr i) ≠ 0 := (Classical.choose_spec (chosen i)).1
  have reprKey (i : Fin kept.length) : (keyOf) (repr i) = some (kept.get i).1 :=
    (Classical.choose_spec (chosen i)).2
  let label (i : Fin kept.length) : Ray := ⟨(ray) (repr i), Finset.mem_erase.mpr
    ⟨fun zero => reprLive i ((projectiveRay_eq_bot_iff P.K _).mp zero),
      Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩⟩
  have unique : Function.Injective label := by
    intro i j same
    have keys := (normalizedFieldRowPacketProgram_eq_iff_ray_eq P fallback _ _
      (reprLive i) (reprLive j)).mpr (congrArg Subtype.val same)
    have keyEq : (kept.get i).1 = (kept.get j).1 :=
      Option.some.inj ((reprKey i).symm.trans (keys.trans (reprKey j)))
    have nodup : (kept.map Prod.fst).Nodup :=
      entryRayDistinctChildrenProgram_keys_nodup P contextBits fallback operation writer source frontier
    exact Fin.ext ((nodup.getElem_inj_iff (hi := by simp) (hj := by simp)).mp (by simpa using keyEq))
  have count := Fintype.card_le_of_injective label unique
  have hcount : kept.length ≤ rays.card := by simpa [Ray] using count
  exact hcount.trans capacity

include malTsev valid sameLevel next in
/-- One round retains all attainable rays, with at most `d`
prefixes at the next length. -/
theorem entryRayFrontierStepProgram_exact
    (capacity : (nonplanarNonzeroRowRaySet P f).card ≤ d)
    (rayPreserves : PreservesRelation operation (NonplanarNonzeroRowRayRelation P f)) :
    let after := (entryRayFrontierStepProgram P contextBits fallback operation writer).run (source, frontier)
    (∀ pre ∈ after, pre.length = level + 1) ∧ after.length ≤ d ∧
      frontierRowRays P f after = frontierRowRays P f frontier := by
  let kept := (distinct) (source, frontier)
  have card : kept.length ≤ d :=
    entryRayDistinctChildrenProgram_length_le P contextBits fallback operation writer f source
      malTsev valid frontier level sameLevel next capacity
  simp only [entryRayFrontierStepProgram_run]
  rw [List.take_of_length_le (by simpa using card)]
  change (∀ pre ∈ kept.map Prod.snd, pre.length = level + 1) ∧ _ ∧ _
  have sampleIn (item : EntryRayKey P × List (Fin d)) (member : item ∈ kept) :
      item ∈ (children) (source, frontier) :=
    entryRayDistinctChildrenProgram_mem P contextBits fallback operation writer source frontier item member
  have exactMem (item : EntryRayKey P × List (Fin d)) (member : item ∈ kept) :=
    child_sample_exact P contextBits fallback operation writer f source malTsev valid
      frontier level sameLevel next item.1 item.2 (sampleIn item member)
  refine ⟨?_, by simpa using card, ?_⟩
  · intro child member
    obtain ⟨item, present, rfl⟩ := List.mem_map.mp member
    exact (exactMem item present).1
  · ext target
    constructor
    · rintro ⟨child, member, tuple, live, childPrefix, foundRay⟩
      obtain ⟨item, present, rfl⟩ := List.mem_map.mp member
      obtain ⟨⟨parent, parentIn, colour, childEq⟩, _⟩ :=
        (entryRayChildSamplesProgram_mem_iff P contextBits fallback operation writer
          source frontier item.1 item.2).mp (sampleIn item present)
      refine ⟨parent, parentIn, tuple, live, ?_, foundRay⟩
      have length : parent.length ≤ item.2.length := by simp [childEq]
      calc
        (List.ofFn tuple).take parent.length =
          ((List.ofFn tuple).take item.2.length).take parent.length := by
            rw [List.take_take, min_eq_left length]
        _ = parent := by simpa [childEq] using (congrArg (List.take parent.length) childPrefix)
    · rintro ⟨parent, parentIn, tuple, live, parentPrefix, foundRay⟩
      let c := tuple ⟨level, next⟩
      let child := parent ++ [c]
      have childLength : child.length = level + 1 := by simp [child, sameLevel parent parentIn]
      have childPrefix : (List.ofFn tuple).take child.length = child := by
        rw [childLength, List.take_succ_eq_append_getElem (by simpa)]
        simpa [child, c, ← sameLevel parent parentIn] using
          congrArg (fun pre => pre ++ [c]) parentPrefix
      have targetIn : target ∈ Types child := ⟨tuple, live, childPrefix, foundRay⟩
      have exact := entryRayProbe_exact_of_sourceAt P contextBits fallback operation writer f
        source malTsev valid child (by omega)
      cases answer : (probe) (source, child) with
      | none =>
          rw [answer] at exact
          rw [exact] at targetIn
          exact False.elim targetIn
      | some key =>
          rw [answer] at exact
          obtain ⟨first, firstLive, firstPrefix, firstKey⟩ := exact
          have member : (key, child) ∈ (children) (source, frontier) :=
            (entryRayChildSamplesProgram_mem_iff P contextBits fallback operation writer
              source frontier key child).mpr ⟨⟨parent, parentIn, c, rfl⟩, answer⟩
          obtain ⟨later, laterIn⟩ := entryRayDistinctChildrenProgram_has_key
            P contextBits fallback operation writer source frontier key child member
          obtain ⟨laterLength, second, secondLive, secondPrefix, secondKey⟩ :=
            exactMem (key, later) laterIn
          have common := (normalizedFieldRowPacketProgram_eq_iff_ray_eq P fallback _ _
            firstLive secondLive).mp (firstKey.trans secondKey.symm)
          have equal : Types child = Types later := by
            rcases nonzeroRowRay_prefixClasses_partition P f operation malTsev rayPreserves
              child later (childLength.trans laterLength.symm) with same | disjoint
            · exact same
            · have firstIn : (ray) first ∈ Types child := ⟨first, firstLive, firstPrefix, rfl⟩
              have secondIn : (ray) first ∈ Types later :=
                ⟨second, secondLive, secondPrefix, common.symm⟩
              exact False.elim (Set.disjoint_left.mp disjoint firstIn secondIn)
          exact ⟨later, List.mem_map.mpr ⟨(key, later), laterIn, rfl⟩, equal ▸ targetIn⟩

end SymPlGH.Problem.CaiChen
