module

public import SymPlGH.Problem.CaiChen.CaiChenEntryRayProbe
public import SymPlGH.Complexity.Structured.FramedOptionCompact
public import SymPlGH.Complexity.Structured.FramedListDedupByKey
public import SymPlGH.Complexity.Structured.FramedListSplitAt
public import SymPlGH.Complexity.Structured.OptionMapWithRetained

/-!
# Breadth-first search for marginal row representatives

In each round, extend every retained prefix by each colour. Probe
one full supported extension of each child and keep one child per
sampled ray. Sharing a sample puts two children in the same type.
The loop stores prefixes, so field-valued keys are transient.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Problem.CaiChen

open SymPlGH.Core SymPlGH.Statement SymPlGH.Complexity.Structured

variable {Context : Type} {d : ℕ} (P : Presentation d) (contextBits : BitEncoding Context)
variable (fallback : Fin d) (operation : Fin d → Fin d → Fin d → Fin d)
variable (writer : Program (Context × List (Fin d)) (List P.K)
  (prodBitEncoding contextBits (listBitEncoding (finBitEncoding d))) (listBitEncoding P.bitEncoding))

local notation "B" => finBitEncoding d
local notation "W" => listBitEncoding B
local notation "Front" => listBitEncoding W
local notation "Source" => entryRaySourceBits contextBits d
local notation "State" => prodBitEncoding Source Front
local notation "Key" => entryRayKeyBits P
local notation "Sample" => prodBitEncoding Key W

def rayChildWordsProgram (d : ℕ) :
    Program (List (Fin d)) (List (List (Fin d)))
      (listBitEncoding (finBitEncoding d)) (listBitEncoding (listBitEncoding (finBitEncoding d))) := by
  let letterBits := finBitEncoding d
  let wordBits := listBitEncoding letterBits
  let appendLetter := (appendFramedList letterBits).comp
    ((projectFirst wordBits letterBits).fanout
      ((singletonFramedList letterBits).comp (projectSecond wordBits letterBits)))
  exact (retainedWordRow appendLetter).comp
    ((Program.identity wordBits).fanout (constant wordBits wordBits (List.finRange d)))

@[simp] theorem rayChildWordsProgram_run (pre : List (Fin d)) :
    (rayChildWordsProgram d).run pre = (List.finRange d).map (fun c => pre ++ [c]) := by
  simp [rayChildWordsProgram, retainedWordRow_run]

/-- Read one key per supported prefix and retain the original prefix. -/
def entryRaySampledPrefixesProgram :
    Program (EntryRaySource Context d × List (List (Fin d))) (List (EntryRayKey P × List (Fin d)))
      State (listBitEncoding Sample) := by
  let input := prodBitEncoding Source W
  let optional := entryRayProbeProgram P contextBits fallback operation writer
  let keyAndPrefix := (mapOptionWithRetained (projectSecond Key W) (fallback, [])).comp
    (optional.fanout (projectSecond Source W))
  exact (compactOptionFramedList Sample ((fallback, []), [])).comp
    (retainedWordRow keyAndPrefix)

/-- `(key, pre)` is a sampled prefix exactly when `pre` is in the frontier and the probe of `pre`
    returns `key`. -/
theorem entryRaySampledPrefixesProgram_mem_iff (source : EntryRaySource Context d)
    (frontier : List (List (Fin d))) (key : EntryRayKey P) (pre : List (Fin d)) :
    (key, pre) ∈ (entryRaySampledPrefixesProgram P contextBits fallback operation writer).run
      (source, frontier) ↔ pre ∈ frontier ∧
        (entryRayProbeProgram P contextBits fallback operation writer).run (source, pre) = some key := by
  simp only [entryRaySampledPrefixesProgram, Program.comp_run, compactOptionFramedList_run,
    retainedWordRow_run, mapOptionWithRetained_run, Program.fanout_run, projectSecond_run,
    List.filterMap_map, Function.comp_apply, List.mem_filterMap, id_eq]
  constructor
  · rintro ⟨pre', hpre, hkey⟩
    cases h : (entryRayProbeProgram P contextBits fallback operation writer).run (source, pre') with
    | none => simp [h] at hkey
    | some key' =>
        simp only [h, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hkey
        obtain ⟨rfl, rfl⟩ := hkey
        exact ⟨hpre, h⟩
  · rintro ⟨hpre, hkey⟩
    exact ⟨pre, hpre, by simp [hkey]⟩

/-- There are at most as many sampled prefixes as entries of the frontier. -/
theorem entryRaySampledPrefixesProgram_length_le (source : EntryRaySource Context d)
    (frontier : List (List (Fin d))) :
    ((entryRaySampledPrefixesProgram P contextBits fallback operation writer).run
      (source, frontier)).length ≤ frontier.length := by
  simp only [entryRaySampledPrefixesProgram, Program.comp_run,
    compactOptionFramedList_run, retainedWordRow_run]
  exact (List.length_filterMap_le _ _).trans (by simp)

/-- One exhaustive child expansion, with a single sample per
present prefix. -/
def entryRayChildSamplesProgram :
    Program (EntryRaySource Context d × List (List (Fin d))) (List (EntryRayKey P × List (Fin d)))
      State (listBitEncoding Sample) := by
  let children := (flattenFramedList W).comp (mapFramedList (rayChildWordsProgram d))
  exact (entryRaySampledPrefixesProgram P contextBits fallback operation writer).comp
    ((projectFirst Source Front).fanout (children.comp (projectSecond Source Front)))

/-- `(key, child)` is a child sample exactly when `child` extends a frontier word by one letter and
    the probe of `child` returns `key`. -/
theorem entryRayChildSamplesProgram_mem_iff (source : EntryRaySource Context d)
    (frontier : List (List (Fin d))) (key : EntryRayKey P) (child : List (Fin d)) :
    (key, child) ∈ (entryRayChildSamplesProgram P contextBits fallback operation writer).run
      (source, frontier) ↔
      (∃ parent ∈ frontier, ∃ c : Fin d, child = parent ++ [c]) ∧
      (entryRayProbeProgram P contextBits fallback operation writer).run (source, child) = some key := by
  unfold entryRayChildSamplesProgram
  have expanded : (rayChildWordsProgram d).run =
      (fun parent => (List.finRange d).map (fun c => parent ++ [c])) :=
    funext (rayChildWordsProgram_run (d := d))
  simp only [Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    flattenFramedList_run, mapFramedList_run, expanded]
  rw [entryRaySampledPrefixesProgram_mem_iff]
  constructor
  · rintro ⟨hit, sample⟩
    obtain ⟨words, wordsIn, childIn⟩ := List.mem_flatten.mp hit
    obtain ⟨parent, hp, rfl⟩ := List.mem_map.mp wordsIn
    obtain ⟨c, _, hc⟩ := List.mem_map.mp childIn
    exact ⟨⟨parent, hp, c, hc.symm⟩, sample⟩
  · rintro ⟨⟨parent, hp, c, rfl⟩, sample⟩
    exact ⟨List.mem_flatten.mpr
      ⟨_, List.mem_map.mpr ⟨parent, hp, rfl⟩, List.mem_map.mpr ⟨c, List.mem_finRange c, rfl⟩⟩,
      sample⟩

/-- The untrimmed deduplicated list retains one real child for each
sampled row key. -/
def entryRayDistinctChildrenProgram :
    Program (EntryRaySource Context d × List (List (Fin d))) (List (EntryRayKey P × List (Fin d)))
      State (listBitEncoding Sample) := by
  classical
  exact (dedupFramedListByKey Sample Key (projectFirst Key W)).comp
    (entryRayChildSamplesProgram P contextBits fallback operation writer)

/-- The distinct children have distinct keys. -/
theorem entryRayDistinctChildrenProgram_keys_nodup (source : EntryRaySource Context d)
    (frontier : List (List (Fin d))) :
    (((entryRayDistinctChildrenProgram P contextBits fallback operation writer).run
      (source, frontier)).map Prod.fst).Nodup := by
  classical
  apply dedupFramedListByKey_keys_nodup Sample Key (projectFirst Key W)

/-- Every distinct child is a child sample. -/
theorem entryRayDistinctChildrenProgram_mem (source : EntryRaySource Context d)
    (frontier : List (List (Fin d))) (item : EntryRayKey P × List (Fin d))
    (member : item ∈ (entryRayDistinctChildrenProgram P contextBits fallback operation writer).run
      (source, frontier)) :
    item ∈ (entryRayChildSamplesProgram P contextBits fallback operation writer).run
      (source, frontier) := by
  classical
  exact mem_dedupFramedListByKey_run Sample Key (projectFirst Key W) _ item member

/-- Every child key occurs among the distinct children. -/
theorem entryRayDistinctChildrenProgram_has_key (source : EntryRaySource Context d)
    (frontier : List (List (Fin d))) (key : EntryRayKey P) (pre : List (Fin d))
    (member : (key, pre) ∈ (entryRayChildSamplesProgram P contextBits fallback operation writer).run
      (source, frontier)) :
    ∃ child : List (Fin d),
      (key, child) ∈ (entryRayDistinctChildrenProgram P contextBits fallback operation writer).run
        (source, frontier) := by
  classical
  have seen := (mem_keys_dedupFramedListByKey Sample Key (projectFirst Key W)
    ((entryRayChildSamplesProgram P contextBits fallback operation writer).run
      (source, frontier)) key).mpr (List.mem_map.mpr ⟨_, member, rfl⟩)
  obtain ⟨⟨sameKey, child⟩, member, equal⟩ := List.mem_map.mp seen
  change sameKey = key at equal
  subst sameKey
  exact ⟨child, member⟩

/-- Trim at the fixed physical capacity for a total step program.
On valid marginals every distinct child fits this capacity. -/
def entryRayFrontierStepProgram :
    Program (EntryRaySource Context d × List (List (Fin d))) (List (List (Fin d))) State Front :=
  (takeFramedList W).comp ((constant State natBitEncoding d).fanout
    ((mapFramedList (projectSecond Key W)).comp
      (entryRayDistinctChildrenProgram P contextBits fallback operation writer)))

/-- The next frontier consists of the first `d` distinct children of the frontier. -/
@[simp] theorem entryRayFrontierStepProgram_run (source : EntryRaySource Context d)
    (frontier : List (List (Fin d))) :
    (entryRayFrontierStepProgram P contextBits fallback operation writer).run (source, frontier) =
      (((entryRayDistinctChildrenProgram P contextBits fallback operation writer).run
        (source, frontier)).map Prod.snd).take d := by
  simp only [entryRayFrontierStepProgram, Program.comp_run, Program.fanout_run,
    constant_run, mapFramedList_run, takeFramedList_run]
  rfl

/-- Every element of the next frontier is a child. -/
theorem entryRayFrontierStepProgram_mem_child (source : EntryRaySource Context d)
    (frontier : List (List (Fin d))) (child : List (Fin d))
    (member : child ∈ (entryRayFrontierStepProgram P contextBits fallback operation writer).run
      (source, frontier)) :
    ∃ parent ∈ frontier, ∃ c : Fin d, child = parent ++ [c] := by
  rw [entryRayFrontierStepProgram_run] at member
  obtain ⟨⟨key, pre⟩, kept, rfl⟩ := List.mem_map.mp (List.mem_of_mem_take member)
  exact ((entryRayChildSamplesProgram_mem_iff P contextBits fallback operation writer
    source frontier key pre).mp
      (entryRayDistinctChildrenProgram_mem P contextBits fallback operation writer source frontier
        (key, pre) kept)).1

end SymPlGH.Problem.CaiChen
