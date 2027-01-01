module

public import SymPlGH.Complexity.Structured.MalTsevQuotientSeedRepresentatives
public import SymPlGH.Complexity.Structured.MalTsevPointwiseProgram
public import SymPlGH.Complexity.Structured.FinitePiGet
public import SymPlGH.Complexity.Structured.FramedOptionCompact
public import SymPlGH.Complexity.Structured.OptionMap

/-!
# One paid round of quotient representatives

Keep the old representative words. For every triple of occupied
slots, compute its pointwise Mal'tsev combination and label that
new word with the same oracle.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

noncomputable section

variable {d r : ℕ} {Context : Type}

local notation "Word" => List (Fin d)
local notation "Table" => Fin r → Option (List (Fin d))
local notation "W" => listBitEncoding (finBitEncoding d)
local notation "R" => listBitEncoding W
local notation "T" => quotientRepresentativeBits d r
local notation "O" => optionBitEncoding W

/-- Combine the specified representative words when all three
slots are occupied. The occupied words stay in their original encoding. -/
def combineQuotientRepresentativesProgram (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) (first second third : Fin r) :
    Program Table (Option Word) T O := by
  let slot := finitePiGet (fun _ : Fin r => O)
  let flags := (optionIsSome W).comp (slot first)
  let flags' := ((optionIsSome W).comp (slot second)).fanout ((optionIsSome W).comp (slot third))
  let all := ofFiniteDomain (prodBitEncoding boolBitEncoding (prodBitEncoding boolBitEncoding boolBitEncoding))
    boolBitEncoding fun mark => mark.1 && mark.2.1 && mark.2.2
  let read i := (optionGetD W []).comp (slot i)
  let value := (malTsevPointwiseProgram d fallback operation).comp
    (((read first).fanout (read second)).fanout (read third))
  let present := (optionSome W).comp value
  exact (selectByBool O).comp ((all.comp (flags.fanout flags')).fanout (present.fanout (constant T O none)))

/-- The program combines the representatives in three occupied slots pointwise by the operation,
    and returns `none` if a slot is empty. -/
theorem combineQuotientRepresentativesProgram_run (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) (first second third : Fin r) (table : Table) :
    (combineQuotientRepresentativesProgram fallback operation first second third).run table =
      (table first).bind (fun x => (table second).bind fun y => (table third).map fun z =>
        (malTsevPointwiseProgram d fallback operation).run ((x,y),z)) := by
  simp only [combineQuotientRepresentativesProgram, Program.comp_run, Program.fanout_run,
    selectByBool_run, ofFiniteDomain_run, optionIsSome_run, finitePiGet_run,
    optionGetD_run, optionSome_run, constant_run]
  cases table first <;> cases table second <;> cases table third <;> rfl

def quotientCombinationWordsProgram (fallback : Fin d) (operation : Fin d → Fin d → Fin d → Fin d) :
    Program Table (List Word) T R := by
  let slot := finitePiGet (fun _ : Fin r => O)
  let old := listFixedPrograms T O (List.ofFn slot)
  let triples : Finset (Fin r × Fin r × Fin r) := Finset.univ
  let next := listFixedPrograms T O (triples.toList.map fun (a,b,c) =>
    combineQuotientRepresentativesProgram fallback operation a b c)
  exact (compactOptionFramedList W []).comp ((appendFramedList O).comp (old.fanout next))

private theorem mem_quotientCombinationWordsProgram_iff (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) (table : Table) (word : Word) :
    word ∈ (quotientCombinationWordsProgram fallback operation).run table ↔
      (∃ i, table i = some word) ∨
      ∃ a b c : Fin r, ∃ x y z : Word, table a = some x ∧ table b = some y ∧ table c = some z ∧
        (malTsevPointwiseProgram d fallback operation).run ((x,y),z) = word := by
  simp only [quotientCombinationWordsProgram, Program.comp_run, Program.fanout_run,
    compactOptionFramedList_run, appendFramedList_run, listFixedPrograms_run, List.mem_filterMap,
    List.mem_append, List.map_ofFn, List.mem_ofFn, List.map_map, List.mem_map, Function.comp_apply,
    finitePiGet_run]
  constructor
  · rintro ⟨entry,(⟨i,same⟩ | ⟨⟨a,b,c⟩,_,same⟩),read⟩
    · exact Or.inl ⟨i,same.trans read⟩
    · change (combineQuotientRepresentativesProgram fallback operation a b c).run table = entry at same
      rw [combineQuotientRepresentativesProgram_run] at same
      have live := same.trans read
      cases ha : table a with
      | none => simp [ha] at live
      | some x =>
        cases hb : table b with
        | none => simp [ha,hb] at live
        | some y =>
          cases hc : table c with
          | none => simp [ha,hb,hc] at live
          | some z =>
            exact Or.inr ⟨a,b,c,x,y,z,ha,hb,hc,by simpa only [ha,hb,hc,Option.bind_some,Option.map_some,
              Option.some.injEq] using live⟩
  · rintro (⟨i,read⟩ | ⟨a,b,c,x,y,z,ha,hb,hc,read⟩)
    · exact ⟨some word,Or.inl ⟨i,read⟩,rfl⟩
    · refine ⟨some word,Or.inr ⟨(a,b,c),Finset.mem_toList.mpr (Finset.mem_univ _),?_⟩,rfl⟩
      change (combineQuotientRepresentativesProgram fallback operation a b c).run table = some word
      rw [combineQuotientRepresentativesProgram_run, ha, hb, hc]
      exact congrArg some read

/-- One closure round on the original context and its representative table. -/
def quotientRepresentativeRoundProgram (bits : BitEncoding Context)
    (label : Program (Context × List (Fin d)) (Fin r) (prodBitEncoding bits W) (finBitEncoding r))
    (fallback : Fin d) (operation : Fin d → Fin d → Fin d → Fin d) :
    Program (Context × Table) Table (prodBitEncoding bits T) T :=
  (quotientSeedRepresentativesProgram bits label).comp
    ((projectFirst bits T).fanout
      ((quotientCombinationWordsProgram fallback operation).comp (projectSecond bits T)))

/-- The slot chosen by one round is an actual old or newly combined word,
and the output labels are exactly the labels of those words. -/
theorem quotientRepresentativeRoundProgram_sound (bits : BitEncoding Context)
    (label : Program (Context × List (Fin d)) (Fin r) (prodBitEncoding bits W) (finBitEncoding r))
    (fallback : Fin d) (operation : Fin d → Fin d → Fin d → Fin d)
    (context : Context) (table : Table) (i : Fin r) (word : Word)
    (read : (quotientRepresentativeRoundProgram bits label fallback operation).run (context,table) i = some word) :
    label.run (context,word) = i ∧
      ((∃ j, table j = some word) ∨
        ∃ a b c : Fin r, ∃ x y z : Word, table a = some x ∧ table b = some y ∧ table c = some z ∧
          (malTsevPointwiseProgram d fallback operation).run ((x,y),z) = word) := by
  have info := quotientSeedRepresentativesProgram_sound bits label context
    ((quotientCombinationWordsProgram fallback operation).run table) i word read
  exact ⟨info.2,(mem_quotientCombinationWordsProgram_iff fallback operation table word).mp info.1⟩

/-- If a word already occupies some slot, or is the pointwise combination of three occupied
    representatives, then after one representative round the slot of its label is occupied. -/
theorem quotientRepresentativeRoundProgram_complete (bits : BitEncoding Context)
    (label : Program (Context × List (Fin d)) (Fin r) (prodBitEncoding bits W) (finBitEncoding r))
    (fallback : Fin d) (operation : Fin d → Fin d → Fin d → Fin d)
    (context : Context) (table : Table) (i : Fin r) (word : Word)
    (read : label.run (context,word) = i)
    (occurs : (∃ j, table j = some word) ∨
      ∃ a b c : Fin r, ∃ x y z : Word, table a = some x ∧ table b = some y ∧ table c = some z ∧
        (malTsevPointwiseProgram d fallback operation).run ((x,y),z) = word) :
    ∃ next, (quotientRepresentativeRoundProgram bits label fallback operation).run (context,table) i = some next :=
  quotientSeedRepresentativesProgram_complete bits label context _
    i ⟨word,(mem_quotientCombinationWordsProgram_iff fallback operation table word).mpr occurs,read⟩

end
end SymPlGH.Complexity.Structured
