module

public import SymPlGH.Problem.CompiledWordOwnerEarlier

/-!
# Old word columns are stable under replay
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured

private theorem routeFold_prefix_length {α β : Type} (step : List α → β → List α)
    (extendsTable : ∀ prior x, ∃ entry, step prior x = prior ++ [entry])
    (prior : List α) (rows : List β) :
    prior <+: rows.foldl step prior ∧ (rows.foldl step prior).length = prior.length+rows.length := by
  induction rows generalizing prior with
  | nil => exact ⟨List.prefix_rfl,by simp⟩
  | cons row tail ih =>
    obtain ⟨value,appended⟩ := extendsTable prior row
    obtain ⟨kept,count⟩ := ih (step prior row)
    change prior <+: tail.foldl step (step prior row) ∧
      (tail.foldl step (step prior row)).length = prior.length+(row::tail).length
    refine ⟨(show prior <+: step prior row from appended ▸ List.prefix_append _ _).trans kept,?_⟩
    rw [count,appended,List.length_append,List.length_singleton,List.length_cons]
    omega

/-- There is one block route per word. -/
theorem addressedWordBlockRoutesProgram_length {cols : ℕ}
    (route : Program (ℕ × Bool) (WordBlockRoute cols) (prodBitEncoding natBitEncoding boolBitEncoding)
      (wordBlockRouteBits cols)) (words : AddressedWord) :
    ((addressedWordBlockRoutesProgram route).run words).length = words.length := by
  rw [addressedWordBlockRoutesProgram_run]
  calc
    _ = ([] : List (WordBlockRoute cols)).length + words.length :=
      (routeFold_prefix_length _ (fun _ _ => ⟨_,rfl⟩) [] words).2
    _ = _ := Nat.zero_add _

/-- Extending the word list extends the block routes. -/
theorem addressedWordBlockRoutesProgram_prefix {cols : ℕ}
    (route : Program (ℕ × Bool) (WordBlockRoute cols) (prodBitEncoding natBitEncoding boolBitEncoding)
      (wordBlockRouteBits cols)) {before after : AddressedWord} (retained : before <+: after) :
    (addressedWordBlockRoutesProgram route).run before <+: (addressedWordBlockRoutesProgram route).run after := by
  obtain ⟨suffix,rfl⟩ := retained
  rw [addressedWordBlockRoutesProgram_run,addressedWordBlockRoutesProgram_run,List.foldl_append]
  exact (routeFold_prefix_length _ (fun _ _ => ⟨_,rfl⟩) _ suffix).1

variable {Kind Binding : Type} {a w cols : ℕ}
  (kindBits : BitEncoding Kind) (bindingBits : BitEncoding Binding)
  (kinds : StripColumnKinds Kind cols) (ports : Fin 2 ↪ Fin w)
  (letter : Program (Binding × ℕ × (ℕ × Bool)) (Fin cols → Kind × (Fin a → Option CornerAddress))
    (prodBitEncoding bindingBits (prodBitEncoding natBitEncoding (prodBitEncoding natBitEncoding boolBitEncoding)))
    (finitePiBitEncoding (fun _ : Fin cols => prodBitEncoding kindBits
      (finitePiBitEncoding (fun _ : Fin a => optionBitEncoding cornerAddressBits)))))
  (route : Program (ℕ × Bool) (WordBlockRoute cols) (prodBitEncoding natBitEncoding boolBitEncoding)
    (wordBlockRouteBits cols))

local notation "Strip" => addressedWordStripRosterProgram kindBits bindingBits kinds ports letter route

/-- Replaying more words leaves each original instruction in place.
In particular the choice of middle block at an old composition
uses the same right-factor route. -/
theorem addressedWordStripRosterProgram_prefix_of_letterReads {n : ℕ} (d : WordDag ℕ n) (after : AddressedWord)
    (retained : d.addressedWord <+: after) (prior next : Binding) (column : Fin cols)
    (sameLetter : ∀ (i : ℕ) (row : AddressedWordRow) (packet : ℕ × Bool),
      d.addressedWord[i]? = some row → row.1 = some packet →
        letter.run (prior,i,packet) = letter.run (next,i,packet)) :
    ((Strip).run (prior,d.addressedWord,(0,column))).1 <+:
      ((Strip).run (next,after,(0,column))).1 := by
  let old := (addressedWordBlockRoutesProgram route).run d.addressedWord
  let full := (addressedWordBlockRoutesProgram route).run after
  have routePrefix := addressedWordBlockRoutesProgram_prefix route retained
  have width : old.length = n :=
    (addressedWordBlockRoutesProgram_length route d.addressedWord).trans (WordDag.addressedWord_length d)
  have routesAgree (i : ℕ) (atOld : i < n) : full[i]? = old[i]? := by
    obtain ⟨extra,split⟩ := routePrefix
    change old ++ extra = full at split
    rw [← split,List.getElem?_append_left (by rwa [width])]
  obtain ⟨suffix,extended⟩ := retained
  simp only [addressedWordStripRosterProgram_run]
  change (d.addressedWord.mapIdx (fun i row => stripColumnInstruction kindBits bindingBits kinds ports letter prior
    old i row)) <+: (after.mapIdx (fun i row => stripColumnInstruction kindBits bindingBits kinds ports letter next full
        i row))
  rw [← extended,List.mapIdx_append]
  have same : d.addressedWord.mapIdx (fun i row => stripColumnInstruction kindBits bindingBits kinds ports letter next
       full i row) = d.addressedWord.mapIdx (fun i row =>
           stripColumnInstruction kindBits bindingBits kinds ports letter prior
       old i row) := by
    apply List.ext_getElem?
    intro i
    simp only [List.getElem?_mapIdx]
    cases read : d.addressedWord[i]? with
    | none => rfl
    | some row =>
      have available := (List.getElem?_eq_some_iff.mp read).1
      rw [WordDag.addressedWord_length] at available
      simp only [Option.map_some,Option.some.injEq]
      funext c
      unfold stripColumnInstruction
      split
      · rename_i operator
        obtain ⟨first,second⟩ := addressed_operands_earlier d i row read operator
        split
        · dsimp only
          rw [routesAgree _ (first.trans available)]
        · rename_i forward
          dsimp only
          rw [routesAgree _ ((second (Bool.eq_false_of_not_eq_true forward)).trans available)]
      · dsimp only
        cases name : row.1 with
        | none => rfl
        | some chosen =>
          simp only [Option.map_some,Option.getD_some,sameLetter i row chosen read name]
  rw [same]
  exact List.prefix_append _ _

end SymPlGH.Record
