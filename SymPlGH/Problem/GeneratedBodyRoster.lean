module

public import SymPlGH.Problem.Numbered.NumberedBodyNextEdit

/-!
# Write and retain the edits selected from bounded original rows

The selected child is charged to the original input context. At
each edit only the actual roster and numerical instructions are
materialized. The two selectors can retain their full histories
without expanding the represented objects.
-/

@[expose] public section

namespace SymPlGH

open PlanarHom PlanarHom.Complexity PairProjectionMachines ListFlattenMachines Polynomial

/-- A body edit: a kind, a position and a list of numbers. -/
abbrev BodyEdit := ℕ × (ℕ × List ℕ)
abbrev GeneratedBodyRoster.N := BitEncoding.nat
open GeneratedBodyRoster
abbrev GeneratedBodyRoster.L := N.list
abbrev GeneratedBodyRoster.Ed := N.prod (N.prod L)
abbrev GeneratedBodyRoster.Output := L.prod Ed.list
/-- The context of body edits. -/
abbrev BodyEditContext := List ℕ × List (List ℕ)
abbrev GeneratedBodyRoster.Context := L.prod L.list

variable {C : Type}

/-- Keep the original tables, write the chosen edit, and save it in
reverse order for a single reversal when the fold finishes. -/
def generatedBodyStep (choose : C × List ℕ → BodyEdit) (state : C × (List ℕ × List BodyEdit)) :
    C × (List ℕ × List BodyEdit) :=
  let current := state.2.1
  let edit := choose (state.1,current)
  (state.1,writeBodyRoster (current,edit),edit :: state.2.2)

private theorem fp_generatedBodyStep (code : Complexity.BitEncoding C) (choose : C × List ℕ → BodyEdit)
    (fp_choose : FP (code.prod L) Ed choose) :
    FP (code.prod Output) (code.prod Output) (generatedBodyStep choose) := by
  let context := fp_fst code Output
  let content := fp_snd code Output
  let rows := content.comp (fp_fst L Ed.list)
  let history := content.comp (fp_snd L Ed.list)
  let edit := (context.pair rows).comp fp_choose
  let next := (rows.pair edit).comp fp_writeBodyRoster
  let save := (edit.pair history).comp (ListMutationMachines.fp_cons Ed)
  exact context.pair (next.pair save)

private theorem encodedEdit_le (row : List ℕ) (edit : BodyEdit) (contextSize : ℕ)
    (cursor : edit.1 ≤ row.length) (cut : edit.2.1 ≤ row.length + 2) (child : payloadSize N edit.2.2 ≤ contextSize) :
    (Ed.encode edit).length ≤ 4 * payloadSize N row + 3 * contextSize + 7 := by
  have cursorWord := (encodeNat_length_le edit.1).trans cursor
  have cutWord := (encodeNat_length_le edit.2.1).trans cut
  have childWord := (word_length_le_payload N edit.2.2).trans (by omega : _ ≤ 3*contextSize+1)
  have total := BitEncoding.prod_length N (N.prod L) edit
  have rest := BitEncoding.prod_length N L edit.2
  have size : row.length ≤ payloadSize N row := by rw [payloadSize_eq]; omega
  change (Ed.encode edit).length = _ at total
  rw [total,rest]
  change 2*(BitEncoding.nat.encode edit.1).length+
    (2*(BitEncoding.nat.encode edit.2.1).length+(L.encode edit.2.2).length+1)+1 ≤ _
  change (L.encode edit.2.2).length ≤ 3*contextSize+1 at childWord
  omega

private theorem generated_body_edit_sizes (code : Complexity.BitEncoding C) (choose : C × List ℕ → BodyEdit)
    (bounded : ∀ context row, let edit := choose (context,row)
      edit.1 ≤ row.length ∧ edit.2.1 ≤ row.length + 2 ∧ payloadSize N edit.2.2 ≤ (code.encode context).length)
    (context : C) (old : List ℕ) (history : List BodyEdit) (fuel : List ℕ) :
    let state := fuel.foldl (fun state _ => generatedBodyStep choose state) (context,old,history)
    let tables := (code.encode context).length
    let rowLimit := payloadSize N old + fuel.length * tables
    state.1 = context ∧ payloadSize N state.2.1 ≤ rowLimit ∧
      payloadSize Ed state.2.2 ≤ payloadSize Ed history + fuel.length * (8*rowLimit+6*tables+15) := by
  induction fuel using List.reverseRecOn with
  | nil => simp
  | append_singleton preceding marker ih =>
    let state := preceding.foldl (fun state (_ : ℕ) => generatedBodyStep choose state) (context,old,history)
    let tables := (code.encode context).length
    let before := payloadSize N old + preceding.length * tables
    let after := payloadSize N old + (preceding.length+1) * tables
    have envelope : before ≤ after := by dsimp [before,after]; rw [Nat.add_mul]; omega
    have stage : state.1 = context ∧ payloadSize N state.2.1 ≤ before ∧
        payloadSize Ed state.2.2 ≤ payloadSize Ed history + preceding.length * (8*before+6*tables+15) := ih
    let edit := choose (state.1,state.2.1)
    have paid : edit.1 ≤ state.2.1.length ∧ edit.2.1 ≤ state.2.1.length + 2 ∧ payloadSize N edit.2.2 ≤ tables := by
      dsimp only [edit,tables]
      rw [stage.1]
      exact bounded context state.2.1
    have oneSize := encodedEdit_le state.2.1 edit tables paid.1 paid.2.1 paid.2.2
    have oldSize := writeBodyRoster_payload state.2.1 edit
    have single : payloadSize Ed [edit] ≤ 8*before+6*tables+15 := by
      rw [payloadSize_eq]
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,List.length_singleton]
      omega
    have saved := payloadSize_append Ed [edit] state.2.2
    have extended : payloadSize Ed (edit :: state.2.2) ≤
        payloadSize Ed history + (preceding.length+1) * (8*after+6*tables+15) := by
      have charge : 8*before+6*tables+15 ≤ 8*after+6*tables+15 := by omega
      have allPast := Nat.mul_le_mul_left preceding.length charge
      have recorded := stage.2.2
      change payloadSize Ed (edit :: state.2.2) = _ at saved
      rw [Nat.add_mul]
      omega
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,List.length_append,List.length_singleton]
    change state.1 = context ∧ payloadSize N (writeBodyRoster (state.2.1,edit)) ≤ after ∧ _
    refine ⟨stage.1,?_,extended⟩
    calc
      payloadSize N (writeBodyRoster (state.2.1,edit)) ≤
          payloadSize N state.2.1+payloadSize N edit.2.2 := oldSize
      _ ≤ before+tables := Nat.add_le_add stage.2.1 paid.2.2
      _ = after := by dsimp only [before,after]; rw [Nat.add_mul]; omega

private theorem fp_generatedBodyHistory (code : Complexity.BitEncoding C) (choose : C × List ℕ → BodyEdit)
    (fp_choose : FP (code.prod L) Ed choose)
    (bounded : ∀ context row, let edit := choose (context,row)
      edit.1 ≤ row.length ∧ edit.2.1 ≤ row.length + 2 ∧ payloadSize N edit.2.2 ≤ (code.encode context).length) :
    FP ((code.prod Output).prod L) (code.prod Output)
      (fun p => p.2.foldl (fun state _ => generatedBodyStep choose state) p.1) := by
  let bound : Polynomial ℕ := Polynomial.C 200 * (X+1)^3
  have step : FP ((code.prod Output).prod N) (code.prod Output)
      (fun p => generatedBodyStep choose p.1) :=
    (fp_fst (code.prod Output) N).comp (fp_generatedBodyStep code choose fp_choose)
  apply ListFoldMachines.fp_foldl N (code.prod Output) (fun state _ => generatedBodyStep choose state) step bound
  rintro ⟨context,row,history⟩ fuel i _
  let n := (((code.prod Output).prod L).encode ((context,row,history),fuel)).length
  let steps := fuel.take i
  let state := steps.foldl (fun state (_ : ℕ) => generatedBodyStep choose state) (context,row,history)
  let tables := (code.encode context).length
  have nRead : n = 2*(2*tables+2*(L.encode row).length+(Ed.list.encode history).length+2)+
      (L.encode fuel).length+1 := by
    dsimp only [n,tables,Output]
    simp only [BitEncoding.prod_length]
    omega
  have tSmall : tables ≤ n := by omega
  have kSmall : steps.length ≤ n := by
    have size : fuel.length ≤ (L.encode fuel).length := BitEncoding.list_length_le N fuel
    have count : steps.length ≤ fuel.length := by simp [steps]
    exact count.trans (size.trans (by omega))
  have rowSize : payloadSize N row ≤ (L.encode row).length := payloadSize_le_word N row
  have rowSmall : payloadSize N row ≤ n := rowSize.trans (by omega)
  have historySmall : payloadSize Ed history ≤ n := (payloadSize_le_word Ed history).trans (by omega)
  have rowLimit : payloadSize N row + steps.length * tables ≤ n + n*n :=
    Nat.add_le_add rowSmall (Nat.mul_le_mul kSmall tSmall)
  obtain ⟨same,rows,historyRows⟩ := generated_body_edit_sizes code choose bounded context row history steps
  have boundRows : payloadSize N state.2.1 ≤ n + n*n := rows.trans rowLimit
  have boundHistory : payloadSize Ed state.2.2 ≤ n+n*(8*(n+n*n)+6*n+15) := by
    apply historyRows.trans
    have charge : 8*(payloadSize N row+steps.length*tables)+6*tables+15 ≤ 8*(n+n*n)+6*n+15 :=
      Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 rowLimit) (Nat.mul_le_mul_left 6 tSmall)) le_rfl
    exact Nat.add_le_add historySmall (Nat.mul_le_mul kSmall charge)
  have rowWord := word_length_le_payload N state.2.1
  have histWord := word_length_le_payload Ed state.2.2
  change ((code.prod Output).encode state).length ≤ bound.eval n
  simp only [bound,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_add,
    Polynomial.eval_X,Polynomial.eval_one,Output,BitEncoding.prod_length]
  change state.1 = context at same
  rw [same]
  nlinarith only [tSmall,boundRows,boundHistory,rowWord,histWord]

/-- The full roster and chronological edit list are computable in
polynomial time, using a number of steps equal to the fuel length. -/
def generatedBodyRoster (choose : C × List ℕ → BodyEdit)
    (input : C × (List ℕ × List ℕ)) : List ℕ × List BodyEdit :=
  let result := input.2.2.foldl (fun state _ => generatedBodyStep choose state) (input.1,input.2.1,[])
  (result.2.1,result.2.2.reverse)

private theorem generatedBodyHistory_append (choose : C × List ℕ → BodyEdit)
    (context : C) (row : List ℕ) (earlier : List BodyEdit) (fuel : List ℕ) :
    let later := fuel.foldl (fun state _ => generatedBodyStep choose state) (context,row,[])
    fuel.foldl (fun state _ => generatedBodyStep choose state) (context,row,earlier) =
      (later.1,later.2.1,later.2.2 ++ earlier) := by
  induction fuel generalizing row earlier with
  | nil => rfl
  | cons marker tail ih =>
    let edit := choose (context,row)
    let next := writeBodyRoster (row,edit)
    let kept := tail.foldl (fun state (_ : ℕ) => generatedBodyStep choose state) (context,next,[edit])
    rw [List.foldl_cons,List.foldl_cons]
    change tail.foldl (fun state (_ : ℕ) => generatedBodyStep choose state)
      (context,next,edit :: earlier) = (kept.1,kept.2.1,kept.2.2 ++ earlier)
    dsimp only [kept]
    rw [ih next (edit :: earlier),ih next [edit]]
    simp only [List.append_assoc,List.singleton_append]

/-- The first printed instruction is exactly the selection on the
current row. Later instructions use the new row after that edit. -/
theorem generatedBodyRoster_cons (choose : C × List ℕ → BodyEdit)
    (context : C) (row : List ℕ) (marker : ℕ) (fuel : List ℕ) :
    let edit := choose (context,row)
    let next := generatedBodyRoster choose (context,writeBodyRoster (row,edit),fuel)
    generatedBodyRoster choose (context,row,marker :: fuel) = (next.1,edit :: next.2) := by
  let edit := choose (context,row)
  let next := writeBodyRoster (row,edit)
  let state (history : List BodyEdit) := fuel.foldl
    (fun state (_ : ℕ) => generatedBodyStep choose state) (context,next,history)
  change ((state [edit]).2.1,(state [edit]).2.2.reverse) = ((state []).2.1,edit :: (state []).2.2.reverse)
  dsimp only [state]
  rw [generatedBodyHistory_append choose context next [edit] fuel]
  simp

/-- The consumed interval may be as wide as the current row. -/
theorem fp_generatedBodyRoster_boundedCut (code : Complexity.BitEncoding C) (choose : C × List ℕ → BodyEdit)
    (fp_choose : FP (code.prod L) Ed choose)
    (bounded : ∀ context row, let edit := choose (context,row)
      edit.1 ≤ row.length ∧ edit.2.1 ≤ row.length + 2 ∧ payloadSize N edit.2.2 ≤ (code.encode context).length) :
    FP (code.prod (L.prod L)) Output (generatedBodyRoster choose) := by
  let context := fp_fst code (L.prod L)
  let args := fp_snd code (L.prod L)
  let row := args.comp (fp_fst L L)
  let fuel := args.comp (fp_snd L L)
  let initial := context.pair (row.pair (fp_const (code.prod (L.prod L)) Ed.list []))
  let final := (initial.pair fuel).comp (fp_generatedBodyHistory code choose fp_choose bounded)
  let result := final.comp (fp_snd code Output)
  exact (result.comp (fp_fst L Ed.list)).pair
    (result.comp ((fp_snd L Ed.list).comp (ListReverseMachines.fp_reverse Ed)))

/-- The generated body roster is polynomial-time computable. -/
theorem fp_generatedBodyRoster (code : Complexity.BitEncoding C) (choose : C × List ℕ → BodyEdit)
    (fp_choose : FP (code.prod L) Ed choose)
    (bounded : ∀ context row, let edit := choose (context,row)
      edit.1 ≤ row.length ∧ edit.2.1 ≤ 2 ∧ payloadSize N edit.2.2 ≤ (code.encode context).length) :
    FP (code.prod (L.prod L)) Output (generatedBodyRoster choose) := by
  apply fp_generatedBodyRoster_boundedCut code choose fp_choose
  intro context row
  obtain ⟨cursor,cut,child⟩ := bounded context row
  exact ⟨cursor,cut.trans (by omega),child⟩

private theorem bodyRowAfterMate_payload (a : ℕ) (row : List ℕ) :
    payloadSize N (bodyRowAfterMate (a,row)) ≤ payloadSize N row := by
  let before := row.take (row.idxOf a)
  let after := row.drop (row.idxOf a+1)
  have direct : writeBodyRoster (row,row.idxOf a,1,[]) = before ++ after := rfl
  have recut : bodyRowAfterMate (a,row) = after ++ before := rfl
  rw [recut,payloadSize_append,Nat.add_comm,← payloadSize_append,← direct]
  exact (writeBodyRoster_payload row (row.idxOf a,1,[])).trans_eq (by simp [payloadSize,BitEncoding.frames])

private theorem bodyOwnerRow_payload (a : ℕ) (table : List (List ℕ)) :
    payloadSize N (numberedBodyOwnerRow (a,table)) ≤ (L.list.encode table).length := by
  change payloadSize N ((table.filter (fun row => decide (a ∈ row))).headD []) ≤ _
  cases found : table.filter (fun row => decide (a ∈ row)) with
  | nil => simp [payloadSize,BitEncoding.frames]
  | cons row rest =>
    have member : row ∈ table := List.mem_of_mem_filter (found.symm ▸ List.mem_cons_self ..)
    have size := ListMapMachines.mem_le_sum_map (fun row => (L.encode row).length) member
    have allRows := payloadSize_le_word L table
    rw [payloadSize_eq] at allRows
    simp only [List.headD_cons]
    calc
      payloadSize N row ≤ (L.encode row).length := payloadSize_le_word N row
      _ ≤ (table.map (fun row => (L.encode row).length)).sum := size
      _ ≤ (L.list.encode table).length := by omega

/-- The selected forest itself supplies the step count and membership
list. The original rotation table is read without duplicating words. -/
def numberedBodyForestRoster (input : BodyEditContext × List ℕ) : List ℕ × List BodyEdit :=
  generatedBodyRoster numberedNextBodyGraft (input.1,input.2,input.1.1)

/-- The numbered body forest roster is computable in polynomial time. -/
theorem fp_numberedBodyForestRoster : FP (Context.prod L) Output numberedBodyForestRoster := by
  have limit (context : BodyEditContext) (row : List ℕ) : let edit := numberedNextBodyGraft (context,row)
      edit.1 ≤ row.length ∧ edit.2.1 ≤ 2 ∧ payloadSize N edit.2.2 ≤ (Context.encode context).length := by
    have tableSmall : (L.list.encode context.2).length ≤ (Context.encode context).length := by
      simp only [Context,BitEncoding.prod_length]
      omega
    simp only [numberedNextBodyGraft]
    split
    · simp [payloadSize,BitEncoding.frames]
    · let d := (numberedBodyForestPorts (context.1,row)).headD 0
      let a := bodyDartMate d
      exact ⟨List.idxOf_le_length,(show 1 ≤ 2 by decide),
        (bodyRowAfterMate_payload a (numberedBodyOwnerRow (a,context.2))).trans
          ((bodyOwnerRow_payload a context.2).trans tableSmall)⟩
  let context := fp_fst Context L
  let row := fp_snd Context L
  let fuel := context.comp (fp_fst L L.list)
  exact (context.pair (row.pair fuel)).comp (fp_generatedBodyRoster Context _ fp_numberedNextBodyGraft limit)

/-- The selected residual list supplies the number of cap steps. -/
def numberedBodyResidualRoster (input : List ℕ × List ℕ) : List ℕ × List BodyEdit :=
  generatedBodyRoster numberedNextBodyCap (input.1,input.2,input.1)

/-- The numbered body residual roster is computable in polynomial time. -/
theorem fp_numberedBodyResidualRoster : FP (L.prod L) Output numberedBodyResidualRoster := by
  have limit (context row : List ℕ) : let edit := numberedNextBodyCap (context,row)
      edit.1 ≤ row.length ∧ edit.2.1 ≤ 2 ∧ payloadSize N edit.2.2 ≤ (L.encode context).length := by
    simp only [numberedNextBodyCap]
    split
    · simp [payloadSize,BitEncoding.frames]
    · simp [List.idxOf_le_length,payloadSize,BitEncoding.frames]
  let cut := fp_fst L L
  let row := fp_snd L L
  exact (cut.pair (row.pair cut)).comp (fp_generatedBodyRoster L _ fp_numberedNextBodyCap limit)

end SymPlGH
