module

public import SymPlGH.Problem.SavedHostWordFold
public import SymPlGH.Core.Native.NativeWordAddressedTraceProgram

/-!
# Compile the actual saved host word in polynomial time

The checked postorder scan appends at most three instructions
per node. It operates on typed addresses and never decodes the
words at those addresses into lists of letters.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

abbrev N_savedHostWordProgram := natBitEncoding
abbrev W_savedHostWordProgram := addressedWordBits
abbrev R_savedHostWordProgram := savedHostWordRosterBits
abbrev T_savedHostWordProgram := layeredHostInstructionBits archivedHostFringeBits
abbrev SavedHostWordProgram.Tape := listBitEncoding T_savedHostWordProgram
open SavedHostWordProgram
abbrev SavedHostWordProgram.Env := prodBitEncoding W_savedHostWordProgram R_savedHostWordProgram
abbrev Input_savedHostWordProgram := prodBitEncoding Env Tape
abbrev SavedHostWordProgram.Out := prodBitEncoding W_savedHostWordProgram N_savedHostWordProgram
private abbrev Name := optionBitEncoding (prodBitEncoding N_savedHostWordProgram boolBitEncoding)

private def fitsOld (n : ℕ) (r : SavedHostWordRoster) : ArchivedHostToken → Prop
  | .inl (tag,_) => tag.elim r.1 (fun f => f.2.2) < n
  | .inr (.inl (a,_)) => r.2[a]?.getD 0 < n
  | .inr (.inr _) => True

/-- Each ordinary scan step appends typed instructions. The
constructor bound does not depend on the expanded words. -/
private theorem local_fits {n : ℕ} (d : WordDag ℕ n) (stack : List ℕ) (roster : SavedHostWordRoster)
    (token : ArchivedHostToken) (tokenFits : fitsOld n roster token)
    (stackFits : ∀ i ∈ stack, i < n) :
    ∃ (m : ℕ) (after : WordDag ℕ m) (result : List ℕ),
      savedHostWordStep.run (((d.addressedWord,stack),roster),token) = ((after.addressedWord,result),roster) ∧
      n ≤ m ∧ m ≤ n+3 ∧ result.length ≤ stack.length+1 ∧
      (∀ j ∈ result, j < m) ∧
      after.addressedWord.filterMap Prod.fst = d.addressedWord.filterMap Prod.fst := by
  rcases token with ⟨tag,hints⟩ | (⟨address,hints⟩ | ⟨kind,hints⟩)
  · refine ⟨n,d,tag.elim roster.1 (fun f => f.2.2) :: stack,savedHostWordStep_leaf _ _ _ _ _,
      le_rfl,by omega,le_rfl,?_,rfl⟩
    intro j visit
    rcases List.mem_cons.mp visit with atLeaf | prior
    · rw [atLeaf]
      exact tokenFits
    · exact stackFits j prior
  · cases stack with
    | nil =>
      exact ⟨n,d,[],savedHostWordStep_emptyStrip _ _ _ _,le_rfl,by omega,by simp,
        fun _ h => (List.not_mem_nil h).elim,rfl⟩
    | cons i tail =>
      let child : Fin n := ⟨i,stackFits i List.mem_cons_self⟩
      let strip : Fin n := ⟨roster.2[address]?.getD 0,tokenFits⟩
      let after := d.afterFringeInterchange child strip
      have tailFit j (prior : j ∈ tail) : j < n+3 := by
        have old := stackFits j (List.mem_cons_of_mem _ prior)
        omega
      refine ⟨n+3,after,(n+2) :: tail,?_,by omega,le_rfl,by simp,?_,?_⟩
      · rw [savedHostWordStep_strip,WordDag.addressedWord_length]
        simp only [after,WordDag.afterFringeInterchange,WordDag.addressedWord_push,WordNode.map,child,strip,
          Fin.val_castSucc,Fin.val_last,List.append_assoc,List.singleton_append]
        rfl
      · intro j visit
        rcases List.mem_cons.mp visit with rfl | prior
        · omega
        · exact tailFit j prior
      · simp [after,WordDag.afterFringeInterchange,WordNode.map,WordNode.addressedRow,List.filterMap_append]
  · cases kind
    cases stack with
    | nil =>
      exact ⟨n,d,[],savedHostWordStep_shortProduct _ _ _ _ (by simp),le_rfl,by omega,by simp,
        fun _ h => (List.not_mem_nil h).elim,rfl⟩
    | cons last more =>
      cases more with
      | nil =>
        exact ⟨n,d,[last],savedHostWordStep_shortProduct _ _ _ _ (by simp),le_rfl,by omega,by simp,stackFits,rfl⟩
      | cons first tail =>
        let left : Fin n := ⟨first,stackFits first (List.mem_cons_of_mem _ List.mem_cons_self)⟩
        let right : Fin n := ⟨last,stackFits last List.mem_cons_self⟩
        refine ⟨n+1,d.push (.cat left right),n :: tail,?_,by omega,by omega,by simp,?_,?_⟩
        · rw [savedHostWordStep_product,WordDag.addressedWord_length,WordDag.addressedWord_push]
          rfl
        · intro j visit
          rcases List.mem_cons.mp visit with rfl | keep
          · omega
          · have old := stackFits j (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ keep))
            omega
        · simp [WordNode.map,WordNode.addressedRow,List.filterMap_append]

private theorem prefix_typed {n : ℕ} (d : WordDag ℕ n) (roster : SavedHostWordRoster) (used : List ArchivedHostToken)
    (old : ∀ t ∈ used, fitsOld n roster t) :
    ∃ (m : ℕ) (after : WordDag ℕ m) (stack : List ℕ),
      stateAfter savedHostWordStep.run ((d.addressedWord,[]),roster) used = ((after.addressedWord,stack),roster) ∧
      n ≤ m ∧ m ≤ n+3*used.length ∧ stack.length ≤ used.length ∧
      (∀ j ∈ stack, j < m) ∧
      after.addressedWord.filterMap Prod.fst = d.addressedWord.filterMap Prod.fst := by
  induction used using List.reverseRecOn with
  | nil =>
    exact ⟨n,d,[],rfl,le_rfl,by simp,le_rfl,fun _ h => (List.not_mem_nil h).elim,rfl⟩
  | append_singleton before token prior =>
    obtain ⟨k,table,stack,run,lower,bound,count,stackFits,names⟩ :=
      prior (fun t there => old t (List.mem_append_left _ there))
    have tokenFits := old token (List.mem_append_right _ List.mem_cons_self)
    have wider : fitsOld k roster token := by
      rcases token with ⟨tag,hints⟩ | (⟨address,hints⟩ | ⟨kind,hints⟩)
      · exact tokenFits.trans_le lower
      · exact tokenFits.trans_le lower
      · trivial
    obtain ⟨m,after,fresh,write,width,growth,size,fit,kept⟩ :=
      local_fits table stack roster token wider stackFits
    refine ⟨m,after,fresh,?_,lower.trans width,?_,?_,fit,kept.trans names⟩
    · rw [stateAfter_append_singleton,run,write]
    · simp only [List.length_append,List.length_singleton]
      omega
    · simp only [List.length_append,List.length_singleton]
      omega

/-- The polynomial machine reads the original printed archive
and appends only the addressed nodes of its marked old word. -/
def savedHostWordProgram : Program ((AddressedWord × SavedHostWordRoster) × List ArchivedHostToken)
    (AddressedWord × ℕ) Input_savedHostWordProgram Out := by
  let entry := projectFirst Env Tape
  let words := (projectFirst W_savedHostWordProgram R_savedHostWordProgram).comp entry
  let roster := (projectSecond W_savedHostWordProgram R_savedHostWordProgram).comp entry
  let initial := (words.fanout (constant Input_savedHostWordProgram (listBitEncoding N_savedHostWordProgram) [])).fanout roster
  let budget := physicalMonomialBudget Input_savedHostWordProgram 800 2
  let fold := cappedThreadFold savedHostWordStateBits T_savedHostWordProgram savedHostWordStep (([],[]),(0,[]))
  let run := (projectSecond unaryNatBitEncoding savedHostWordStateBits).comp
    (fold.comp ((budget.fanout initial).fanout (projectSecond Env Tape)))
  let endState := (projectFirst fringeWordTableBits R_savedHostWordProgram).comp run
  let written := (projectFirst W_savedHostWordProgram (listBitEncoding N_savedHostWordProgram)).comp endState
  let stack := (projectSecond W_savedHostWordProgram (listBitEncoding N_savedHostWordProgram)).comp endState
  let root := (selectFramedListGetD N_savedHostWordProgram 0).comp ((constant Input_savedHostWordProgram N_savedHostWordProgram 0).fanout stack)
  exact written.fanout root

private theorem prefix_fits {n : ℕ} (d : WordDag ℕ n) (r : SavedHostWordRoster)
    (tape used rest : List ArchivedHostToken) (split : tape = used ++ rest)
    (old : ∀ t ∈ tape, fitsOld n r t) :
    savedHostWordStateBits.size (stateAfter savedHostWordStep.run ((d.addressedWord,[]),r) used) ≤
      800*(Input_savedHostWordProgram.size ((d.addressedWord,r),tape)+1)^2 := by
  let room := Input_savedHostWordProgram.size ((d.addressedWord,r),tape)+1
  obtain ⟨m,after,stack,run,_,width,count,addresses,names⟩ :=
    prefix_typed d r used (fun t there => old t (split.symm ▸ List.mem_append_left _ there))
  have positive : 1 ≤ room := by omega
  have encoded : room = 2*(2*W_savedHostWordProgram.size d.addressedWord+1+R_savedHostWordProgram.size r)+2+Tape.size tape := by
    simp only [room,Input_savedHostWordProgram,Env,prodBitEncoding_size]
    omega
  have sourceRows : n ≤ W_savedHostWordProgram.size d.addressedWord := by
    simpa only [WordDag.addressedWord_length] using length_le_listBitEncodingSize addressedWordRowBits d.addressedWord
  have usedCount : used.length ≤ room := by
    have h := length_le_listBitEncodingSize T_savedHostWordProgram tape
    change tape.length ≤ Tape.size tape at h
    have splitLength : tape.length = used.length + rest.length := by rw [split,List.length_append]
    omega
  have maxWidth : m ≤ 4*room := by omega
  have labels (row : AddressedWordRow) (present : row ∈ after.addressedWord) : Name.size row.1 ≤ room := by
    cases key : row.1 with
    | none => simpa only [Name,optionBitEncoding_size_none] using positive
    | some keyValue =>
      have existsName : keyValue ∈ after.addressedWord.filterMap Prod.fst :=
        List.mem_filterMap.mpr ⟨row,present,key⟩
      rw [names] at existsName
      obtain ⟨owner,oldRow,equal⟩ := List.mem_filterMap.mp existsName
      change owner.1 = some keyValue at equal
      rw [← equal]
      have rowBits := bitEncoding_size_le_listBitEncoding_size_of_mem addressedWordRowBits d.addressedWord owner oldRow
      change addressedWordRowBits.size owner ≤ W_savedHostWordProgram.size d.addressedWord at rowBits
      have fieldBits : Name.size owner.1 ≤ addressedWordRowBits.size owner := by
        rw [show addressedWordRowBits = prodBitEncoding Name WordCursor.cursorRowBits from rfl,prodBitEncoding_size]
        omega
      have fits := fieldBits.trans rowBits
      omega
  have wordCost := after.addressedWordBits_bound (4*room) room maxWidth labels
  have boundedCost : W_savedHostWordProgram.size after.addressedWord ≤ 201*room^2 := by
    change W_savedHostWordProgram.size after.addressedWord ≤ _ at wordCost
    have part : 2*room + 3*(4*room)+11 ≤ 25*room := by omega
    have count := Nat.mul_le_mul_left (4*room) part
    nlinarith
  have stackBits (address : ℕ) (present : address ∈ stack) : N_savedHostWordProgram.size address ≤ 4*room := by
    rw [natBitEncoding_size_eq_natSize]
    exact (natSize_le_self _).trans ((addresses address present).le.trans maxWidth)
  have stackCost := listBitEncoding_size_le N_savedHostWordProgram stack (4*room) stackBits
  have stackBound : (listBitEncoding N_savedHostWordProgram).size stack ≤ 12*room^2 := by
    have multiply := Nat.mul_le_mul (count.trans usedCount) (show 4*room+1 ≤ 5*room by omega)
    nlinarith
  rw [run]
  change (prodBitEncoding (prodBitEncoding W_savedHostWordProgram (listBitEncoding N_savedHostWordProgram)) R_savedHostWordProgram).size ((after.addressedWord,stack),r) ≤ _
  rw [prodBitEncoding_size,prodBitEncoding_size]
  change 2*(2*W_savedHostWordProgram.size after.addressedWord+1+(listBitEncoding N_savedHostWordProgram).size stack)+1+R_savedHostWordProgram.size r ≤ 800*room^2
  nlinarith

end SymPlGH.Record
