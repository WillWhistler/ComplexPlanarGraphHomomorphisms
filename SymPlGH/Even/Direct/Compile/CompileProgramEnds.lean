module

public import SymPlGH.Even.Direct.Compile.CompileProgramWindowsFold
public import SymPlGH.Even.Direct.Compile.CompileReads

/-!
# The ends at which the letters of the strand starts enter

See Section 14. The reader of a strand start sits at the end of its ribbon where its letter enters, the
descended end of its letter piece (`readEnd`). One pass over the word program computes the descended ends and the
nonemptiness of all nodes (`endsOf`, `endsOf_eraseDecorated`, `endsOf_readEnd`); the pass is a threaded fold of two bits
per node (`endsProgram`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner


/-! ## The pass over the word program -/

/-- The descended end and the nonemptiness of a word node from those of the nodes it refers to. -/
def endNode (get : ℕ → Bool × Bool) : WordNode ℕ ℕ → Bool × Bool
  | .empty => (false, false)
  | .letter _ _ => (true, true)
  | .cat x y => (if (get x).2 then (get x).1 else (get y).1, (get x).2 || (get y).2)
  | .dual x => ((get x).2 && !(get x).1, (get x).2)

/-- One step of the pass: append the end of the next node. -/
def endsStep (acc : List (Bool × Bool)) (n : WordNode ℕ ℕ) : List (Bool × Bool) :=
  acc ++ [endNode (fun i => acc.getD i (false, false)) n]

/-- **The descended ends of all nodes of a word program.** -/
def endsOf (ws : WordProgram) : List (Bool × Bool) := ws.foldl endsStep []

/-- Folding the end step adds one entry for each node. -/
theorem length_foldl_endsStep : ∀ (ws : WordProgram) (acc : List (Bool × Bool)),
    (ws.foldl endsStep acc).length = acc.length + ws.length
  | [], _ => rfl
  | n :: ws, acc => by
      rw [List.foldl_cons, length_foldl_endsStep ws]
      simp [endsStep]
      omega

/-- **The pass computes the descended ends of the decorated program.** -/
theorem endsOf_eraseDecorated (P : DecoProgram) :
    ∀ i, (endsOf (eraseDecorated P)).getD i (false, false) = DecoProgram.endNE P i := by
  induction P using List.reverseRecOn with
  | nil =>
      intro i
      rw [DecoProgram.endNE_of_length_le _ (by simp)]
      simp [endsOf, eraseDecorated]
  | append_singleton P n ih =>
      intro i
      have hlen : (endsOf (eraseDecorated P)).length = P.length := by
        unfold endsOf
        rw [length_foldl_endsStep]
        simp [eraseDecorated]
      have hE : endsOf (eraseDecorated (P ++ [n])) =
          endsOf (eraseDecorated P) ++ [endNode (fun j => (endsOf (eraseDecorated P)).getD j (false, false))
            (n.eraseAt P.length)] := by
        rw [eraseDecorated_append]
        simp [endsOf, endsStep]
      rw [hE]
      rcases Nat.lt_trichotomy i P.length with hi | rfl | hi
      · rw [List.getD_append _ _ _ _ (by omega), ih i, DecoProgram.endNE_append P [n] i hi]
      · rw [List.getD_eq_getElem _ _ (by simp [hlen]), List.getElem_append_right (by omega)]
        simp only [hlen, Nat.sub_self, List.getElem_cons_zero]
        have hg : (fun j => (endsOf (eraseDecorated P)).getD j (false, false)) = DecoProgram.endNE P := funext ih
        have hnode : DecoProgram.node (P ++ [n]) P.length = n := by
          unfold DecoProgram.node
          simp
        rw [hg]
        conv_rhs => rw [DecoProgram.endNE, hnode]
        have e' : ∀ j, (if _h : j < P.length then DecoProgram.endNE (P ++ [n]) j else (false, false)) =
            DecoProgram.endNE P j := fun j => by
          by_cases hj : j < P.length
          · simp only [hj, dite_true]
            exact DecoProgram.endNE_append P [n] j hj
          · simp only [hj, dite_false]
            exact (DecoProgram.endNE_of_length_le P (by omega)).symm
        cases n with
        | empty => rfl
        | letter p => rfl
        | cat l r => simp only [DecoNode.eraseAt, endNode, e' l, e' r]
        | dual j => simp only [DecoNode.eraseAt, endNode, e' j]
        | deco h j =>
            simp only [DecoNode.eraseAt, endNode, e' j, DecoProgram.endNE_of_length_le P (le_refl _),
              Bool.or_false]
            have s := (DecoProgram.endNE_spec P j).2.1
            generalize DecoProgram.endNE P j = E at s ⊢
            obtain ⟨e1, e2⟩ := E
            cases e2
            · simp only [forall_const] at s
              simp [s]
            · simp
      · rw [List.getD_eq_default _ _ (by simp [hlen]; omega),
          DecoProgram.endNE_of_length_le _ (by simp; omega)]

/-- **The pass reads the end at which the letter of a letter piece enters.** -/
theorem endsOf_readEnd (P : DecoProgram) (a : ℕ) :
    ((endsOf (eraseDecorated P)).getD a (false, false)).1 = readEnd P a := by
  rw [endsOf_eraseDecorated]
  rfl

/-! ## The program of the pass -/

namespace CompileProg

open SymPlGH.Complexity SymPlGH.Complexity.Structured

/-- The bit encoding of an end. -/
abbrev EndB : BitEncoding (Bool × Bool) := prodBitEncoding BB BB
/-- The bit encoding of a list of ends. -/
abbrev EndsB : BitEncoding (List (Bool × Bool)) := listBitEncoding EndB

/-- The end of a node from its code. -/
def endNodeCode (get : ℕ → Bool × Bool) (c : ℕ × ℕ × ℕ) : Bool × Bool :=
  if c.1 = 1 then endNode get (.letter c.2.1 false)
  else if c.1 = 2 then endNode get (.letter c.2.1 true)
  else if c.1 = 3 then endNode get (.cat c.2.1 c.2.2)
  else if c.1 = 4 then endNode get (.dual c.2.1)
  else endNode get .empty

/-- The end code of a node code is the end of the node. -/
theorem endNodeCode_code (get : ℕ → Bool × Bool) (x : WordNode ℕ ℕ) :
    endNodeCode get (wordNodeCode x) = endNode get x := by
  rcases x with _ | ⟨a,_ | _⟩ | ⟨x,y⟩ | x <;> rfl

/-- The context of the step: the ends so far and a code. -/
abbrev eCtxB : BitEncoding (List (Bool × Bool) × (ℕ × ℕ × ℕ)) := prodBitEncoding EndsB CodeB

/-- The end of an address. -/
def getEndProgram (i : Program (List (Bool × Bool) × (ℕ × ℕ × ℕ)) ℕ eCtxB NB) :
    Program (List (Bool × Bool) × (ℕ × ℕ × ℕ)) (Bool × Bool) eCtxB EndB :=
  (selectFramedListGetD EndB (false, false)).comp (i.fanout (projectFirst EndsB CodeB))

/-- Running the program `getEndProgram i` on `x` returns `x.1.getD (i.run x) (false, false)`. -/
@[simp] theorem getEndProgram_run (i : Program (List (Bool × Bool) × (ℕ × ℕ × ℕ)) ℕ eCtxB NB)
    (x : List (Bool × Bool) × (ℕ × ℕ × ℕ)) : (getEndProgram i).run x = x.1.getD (i.run x) (false, false) := by
  simp [getEndProgram, selectFramedListGetD_run, projectFirst_run, List.getD_eq_getElem?_getD]

/-- **The end of a node**, input `(ends, code)`. -/
def endNodeProgram : Program (List (Bool × Bool) × (ℕ × ℕ × ℕ)) (Bool × Bool) eCtxB EndB :=
  let I := eCtxB
  let tag : Program _ ℕ I NB := (projectFirst NB _).comp (projectSecond EndsB CodeB)
  let a : Program _ ℕ I NB := (projectFirst NB NB).comp ((projectSecond NB _).comp (projectSecond EndsB CodeB))
  let c : Program _ ℕ I NB := (projectSecond NB NB).comp ((projectSecond NB _).comp (projectSecond EndsB CodeB))
  let isTag (t : ℕ) : Program _ Bool I BB := equal.comp (tag.fanout (constant I NB t))
  let gx : Program _ (Bool × Bool) I EndB := getEndProgram a
  let gy : Program _ (Bool × Bool) I EndB := getEndProgram c
  let en (g : Program _ (Bool × Bool) I EndB) : Program _ Bool I BB := (projectFirst BB BB).comp g
  let ne (g : Program _ (Bool × Bool) I EndB) : Program _ Bool I BB := (projectSecond BB BB).comp g
  let letterE : Program _ (Bool × Bool) I EndB := constant I EndB (true, true)
  let catE : Program _ (Bool × Bool) I EndB :=
    (ifProgram (ne gx) (en gx) (en gy)).fanout (orBoolProgram.comp ((ne gx).fanout (ne gy)))
  let dualE : Program _ (Bool × Bool) I EndB := (andP (ne gx) (notP (en gx))).fanout (ne gx)
  let emptyE : Program _ (Bool × Bool) I EndB := constant I EndB (false, false)
  ifProgram (isTag 1) letterE (ifProgram (isTag 2) letterE (ifProgram (isTag 3) catE (ifProgram (isTag 4) dualE emptyE)))

/-- Running the program `endNodeProgram` on `(acc, c)` returns `endNodeCode (fun i => acc.getD i
(false, false)) c`. -/
theorem endNodeProgram_run (acc : List (Bool × Bool)) (c : ℕ × ℕ × ℕ) :
    endNodeProgram.run (acc, c) = endNodeCode (fun i => acc.getD i (false, false)) c := by
  obtain ⟨t, a, c⟩ := c
  simp only [endNodeProgram, endNodeCode, ifProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, equal_run, constant_run, getEndProgram_run, andP_run, notP_run, orBoolProgram_run]
  by_cases h1 : t = 1
  · subst h1; simp [endNode]
  · by_cases h2 : t = 2
    · subst h2; simp [endNode]
    · by_cases h3 : t = 3
      · subst h3; simp [endNode]
      · by_cases h4 : t = 4
        · subst h4; simp [endNode]
        · simp [h1, h2, h3, h4, endNode]

/-- **One step of the pass**, input `(ends, node)`. -/
def endsStepProgram : Program (List (Bool × Bool) × WordNode ℕ ℕ) (List (Bool × Bool))
    (prodBitEncoding EndsB wordNodeBits) EndsB :=
  (appendFramedList EndB).comp ((projectFirst EndsB wordNodeBits).fanout ((singletonFramedList EndB).comp
    (endNodeProgram.comp ((projectFirst EndsB wordNodeBits).fanout
      (wordNodeCodeProgram.comp (projectSecond EndsB wordNodeBits))))))

/-- Running the program `endsStepProgram` on `(acc, x)` returns `endsStep acc x`. -/
theorem endsStepProgram_run (acc : List (Bool × Bool)) (x : WordNode ℕ ℕ) :
    endsStepProgram.run (acc, x) = endsStep acc x := by
  simp only [endsStepProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    wordNodeCodeProgram_run, endNodeProgram_run, endNodeCode_code, singletonFramedList_run, appendFramedList_run]
  rfl

/-- Every state of the pass has two bits per node read. -/
theorem ends_prefixBound :
    TM2ThreadedListFold.IntermediateStateSizeBound EndsB wordNodeBits endsStepProgram.run (monomialMajorant 20 1) := by
  intro acc entries consumed remaining hsplit
  have hin : (TM2ThreadedListFold.inputEncoding EndsB wordNodeBits).size (acc, entries) =
      2 * EndsB.size acc + 1 + (listBitEncoding wordNodeBits).size entries := prodBitEncoding_size _ _ _
  generalize (TM2ThreadedListFold.inputEncoding EndsB wordNodeBits).size (acc, entries) = n at hin ⊢
  have run : TM2ThreadedListFold.stateAfter endsStepProgram.run acc consumed = consumed.foldl endsStep acc := by
    simp only [TM2ThreadedListFold.stateAfter, endsStepProgram_run]
  rw [run]
  have hsz : EndsB.size (consumed.foldl endsStep acc) ≤
      2 * (((consumed.foldl endsStep acc).map fun _ => 4).sum + (consumed.foldl endsStep acc).length + 1) :=
    listSize_le_sum EndB (fun _ => 4) (fun x => by simp) (consumed.foldl endsStep acc)
  have hsum : ((consumed.foldl endsStep acc).map fun _ => 4).sum = 4 * (consumed.foldl endsStep acc).length := by
    simp [List.sum_replicate, mul_comm]
  rw [hsum, length_foldl_endsStep] at hsz
  have hl : acc.length + consumed.length ≤ n := by
    have h1 : acc.length ≤ EndsB.size acc := length_le_listBitEncodingSize EndB acc
    have h2 : entries.length ≤ (listBitEncoding wordNodeBits).size entries :=
      length_le_listBitEncodingSize wordNodeBits entries
    have : consumed.length ≤ entries.length := by rw [hsplit]; simp
    omega
  rw [monomialMajorant_eval]
  nlinarith

/-- **The descended ends of a word program**, by one pass over its nodes. -/
def endsProgram : Program WordProgram (List (Bool × Bool)) (listBitEncoding wordNodeBits) EndsB :=
  (threadedListFold EndsB wordNodeBits endsStepProgram 20 1 ends_prefixBound).comp
    ((constant _ EndsB []).fanout (Program.identity _))

/-- Running the program `endsProgram` on `ws` returns `endsOf ws`. -/
theorem endsProgram_run (ws : WordProgram) : endsProgram.run ws = endsOf ws := by
  simp only [endsProgram, Program.comp_run, Program.fanout_run, constant_run, Program.identity_run,
    threadedListFold_run, TM2ThreadedListFold.foldWords]
  simp only [endsStepProgram_run]
  rfl

end CompileProg

end SymPlGH.Record.Direct
