module

public import SymPlGH.Paper.Section14RecordRunFold
public import SymPlGH.Paper.Section14RecordProgramBits
public import SymPlGH.Paper.Section14RecordProgramScalars
public import SymPlGH.Complexity.Structured.CappedThreadFold
public import SymPlGH.Complexity.Structured.PhysicalMonomialBudget
public import SymPlGH.Even.Direct.Seed.SeedDesign

/-!
# The run of Lemma 14.23 in polynomial time

The run (`recordRun`) is the record of the entrance followed by `|E|/2` steps, each a selection and a move. Its
machine threads the state of the run, the current record (none after the value `0`) and the records written, through
one step for each entry of a list of `|E|/2` entries (`foldStep`), with the cap of `cappedThreadFold`. Given machines
for the entrance, the selection and the five moves, under any bit encoding of the records, and a polynomial bound on
the bits of the records of the run, the records of the run (`runRecordsProgram`), its end (`runOutcomeProgram`) and
the exponents of the scalar of Lemma 14.38 (`runExponentsProgram`) are computed in polynomial time.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity
open SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run optCase optCase_run)

/-! ## The step of the fold -/

section Fold

variable (select : Record → Option (ℕ × ℕ)) (ops : MoveKind → Record → ℕ → Option Record)

/-- **One step of the run** on its state, the current record and the records written. -/
def foldStep : Option Record × List Record → Option Record × List Record
  | (none, acc) => (none, acc)
  | (some r, acc) =>
      match select r with
      | none => (some r, acc)
      | some (c, d) =>
          match ops (MoveKind.ofCode c) r d with
          | none => (none, acc)
          | some r' => (some r', acc ++ [r'])

theorem iterate_foldStep_none (acc : List Record) : ∀ f, (foldStep select ops)^[f] (none, acc) = (none, acc)
  | 0 => rfl
  | f + 1 => by rw [Function.iterate_succ_apply]; exact iterate_foldStep_none acc f

theorem runMoves_of_select_none {r : Record} (h : select r = none) : ∀ f, runMoves select ops f r = ([], some r)
  | 0 => rfl
  | f + 1 => by simp only [runMoves, h]

/-- **The steps of the fold are the moves of the run.** -/
theorem iterate_foldStep : ∀ (f : ℕ) (r : Record) (acc : List Record),
    (foldStep select ops)^[f] (some r, acc) =
      ((runMoves select ops f r).2, acc ++ (runMoves select ops f r).1)
  | 0, r, acc => by simp [runMoves]
  | f + 1, r, acc => by
      rw [Function.iterate_succ_apply]
      rcases hs : select r with _ | ⟨c, d⟩
      · have hstep : foldStep select ops (some r, acc) = (some r, acc) := by simp only [foldStep, hs]
        rw [hstep, iterate_foldStep f r acc, runMoves_of_select_none select ops hs,
          runMoves_of_select_none select ops hs]
      · rcases ho : ops (MoveKind.ofCode c) r d with _ | r'
        · have hstep : foldStep select ops (some r, acc) = (none, acc) := by simp only [foldStep, hs, ho]
          rw [hstep, iterate_foldStep_none]
          simp only [runMoves, hs, ho, List.append_nil]
        · have hstep : foldStep select ops (some r, acc) = (some r', acc ++ [r']) := by simp only [foldStep, hs, ho]
          rw [hstep, iterate_foldStep f r' (acc ++ [r'])]
          simp only [runMoves, hs, ho, List.append_assoc, List.singleton_append]

theorem foldl_const_iterate {α β : Type} (g : α → α) : ∀ (l : List β) (a : α),
    l.foldl (fun s _ => g s) a = g^[l.length] a
  | [], _ => rfl
  | _ :: l, a => by rw [List.foldl_cons, foldl_const_iterate g l, List.length_cons, Function.iterate_succ_apply]

/-- The records written in fewer steps are a prefix of the records written. -/
theorem runMoves_prefix : ∀ (j f : ℕ) (r : Record), j ≤ f →
    (runMoves select ops j r).1 <+: (runMoves select ops f r).1
  | 0, f, r, _ => by simp [runMoves]
  | j + 1, 0, r, h => by omega
  | j + 1, f + 1, r, h => by
      rcases hs : select r with _ | ⟨c, d⟩
      · simp only [runMoves, hs]; exact List.prefix_refl _
      · rcases ho : ops (MoveKind.ofCode c) r d with _ | r'
        · simp only [runMoves, hs, ho]; exact List.prefix_refl _
        · simp only [runMoves, hs, ho]
          exact (List.prefix_cons_inj r').2 (runMoves_prefix j f r' (by omega))

/-- The current record is the record of the entrance or a record written. -/
theorem runMoves_last : ∀ (f : ℕ) (r r' : Record), (runMoves select ops f r).2 = some r' →
    r' ∈ r :: (runMoves select ops f r).1
  | 0, r, r', h => by simp only [runMoves, Option.some.injEq] at h; simp [h]
  | f + 1, r, r', h => by
      rcases hs : select r with _ | ⟨c, d⟩
      · simp only [runMoves, hs, Option.some.injEq] at h ⊢; simp [h]
      · rcases ho : ops (MoveKind.ofCode c) r d with _ | r''
        · simp [runMoves, hs, ho] at h
        · simp only [runMoves, hs, ho] at h ⊢
          exact List.mem_cons_of_mem _ (runMoves_last f r'' r' h)

end Fold

/-! ## The machine of the step -/

section StepMachine

variable {eR : BitEncoding Record}

/-- The encoding of the state of the run. -/
abbrev stateBits (eR : BitEncoding Record) : BitEncoding (Option Record × List Record) :=
  prodBitEncoding (optionBitEncoding eR) (listBitEncoding eR)

/-- The machine of a move chosen by its code: the codes `0, 1, 2, 3` and the rest. -/
def opByCode {I : Type} {eI : BitEncoding I} (op : MoveKind → Program (Record × ℕ) (Option Record)
      (prodBitEncoding eR NB) (optionBitEncoding eR)) (c : Program I ℕ eI NB) (rd : Program I (Record × ℕ) eI
      (prodBitEncoding eR NB)) : Program I (Option Record) eI (optionBitEncoding eR) :=
  let is (k : ℕ) := SymPlGH.Evaluation.Odd.Record.EvenProg.isNatProgram c k
  ifProgram (is 0) ((op .contraction).comp rd) (ifProgram (is 1) ((op .shadedBigon).comp rd) (ifProgram (is 2)
    ((op .unshadedBigon).comp rd) (ifProgram (is 3) ((op .shadedLeaf).comp rd) ((op .unshadedLeaf).comp rd))))

theorem opByCode_run {I : Type} {eI : BitEncoding I} (op : MoveKind → Program (Record × ℕ) (Option Record)
      (prodBitEncoding eR NB) (optionBitEncoding eR)) (c : Program I ℕ eI NB)
    (rd : Program I (Record × ℕ) eI (prodBitEncoding eR NB)) (i : I) :
    (opByCode op c rd).run i = (op (MoveKind.ofCode (c.run i))).run (rd.run i) := by
  simp only [opByCode, ifProgram_run, SymPlGH.Evaluation.Odd.Record.EvenProg.isNatProgram_run, Program.comp_run]
  rcases c.run i with _ | _ | _ | _ | k <;> simp [MoveKind.ofCode]

variable (selP : Program Record (Option (ℕ × ℕ)) eR (optionBitEncoding (prodBitEncoding NB NB)))
  (op : MoveKind → Program (Record × ℕ) (Option Record) (prodBitEncoding eR NB) (optionBitEncoding eR))

/-- The input of the step: the state and an entry. -/
abbrev StepIn := (Option Record × List Record) × ℕ

/-- **The machine of one step of the run.** -/
def stepMachine (default : Record) : Program StepIn (Option Record × List Record)
    (prodBitEncoding (stateBits eR) NB) (stateBits eR) :=
  let S := stateBits eR
  let eI := prodBitEncoding S NB
  let state : Program StepIn _ eI S := projectFirst S NB
  let cur : Program StepIn (Option Record) eI (optionBitEncoding eR) := (projectFirst _ _).comp state
  -- with the current record `r` beside the input
  let eA := prodBitEncoding eR eI
  let acc1 : Program (Record × StepIn) (List Record) eA (listBitEncoding eR) :=
    (projectSecond _ _).comp (state.comp (projectSecond eR eI))
  let sel : Program (Record × StepIn) (Option (ℕ × ℕ)) eA _ := selP.comp (projectFirst eR eI)
  -- with the selection `(c, d)` beside
  let eB := prodBitEncoding (prodBitEncoding NB NB) eA
  let rB : Program _ Record eB eR := (projectFirst eR eI).comp (projectSecond _ eA)
  let cB : Program _ ℕ eB NB := (projectFirst NB NB).comp (projectFirst _ eA)
  let dB : Program _ ℕ eB NB := (projectSecond NB NB).comp (projectFirst _ eA)
  let accB : Program _ (List Record) eB (listBitEncoding eR) := acc1.comp (projectSecond _ eA)
  let res : Program _ (Option Record) eB (optionBitEncoding eR) := opByCode op cB (rB.fanout dB)
  -- with the new record `r'` beside
  let eC := prodBitEncoding eR eB
  let r' : Program _ Record eC eR := projectFirst eR eB
  let accC : Program _ (List Record) eC (listBitEncoding eR) := accB.comp (projectSecond eR eB)
  let written : Program _ (Option Record × List Record) eC S :=
    ((optionSome eR).comp r').fanout (SymPlGH.Evaluation.Odd.Record.EvenProg.appP accC
      (SymPlGH.Evaluation.Odd.Record.EvenProg.singleProgram r'))
  let zero : Program _ (Option Record × List Record) eB S :=
    (constant eB (optionBitEncoding eR) none).fanout accB
  let moved : Program _ (Option Record × List Record) eB S := optCase res default written zero
  let selected : Program _ (Option Record × List Record) eA S :=
    optCase sel (0, 0) moved (state.comp (projectSecond eR eI))
  optCase cur default selected state

theorem stepMachine_run (default : Record) (sel : Record → Option (ℕ × ℕ)) (ops : MoveKind → Record → ℕ → Option Record)
    (hsel : ∀ r, selP.run r = sel r) (hop : ∀ k r d, (op k).run (r, d) = ops k r d) (s : Option Record × List Record)
    (e : ℕ) : (stepMachine selP op default).run (s, e) = foldStep sel ops s := by
  rcases s with ⟨_ | r, acc⟩
  · simp only [stepMachine, optCase_run, Program.comp_run, projectFirst_run, foldStep]
  · simp only [stepMachine, optCase_run, Program.comp_run, projectFirst_run, projectSecond_run, foldStep, hsel]
    rcases sel r with _ | ⟨c, d⟩
    · rfl
    · simp only [optCase_run, opByCode_run, Program.comp_run, Program.fanout_run, projectFirst_run,
        projectSecond_run, hop]
      rcases ops (MoveKind.ofCode c) r d with _ | r'
      · simp [constant_run]
      · simp [SymPlGH.Evaluation.Odd.Record.EvenProg.appP_run, SymPlGH.Evaluation.Odd.Record.EvenProg.singleProgram_run]

end StepMachine

/-! ## The machine of the run -/

section Run

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}

/-- **The supply of the steps**: `|E|/2` entries, a quarter of the rotation table of the plane map. -/
def supplyProgram : Program (Input D) (List ℕ) (InputBits D) LNB :=
  let rot : Program (Input D) (List ℕ) (InputBits D) LNB :=
    (projectFirst LNB LNB).comp ((projectFirst _ _).comp ((projectSecond _ _).comp (seedInputProgram (D := D))))
  SymPlGH.Record.Direct.CoreProg.takeP (divTwo.comp (divTwo.comp (SymPlGH.Record.Direct.CoreProg.lengthProgram rot))) rot

theorem supplyProgram_length (x : Input D) : ((supplyProgram (D := D)).run x).length = edges D x / 2 := by
  simp only [supplyProgram, SymPlGH.Record.Direct.CoreProg.takeP_run, SymPlGH.Record.Direct.CoreProg.lengthProgram_run,
    Program.comp_run, divTwo_run, projectFirst_run, projectSecond_run, seedInputProgram_run, List.length_take]
  simp only [SymPlGH.Algorithm.Pfaffian.numericSuccessorTable, List.length_ofFn]
  have h : (board D x).dartCount = 2 * edges D x := dartCount_publicBlockFaceMap (seedGraph x)
  rw [h]
  omega

variable {eR : BitEncoding Record}
  (entProgram : Program (Input D) Record (InputBits D) eR)
  (selP : Program Record (Option (ℕ × ℕ)) eR (optionBitEncoding (prodBitEncoding NB NB)))
  (op : MoveKind → Program (Record × ℕ) (Option Record) (prodBitEncoding eR NB) (optionBitEncoding eR))
  (default : Record) (c d : ℕ)

/-- **The machine of the fold**: the state after the steps of the supply, with the cap `c (|x| + 1)^d`. -/
def foldProgram : Program (Input D) (Option Record × List Record) (InputBits D) (stateBits eR) :=
  let budget := physicalMonomialBudget (InputBits D) c d
  let init : Program (Input D) (Option Record × List Record) (InputBits D) (stateBits eR) :=
    ((optionSome eR).comp entProgram).fanout (constant (InputBits D) (listBitEncoding eR) [])
  let fold := cappedThreadFold (stateBits eR) NB (stepMachine selP op default) (none, [])
  (projectSecond unaryNatBitEncoding (stateBits eR)).comp (fold.comp ((budget.fanout init).fanout supplyProgram))

variable (sel : Record → Option (ℕ × ℕ)) (ops : MoveKind → Record → ℕ → Option Record)

/-- **The fold computes the run** when the states of the run fit the cap. -/
theorem foldProgram_run (hsel : ∀ r, selP.run r = sel r) (hop : ∀ k r e, (op k).run (r, e) = ops k r e)
    (x : Input D)
    (hcap : ∀ j ≤ edges D x / 2, (stateBits eR).size ((runMoves sel ops j (entProgram.run x)).2,
      (runMoves sel ops j (entProgram.run x)).1) ≤ c * ((InputBits D).size x + 1) ^ d) :
    (foldProgram entProgram selP op default c d).run x =
      ((runMoves sel ops (edges D x / 2) (entProgram.run x)).2, (runMoves sel ops (edges D x / 2) (entProgram.run x)).1) := by
  have hstep : ∀ s e, (stepMachine selP op default).run (s, e) = foldStep sel ops s :=
    stepMachine_run selP op default sel ops hsel hop
  have hafter : ∀ l : List ℕ, stateAfter (stepMachine selP op default).run (some (entProgram.run x), []) l =
      ((runMoves sel ops l.length (entProgram.run x)).2, (runMoves sel ops l.length (entProgram.run x)).1) := by
    intro l
    rw [stateAfter]
    simp only [hstep]
    rw [foldl_const_iterate (foldStep sel ops), iterate_foldStep]
    simp
  have hprefix : ∀ consumed remaining, (supplyProgram (D := D)).run x = consumed ++ remaining →
      (stateBits eR).size (stateAfter (stepMachine selP op default).run (some (entProgram.run x), []) consumed) ≤
        c * ((InputBits D).size x + 1) ^ d := by
    intro consumed remaining h
    rw [hafter]
    refine hcap _ ?_
    have := congrArg List.length h
    rw [supplyProgram_length, List.length_append] at this
    omega
  have e : (foldProgram entProgram selP op default c d).run x =
      ((cappedThreadFold (stateBits eR) NB (stepMachine selP op default) (none, [])).run
        ((c * ((InputBits D).size x + 1) ^ d, (some (entProgram.run x), [])), (supplyProgram (D := D)).run x)).2 := by
    show ((cappedThreadFold (stateBits eR) NB (stepMachine selP op default) (none, [])).run
        (((physicalMonomialBudget (InputBits D) c d).run x, (some (entProgram.run x), [])),
          (supplyProgram (D := D)).run x)).2 = _
    rw [physicalMonomialBudget_run]
  rw [e, cappedThreadFold_run_of_prefixBound _ _ _ _ _ _ _ hprefix]
  change foldWords _ (_, _) = _
  rw [foldWords_eq_stateAfter, hafter, supplyProgram_length]

/-- **The records of the run**: the record of the entrance and the records written. -/
def runRecordsProgram : Program (Input D) (List Record) (InputBits D) (listBitEncoding eR) :=
  SymPlGH.Evaluation.Odd.Record.EvenProg.consP entProgram
    ((projectSecond _ _).comp (foldProgram entProgram selP op default c d))

/-- The node of the content of the first face. -/
def rootProgram : Program Record ℕ recordData NB :=
  (projectSecond _ _).comp ((projectSecond LNB _).comp
    (SymPlGH.Evaluation.Odd.Record.EvenProg.getDP (constant recordData NB 0) (facesP (Program.identity recordData))
      ([], [], 0)))

@[simp] theorem rootProgram_run (r : Record) : rootProgram.run r = r.root := by
  simp only [rootProgram, Program.comp_run, projectSecond_run, SymPlGH.Evaluation.Odd.Record.EvenProg.getDP_run,
    constant_run, facesP_run, Program.identity_run, Record.root]
  rcases r.faces with _ | ⟨f, l⟩ <;> rfl

/-- **The end of the run**, on the encoding of records by their fields: the closed record with the node of its
content, or nothing. -/
def runOutcomeProgram (entProgram : Program (Input D) Record (InputBits D) recordData)
    (selP : Program Record (Option (ℕ × ℕ)) recordData (optionBitEncoding (prodBitEncoding NB NB)))
    (op : MoveKind → Program (Record × ℕ) (Option Record) (prodBitEncoding recordData NB)
      (optionBitEncoding recordData)) :
    Program (Input D) (Option (Record × ℕ)) (InputBits D) (optionBitEncoding (prodBitEncoding recordData NB)) :=
  (mapOptionProgram ((Program.identity recordData).fanout rootProgram) default).comp
    ((projectFirst _ _).comp (foldProgram entProgram selP op default c d))

/-- **The exponents of Lemma 14.38** of the end of a run: the exponent `q` and the exponents of the first `m` fixed
scalars. -/
def exponentsProgram (m : ℕ) : Program (Record × ℕ) (ℕ × List ℕ) (prodBitEncoding recordData NB)
    (prodBitEncoding NB (listBitEncoding NB)) :=
  let rec_ := projectFirst recordData NB
  (qP rec_).fanout (SymPlGH.Record.Direct.CoreProg.mapWithProgram (constant _ LNB (List.range m))
    (scalarCountProgram.comp ((projectFirst NB _).fanout (rec_.comp (projectSecond NB _)))))

theorem exponentsProgram_run (m : ℕ) (r : Record) (root : ℕ) :
    (exponentsProgram m).run (r, root) = (r.q, (List.range m).map r.scalarExponents) := by
  simp only [exponentsProgram, Program.fanout_run, qProgram_run, projectFirst_run,
    SymPlGH.Record.Direct.CoreProg.mapWithProgram_run, constant_run, Program.comp_run, Function.comp_apply,
    projectSecond_run, scalarCountProgram_run]

end Run

/-! ## The machines of the run, with the cap paid by the bits of its records -/

section Assembly

theorem length_runMoves_le (select : Record → Option (ℕ × ℕ)) (ops : MoveKind → Record → ℕ → Option Record) :
    ∀ (f : ℕ) (r : Record), (runMoves select ops f r).1.length ≤ f
  | 0, _ => by simp [runMoves]
  | f + 1, r => by
      rcases hs : select r with _ | ⟨c, d⟩
      · simp [runMoves, hs]
      · rcases ho : ops (MoveKind.ofCode c) r d with _ | r'
        · simp [runMoves, hs, ho]
        · simp only [runMoves, hs, ho, List.length_cons]
          have := length_runMoves_le select ops f r'
          omega

/-- **The bits of a state of the run** after `j ≤ f` steps, when every record of the run of `f` steps has at most
`B` bits. -/
theorem stateBits_size_le {eR : BitEncoding Record} (select : Record → Option (ℕ × ℕ))
    (ops : MoveKind → Record → ℕ → Option Record) (r : Record) (f j B : ℕ) (hj : j ≤ f)
    (hB : ∀ r' ∈ r :: (runMoves select ops f r).1, eR.size r' ≤ B) :
    (stateBits eR).size ((runMoves select ops j r).2, (runMoves select ops j r).1) ≤
      2 * (B + 1) + 1 + 2 * (f * (B + 1) + 1) := by
  have hpre := runMoves_prefix select ops j f r hj
  have hmem : ∀ r' ∈ r :: (runMoves select ops j r).1, eR.size r' ≤ B := by
    intro r' h
    refine hB r' ?_
    rcases List.mem_cons.1 h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hpre.subset h)
  rw [prodBitEncoding_size]
  have h1 : (optionBitEncoding eR).size (runMoves select ops j r).2 ≤ B + 1 := by
    rcases ho : (runMoves select ops j r).2 with _ | r'
    · simp
    · rw [optionBitEncoding_size_some]
      have := hmem r' (runMoves_last select ops j r r' ho)
      omega
  have h2 := listBitEncoding_size_le eR (runMoves select ops j r).1 B fun r' h =>
    hmem r' (List.mem_cons_of_mem _ h)
  have h3 : (runMoves select ops j r).1.length ≤ f := (length_runMoves_le select ops j r).trans hj
  have h4 : (runMoves select ops j r).1.length * (B + 1) ≤ f * (B + 1) := Nat.mul_le_mul_right _ h3
  linarith

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
  {eR : BitEncoding Record}
  (entProgram : Program (Input D) Record (InputBits D) eR)
  (selP : Program Record (Option (ℕ × ℕ)) eR (optionBitEncoding (prodBitEncoding NB NB)))
  (op : MoveKind → Program (Record × ℕ) (Option Record) (prodBitEncoding eR NB) (optionBitEncoding eR))
  (sel : Record → Option (ℕ × ℕ)) (ops : MoveKind → Record → ℕ → Option Record)

/-- The empty record, the reset value of the machines. -/
def Record.empty : Record := ⟨⟨0, [], [], [], [], []⟩, [], [], [], [], [], [], 0⟩

/-- **The cap of the fold is paid** by a polynomial bound on the bits of the records of the run. -/
theorem exists_cap (a b : ℕ)
    (hsize : ∀ x, ∀ r ∈ (recordRun D entProgram.run sel ops x).records, eR.size r ≤ a * ((InputBits D).size x + 1) ^ b) :
    ∃ c d : ℕ, ∀ x, ∀ j ≤ edges D x / 2, (stateBits eR).size ((runMoves sel ops j (entProgram.run x)).2,
      (runMoves sel ops j (entProgram.run x)).1) ≤ c * ((InputBits D).size x + 1) ^ d := by
  obtain ⟨a', b', hsup⟩ := (supplyProgram (D := D)).outputSize
  refine ⟨7 * (a + a' + 1) ^ 2, 2 * (b + b'), fun x j hj => ?_⟩
  set s := (InputBits D).size x + 1
  have hs : 1 ≤ s := Nat.le_add_left 1 _
  set M := (a + a' + 1) * s ^ (b + b')
  have hpb : s ^ b ≤ s ^ (b + b') := Nat.pow_le_pow_right hs (by omega)
  have hpb' : s ^ b' ≤ s ^ (b + b') := Nat.pow_le_pow_right hs (by omega)
  have hone : 1 ≤ s ^ (b + b') := Nat.one_le_pow _ _ hs
  have hB : a * s ^ b + 1 ≤ M := by
    have : a * s ^ b ≤ a * s ^ (b + b') := Nat.mul_le_mul_left _ hpb
    simp only [M, add_mul, one_mul]; nlinarith
  have hf : edges D x / 2 ≤ M := by
    have h1 := supplyProgram_length (D := D) x
    have h2 : ((supplyProgram (D := D)).run x).length ≤ LNB.size ((supplyProgram (D := D)).run x) :=
      length_le_listBitEncodingSize natBitEncoding _
    have h3 : LNB.size ((supplyProgram (D := D)).run x) ≤ a' * s ^ b' := hsup x
    have h4 : a' * s ^ b' ≤ a' * s ^ (b + b') := Nat.mul_le_mul_left _ hpb'
    simp only [M, add_mul, one_mul]
    rw [← h1]
    linarith [Nat.zero_le (a * s ^ (b + b'))]
  have hstate := stateBits_size_le (eR := eR) sel ops (entProgram.run x) (edges D x / 2) j (a * s ^ b) hj
    (fun r' h => hsize x r' h)
  have hM : 1 ≤ M := by simp only [M]; nlinarith
  have key : 2 * (a * s ^ b + 1) + 1 + 2 * (edges D x / 2 * (a * s ^ b + 1) + 1) ≤ 7 * M ^ 2 := by
    have := Nat.mul_le_mul hf hB
    nlinarith
  calc _ ≤ _ := hstate
    _ ≤ 7 * M ^ 2 := key
    _ = 7 * (a + a' + 1) ^ 2 * s ^ (2 * (b + b')) := by simp only [M]; ring

/-- **The records of the run in polynomial time** (Lemma 14.23, its last clause), for machines of the entrance, the
selection and the moves, under a polynomial bound on the bits of the records of the run. -/
theorem exists_runRecordsProgram (hsel : ∀ r, selP.run r = sel r) (hop : ∀ k r e, (op k).run (r, e) = ops k r e)
    (a b : ℕ)
    (hsize : ∀ x, ∀ r ∈ (recordRun D entProgram.run sel ops x).records, eR.size r ≤ a * ((InputBits D).size x + 1) ^ b) :
    ∃ program : Program (Input D) (List Record) (InputBits D) (listBitEncoding eR),
      ∀ x, program.run x = (recordRun D entProgram.run sel ops x).records := by
  obtain ⟨c, d, hcap⟩ := exists_cap entProgram sel ops a b hsize
  refine ⟨runRecordsProgram entProgram selP op Record.empty c d, fun x => ?_⟩
  simp only [runRecordsProgram, SymPlGH.Evaluation.Odd.Record.EvenProg.consP_run, Program.comp_run,
    projectSecond_run, foldProgram_run entProgram selP op Record.empty c d sel ops hsel hop x (hcap x), recordRun]

/-- **The end of the run in polynomial time**, on the encoding of records by their fields. -/
theorem exists_runOutcomeProgram (entProgram : Program (Input D) Record (InputBits D) recordData)
    (selP : Program Record (Option (ℕ × ℕ)) recordData (optionBitEncoding (prodBitEncoding NB NB)))
    (op : MoveKind → Program (Record × ℕ) (Option Record) (prodBitEncoding recordData NB)
      (optionBitEncoding recordData))
    (hsel : ∀ r, selP.run r = sel r) (hop : ∀ k r e, (op k).run (r, e) = ops k r e) (a b : ℕ)
    (hsize : ∀ x, ∀ r ∈ (recordRun D entProgram.run sel ops x).records,
      recordData.size r ≤ a * ((InputBits D).size x + 1) ^ b) :
    ∃ program : Program (Input D) (Option (Record × ℕ)) (InputBits D)
        (optionBitEncoding (prodBitEncoding recordData NB)),
      ∀ x, program.run x = (recordRun D entProgram.run sel ops x).outcome := by
  obtain ⟨c, d, hcap⟩ := exists_cap entProgram sel ops a b hsize
  refine ⟨runOutcomeProgram Record.empty c d entProgram selP op, fun x => ?_⟩
  simp only [runOutcomeProgram, Program.comp_run, projectFirst_run, mapOptionProgram_run,
    foldProgram_run entProgram selP op Record.empty c d sel ops hsel hop x (hcap x), recordRun]
  congr 1
  funext r
  simp [Program.fanout_run, rootProgram_run]

/-- **The exponents of Lemma 14.38 in polynomial time**: the exponent `q` and the exponents of the first `m` fixed
scalars of the end of the run. -/
theorem exists_runExponentsProgram (entProgram : Program (Input D) Record (InputBits D) recordData)
    (selP : Program Record (Option (ℕ × ℕ)) recordData (optionBitEncoding (prodBitEncoding NB NB)))
    (op : MoveKind → Program (Record × ℕ) (Option Record) (prodBitEncoding recordData NB)
      (optionBitEncoding recordData))
    (hsel : ∀ r, selP.run r = sel r) (hop : ∀ k r e, (op k).run (r, e) = ops k r e) (a b m : ℕ)
    (hsize : ∀ x, ∀ r ∈ (recordRun D entProgram.run sel ops x).records,
      recordData.size r ≤ a * ((InputBits D).size x + 1) ^ b) :
    ∃ program : Program (Input D) (Option (ℕ × List ℕ)) (InputBits D)
        (optionBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))),
      ∀ x, program.run x = (recordRun D entProgram.run sel ops x).outcome.map fun o =>
        (o.1.q, (List.range m).map o.1.scalarExponents) := by
  obtain ⟨c, d, hcap⟩ := exists_cap entProgram sel ops a b hsize
  refine ⟨(mapOptionProgram (exponentsProgram m) (Record.empty, 0)).comp (runOutcomeProgram Record.empty c d entProgram selP op),
    fun x => ?_⟩
  simp only [Program.comp_run, mapOptionProgram_run, runOutcomeProgram, projectFirst_run,
    foldProgram_run entProgram selP op Record.empty c d sel ops hsel hop x (hcap x), recordRun, Option.map_map]
  congr 1
  funext r
  simp [exponentsProgram_run]

end Assembly

end SymPlGH.Paper.Section14Record
