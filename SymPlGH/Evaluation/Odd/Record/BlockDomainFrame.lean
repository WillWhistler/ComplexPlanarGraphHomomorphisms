module

public import SymPlGH.Evaluation.Odd.Record.BlockLayout
public import SymPlGH.Even.Direct.GroupedConstraintFrame
public import SymPlGH.Even.Direct.ZstarCSP
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProgramBasics
public import SymPlGH.Complexity.Structured.MalTsevFullFrameProgram
public import SymPlGH.Problem.Record.RecordProductFrame
public import SymPlGH.Even.Direct.LabelledTextLiftsProgram

/-!
# The witness frame of the domain of a tuple of blocks

Section 12 and Lemma 14.36, read in the labelled
frame of Section 14 on the slot legs of Lemma 13.27.

When the root of the layout of a tuple of blocks is off its word program and the layout has no circle, its domain
(`BlockDomain`) is a conjunction of tables on the legs of the tuple (`blockDomain_iff`): every occurrence block is the
slot block of a permitted list, every reader leg is a slot of its sort. So it is preserved by an operation preserving
these tables (`blockDomain_preserved_of_tables`), and the Mal'tsev constraint fold, run once for the occurrences and
once for the readers from the full frame, prints its witness frame (`blockDomainFrame`). As a program, the tables are
read off the starts of the blocks and finite data of the permitted sets and of the sorts (`blockDomainFrameProgram`,
`blockDomainFrameP_for`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Core SymPlGH.Problem.CaiChen SymPlGH.Record SymPlGH.Record.Direct
open SymPlGH.Complexity.Structured
open SymPlGH.Evaluation.Summation (blocksOf blockStart finSigmaFinEquiv_val)

attribute [local instance] Classical.propDecidable

variable {L : ExactFieldPresentation} (R : RecordDatum L) {q : ℕ} (hq : R.slotWidth ≤ q)

/-! ## The tables of the domain -/

section Tables

/-- **The rows of the slot blocks of a set of slot permutations.** -/
def slotBlockRows (G : Set R.Perms) : List (List (Fin q)) :=
  (Finset.univ.filter (· ∈ G)).toList.map fun g => List.ofFn (R.slotBlock hq g)

/-- A row lies in the slot block rows iff it satisfies the slot block relation. -/
theorem mem_slotBlockRows (G : Set R.Perms) (w : Fin R.slotWidth → Fin q) :
    List.ofFn w ∈ slotBlockRows R hq G ↔ SlotBlockRel R hq G w := by
  unfold slotBlockRows SlotBlockRel
  simp only [List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and, List.ofFn_inj]
  constructor
  · rintro ⟨g, hg, e⟩
    exact ⟨g, hg, e.symm⟩
  · rintro ⟨g, hg, e⟩
    exact ⟨g, hg, e.symm⟩

/-- **The rows of the slots of a sort**, one leg each. -/
def sortSlotRows (s : R.sorts) : List (List (Fin q)) :=
  (List.finRange (R.slots s)).map fun i => [Fin.castLE hq (R.globalSlot ⟨s, i⟩)]

/-- A row lies in the sort slot rows iff it satisfies the sort slot relation. -/
theorem mem_sortSlotRows (s : R.sorts) (w : Fin 1 → Fin q) :
    List.ofFn w ∈ sortSlotRows R hq s ↔ SortSlotsRel R hq s w := by
  unfold sortSlotRows SortSlotsRel
  simp only [List.mem_map, List.mem_finRange, true_and, List.ofFn_succ, List.ofFn_zero]
  constructor
  · rintro ⟨i, e⟩
    refine ⟨i, funext fun t => ?_⟩
    rw [Fin.fin_one_eq_zero t]
    simpa using (List.singleton_inj.mp e).symm
  · rintro ⟨i, e⟩
    exact ⟨i, by rw [e]; rfl⟩

end Tables

variable (Φ : Finset R.sorts) {H : Type} {m : ℕ} (s : Fin m → ℕ) {K K' : ℕ} (occ : Fin K → Fin m)
  (hocc : ∀ f, s (occ f) = R.slotWidth) (τ : H → Equiv.Perm (Σ s, Fin (R.slots s))) (tw : Fin K → H)
  (π : Fin K → Equiv.Perm R.sorts) (hτπ : ∀ f x, (τ (tw f) x).1 = π f x.1) (hπ : ∀ f s, π f s ∈ Φ ↔ s ∈ Φ)
  (G : Fin K → Set R.Perms) (rd : Fin K' → Fin m) (hrd : ∀ r, s (rd r) = 1) (rcode : Fin K' → Fin Φ.card)

/-! ## The domain as a conjunction of tables -/

section Domain

variable (words : List GroupWordNode) (root : ℕ)

/-- **The domain of a tuple of blocks is a conjunction of tables** when the root is off the word program and there is
no circle (Section 14, the assignments of `Z`): its occurrence blocks are slot blocks of permitted lists and its
reader legs are slots of their sorts. -/
theorem blockDomain_iff (hroot : words.length ≤ root) (z : Fin (∑ j, s j) → Fin q) :
    BlockDomain R hq Φ s occ hocc τ tw π hτπ hπ G rd hrd rcode words root [] z ↔
      (∀ f, SlotBlockRel R hq (G f) fun i => blocksOf s z (occ f) (Fin.cast (hocc f).symm i)) ∧
        ∀ r, SortSlotsRel R hq (R.sortFrameSort Φ (rcode r))
          fun i => blocksOf s z (rd r) (Fin.cast (hrd r).symm i) := by
  constructor
  · rintro ⟨-, ho, hr⟩
    exact ⟨ho, hr⟩
  · rintro ⟨ho, hr⟩
    refine ⟨?_, ho, hr⟩
    choose g hg hgz using ho
    choose pos hpos using hr
    refine ⟨_, pos, blockLayout_reads R hq Φ s occ hocc τ tw π hτπ hπ G rd hrd rcode words root [] z g hg
      (fun f i => congrFun (hgz f) i) pos (fun r => ?_), groupWordValue_of_ge _ _ _ hroot, ?_⟩
    · have e := congrFun (hpos r) 0
      rw [RecordDatum.sortFrame_embed]
      simpa using e
    · intro c hc
      exact absurd hc List.not_mem_nil

end Domain

/-! ## The witness frame of the domain -/

section Frame

variable (rsort : Fin K' → R.sorts)

/-- The table of an occurrence: its block is the slot block of a permitted list. -/
def occDomEntry (f : Fin K) : List ℕ × List (List (Fin q)) :=
  (List.ofFn fun i : Fin R.slotWidth => ((finSigmaFinEquiv ⟨occ f, Fin.cast (hocc f).symm i⟩ : Fin (∑ j, s j)) : ℕ),
    slotBlockRows R hq (G f))

/-- The table of a reader: its leg is a slot of its sort. -/
def rdDomEntry (r : Fin K') : List ℕ × List (List (Fin q)) :=
  ([((finSigmaFinEquiv ⟨rd r, Fin.cast (hrd r).symm ⟨0, Nat.one_pos⟩⟩ : Fin (∑ j, s j)) : ℕ)],
    sortSlotRows R hq (rsort r))

/-- **The two groups of tables of the domain**: one table per occurrence, of the arity of a block of slot legs, and one
per reader, of arity one. -/
def domGroups : List (ConstraintGroup q) :=
  [(R.slotWidth, (List.finRange K).map (occDomEntry R hq s occ hocc G)),
    (1, (List.finRange K').map (rdDomEntry R hq s rd hrd rsort))]

/-- The conjunction of the domain groups holds at `z` iff each block of `z` satisfies its relation. -/
theorem domGroups_conj_iff (default : Fin q) (z : Fin (∑ j, s j) → Fin q) :
    MalTsevConstraintConjunction default (fun _ => True) (allEntries (domGroups R hq s occ hocc G rd hrd rsort)) z ↔
      (∀ f, SlotBlockRel R hq (G f) fun i => blocksOf s z (occ f) (Fin.cast (hocc f).symm i)) ∧
        ∀ r, SortSlotsRel R hq (rsort r) fun i => blocksOf s z (rd r) (Fin.cast (hrd r).symm i) := by
  have hoccE : ∀ f, MalTsevConstraintSatisfied default (occDomEntry R hq s occ hocc G f) z ↔
      SlotBlockRel R hq (G f) fun i => blocksOf s z (occ f) (Fin.cast (hocc f).symm i) := by
    intro f
    unfold MalTsevConstraintSatisfied occDomEntry
    rw [RecordLayout.key_ofFn default z _ fun i => (finSigmaFinEquiv _).isLt]
    exact mem_slotBlockRows R hq (G f) _
  have hrdE : ∀ r, MalTsevConstraintSatisfied default (rdDomEntry R hq s rd hrd rsort r) z ↔
      SortSlotsRel R hq (rsort r) fun i => blocksOf s z (rd r) (Fin.cast (hrd r).symm i) := by
    intro r
    unfold MalTsevConstraintSatisfied rdDomEntry
    have e : [((finSigmaFinEquiv ⟨rd r, Fin.cast (hrd r).symm ⟨0, Nat.one_pos⟩⟩ : Fin (∑ j, s j)) : ℕ)] =
        List.ofFn fun i : Fin 1 => ((finSigmaFinEquiv ⟨rd r, Fin.cast (hrd r).symm i⟩ : Fin (∑ j, s j)) : ℕ) := by
      simp
    rw [e, RecordLayout.key_ofFn default z _ fun i => (finSigmaFinEquiv _).isLt]
    exact mem_sortSlotRows R hq (rsort r) _
  unfold MalTsevConstraintConjunction allEntries domGroups
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append, List.mem_map, List.mem_finRange,
    true_and]
  constructor
  · intro h
    exact ⟨fun f => (hoccE f).mp (h _ (Or.inl ⟨f, rfl⟩)), fun r => (hrdE r).mp (h _ (Or.inr ⟨r, rfl⟩))⟩
  · rintro ⟨ho, hr⟩ e (⟨f, rfl⟩ | ⟨r, rfl⟩)
    · exact (hoccE f).mpr (ho f)
    · exact (hrdE r).mpr (hr r)

/-- The domain groups are preserved by every operation preserving the slot block and sort slot relations. -/
theorem domGroups_spec {op : Fin q → Fin q → Fin q → Fin q}
    (hG : ∀ f, PreservesRelation op (SlotBlockRel R hq (G f)))
    (hS : ∀ r, PreservesRelation op (SortSlotsRel R hq (rsort r))) :
    ∀ g ∈ domGroups R hq s occ hocc G rd hrd rsort, GroupSpec (∑ j, s j) op g := by
  intro g hg
  simp only [domGroups, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl
  · intro e he
    obtain ⟨f, -, rfl⟩ := List.mem_map.mp he
    refine ⟨List.length_ofFn, fun index hi => ?_, fun a b c ha hb hc => ?_⟩
    · unfold occDomEntry at hi
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hi
      exact (finSigmaFinEquiv _).isLt
    · exact (mem_slotBlockRows R hq (G f) _).mpr
        (hG f a b c ((mem_slotBlockRows R hq (G f) a).mp ha) ((mem_slotBlockRows R hq (G f) b).mp hb)
          ((mem_slotBlockRows R hq (G f) c).mp hc))
  · intro e he
    obtain ⟨r, -, rfl⟩ := List.mem_map.mp he
    refine ⟨rfl, fun index hi => ?_, fun a b c ha hb hc => ?_⟩
    · unfold rdDomEntry at hi
      rw [List.mem_singleton] at hi
      rw [hi]
      exact (finSigmaFinEquiv _).isLt
    · exact (mem_sortSlotRows R hq (rsort r) _).mpr
        (hS r a b c ((mem_sortSlotRows R hq (rsort r) a).mp ha) ((mem_sortSlotRows R hq (rsort r) b).mp hb)
          ((mem_sortSlotRows R hq (rsort r) c).mp hc))

variable (words : List GroupWordNode) (root : ℕ)

end Frame

/-! ## The frame as a program -/

namespace EvenProg

open SymPlGH.Record.Direct.CompileProg (NB)

section Program

variable {d : ℕ} (default : Fin d) (op : Fin d → Fin d → Fin d → Fin d)

-- the bits of rows, of a table and of the groups of tables
local notation "RowsB" => listBitEncoding (listBitEncoding (finBitEncoding d))
local notation "EntB" => prodBitEncoding (listBitEncoding NB) (listBitEncoding (listBitEncoding (finBitEncoding d)))

/-- **The constraint folds of groups of given arities, as a program**: from the markers and the rows, one run of the
constraint fold of every arity of `ars`, in order, on the tables of its group. -/
def foldGroupsProgram : (ars : List ℕ) →
    Program ((List Unit × List (List (Fin d))) × List (List (List ℕ × List (List (Fin d))))) (List (List (Fin d)))
      (prodBitEncoding (prodBitEncoding (listBitEncoding unitBitEncoding) RowsB)
        (listBitEncoding (listBitEncoding EntB))) RowsB
  | [] => (projectSecond _ _).comp (projectFirst _ _)
  | a :: ars =>
      let mk := (projectFirst (listBitEncoding unitBitEncoding) RowsB).comp (projectFirst _ _)
      let es := projectSecond (prodBitEncoding (listBitEncoding unitBitEncoding) RowsB)
        (listBitEncoding (listBitEncoding EntB))
      let step := (projectSecond (listBitEncoding unitBitEncoding) RowsB).comp
        ((malTsevConstraintFoldProgram d a default op).comp ((projectFirst _ _).fanout (getDP (constant _ NB 0) es [])))
      (foldGroupsProgram ars).comp ((mk.fanout step).fanout ((dropVariableFramedList _).comp ((constant _ NB 1).fanout es)))

/-- The fold program computes the domain groups. -/
theorem foldGroupsProgram_run : ∀ (ars : List ℕ) (markers : List Unit) (rows : List (List (Fin d)))
    (es : List (List (List ℕ × List (List (Fin d))))), es.length = ars.length →
    (foldGroupsProgram default op ars).run ((markers, rows), es) = foldGroups default op markers rows (ars.zip es)
  | [], _, _, _, _ => rfl
  | a :: ars, markers, rows, e :: es, h => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [foldGroupsProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, getDP_run,
        constant_run, dropVariableFramedList_run, List.zip_cons_cons, foldGroups]
      rw [List.drop_one, List.tail_cons, List.getD_cons_zero, foldGroupsProgram_run ars markers _ es h]
  | _ :: _, _, _, [], h => by simp at h

end Program

section Tables

variable {L : ExactFieldPresentation} (R : RecordDatum L) {q : ℕ} (hq : R.slotWidth ≤ q)
  {Γ : Type} [Fintype Γ] (eΓ : BitEncoding Γ) (Gof : Γ → Set R.Perms)

-- the bits of a table
local notation "EntB" => prodBitEncoding (listBitEncoding NB) (listBitEncoding (listBitEncoding (finBitEncoding q)))

/-- **The table of an occurrence as a program**: on the start of its block and the datum of its permitted set. -/
def occEntryP : Program (ℕ × Γ) (List ℕ × List (List (Fin q))) (prodBitEncoding NB eΓ) EntB :=
  ((retainedWordRow (addP (projectFirst NB NB) (projectSecond NB NB))).comp
      ((projectFirst _ _).fanout (constant _ (listBitEncoding NB) (List.range R.slotWidth)))).fanout
    ((ofFiniteDomain eΓ _ fun γ => slotBlockRows R hq (Gof γ)).comp (projectSecond _ _))

/-- The occurrence entry program returns the slot positions and the slot block rows. -/
@[simp] theorem occEntryProgram_run (st : ℕ) (γ : Γ) :
    (occEntryP R hq eΓ Gof).run (st, γ) = ((List.range R.slotWidth).map (st + ·), slotBlockRows R hq (Gof γ)) := by
  simp [occEntryP]

/-- **The table of a reader as a program**: on its leg and its sort. -/
def rdEntryProgram : Program (ℕ × R.sorts) (List ℕ × List (List (Fin q))) (prodBitEncoding NB (finTypeBits R.sorts)) EntB :=
  (singleProgram (projectFirst _ _)).fanout ((ofFiniteDomain (finTypeBits R.sorts) _ (sortSlotRows R hq)).comp
    (projectSecond _ _))

/-- The reader entry program returns the position and the sort slot rows. -/
@[simp] theorem rdEntryProgram_run (st : ℕ) (x : R.sorts) :
    (rdEntryProgram R hq).run (st, x) = ([st], sortSlotRows R hq x) := by
  simp [rdEntryProgram]

variable {E : Type} (eE : BitEncoding E) (markersP : Program E (List Unit) eE (listBitEncoding unitBitEncoding))
  (occDP : Program E (List (ℕ × Γ)) eE (listBitEncoding (prodBitEncoding NB eΓ)))
  (rdDP : Program E (List (ℕ × R.sorts)) eE (listBitEncoding (prodBitEncoding NB (finTypeBits R.sorts))))
  (default : Fin q) (op : Fin q → Fin q → Fin q → Fin q)

/-- **The witness frame of the domain of a tuple of blocks, as a program** on an environment: the markers of the legs,
and the constraint folds of the tables of the occurrences (from the starts of their blocks and the data of their
permitted sets) and of the readers (from their legs and their sorts), from the full frame of the legs. -/
def blockDomainFrameProgram : Program E (RecordFrameCode q) eE (recordFrameCodeBits q) :=
  markersP.fanout ((foldGroupsProgram default op [R.slotWidth, 1]).comp
    ((markersP.fanout ((malTsevFullFrameProgram q default).comp markersP)).fanout
      (consP ((mapFramedList (occEntryP R hq eΓ Gof)).comp occDP)
        (singleProgram ((mapFramedList (rdEntryProgram R hq)).comp rdDP)))))

variable (Φ : Finset R.sorts) {H : Type} {m : ℕ} (s : Fin m → ℕ) {K K' : ℕ} (occ : Fin K → Fin m)
  (hocc : ∀ f, s (occ f) = R.slotWidth) (τ : H → Equiv.Perm (Σ s, Fin (R.slots s))) (tw : Fin K → H)
  (π : Fin K → Equiv.Perm R.sorts) (hτπ : ∀ f x, (τ (tw f) x).1 = π f x.1) (hπ : ∀ f s, π f s ∈ Φ ↔ s ∈ Φ)
  (γ : Fin K → Γ) (rd : Fin K' → Fin m) (hrd : ∀ r, s (rd r) = 1) (rcode : Fin K' → Fin Φ.card)
  (words : List GroupWordNode) (root : ℕ)

/-- The occurrence entries computed by the program are the occurrence domain entries. -/
theorem occEntries_eq :
    ((List.finRange K).map fun f => (blockStart s (occ f), γ f)).map (occEntryP R hq eΓ Gof).run =
      (List.finRange K).map (occDomEntry R hq s occ hocc fun f => Gof (γ f)) := by
  rw [List.map_map]
  refine List.map_congr_left fun f _ => ?_
  simp only [Function.comp_apply, occEntryProgram_run]
  unfold occDomEntry
  refine Prod.ext ?_ rfl
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    rw [finSigmaFinEquiv_val, Fin.val_cast]

/-- The reader entries computed by the program are the reader domain entries. -/
theorem rdEntries_eq :
    ((List.finRange K').map fun r => (blockStart s (rd r), R.sortFrameSort Φ (rcode r))).map (rdEntryProgram R hq).run =
      (List.finRange K').map (rdDomEntry R hq s rd hrd fun r => R.sortFrameSort Φ (rcode r)) := by
  rw [List.map_map]
  refine List.map_congr_left fun r _ => ?_
  simp only [Function.comp_apply, rdEntryProgram_run]
  unfold rdDomEntry
  refine Prod.ext ?_ rfl
  rw [finSigmaFinEquiv_val, Fin.val_cast, Nat.add_zero]

/-- **The program of the frame of the domain prints the markers of the legs and the frame of the constraint folds of
the two groups of tables**, when the environment holds the markers, the starts of the occurrence blocks with the data of
their permitted sets, and the reader legs with their sorts. -/
theorem blockDomainFrameProgram_run {e : E} (hmarkers : markersP.run e = List.replicate (∑ j, s j) ())
    (hocc' : occDP.run e = (List.finRange K).map fun f => (blockStart s (occ f), γ f))
    (hrd' : rdDP.run e = (List.finRange K').map fun r => (blockStart s (rd r), R.sortFrameSort Φ (rcode r))) :
    (blockDomainFrameProgram R hq eΓ Gof eE markersP occDP rdDP default op).run e =
      (List.replicate (∑ j, s j) (), groupedFrameRows default op (List.replicate (∑ j, s j) ())
        (domGroups R hq s occ hocc (fun f => Gof (γ f)) rd hrd fun r => R.sortFrameSort Φ (rcode r))) := by
  have hentries : (consP ((mapFramedList (occEntryP R hq eΓ Gof)).comp occDP) (singleProgram ((mapFramedList
      (rdEntryProgram R hq)).comp rdDP))).run e = [(occDP.run e).map (occEntryP R hq eΓ Gof).run,
        (rdDP.run e).map (rdEntryProgram R hq).run] := by
    rw [consP_run, singleProgram_run, Program.comp_run, Program.comp_run, mapFramedList_run, mapFramedList_run]
  have hseed : (markersP.fanout ((malTsevFullFrameProgram q default).comp markersP)).run e =
      (markersP.run e, (malTsevFullFrameProgram q default).run (markersP.run e)) := by
    rw [Program.fanout_run, Program.comp_run]
  have hzip : [R.slotWidth, 1].zip [(List.finRange K).map (occDomEntry R hq s occ hocc fun f => Gof (γ f)),
      (List.finRange K').map (rdDomEntry R hq s rd hrd fun r => R.sortFrameSort Φ (rcode r))] =
      domGroups R hq s occ hocc (fun f => Gof (γ f)) rd hrd fun r => R.sortFrameSort Φ (rcode r) := rfl
  unfold blockDomainFrameProgram
  rw [Program.fanout_run, Program.comp_run, Program.fanout_run, hseed, hentries, hmarkers, hocc', hrd',
    foldGroupsProgram_run default op [R.slotWidth, 1] _ _ _ (by simp), occEntries_eq R hq eΓ Gof s occ hocc γ,
    rdEntries_eq R hq Φ s rd hrd rcode, hzip]
  unfold groupedFrameRows
  rfl

end Tables

end EvenProg

end SymPlGH.Evaluation.Odd.Record
