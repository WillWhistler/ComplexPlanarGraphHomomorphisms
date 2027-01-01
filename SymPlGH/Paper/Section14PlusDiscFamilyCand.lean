module

public import SymPlGH.Paper.Section14PlusDiscFamilyRowConcrete
public import SymPlGH.Paper.Section14PlusDiscFamilySafeRows

/-! The raw candidate rows of Rule 1, in hole-major order (Lemma 14.36). -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct
  SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations
open SymPlGH.Record.Direct.CompileProg (NB)
open SymPlGH.Record.Direct.CoreProg (flatMapWithProgram flatMapWithProgram_run mapWithProgram
  mapWithProgram_run entProgram entProgram_run inProgram inProgram_run)

variable {B : ℕ}

/-- One entry for every child position and block, with the block varying fastest.
An absent block retains the unsuccessful lookup value. -/
def rawC1Row (ps : List (List Step)) (find : List Step → Fin B → ℕ) : List ℕ :=
  ps.flatMap fun p => (List.finRange B).map (find p)

theorem rawC1Row_length (ps : List (List Step)) (find : List Step → Fin B → ℕ) :
    (rawC1Row ps find).length = ps.length * B := by
  induction ps with
  | nil => simp [rawC1Row]
  | cons p ps ih =>
    simp only [rawC1Row, List.flatMap_cons, List.length_append, List.length_map, List.length_finRange,
      List.length_cons] at ih ⊢
    rw [ih, Nat.succ_mul, Nat.add_comm]

theorem rawC1Row_get (find : List Step → Fin B → ℕ) {ps : List (List Step)} {j : ℕ}
    {p : List Step} (hj : ps[j]? = some p) (b : Fin B) :
    (rawC1Row ps find)[j * B + b.val]? = some (find p b) := by
  induction ps generalizing j with
  | nil => simp at hj
  | cons q ps ih =>
    rw [rawC1Row, List.flatMap_cons]
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
      subst q
      rw [Nat.zero_mul, Nat.zero_add, List.getElem?_append_left (by simp)]
      simp
    | succ j =>
      rw [List.getElem?_cons_succ] at hj
      rw [Nat.succ_mul, List.getElem?_append_right (by simp; omega), List.length_map,
        List.length_finRange, show j * B + B + b.val - B = j * B + b.val by omega]
      exact ih hj

/-- The lift is determined by the position. Projecting to the block gives the
same first match, even when the search fails. -/
theorem rawC1Row_idx {H : Type} [DecidableEq H] (lift : List Step → H)
    (xs : List (List Step × H × Fin B)) (h : ∀ a ∈ xs, a.2.1 = lift a.1)
    (p : List Step) (b : Fin B) :
    (xs.map fun a => (a.1, a.2.2)).idxOf (p,b) = xs.idxOf (p,lift p,b) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rcases a with ⟨q, hq, c⟩
    have hq' : hq = lift q := h _ List.mem_cons_self
    subst hq
    rw [List.map_cons, List.idxOf_cons, List.idxOf_cons, ih (fun _ ha => h _ (List.mem_cons_of_mem _ ha))]
    by_cases hp : q = p
    · subst q
      simp
    · simp [hp]

variable {P : PlusData} {H I : Type} [Fintype H] {eI : BitEncoding I}
    (ep : Program I (List (DiscEntry P × (H × Fin B))) eI
      (listBitEncoding (prodBitEncoding (discEntryBits P) (finTypeBits (H × Fin B)))))
    (pathsP : Program I (List (List Step)) eI (listBitEncoding stepsBits))

/-- Keep the order of the actual entry list and remove only the lift component. -/
def rawC1BlocksP : Program I (List (DiscEntry P × Fin B)) eI
    (listBitEncoding (prodBitEncoding (discEntryBits P) (finTypeBits (Fin B)))) :=
  let block := ofFiniteDomain (finTypeBits (H × Fin B)) (finTypeBits (Fin B)) Prod.snd
  (mapFramedList ((projectFirst (discEntryBits P) _).fanout
    (block.comp (projectSecond _ _)))).comp ep

/-- Search the projected table at all the child positions and all blocks. -/
def rawC1RowP : Program I (List ℕ) eI (listBitEncoding NB) :=
  let blocks := constant (prodBitEncoding stepsBits eI) (listBitEncoding (finTypeBits (Fin B)))
    (List.finRange B)
  flatMapWithProgram pathsP (mapWithProgram blocks
    (rowFindP (inProgram (inProgram (rawC1BlocksP ep))) (inProgram (entProgram stepsBits))
      (entProgram (finTypeBits (Fin B)))))

theorem rawC1RowP_run (y : I) :
    (rawC1RowP ep pathsP).run y = rawC1Row (pathsP.run y) fun p b =>
      ((ep.run y).map fun a => (a.1.2.2.1, a.2.2)).idxOf (p, (b : Fin B)) := by
  simp only [rawC1RowP, flatMapWithProgram_run, mapWithProgram_run, constant_run, rowFindP_run,
    inProgram_run, entProgram_run, rawC1BlocksP, Program.comp_run, mapFramedList_run,
    Program.fanout_run, projectFirst_run, projectSecond_run, ofFiniteDomain_run,
    List.map_map, Function.comp_def, rawC1Row]

/-- Every choice sees the same list of candidates. -/
def rawC1RowsP (r : ℕ) : Program I (List (List ℕ)) eI (listBitEncoding (listBitEncoding NB)) :=
  mapWithProgram (constant eI (listBitEncoding NB) (List.replicate r 0))
    (inProgram (rawC1RowP ep pathsP))

theorem rawC1RowsP_run (r : ℕ) (y : I) :
    (rawC1RowsP ep pathsP r).run y = List.replicate r ((rawC1RowP ep pathsP).run y) := by
  simp only [rawC1RowsP, mapWithProgram_run, constant_run, inProgram_run, List.map_replicate]

theorem rawC1RowsP_safe (r : ℕ) (tp : Program I ℕ eI NB) (y : I) (v : Fin r) :
    ((safeC1RowsP tp (rawC1RowsP ep pathsP r)).run y).getD v.val [] =
      safeC1Row (tp.run y) ((rawC1RowP ep pathsP).run y) := by
  rw [safeC1RowsP_run, rawC1RowsP_run]
  exact safeC1Rows_replicate _ _ v.isLt


end SymPlGH.Paper.Section14Record
