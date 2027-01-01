module

public import SymPlGH.Evaluation.Odd.Overlap.Programs.Step1.FullData
public import SymPlGH.Evaluation.Odd.Overlap.Programs.DoubledRawProgram
public import SymPlGH.Complexity.Structured.FramedListGather
public import SymPlGH.Complexity.Structured.FixedFiniteValueTable
public import SymPlGH.Complexity.Structured.FramedListOptionalLookup
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.FramedListAttachRetained
public import SymPlGH.Complexity.Structured.ThreadedListFold
public import SymPlGH.Encoding.FinListUniformSize

/-!
# The update of the corner word as a program

See Lemma 12.7.

One update (`stepProg`) gathers the corners at the positions of the block, looks up the corners of the
supports in a fixed finite table (`tableProg`), and writes them back position by position with a
first-occurrence lookup (`writeProg`). The updates are folded over a list of blocks (`foldProg`); the
state keeps its length, so its size is linear in the input.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Step1

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {S : SiteAlphabet} {conj : L.K →+* L.K}

section Programs

variable (C : ActualCollection L S conj) (spinors : SpinorList L S) (hsp : C.SpinorsActual spinors)
  (c0 : Fin (Kc C).S'.types)

/-- The encoding of corner words. -/
abbrev cwBits : BitEncoding (List (Fin (Kc C).S'.types)) := listBitEncoding (finBitEncoding (Kc C).S'.types)

/-- The corners read at the positions of a block. -/
def readProg :
    Program (List (Fin (Kc C).S'.types) × Block spinors.size) (List (Fin (Kc C).S'.types))
      (prodBitEncoding (cwBits C) (Doubling.blockBits spinors.size)) (cwBits C) :=
  (gatherFramedList (finBitEncoding (Kc C).S'.types) c0).comp
    ((projectFirst (cwBits C) (Doubling.blockBits spinors.size)).fanout
      ((projectSecond (finBitEncoding spinors.size) (listBitEncoding natBitEncoding)).comp
        (projectSecond (cwBits C) (Doubling.blockBits spinors.size))))

/-- The keys of the table: every spinor with every tuple of corners at its slots. -/
def tableKeys : List (Fin spinors.size × List (Fin (Kc C).S'.types)) :=
  (Finset.univ : Finset (Compress.CIndex (S' := (Kc C).S') (spinors.map (Kc C).ι))).toList.map
    fun p => (p.1, List.ofFn p.2)

/-- **The table of supports** as a program. -/
def tableProg :
    Program (Fin spinors.size × List (Fin (Kc C).S'.types)) (List (Fin (Kc C).S'.types))
      (prodBitEncoding (finBitEncoding spinors.size) (cwBits C)) (cwBits C) :=
  fixedFiniteValueTableProgram _ _ (tableKeys C spinors) (fun p => tableFn C spinors hsp p.1 p.2) []

/-- The table program computes the table function. -/
theorem tableProg_run (k : Fin spinors.size) (ζs : List (Fin (Kc C).S'.types))
    (h : ζs.length = (spinors.sites k).length) :
    (tableProg C spinors hsp).run (k, ζs) = tableFn C spinors hsp k ζs := by
  apply fixedFiniteValueTableProgram_mem
  unfold tableKeys
  rw [List.mem_map]
  refine ⟨⟨k, fun j => ζs[j.val]'(by rw [h]; exact j.2)⟩, Finset.mem_toList.mpr (Finset.mem_univ _), ?_⟩
  simp only [Prod.mk.injEq, true_and]
  apply List.ext_getElem
  · simp [h]
  · intro i h1 h2
    simp

/-- The encoding of the retained positions and new corners. -/
abbrev retBits : BitEncoding (List ℕ × List (Fin (Kc C).S'.types)) :=
  prodBitEncoding (listBitEncoding natBitEncoding) (cwBits C)

/-- The new corner at one enumerated position. -/
def entryProg :
    Program ((ℕ × Fin (Kc C).S'.types) × (List ℕ × List (Fin (Kc C).S'.types))) (Fin (Kc C).S'.types)
      (prodBitEncoding (prodBitEncoding natBitEncoding (finBitEncoding (Kc C).S'.types)) (retBits C))
      (finBitEncoding (Kc C).S'.types) :=
  let P := prodBitEncoding natBitEncoding (finBitEncoding (Kc C).S'.types)
  let posOf := (projectFirst natBitEncoding (finBitEncoding (Kc C).S'.types)).comp (projectFirst P (retBits C))
  let cOf := (projectSecond natBitEncoding (finBitEncoding (Kc C).S'.types)).comp (projectFirst P (retBits C))
  let look := (firstOptionalValueForKey natBitEncoding (finBitEncoding (Kc C).S'.types)).comp
    (posOf.fanout (projectSecond P (retBits C)))
  (ofFiniteDomain (prodBitEncoding (optionBitEncoding (finBitEncoding (Kc C).S'.types))
      (finBitEncoding (Kc C).S'.types)) (finBitEncoding (Kc C).S'.types)
      (fun q : Option (Fin (Kc C).S'.types) × Fin (Kc C).S'.types => q.1.getD q.2)).comp (look.fanout cOf)

/-- **Writing back** the new corners at the positions. -/
def writeProg :
    Program (List (Fin (Kc C).S'.types) × (List ℕ × List (Fin (Kc C).S'.types))) (List (Fin (Kc C).S'.types))
      (prodBitEncoding (cwBits C) (retBits C)) (cwBits C) :=
  (mapFramedList (entryProg C)).comp
    ((attachRetainedToFramedList (prodBitEncoding natBitEncoding (finBitEncoding (Kc C).S'.types)) (retBits C)).comp
      ((enumerateFramedList (finBitEncoding (Kc C).S'.types)).parallel (Program.identity (retBits C))))

/-- The write program writes back new corners. -/
theorem writeProg_run (cw : List (Fin (Kc C).S'.types)) (ps : List ℕ) (new : List (Fin (Kc C).S'.types)) :
    (writeProg C).run (cw, (ps, new)) = writeBack ps new cw := by
  apply List.ext_getElem
  · simp [writeProg, writeBack]
  · intro i h1 h2
    simp [writeProg, writeBack, entryProg]

/-- **One update** as a program. -/
def stepProg :
    Program (List (Fin (Kc C).S'.types) × Block spinors.size) (List (Fin (Kc C).S'.types))
      (prodBitEncoding (cwBits C) (Doubling.blockBits spinors.size)) (cwBits C) :=
  let I := prodBitEncoding (cwBits C) (Doubling.blockBits spinors.size)
  let βOf := projectSecond (cwBits C) (Doubling.blockBits spinors.size)
  let kOf := (projectFirst (finBitEncoding spinors.size) (listBitEncoding natBitEncoding)).comp βOf
  let psOf := (projectSecond (finBitEncoding spinors.size) (listBitEncoding natBitEncoding)).comp βOf
  let newOf : Program _ _ I (cwBits C) := (tableProg C spinors hsp).comp (kOf.fanout (readProg C spinors c0))
  (writeProg C).comp ((projectFirst (cwBits C) (Doubling.blockBits spinors.size)).fanout (psOf.fanout newOf))

/-- The step program writes back the table of the corners read at a block. -/
theorem stepProg_run (cw : List (Fin (Kc C).S'.types)) (β : Block spinors.size) :
    (stepProg C spinors hsp c0).run (cw, β) =
      writeBack β.2 ((tableProg C spinors hsp).run (β.1, readC c0 cw β.2)) cw := by
  change (writeProg C).run (cw, (β.2, (tableProg C spinors hsp).run (β.1, readC c0 cw β.2))) = _
  rw [writeProg_run]

/-- The step program computes one update. -/
theorem stepProg_run_eq (cw : List (Fin (Kc C).S'.types)) (β : Block spinors.size)
    (h : β.2.length = (spinors.sites β.1).length) :
    (stepProg C spinors hsp c0).run (cw, β) = stepFn C spinors hsp c0 cw β := by
  rw [stepProg_run, tableProg_run C spinors hsp _ _ (by rw [length_readC]; exact h)]
  rfl

/-- One update keeps the length of the corner word. -/
theorem length_stepProg (cw : List (Fin (Kc C).S'.types)) (β : Block spinors.size) :
    ((stepProg C spinors hsp c0).run (cw, β)).length = cw.length := by
  rw [stepProg_run, length_writeBack]

/-- Updates keep the length of the corner word. -/
theorem length_stateAfter (initial : List (Fin (Kc C).S'.types)) :
    ∀ consumed : List (Block spinors.size),
      (stateAfter (stepProg C spinors hsp c0).run initial consumed).length = initial.length := by
  intro consumed
  induction consumed using List.reverseRecOn with
  | nil => rfl
  | append_singleton l e ih =>
    rw [stateAfter_append_singleton, length_stepProg, ih]

/-- The intermediate states of the step program have size bounded by a fixed monomial. -/
theorem stepProg_bound :
    IntermediateStateSizeBound (cwBits C) (Doubling.blockBits spinors.size) (stepProg C spinors hsp c0).run
      (monomialMajorant (2 * (finBitEncodingUniformBound (Kc C).S'.types + 2)) 1) := by
  intro initial entries consumed remaining _
  rw [monomialMajorant_eval, pow_one]
  have h1 := finListBitEncoding_size_le_uniformBound (Kc C).S'.types
    (stateAfter (stepProg C spinors hsp c0).run initial consumed)
  rw [length_stateAfter] at h1
  have h2 := length_le_listBitEncodingSize (finBitEncoding (Kc C).S'.types) initial
  have h3 : (cwBits C).size initial ≤ (inputEncoding (cwBits C) (Doubling.blockBits spinors.size)).size
      (initial, entries) := by
    simp only [inputEncoding, prodBitEncoding_size]
    omega
  set U := finBitEncodingUniformBound (Kc C).S'.types
  set n := (inputEncoding (cwBits C) (Doubling.blockBits spinors.size)).size (initial, entries)
  have h4 : initial.length ≤ n := le_trans h2 h3
  calc (cwBits C).size (stateAfter (stepProg C spinors hsp c0).run initial consumed)
      ≤ 2 * (initial.length * (U + 1) + 1) := h1
    _ ≤ 2 * (n * (U + 1) + 1) := by
        have := Nat.mul_le_mul_right (U + 1) h4
        omega
    _ ≤ 2 * (U + 2) * (n + 1) := by nlinarith

/-- **The updates folded over a list of blocks.** -/
def foldProg :
    Program (List (Fin (Kc C).S'.types) × List (Block spinors.size)) (List (Fin (Kc C).S'.types))
      (inputEncoding (cwBits C) (Doubling.blockBits spinors.size)) (cwBits C) :=
  threadedListFold (cwBits C) (Doubling.blockBits spinors.size) (stepProg C spinors hsp c0) _ _
    (stepProg_bound C spinors hsp c0)

/-- The fold program runs the update over the given blocks. -/
theorem foldProg_run (cw : List (Fin (Kc C).S'.types)) (entries : List (Block spinors.size))
    (h : ∀ β ∈ entries, β.2.length = (spinors.sites β.1).length) :
    (foldProg C spinors hsp c0).run (cw, entries) = entries.foldl (stepFn C spinors hsp c0) cw := by
  rw [foldProg, threadedListFold_run, foldWords]
  induction entries generalizing cw with
  | nil => rfl
  | cons β entries ih =>
    rw [List.foldl_cons, List.foldl_cons, stepProg_run_eq C spinors hsp c0 cw β (h β List.mem_cons_self)]
    exact ih _ fun β' h' => h β' (List.mem_cons_of_mem _ h')

end Programs

end Step1

end SymPlGH.Evaluation.Odd.Overlap
