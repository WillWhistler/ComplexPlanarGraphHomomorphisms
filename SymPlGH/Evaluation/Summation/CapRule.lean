module

public import SymPlGH.Evaluation.Summation.ClassUnion
public import SymPlGH.Complexity.Structured.ThreadedListFold
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.MalTsevPrefixPinFoldProgram
public import SymPlGH.Evaluation.Summation.Common

/-!
# The cap rule: a witness through polynomially many caps

See Lemmas 12.7 and 12.8 (the cap rule: `X=I` for the old support, `X=M_w` for the first positive test and
`X=b_{κ(z)}^* b_{κ(z)}` for survival); survival is constant on each class and the union is preserved by the new norm
test. Thus Lemma 12.4 updates the witness, using only key
comparison and complete zero tests of the kernel and next norm, and polynomially many such steps cost polynomial time
when their complete tests do; the witness of the support in the inner summation is that of Lemma 15.23.

One polynomial-time program folds the class union step of `ClassUnion.lean` over a list of
step contexts. The state is a frame; after every step the rows are cut to the full length
of the markers, which is the identity on valid frames and gives the all-input state bound
required by the threaded fold (at most `1 + n d` rows of length `n`).

`capFold_for`: if the first frame is a frame of `S_0`, and at step `j` the comparison and
the test satisfy `ClassUnionHypotheses` for `S_j` with passing set `P_j`, where
`S_{j+1} = S_j ∧ P_j`, then the output is a frame of the last support.
-/

@[expose] public section

namespace SymPlGH.Evaluation.Summation

open SymPlGH SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold
open SymPlGH.Problem.CaiChen SymPlGH.Record

noncomputable section

variable {E : Type} (ebits : BitEncoding E) {d : ℕ}

local notation "M" => listBitEncoding unitBitEncoding
local notation "W" => wordBits d
local notation "R" => wordsBits d
local notation "F" => recordFrameCodeBits d

/-! ## Cutting rows to the full length -/

/-- `true` when the row has the length of the markers. -/
def fullRowTest : Program (RecordFrameCode d × List (Fin d)) Bool (prodBitEncoding F W)
    boolBitEncoding :=
  equal.comp (((lengthFramedList (finBitEncoding d)).comp (projectSecond F W)).fanout
    ((lengthFramedList unitBitEncoding).comp ((projectFirst M R).comp (projectFirst F W))))

/-- Keep the rows of the length of the markers. -/
def fullRows : Program (RecordFrameCode d) (RecordFrameCode d) F F :=
  (projectFirst M R).fanout (retainedFramedFilter F W (projectSecond M R) fullRowTest)

/-- The full rows program lists all rows of a frame. -/
theorem fullRows_run (code : RecordFrameCode d) :
    (fullRows (d := d)).run code =
      (code.1, code.2.filter fun row => decide (row.length = code.1.length)) := by
  simp only [fullRows, Program.fanout_run, projectFirst_run, retainedFramedFilter_run,
    projectSecond_run, fullRowTest, Program.comp_run, lengthFramedList_run]
  congr 1

/-- On a frame for a relation, the full rows program returns the frame unchanged. -/
theorem fullRows_of_for {n : ℕ} {relation : (Fin n → Fin d) → Prop} {code : RecordFrameCode d}
    (h : RecordFrameFor relation code) : (fullRows (d := d)).run code = code := by
  rw [fullRows_run]
  obtain ⟨markers, rows⟩ := code
  congr 1
  refine List.filter_eq_self.mpr fun row mem => ?_
  simp [h.rowLength row mem, h.markers]

/-! ## The fold client -/

variable (same : Program (E × (List (Fin d) × List (Fin d))) Bool
  (prodBitEncoding ebits (prodBitEncoding (wordBits d) (wordBits d))) boolBitEncoding)
variable (keep : Program (E × List (Fin d)) Bool (prodBitEncoding ebits (wordBits d)) boolBitEncoding)
variable (r : ℕ) (positive : 0 < r) (fallback : Fin d) (operation : Fin d → Fin d → Fin d → Fin d)

/-- One cap step on the frame state. -/
def capClient : Program (RecordFrameCode d × E) (RecordFrameCode d) (prodBitEncoding F ebits) F :=
  fullRows.comp ((classUnionProgram ebits same keep r positive fallback operation).comp
    (swapProduct F ebits))

/-- The cap client performs one cap step. -/
theorem capClient_run (code : RecordFrameCode d) (e : E) :
    (capClient ebits same keep r positive fallback operation).run (code, e) =
      fullRows.run ((classUnionProgram ebits same keep r positive fallback operation).run (e, code)) := by
  simp [capClient, swapProduct_run]

/-- The class union program keeps the markers. -/
theorem classUnionProgram_markers (e : E) (code : RecordFrameCode d) :
    ((classUnionProgram ebits same keep r positive fallback operation).run (e, code)).1 = code.1 := by
  simp [classUnionProgram, markersOfFrame, recordUnionFrameProgram_run]

/-- The class union program bounds the number of rows. -/
theorem classUnionProgram_rowCount (e : E) (code : RecordFrameCode d) :
    ((classUnionProgram ebits same keep r positive fallback operation).run (e, code)).2.length ≤
      1 + code.1.length * d := by
  have := recordUnionFrameProgram_rowCount_le fallback operation code.1
    ((List.finRange r).map fun tag =>
      (passingFibre ebits same keep r positive fallback operation tag).run (e, code))
  simpa [classUnionProgram, markersOfFrame, Function.comp_def] using this

/-- The cap client keeps the markers. -/
theorem capClient_markers (code : RecordFrameCode d) (e : E) :
    ((capClient ebits same keep r positive fallback operation).run (code, e)).1 = code.1 := by
  rw [capClient_run, fullRows_run, classUnionProgram_markers]

/-- The cap client bounds the number of rows. -/
theorem capClient_rowCount (code : RecordFrameCode d) (e : E) :
    ((capClient ebits same keep r positive fallback operation).run (code, e)).2.length ≤
      1 + code.1.length * d := by
  rw [capClient_run, fullRows_run]
  refine (List.length_filter_le _ _).trans ?_
  exact classUnionProgram_rowCount ebits same keep r positive fallback operation e code

/-- The cap client keeps the row length. -/
theorem capClient_rowLength (code : RecordFrameCode d) (e : E) :
    ∀ row ∈ ((capClient ebits same keep r positive fallback operation).run (code, e)).2,
      row.length = code.1.length := by
  intro row mem
  rw [capClient_run, fullRows_run] at mem
  have := (List.mem_filter.mp mem).2
  rw [classUnionProgram_markers] at this
  simpa using this

/-! ## The all-input state bound -/

private abbrev Rows (d : ℕ) := listBitEncoding (listBitEncoding (finBitEncoding d))

/-- A cubic bit envelope for at most `1 + n d` rows of length `n`, paid by the markers. -/
theorem frameState_size_le (markers : List Unit) (rows : List (List (Fin d))) (budget : ℕ)
    (hmarkers : (listBitEncoding unitBitEncoding).size markers ≤ budget) (hcount : rows.length ≤ 1 + markers.length * d)
    (hlength : ∀ row ∈ rows, row.length = markers.length) :
    (recordFrameCodeBits d).size (markers, rows) ≤
      (64 * (d + 1) * (finBitEncodingUniformBound d + 2)) * (budget + 1) ^ 3 := by
  let B := finBitEncodingUniformBound d
  let n := markers.length
  have hn : n ≤ budget := (length_le_listBitEncodingSize unitBitEncoding markers).trans hmarkers
  have hrowSize : ∀ row ∈ rows, (listBitEncoding (finBitEncoding d)).size row ≤
      2 * (n * (B + 1) + 1) := by
    intro row hrow
    have h := finListBitEncoding_size_le_uniformBound d row
    rw [hlength row hrow] at h
    exact h
  have hrowsSize := listBitEncoding_size_le (listBitEncoding (finBitEncoding d)) rows
    (2 * (n * (B + 1) + 1)) hrowSize
  have hstate : (recordFrameCodeBits d).size (markers, rows) = 2 * (listBitEncoding unitBitEncoding).size markers + 1 + (Rows d).size rows := by
    simp [prodBitEncoding_size]
  rw [hstate]
  have hboundCount : rows.length ≤ budget * d + 1 := by nlinarith
  have hboundRows : (Rows d).size rows ≤
      2 * ((budget * d + 1) * (2 * (budget * (B + 1) + 1) + 1) + 1) := by
    calc _ ≤ 2 * (rows.length * (2 * (n * (B + 1) + 1) + 1) + 1) := hrowsSize
      _ ≤ _ := by gcongr
  have hpoly : 2 * budget + 1 + 2 * ((budget * d + 1) * (2 * (budget * (B + 1) + 1) + 1) + 1) ≤
      (64 * (d + 1) * (B + 2)) * (budget + 1) ^ 3 := by
    have hidentity : (64 * (d + 1) * (B + 2)) * (budget + 1) ^ 3 =
        (2 * budget + 1 + 2 * ((budget * d + 1) * (2 * (budget * (B + 1) + 1) + 1) + 1)) +
        (64 * B * d + 64 * B + 128 * d +
          budget ^ 3 * (64 * B * d + 64 * B + 128 * d + 128) +
          budget ^ 2 * (188 * B * d + 192 * B + 380 * d + 384) +
          budget * (192 * B * d + 188 * B + 378 * d + 378) + 119) := by
      ring
    rw [hidentity]
    omega
  calc 2 * (listBitEncoding unitBitEncoding).size markers + 1 + (Rows d).size rows
      ≤ 2 * budget + 1 + 2 * ((budget * d + 1) * (2 * (budget * (B + 1) + 1) + 1) + 1) := by
        omega
    _ ≤ _ := hpoly

/-- After any sequence of cap steps the markers are the initial markers. -/
theorem capClient_stateAfter_markers (initial : RecordFrameCode d) (consumed : List E) :
    (stateAfter (capClient ebits same keep r positive fallback operation).run initial consumed).1 =
      initial.1 := by
  induction consumed generalizing initial with
  | nil => rfl
  | cons e rest ih =>
    simp only [stateAfter, List.foldl_cons] at ih ⊢
    rw [ih, capClient_markers]

/-- After a nonempty sequence of cap steps the frame has at most `1 + (number of markers) * d`
    rows, each as long as the marker list. -/
theorem capClient_stateAfter_full (initial : RecordFrameCode d) (consumed : List E)
    (h : consumed ≠ []) :
    let final := stateAfter (capClient ebits same keep r positive fallback operation).run
      initial consumed
    final.2.length ≤ 1 + initial.1.length * d ∧ ∀ row ∈ final.2, row.length = initial.1.length := by
  induction consumed using List.reverseRecOn with
  | nil => exact absurd rfl h
  | append_singleton rest e _ =>
    intro final
    have hfinal : final = (capClient ebits same keep r positive fallback operation).run
        (stateAfter (capClient ebits same keep r positive fallback operation).run initial rest, e) := by
      simp [final, stateAfter]
    have hm := capClient_stateAfter_markers ebits same keep r positive fallback operation initial rest
    rw [hfinal]
    refine ⟨?_, ?_⟩
    · have := capClient_rowCount ebits same keep r positive fallback operation
        (stateAfter (capClient ebits same keep r positive fallback operation).run initial rest) e
      rwa [hm] at this
    · intro row mem
      have := capClient_rowLength ebits same keep r positive fallback operation
        (stateAfter (capClient ebits same keep r positive fallback operation).run initial rest) e row mem
      rwa [hm] at this

/-- The intermediate cap states have polynomially bounded size. -/
theorem capClient_prefixBound :
    IntermediateStateSizeBound F ebits (capClient ebits same keep r positive fallback operation).run
      (SymPlGH.Complexity.monomialMajorant (64 * (d + 1) * (finBitEncodingUniformBound d + 2)) 3) := by
  intro initial entries consumed remaining _
  let budget := (inputEncoding F ebits).size (initial, entries)
  have hinitial : (recordFrameCodeBits d).size initial ≤ budget := by
    simp only [budget, prodBitEncoding_size]
    omega
  have hmarkers : (listBitEncoding unitBitEncoding).size initial.1 ≤ budget := by
    have : (recordFrameCodeBits d).size initial = 2 * (listBitEncoding unitBitEncoding).size initial.1 + 1 + (Rows d).size initial.2 := by
      simp [prodBitEncoding_size]
    omega
  rw [SymPlGH.Complexity.monomialMajorant_eval]
  by_cases hconsumed : consumed = []
  · subst consumed
    change (recordFrameCodeBits d).size initial ≤ _
    have hcube : budget ≤ (budget + 1) ^ 3 := by nlinarith [sq_nonneg (budget : ℤ)]
    have hC : 1 ≤ 64 * (d + 1) * (finBitEncodingUniformBound d + 2) :=
      Nat.succ_le_of_lt (by positivity)
    calc (recordFrameCodeBits d).size initial ≤ budget := hinitial
      _ ≤ (budget + 1) ^ 3 := hcube
      _ ≤ _ := by
        conv_lhs => rw [← one_mul ((budget + 1) ^ 3)]
        exact Nat.mul_le_mul_right _ hC
  · obtain ⟨hcount, hlength⟩ :=
      capClient_stateAfter_full ebits same keep r positive fallback operation initial consumed hconsumed
    have hm := capClient_stateAfter_markers ebits same keep r positive fallback operation initial consumed
    have := frameState_size_le initial.1
      (stateAfter (capClient ebits same keep r positive fallback operation).run initial consumed).2
      budget hmarkers hcount hlength
    rw [← hm] at this
    exact this

/-- **The cap rule program**: the class union step folded over a list of step contexts. -/
def capFold : Program (RecordFrameCode d × List E) (RecordFrameCode d) (inputEncoding F ebits) F :=
  threadedListFold F ebits (capClient ebits same keep r positive fallback operation)
    (64 * (d + 1) * (finBitEncodingUniformBound d + 2)) 3
    (capClient_prefixBound ebits same keep r positive fallback operation)

/-- The cap fold program folds the cap steps. -/
theorem capFold_run (initial : RecordFrameCode d) (entries : List E) :
    (capFold ebits same keep r positive fallback operation).run (initial, entries) =
      entries.foldl (fun state e =>
        (capClient ebits same keep r positive fallback operation).run (state, e)) initial := rfl

/-- **The cap rule** (Lemma 12.8). Let `support j` be the support before step `j` and
`pass j` its passing set at step `j`, with `support (j+1) = support j ∧ pass j`. If the first
frame is a frame of `support 0` and every step satisfies the class union hypotheses, the
fold prints a frame of the support after the last step. -/
theorem capFold_for {n : ℕ} (entries : List E) (support : ℕ → (Fin n → Fin d) → Prop)
    (cls : ℕ → (Fin n → Fin d) → Fin r) (pass : ℕ → (Fin n → Fin d) → Prop)
    (next : ∀ j, support (j + 1) = fun a => support j a ∧ pass j a)
    (steps : ∀ j (h : j < entries.length), ClassUnionHypotheses ebits same keep r operation
      entries[j] (support j) (cls j) (pass j))
    (initial : RecordFrameCode d) (start : RecordFrameFor (support 0) initial) :
    RecordFrameFor (support entries.length)
      ((capFold ebits same keep r positive fallback operation).run (initial, entries)) := by
  rw [capFold_run]
  -- induction on the consumed prefix, from the end
  suffices key : ∀ k (hk : k ≤ entries.length),
      RecordFrameFor (support k)
        ((entries.take k).foldl (fun state e =>
          (capClient ebits same keep r positive fallback operation).run (state, e)) initial) by
    have := key entries.length le_rfl
    rwa [List.take_length] at this
  intro k
  induction k with
  | zero => intro _; simpa using start
  | succ k ih =>
    intro hk
    have prev := ih (by omega)
    rw [List.take_add_one, List.foldl_append]
    have hget : entries[k]? = some entries[k] := List.getElem?_eq_getElem (by omega)
    rw [hget]
    simp only [Option.toList_some, List.foldl_cons, List.foldl_nil]
    rw [capClient_run]
    have step := classUnionProgram_for ebits same keep r positive fallback operation entries[k] _ prev
      (steps k (by omega))
    rw [fullRows_of_for step, next k]
    exact step

/-! ## The support witness of a record -/

variable {C : Type} (bits : BitEncoding C)

/-- The witness program: compute the first frame and the step contexts, then fold the caps. -/
def capWitness (start : Program C (RecordFrameCode d) bits F)
    (stepList : Program C (List E) bits (listBitEncoding ebits)) :
    Program C (RecordFrameCode d) bits F :=
  (capFold ebits same keep r positive fallback operation).comp (start.fanout stepList)

/-- **Hypothesis (iii) of Lemmas 12.8 and 17.26 from the cap rule.** If the first frame frames the
initial support, the steps satisfy the class union hypotheses, and the support after the last
step is the support of the record, the cap witness is a support witness of the record. -/
theorem capWitness_isSupportWitness (K : PlanarCounting.Statement.ExactFieldPresentation)
    (start : Program C (RecordFrameCode d) bits F)
    (stepList : Program C (List E) bits (listBitEncoding ebits)) (c : C) {n : ℕ}
    (record : (Fin n → Fin d) → K.K) (support : ℕ → (Fin n → Fin d) → Prop)
    (cls : ℕ → (Fin n → Fin d) → Fin r) (pass : ℕ → (Fin n → Fin d) → Prop)
    (next : ∀ j, support (j + 1) = fun a => support j a ∧ pass j a)
    (steps : ∀ j (h : j < (stepList.run c).length), ClassUnionHypotheses ebits same keep r operation
      (stepList.run c)[j] (support j) (cls j) (pass j))
    (first : RecordFrameFor (support 0) (start.run c))
    (last : support (stepList.run c).length = fun z => record z ≠ 0) :
    IsSupportWitness K record
      ((capWitness ebits same keep r positive fallback operation bits start stepList).run c) := by
  have h := capFold_for ebits same keep r positive fallback operation (stepList.run c) support cls
    pass next steps (start.run c) first
  rw [last] at h
  exact ⟨h.markers, h.rowLength, h.frame⟩

end

end SymPlGH.Evaluation.Summation
