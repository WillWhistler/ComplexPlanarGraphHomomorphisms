module

public import SymPlGH.Problem.Potts.PottsCanvasPublicQueryMachine
public import SymPlGH.Complexity.Structured.FramedListSplitLengths

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-!
# Recovering the Potts canvas answer rows

The source prints the inner parallel queries in row-major order. Their
row lengths are determined by the coefficient query graphs, so the flat
oracle answer list can be split without inspecting any answer value.
-/

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.PottsCanvasSourceReduction
open PlanarHom.PottsSourceCoefficientQueries

/-- Total list slicing by a list of requested row lengths. -/
def splitByLengths {α : Type} : List ℕ → List α → List (List α)
  | [], _ => []
  | n :: ns, xs => xs.take n :: splitByLengths ns (xs.drop n)

/-- Splitting by lengths agrees with the library split. -/
theorem splitByLengths_eq_splitLengths {α : Type}
    (lengths : List ℕ) (xs : List α) :
    splitByLengths lengths xs = lengths.splitLengths xs := by
  induction lengths generalizing xs with
  | nil => rfl
  | cons n ns ih =>
      simp [splitByLengths, List.splitLengths_cons, ih]

/-- The framed-list splitter implements this total
answer-row slicing operation in polynomial time. -/
noncomputable def splitByLengthsProgram {α : Type}
    (encoding : SymPlGH.BitEncoding α) :
    SymPlGH.Complexity.Structured.Program
      (List ℕ × List α) (List (List α))
      (SymPlGH.prodBitEncoding
        (SymPlGH.listBitEncoding SymPlGH.natBitEncoding)
        (SymPlGH.listBitEncoding encoding))
      (SymPlGH.listBitEncoding
        (SymPlGH.listBitEncoding encoding)) :=
  SymPlGH.Complexity.Structured.splitLengthsFramedList encoding

/-- The split program splits a list into consecutive pieces of the given lengths. -/
theorem splitByLengthsProgram_run {α : Type}
    (encoding : SymPlGH.BitEncoding α)
    (lengths : List ℕ) (xs : List α) :
    (splitByLengthsProgram encoding).run (lengths, xs) =
      splitByLengths lengths xs := by
  rw [splitByLengthsProgram,
    SymPlGH.Complexity.Structured.splitLengthsFramedList_run,
    splitByLengths_eq_splitLengths]

/-- Splitting a flattened list by the row lengths recovers the rows. -/
theorem splitByLengths_flatten {α : Type}
    (rows : List (List α)) :
    splitByLengths (rows.map List.length) rows.flatten = rows := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
      simp [splitByLengths, ih]

/-- The official row length is one plus the number of edge occurrences
of the corresponding coefficient query, including loops and parallels. -/
theorem publicCanvasRows_lengths
    (f : PlanarHom.ParsimoniousNorOneInThree.NumericFormula)
    (hf : PlanarHom.ParsimoniousNorOneInThree.NumericValid f) :
    (publicCanvasRows f hf).map List.length =
      (queries (data f)).map (fun p => p.2.edges.length + 1) := by
  unfold publicCanvasRows
  rw [List.map_map]
  calc
    _ = ((queries (data f)).attach).map
        (fun p => p.val.2.edges.length + 1) := by
          apply List.map_congr_left
          intro p _
          simp
    _ = _ := by
      change List.map ((fun p : ℕ × PlanarHom.Complexity.MixedCode =>
          p.2.edges.length + 1) ∘ Subtype.val)
        (queries (data f)).attach = _
      rw [← List.map_map, List.attach_map_subtype_val]

/-- Splitting actual public GH answers recovers exactly the grouped
answer list of the two-stage source interpolation. -/
theorem publicCanvasAnswers_split
    (q : ℕ)
    (f : PlanarHom.ParsimoniousNorOneInThree.NumericFormula)
    (hf : PlanarHom.ParsimoniousNorOneInThree.NumericValid f) :
    splitByLengths
        ((queries (data f)).map (fun p => p.2.edges.length + 1))
        ((publicCanvasQueries f hf).map
          (value (rationalPositivePottsPresentation q))) =
      (publicCanvasRows f hf).map
        (List.map (value (rationalPositivePottsPresentation q))) := by
  rw [← publicCanvasRows_lengths f hf]
  rw [publicCanvasQueries, List.map_flatten]
  have hlengths :
      (publicCanvasRows f hf).map List.length =
        ((publicCanvasRows f hf).map
          (List.map (value (rationalPositivePottsPresentation q)))).map
            List.length := by simp [List.map_map]
  rw [hlengths]
  exact splitByLengths_flatten _

private theorem map_zip_map_same
    {α β γ δ : Type} (xs : List α)
    (first : α → β) (second : α → γ)
    (combine : β → γ → δ) :
    ((xs.map first).zip (xs.map second)).map
        (fun pair => combine pair.1 pair.2) =
      xs.map (fun x => combine (first x) (second x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

/-- Recover each coefficient from the appropriate row of a flat answer
list. The operation is total even if the supplied list has the wrong
length. -/
def canvasCoefficientsFromFlat
    (q : ℕ)
    (f : PlanarHom.ParsimoniousNorOneInThree.NumericFormula)
    (answers : List ℚ) : List ℚ :=
  let ps := queries (data f)
  let rows := splitByLengths
    (ps.map fun p => p.2.edges.length + 1) answers
  (ps.zip rows).map fun pair =>
    PlanarHom.PottsCoefficientPrograms.recover q
      ((PlanarHom.PottsCoefficientPrograms.prepare pair.1).1, pair.2)

/-- From the Potts values of the public canvas queries of a valid formula one recovers the public
    canvas answers. -/
theorem canvasCoefficientsFromFlat_correct
    (q : ℕ)
    (f : PlanarHom.ParsimoniousNorOneInThree.NumericFormula)
    (hf : PlanarHom.ParsimoniousNorOneInThree.NumericValid f) :
    canvasCoefficientsFromFlat q f
        ((publicCanvasQueries f hf).map
          (value (rationalPositivePottsPresentation q))) =
      pottsCanvasPublicAnswers q f hf := by
  dsimp [canvasCoefficientsFromFlat]
  rw [publicCanvasAnswers_split q f hf]
  rw [publicCanvasRows_answers q f hf]
  let ps := queries (data f)
  have hzip := map_zip_map_same ps.attach Subtype.val
    (fun p => pottsPublicCoefficientAnswers q p.val.2
      (pottsCanvas_query_planar f hf p.val p.property))
    (fun p row => PlanarHom.PottsCoefficientPrograms.recover q
      ((PlanarHom.PottsCoefficientPrograms.prepare p).1, row))
  rw [List.attach_map_subtype_val] at hzip
  simpa only [ps, pottsCanvasPublicAnswers] using hzip

end SymPlGH.GHStatement
