module

public import SymPlGH.Problem.BlackFace.BlackFaceExteriorPublicFactors
public import SymPlGH.Bridge.Challenge.ChallengeFieldListProduct
public import SymPlGH.Bridge.Challenge.ChallengeFieldListSum
public import SymPlGH.Complexity.Structured.FixedFiniteValueTable
public import SymPlGH.Complexity.Structured.RetainedWordRow

/-!
# Exact marked values at isolated sites

The zero-leg site tensor is the sum of the original mark product
over fine colours. This value is computed directly, including zero
and repeated marks. It is separate from the placed counit scale.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Bridge SymPlGH.Complexity.Structured
open SymPlGH.TwoSorted PlanarCounting.Statement
open scoped BigOperators Classical

abbrev N_blackFaceIsolatedMarks := natBitEncoding
abbrev MarkWord := listBitEncoding N_blackFaceIsolatedMarks
abbrev BlackFaceIsolatedMarks.V {dim : ℕ} (field : SymPlGH.Statement.Presentation dim) := valueBitEncoding field
open BlackFaceIsolatedMarks

/-- The unscaled colour sum at one original isolated site. -/
def checkerboardIsolatedMarkValue {q dim : ℕ} (F : SymPlGH.Statement.Presentation dim)
    (fields : List (Fin q → F.K)) (marks : List (Fin fields.length)) : F.K :=
  ∑ c : Fin q, (marks.map (fun label => fields.get label c)).prod

def BlackFaceIsolatedMarks.markEntry {q dim : ℕ} (F : SymPlGH.Statement.Presentation dim) (fields : List (Fin q → F.K))
    (p : ℕ × ℕ) : F.K :=
  if c : p.1 < q then
    if label : p.2 < fields.length then fields.get ⟨p.2,label⟩ ⟨p.1,c⟩ else 0
  else 0

def markEntryProgram {q dim : ℕ} (F : SymPlGH.Statement.Presentation dim) (fields : List (Fin q → F.K)) :
    Program (ℕ × ℕ) F.K (prodBitEncoding N_blackFaceIsolatedMarks N_blackFaceIsolatedMarks) (V F) :=
  fixedFiniteValueTableProgram (prodBitEncoding N_blackFaceIsolatedMarks N_blackFaceIsolatedMarks) (V F)
    ((List.range q).flatMap (fun c => (List.range fields.length).map (fun i => (c,i)))) (markEntry F fields) 0

private theorem markEntryProgram_exact {q dim : ℕ} (F : SymPlGH.Statement.Presentation dim) (fields : List (Fin q → F.K))
    (c : Fin q) (label : Fin fields.length) :
    (markEntryProgram F fields).run (c.val,label.val) = fields.get label c := by
  have row : (c.val,label.val) ∈ (List.range q).flatMap
      (fun c => (List.range fields.length).map (fun i => (c,i))) :=
    List.mem_flatMap.mpr ⟨c.val,List.mem_range.mpr c.isLt,
      List.mem_map.mpr ⟨label.val,List.mem_range.mpr label.isLt,rfl⟩⟩
  unfold markEntryProgram
  rw [fixedFiniteValueTableProgram_mem _ _ _ _ _ _ row]
  simp only [markEntry,dite_eq_left c.isLt,dite_eq_left label.isLt]

def markedColourProgram {q dim : ℕ} (F : SymPlGH.Statement.Presentation dim) (fields : List (Fin q → F.K)) :
    Program (List ℕ × ℕ) F.K (prodBitEncoding MarkWord N_blackFaceIsolatedMarks) (V F) :=
  (bitizedFieldListProductProgram F).comp
    ((retainedWordRow (markEntryProgram F fields)).comp (swapProduct MarkWord N_blackFaceIsolatedMarks))

private theorem markedColourProgram_exact {q dim : ℕ} (F : SymPlGH.Statement.Presentation dim) (fields : List (Fin q → F.K))
    (marks : List (Fin fields.length)) (c : Fin q) :
    (markedColourProgram F fields).run (marks.map Fin.val,c.val) =
      (marks.map (fun label => fields.get label c)).prod := by
  simp only [markedColourProgram,Program.comp_run,swapProduct_run,retainedWordRow_run,
    bitizedFieldListProductProgram_run,List.map_map]
  apply congrArg List.prod
  exact List.map_congr_left (fun label _ => markEntryProgram_exact F fields c label)

/-- Compute the coordinatewise product of the original ordered
mark row, in the fixed field and colour order. -/
def checkerboardMarkVectorProgram {q dim : ℕ} (F : SymPlGH.Statement.Presentation dim)
    (fields : List (Fin q → F.K)) : Program (List ℕ) (List F.K) MarkWord (listBitEncoding (V F)) :=
  (retainedWordRow (markedColourProgram F fields)).comp
    ((Program.identity MarkWord).fanout (constant MarkWord MarkWord (List.range q)))

/-- The mark vector program returns, at each coordinate `c`, the product of the `c`-th entries of
    the fields named by `marks`. -/
theorem checkerboardMarkVectorProgram_exact {q dim : ℕ} (F : SymPlGH.Statement.Presentation dim)
    (fields : List (Fin q → F.K)) (marks : List (Fin fields.length)) :
    (checkerboardMarkVectorProgram F fields).run (marks.map Fin.val) =
      List.ofFn (fun c : Fin q => (marks.map (fun label => fields.get label c)).prod) := by
  simp only [checkerboardMarkVectorProgram,Program.comp_run,Program.fanout_run,constant_run,
    Program.identity_run,retainedWordRow_run]
  rw [← List.map_coe_finRange_eq_range,List.map_map,List.ofFn_eq_map]
  exact List.map_congr_left (fun c _ => markedColourProgram_exact F fields marks c)

/-- Compute a nullary site's exact mark sum by the fixed finite
colour menu and the input-length framed multiplication program. -/
def checkerboardIsolatedMarkProgram {q dim : ℕ} (F : SymPlGH.Statement.Presentation dim) (fields : List (Fin q → F.K)) :
    Program (List ℕ) F.K MarkWord (V F) :=
  (bitizedFieldListSumProgram F).comp (checkerboardMarkVectorProgram F fields)

/-- The isolated mark program, run on the indices of `marks`, returns the isolated mark value of
    `marks`. -/
theorem checkerboardIsolatedMarkProgram_exact {q dim : ℕ} (F : SymPlGH.Statement.Presentation dim) (fields : List (Fin q → F.K))
    (marks : List (Fin fields.length)) :
    (checkerboardIsolatedMarkProgram F fields).run (marks.map Fin.val) = checkerboardIsolatedMarkValue F fields marks := by
  simp only [checkerboardIsolatedMarkProgram,Program.comp_run,bitizedFieldListSumProgram_run,
    checkerboardMarkVectorProgram_exact,checkerboardIsolatedMarkValue,List.sum_ofFn]

variable {l r : ℕ} {P : Presentation l r} (source : FieldedInput P)

end SymPlGH.Record
