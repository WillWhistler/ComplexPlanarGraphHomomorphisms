module

public import SymPlGH.Complexity.Structured.MalTsevWitnessPhysicalShortRowsProgram
public import SymPlGH.Complexity.Structured.FramedListSet
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.FramedListSingleton

/-!
# Source-paid initial frame for an unconstrained CSP

For an inhabited fixed finite domain, the initial frame consists of
one constant assignment and a row obtained by replacing each
coordinate with each domain value. The physical marker list pays for
the coordinate count and every printed row length. Duplicates at the
default value are harmless to the frame property.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

abbrev MalTsevFullFrameProgram.F (d : ℕ) := finBitEncoding d
open MalTsevFullFrameProgram
abbrev MalTsevFullFrameProgram.Row (d : ℕ) := listBitEncoding (F d)
abbrev MalTsevFullFrameProgram.Rows (d : ℕ) := listBitEncoding (Row d)
abbrev MalTsevFullFrameProgram.Key (d : ℕ) :=
  prodBitEncoding natBitEncoding (F d)
abbrev MalTsevFullFrameProgram.Markers := listBitEncoding unitBitEncoding

/-- Exact semantic row list printed from one marker per variable. -/
def malTsevFullFrameRows {d : ℕ}
    (default : Fin d) (markers : List Unit) :
    List (List (Fin d)) :=
  let base := markers.map (fun _ => default)
  base :: (allMalTsevWitnessKeys markers.length d).map
    (fun key => base.set key.1 key.2)

/-- A standard-TM2 writer for the initial full-relation frame. -/
noncomputable def malTsevFullFrameProgram (d : ℕ)
    (default : Fin d) :
    Program (List Unit) (List (List (Fin d)))
      Markers (Rows d) := by
  let F := F d
  let R := Row d
  let M := Markers
  let K := Key d
  let base : Program (List Unit) (List (Fin d)) M R :=
    mapFramedList (constant unitBitEncoding F default)
  let keys : Program (List Unit) (List (ℕ × Fin d))
      M (listBitEncoding K) :=
    malTsevWitnessPhysicalKeysProgram d
  let setOne : Program (List (Fin d) × (ℕ × Fin d))
      (List (Fin d)) (prodBitEncoding R K) R :=
    (setFramedList F).comp (swapProduct R K)
  let spikes : Program (List Unit) (List (List (Fin d)))
      M (Rows d) :=
    (retainedWordRow setOne).comp (base.fanout keys)
  let baseSingleton : Program (List Unit)
      (List (List (Fin d))) M (Rows d) :=
    (singletonFramedList R).comp base
  exact (appendFramedList R).comp
    (baseSingleton.fanout spikes)

/-- The program computes the full frame rows on the given markers. -/
@[simp] theorem malTsevFullFrameProgram_run
    (d : ℕ) (default : Fin d) (markers : List Unit) :
    (malTsevFullFrameProgram d default).run markers =
      malTsevFullFrameRows default markers := by
  have hbase :
      markers.map (constant unitBitEncoding (F d) default).run =
        markers.map (fun _ => default) := by
    apply List.map_congr_left
    intro marker _
    rfl
  simp [malTsevFullFrameProgram, malTsevFullFrameRows, hbase]

/-- The full frame on `n` markers has `1 + n * d` rows. -/
theorem malTsevFullFrameRows_length
    {d : ℕ} (default : Fin d) (markers : List Unit) :
    (malTsevFullFrameRows default markers).length =
      1 + markers.length * d := by
  simp [malTsevFullFrameRows,
    allMalTsevWitnessKeys_length, Nat.add_comm]

/-- Every output row has the declared arity, including the base row
and duplicate default-value rows. -/
theorem malTsevFullFrameRows_row_length
    {d : ℕ} (default : Fin d) (markers : List Unit)
    (row : List (Fin d))
    (hrow : row ∈ malTsevFullFrameRows default markers) :
    row.length = markers.length := by
  simp only [malTsevFullFrameRows, List.mem_cons] at hrow
  rcases hrow with rfl | hrow
  · simp
  · obtain ⟨key, _, rfl⟩ := List.mem_map.mp hrow
    simp

end SymPlGH.Complexity.Structured
