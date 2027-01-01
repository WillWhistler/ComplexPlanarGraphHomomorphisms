module

public import SymPlGH.Complexity.Structured.MalTsevConstraintSupportPreservation
public import SymPlGH.Complexity.Structured.MalTsevFullFrameSemantic

/-!
# Fixed-arity CSP frame constructor from a supplied Mal'tsev table

The unconstrained full-relation frame is printed from the variable
marker list. The source-paid fixed-arity constraint fold then inserts
every physically listed support table. No initial frame is supplied
to this public constructor. The positive-variable theorem assumes
the fixed support tables are preserved by the supplied Mal'tsev
operation; zero variables have a separate constant-size programme.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH.Core

abbrev MalTsevCSPFrameProgram.F (d : ℕ) := finBitEncoding d
open MalTsevCSPFrameProgram
abbrev MalTsevCSPFrameProgram.Row (d : ℕ) := listBitEncoding (F d)
abbrev MalTsevCSPFrameProgram.Rows (d : ℕ) := listBitEncoding (Row d)
abbrev MalTsevCSPFrameProgram.Markers := listBitEncoding unitBitEncoding
abbrev MalTsevCSPFrameProgram.Indices := listBitEncoding natBitEncoding
abbrev MalTsevCSPFrameProgram.State (d : ℕ) :=
  prodBitEncoding Markers (Rows d)
abbrev MalTsevCSPFrameProgram.Constraint (d : ℕ) :=
  prodBitEncoding Indices (Rows d)
abbrev MalTsevCSPFrameProgram.Input (d : ℕ) :=
  prodBitEncoding Markers
    (listBitEncoding (Constraint d))

/-- The program constructing the frame of a fixed-arity CSP instance from a supplied Mal'tsev
    table. -/
noncomputable def malTsevCSPFrameProgram
    (d constraintArity : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    Program
      (List Unit ×
        List (List ℕ × List (List (Fin d))))
      (List (List (Fin d)))
      (Input d) (Rows d) := by
  let M := Markers
  let Rs := Rows d
  let C := Constraint d
  let In := Input d
  let markers : Program _ (List Unit) In M :=
    projectFirst M (listBitEncoding C)
  let entries : Program _
      (List (List ℕ × List (List (Fin d))))
      In (listBitEncoding C) :=
    projectSecond M (listBitEncoding C)
  let frame : Program _
      (List (List (Fin d))) In Rs :=
    (malTsevFullFrameProgram d default).comp markers
  let initial : Program _
      (List Unit × List (List (Fin d))) In
      (State d) :=
    markers.fanout frame
  let folded : Program _
      (List Unit × List (List (Fin d))) In
      (State d) :=
    (malTsevConstraintFoldProgram d constraintArity
      default operation).comp
        (initial.fanout entries)
  exact (projectSecond M Rs).comp folded

/-- The CSP frame program folds the constraints into the full frame on the markers. -/
@[simp] theorem malTsevCSPFrameProgram_run
    (d constraintArity : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (markers : List Unit)
    (entries : List (List ℕ × List (List (Fin d)))) :
    (malTsevCSPFrameProgram d constraintArity
      default operation).run (markers, entries) =
      ((malTsevConstraintFoldProgram d constraintArity
        default operation).run
          ((markers,
            (malTsevFullFrameProgram d default).run
              markers), entries)).2 := by
  simp [malTsevCSPFrameProgram]

private theorem markers_eq_replicate
    (markers : List Unit) :
    markers = List.replicate markers.length () := by
  apply List.ext_getElem
  · simp
  · intro position hleft hright
    cases markers[position]
    rfl

private theorem mem_map_ofFn_iff
    {d n : ℕ}
    (frames : List (Fin n → Fin d))
    (tuple : Fin n → Fin d) :
    List.ofFn tuple ∈ frames.map List.ofFn ↔
      tuple ∈ frames := by
  constructor
  · intro htuple
    obtain ⟨source, hsource, hsame⟩ :=
      List.mem_map.mp htuple
    exact (List.ofFn_injective hsame.symm) ▸ hsource
  · intro htuple
    exact List.mem_map.mpr
      ⟨tuple, htuple, rfl⟩

/-- On `n` markers, the full-frame program prints a frame of the full relation on `Fin n → Fin d`. -/
theorem malTsevFullFrameProgram_isFrame_on_markers
    {d n : ℕ} (default : Fin d)
    (markers : List Unit) (hlen : markers.length = n) :
    MalTsevFrame (fun _ : Fin n → Fin d => True)
      (fun tuple => List.ofFn tuple ∈
        (malTsevFullFrameProgram d default).run
          markers) := by
  have hmarkers : markers = List.replicate n () := by
    simpa only [hlen] using markers_eq_replicate
      markers
  rw [hmarkers,
    malTsevFullFrameProgram_eq_typed]
  have hframe := malTsevFullFrame_isFrame
    (n := n) default
  refine ⟨?_, ?_, ?_⟩
  · intro tuple htuple
    exact hframe.subset tuple
      ((mem_map_ofFn_iff _ tuple).mp htuple)
  · intro tuple htuple
    obtain ⟨witness, hwitness⟩ :=
      hframe.nonempty_of_nonempty tuple htuple
    exact ⟨witness,
      (mem_map_ofFn_iff _ witness).mpr hwitness⟩
  · intro index first second hfirst hsecond
      hprefix
    obtain ⟨witnessFirst, witnessSecond,
      hwfirst, hwsecond, hvfirst, hvsecond,
      hwshared⟩ :=
      hframe.commonPrefix index first second
        hfirst hsecond hprefix
    exact ⟨witnessFirst, witnessSecond,
      (mem_map_ofFn_iff _ witnessFirst).mpr hwfirst,
      (mem_map_ofFn_iff _ witnessSecond).mpr hwsecond,
      hvfirst, hvsecond, hwshared⟩

end SymPlGH.Complexity.Structured
