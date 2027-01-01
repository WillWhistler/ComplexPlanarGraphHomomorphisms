module

public import SymPlGH.Problem.Binary.BinaryLowDegreePhysicalToursProgram
public import SymPlGH.Complexity.Structured.FramedListFilter
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.FramedListSingleton
public import SymPlGH.Complexity.Structured.FramedListAppend

/-!
# Paid open-start selection for an interaction component

An open component's canonical orbit minimum may be an internal port.
Read the paid numeric tour, retain ports fixed by their local mate,
and choose the first such port. On a closed component the total
program returns the original seed. This choice will orient the path
transfer packet from an actual open end.
-/

@[expose] public section

namespace SymPlGH.GHStatement

open SymPlGH.Complexity.Structured

abbrev N_binaryLowDegreePhysicalOpenStartProgram := SymPlGH.natBitEncoding
abbrev BinaryLowDegreePhysicalOpenStartProgram.NN := SymPlGH.prodBitEncoding N_binaryLowDegreePhysicalOpenStartProgram N_binaryLowDegreePhysicalOpenStartProgram
open BinaryLowDegreePhysicalOpenStartProgram
abbrev BinaryLowDegreePhysicalOpenStartProgram.Edges := SymPlGH.listBitEncoding NN
abbrev Row_binaryLowDegreePhysicalOpenStartProgram := SymPlGH.listBitEncoding N_binaryLowDegreePhysicalOpenStartProgram
abbrev Input_binaryLowDegreePhysicalOpenStartProgram := SymPlGH.prodBitEncoding Edges N_binaryLowDegreePhysicalOpenStartProgram

noncomputable def binaryLowDegreeIndexedLocalPairProgram :
    Program ((List (ℕ × ℕ) × ℕ) × ℕ) (ℕ × ℕ)
      (SymPlGH.prodBitEncoding Input_binaryLowDegreePhysicalOpenStartProgram N_binaryLowDegreePhysicalOpenStartProgram) NN := by
  let retained : Program _ _ _ Input_binaryLowDegreePhysicalOpenStartProgram := projectFirst Input_binaryLowDegreePhysicalOpenStartProgram N_binaryLowDegreePhysicalOpenStartProgram
  let edges := (projectFirst Edges N_binaryLowDegreePhysicalOpenStartProgram).comp retained
  let port : Program _ _ _ N_binaryLowDegreePhysicalOpenStartProgram := projectSecond Input_binaryLowDegreePhysicalOpenStartProgram N_binaryLowDegreePhysicalOpenStartProgram
  let mate := binaryLowDegreeNumericPhysicalMateProgram.comp
    (edges.fanout port)
  exact port.fanout mate

private theorem map_filter_local_mate
    (row : List ℕ) (mate : ℕ → ℕ) :
    ((row.map fun port => (port, mate port)).filter
        (fun pair => decide (pair.1 = pair.2))).map Prod.fst =
      row.filter (fun port => decide (mate port = port)) := by
  induction row with
  | nil => rfl
  | cons port rest ih =>
      simp only [List.map_cons, List.filter_cons]
      by_cases h : mate port = port
      · have h' : port = mate port := h.symm
        have hp : decide (port = mate port) = true := decide_eq_true h'
        have hq : decide (mate port = port) = true := decide_eq_true h
        simp only [hp, hq, ite_true, List.map_cons]
        exact congrArg (List.cons port) ih
      · have h' : port ≠ mate port := Ne.symm h
        have hp : decide (port = mate port) = false := decide_eq_false h'
        have hq : decide (mate port = port) = false := decide_eq_false h
        simp only [hp, hq]
        exact ih

/-- Print every open numeric half-edge on one supplied successor
orbit, preserving its order. -/
noncomputable def binaryLowDegreeOpenPortsOnTourProgram :
    Program (List (ℕ × ℕ) × ℕ) (List ℕ) Input_binaryLowDegreePhysicalOpenStartProgram Row_binaryLowDegreePhysicalOpenStartProgram := by
  let tour := binaryLowDegreePhysicalOrbitProgram
  let indexed := (retainedWordRow
    binaryLowDegreeIndexedLocalPairProgram).comp
      ((Program.identity Input_binaryLowDegreePhysicalOpenStartProgram).fanout tour)
  let openPair : Program (ℕ × ℕ) Bool NN
      SymPlGH.boolBitEncoding := equal
  exact (mapFramedList (projectFirst N_binaryLowDegreePhysicalOpenStartProgram N_binaryLowDegreePhysicalOpenStartProgram)).comp
    ((filterFramedList openPair).comp indexed)

/-- The open ports program lists the open ports on a tour. -/
@[simp] theorem binaryLowDegreeOpenPortsOnTourProgram_run
    (edges : List (ℕ × ℕ)) (seed : ℕ) :
    binaryLowDegreeOpenPortsOnTourProgram.run (edges, seed) =
      (binaryLowDegreePhysicalOrbitProgram.run (edges, seed)).filter
        (fun port => decide
          (binaryLowDegreeNumericPhysicalMate edges port = port)) := by
  simp [binaryLowDegreeOpenPortsOnTourProgram,
    binaryLowDegreeIndexedLocalPairProgram]
  have hequal : equal.run =
      (fun pair : ℕ × ℕ => decide (pair.1 = pair.2)) := by
    funext pair
    exact equal_run pair.1 pair.2
  have hfirst : (projectFirst N_binaryLowDegreePhysicalOpenStartProgram N_binaryLowDegreePhysicalOpenStartProgram).run =
      (Prod.fst : ℕ × ℕ → ℕ) := by
    funext pair
    rfl
  rw [hequal, hfirst]
  exact map_filter_local_mate
      (SymPlGH.Source.numericOrbitTour
        (List.map (binaryLowDegreeNumericSuccessor edges)
          (List.range (2 * edges.length))) seed)
      (binaryLowDegreeNumericPhysicalMate edges)

/-- Choose an open end if one occurs on the selected orbit; otherwise
return the seed. The default makes the program total on malformed or
closed inputs. -/
noncomputable def binaryLowDegreePhysicalOpenStartProgram :
    Program (List (ℕ × ℕ) × ℕ) ℕ Input_binaryLowDegreePhysicalOpenStartProgram N_binaryLowDegreePhysicalOpenStartProgram := by
  let seed : Program _ _ Input_binaryLowDegreePhysicalOpenStartProgram N_binaryLowDegreePhysicalOpenStartProgram := projectSecond Edges N_binaryLowDegreePhysicalOpenStartProgram
  let openPorts := binaryLowDegreeOpenPortsOnTourProgram
  let fallback := (singletonFramedList N_binaryLowDegreePhysicalOpenStartProgram).comp seed
  let candidates := (appendFramedList N_binaryLowDegreePhysicalOpenStartProgram).comp
    (openPorts.fanout fallback)
  let index : Program _ _ Input_binaryLowDegreePhysicalOpenStartProgram N_binaryLowDegreePhysicalOpenStartProgram := constant Input_binaryLowDegreePhysicalOpenStartProgram N_binaryLowDegreePhysicalOpenStartProgram 0
  exact (selectFramedListGetD N_binaryLowDegreePhysicalOpenStartProgram 0).comp
    (index.fanout candidates)

/-- The open start of a seed is the first open port on its tour, or the seed itself when the tour
    has no open port. -/
@[simp] theorem binaryLowDegreePhysicalOpenStartProgram_run
    (edges : List (ℕ × ℕ)) (seed : ℕ) :
    binaryLowDegreePhysicalOpenStartProgram.run (edges, seed) =
      ((binaryLowDegreeOpenPortsOnTourProgram.run (edges, seed) ++
        [seed])[0]?.getD 0) := by
  simp [binaryLowDegreePhysicalOpenStartProgram]

end SymPlGH.GHStatement
