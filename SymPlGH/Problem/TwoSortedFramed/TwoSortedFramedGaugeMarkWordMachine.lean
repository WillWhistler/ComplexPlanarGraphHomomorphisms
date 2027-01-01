module

public import SymPlGH.Problem.TwoSortedFramed.TwoSortedFramedGaugeMarkRowMachine

/-!
# Costed degree-dependent expansion of field rows

Each numeric field mark may expand to a word chosen from its vertex
degree. The row machine preserves mark order and reads degrees from
the incidence rows, including the empty rows of isolated vertices.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.TwoSorted

open PlanarHom.Complexity
open PairProjectionMachines

abbrev WordN := BitEncoding.nat
abbrev WordRowBits := WordN.list
abbrev TwoSortedFramedGaugeMarkWordMachine.WordRowsBits := WordRowBits.list
open TwoSortedFramedGaugeMarkWordMachine

/-- Replace each mark by a degree-dependent finite word of marks,
keeping the left-to-right order of every row. -/
def degreeExpandedMarkRows (word : ℕ → ℕ → List ℕ)
    (incidenceRows markRows : MarkRows) : MarkRows :=
  markRows.zipIdx.map fun item =>
    item.1.flatMap
      (word (incidenceRows.getD item.2 []).length)

private theorem degreeExpandedMarkRow_fp
    (word : ℕ → ℕ → List ℕ)
    (hword : FP (WordN.prod WordN) WordN.list
      (fun p => word p.1 p.2)) :
    FP (WordRowsBits.prod (WordRowBits.prod WordN)) WordRowBits
      (fun p => p.2.1.flatMap
        (word (p.1.getD p.2.2 []).length)) := by
  let incidence := fp_fst WordRowsBits (WordRowBits.prod WordN)
  let rowIndex := fp_snd WordRowsBits (WordRowBits.prod WordN)
  let index := rowIndex.comp (fp_snd WordRowBits WordN)
  let degreeRow := (incidence.pair index).comp
    (PlanarHom.FisherCodeMachines.fp_getD WordRowBits [])
  let degree := degreeRow.comp (ListCodecMachines.fp_length WordN)
  let marks := rowIndex.comp (fp_fst WordRowBits WordN)
  exact (degree.pair marks).comp
    (PlanarHom.FisherCodeMachines.fp_flatMap WordN WordN WordN
      word hword)

/-- A costed selector of finite mark words gives a standard
polynomial-time expansion of all nested mark rows. -/
theorem degreeExpandedMarkRows_fp
    (word : ℕ → ℕ → List ℕ)
    (hword : FP (WordN.prod WordN) WordN.list
      (fun p => word p.1 p.2)) :
    FP (WordRowsBits.prod WordRowsBits) WordRowsBits
      (fun p => degreeExpandedMarkRows word p.1 p.2) := by
  let incidence := fp_fst WordRowsBits WordRowsBits
  let marks := fp_snd WordRowsBits WordRowsBits
  let indexed := marks.comp
    (PlanarHom.ListIndexMachines.fp_zipIdx WordRowBits)
  exact (incidence.pair indexed).comp
    (PlanarHom.ListContextMachines.fp_mapWithContext
      WordRowsBits (WordRowBits.prod WordN) WordRowBits
      (fun p => p.2.1.flatMap
        (word (p.1.getD p.2.2 []).length))
      (degreeExpandedMarkRow_fp word hword))

/-- On vertex-indexed rows, the incidence-row length is the actual
vertex degree, including at isolated vertices. -/
theorem degreeExpandedMarkRows_ofFn {n : ℕ}
    (word : ℕ → ℕ → List ℕ)
    (marks : Fin n → List ℕ) (degree : Fin n → ℕ) :
    degreeExpandedMarkRows word
      (List.ofFn fun v => List.replicate (degree v) 0)
      (List.ofFn marks) =
      List.ofFn (fun v => (marks v).flatMap (word (degree v))) := by
  apply List.ext_getElem
  · simp [degreeExpandedMarkRows]
  · intro i hi hj
    have hin : i < n := by simpa [degreeExpandedMarkRows] using hi
    have hgetD :
        (List.ofFn fun v : Fin n => List.replicate (degree v) 0).getD i [] =
          List.replicate (degree ⟨i, hin⟩) 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hin])]
      simp
    simp only [degreeExpandedMarkRows, List.getElem_map,
      List.getElem_zipIdx, List.getElem_ofFn, zero_add]
    rw [hgetD, List.length_replicate]

end SymPlGH.TwoSorted
