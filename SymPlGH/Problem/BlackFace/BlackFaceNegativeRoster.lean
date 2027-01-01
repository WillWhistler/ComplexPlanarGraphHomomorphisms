module

public import SymPlGH.Problem.BlackFace.BlackFaceCheckerboardDartRows
public import SymPlGH.Problem.BlackFace.BlackFacePublicNegativeEdges
public import SymPlGH.Complexity.Structured.FramedListFilter
public import SymPlGH.Complexity.Structured.Finite

/-!
# Compact roster of the original negative edges

There is one even-numbered dart per original edge. The roster
contains its original edge index precisely when that dart is black.
Parallel edges retain their distinct original indices.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Complexity.Structured SymPlGH.TwoSorted

abbrev N_blackFaceNegativeRoster := natBitEncoding
abbrev B_blackFaceNegativeRoster := boolBitEncoding
abbrev D_blackFaceNegativeRoster := prodBitEncoding N_blackFaceNegativeRoster B_blackFaceNegativeRoster
abbrev Row_blackFaceNegativeRoster := listBitEncoding N_blackFaceNegativeRoster

def negativeDart : Program (ℕ × Bool) Bool D_blackFaceNegativeRoster B_blackFaceNegativeRoster :=
  (ofFiniteDomain _ B_blackFaceNegativeRoster (fun input : Bool × Bool => input.1 && input.2)).comp
    (((ofFiniteDomain B_blackFaceNegativeRoster B_blackFaceNegativeRoster Bool.not).comp (parity.comp (projectFirst N_blackFaceNegativeRoster B_blackFaceNegativeRoster))).fanout (projectSecond N_blackFaceNegativeRoster B_blackFaceNegativeRoster))

private theorem negativeDart_run (d : ℕ × Bool) :
    negativeDart.run d = (decide (d.1 % 2 = 0) && d.2) := by
  change (!decide (d.1 % 2 = 1) && d.2) = _
  congr 1
  cases h : d.1 % 2 <;> simp_all
  omega

/-- Filter the exact dense checkerboard rows and recover the
original edge index from each even dart. -/
def checkerboardNegativeRosterProgram :
    Program (List (ℕ × Bool)) (List ℕ) checkerboardDartRowBits Row_blackFaceNegativeRoster :=
  (mapFramedList (divTwo.comp (projectFirst N_blackFaceNegativeRoster B_blackFaceNegativeRoster))).comp (filterFramedList negativeDart)

/-- Running `checkerboardNegativeRosterProgram` on `bits` returns `(bits.filter fun d => decide
    (d.1 % 2 = 0) && d.2).map (fun d => d.1 / 2)`. -/
theorem checkerboardNegativeRosterProgram_run (bits : List (ℕ × Bool)) :
    checkerboardNegativeRosterProgram.run bits =
      (bits.filter fun d => decide (d.1 % 2 = 0) && d.2).map (fun d => d.1 / 2) := by
  simp only [checkerboardNegativeRosterProgram,Program.comp_run,filterFramedList_run,
    mapFramedList_run]
  have predicate : negativeDart.run = fun d => decide (d.1 % 2 = 0) && d.2 :=
    funext negativeDart_run
  rw [predicate]
  rfl

/-- Compute the signed roster directly from the original numeric map. -/
def numberedCheckerboardNegativeRosterProgram :
    Program (List ℕ × List ℕ) (List ℕ) checkerboardMapBits Row_blackFaceNegativeRoster :=
  checkerboardNegativeRosterProgram.comp
    ((projectSecond B_blackFaceNegativeRoster checkerboardDartRowBits).comp numberedCheckerboardDartRowsProgram)

/-- Each retained index occurs once in the compact signed roster. -/
theorem numberedCheckerboardNegativeRoster_nodup (map : MapCode) :
    (numberedCheckerboardNegativeRosterProgram.run (numericCheckerboardTables map)).Nodup := by
  simp only [numberedCheckerboardNegativeRosterProgram, Program.comp_run, projectSecond_run,
    numberedCheckerboardDartRowsProgram_exact, checkerboardNegativeRosterProgram_run,
    List.ofFn_eq_map,List.filter_map,List.map_map]
  apply List.Nodup.map_on
  · intro d hd e he same
    simp only [List.mem_filter,Function.comp_apply,Bool.and_eq_true,decide_eq_true_eq] at hd he
    apply Fin.ext
    change d.val / 2 = e.val / 2 at same
    omega
  · exact (List.nodup_finRange _).filter _

variable (input : PlaneInput)
variable (success : (numberedCheckerboardProgram.run (numericCheckerboardTables (publicBlockFaceMap input))).1 = true)

/-- The compact roster keeps all and only the original negative edge
addresses. In particular no multiplicity quotient is taken. -/
theorem mem_numberedCheckerboardNegativeRoster_exact (e : ℕ) :
    e ∈ numberedCheckerboardNegativeRosterProgram.run (numericCheckerboardTables (publicBlockFaceMap input)) ↔
      ∃ i : Fin input.val.edges.length, i.val = e ∧ computedPublicNegativeEdge input success i = true := by
  let map := publicBlockFaceMap input
  simp only [numberedCheckerboardNegativeRosterProgram,Program.comp_run,projectSecond_run,
    numberedCheckerboardDartRowsProgram_exact,checkerboardNegativeRosterProgram_run,List.mem_map,List.mem_filter]
  constructor
  · rintro ⟨⟨d,b⟩,⟨listed,selected⟩,rfl⟩
    obtain ⟨j, identified⟩ := List.mem_ofFn.mp listed
    cases identified
    simp only [Bool.and_eq_true,decide_eq_true_eq] at selected
    let i := publicBlockFaceEdge input j
    have index : i.val = j.val / 2 := rfl
    have orientation : publicBlockEdgeDart input i false = j := by
      apply Fin.ext
      rw [publicBlockEdgeDart_val,index]
      exact (Nat.mod_add_div j.val 2).symm ▸ by simp [selected.1]
    exact ⟨i,index,by rw [computedPublicNegativeEdge_eq_bit,orientation]; exact selected.2⟩
  · rintro ⟨i,rfl,negative⟩
    let d := publicBlockEdgeDart input i false
    refine ⟨(d.val,computedCheckerboardBit map d),⟨List.mem_ofFn.mpr ⟨d,rfl⟩,?_⟩,?_⟩
    · rw [← computedPublicNegativeEdge_eq_bit input success i,negative]
      simp [d]
    · simp [d]

end SymPlGH.Record
