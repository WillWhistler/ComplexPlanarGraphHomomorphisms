module

public import SymPlGH.Source.Numeric.NumericCheckerboardMoveSelection
public import SymPlGH.Source.Permutation.PermutationCheckerboardReductionMoves
public import SymPlGH.Source.Map.MapGeneratedComponents

/-!
# The numbered selector detects exactly the rooted proof-side moves

The trusted input is a displayed finite permutation system on the
original dart indices. The selected pair consists of a move tag and
an original dart, with the same protected root in all three tests.
-/

@[expose] public section

namespace SymPlGH.Source.PermutationSystem

open SymPlGH.Algorithm.Pfaffian SymPlGH.Source.Permutation
open Equiv Equiv.Perm

variable {n : ℕ} (S : PermutationSystem (Fin n))

/-- The two literal successor lists used by the checked machine. -/
def numericCheckerboardMap : NumericCheckerboardMap :=
  (numericSuccessorTable S.left,numericSuccessorTable S.right)

private theorem moveTables_eq :
    numericCheckerboardMoveTablesProgram.run S.numericCheckerboardMap =
      (S.numericCheckerboardMap,(numericSuccessorTable (S.left * S.right),
        (numericSuccessorTable (permutationOrbitId S.left),
          numericSuccessorTable (permutationOrbitId (S.left * S.right))))) :=
  numericCheckerboardMoveTablesProgram_mapCode ⟨n,S.left,S.right⟩

private theorem twoDartCycle_iff (p : Perm (Fin n)) (d : Fin n) :
    TwoDartCycle p d ↔ p d ≠ d ∧ p (p d) = d :=
  ⟨fun h => ⟨h.distinct.symm,h.second_to_first⟩,fun h => ⟨h.1.symm,rfl,h.2⟩⟩

variable (root dart : Fin n)

/-- The numeric DT check is the actual rooted degree-two predicate. -/
theorem numericDegreeTwoCheck_correct :
    numericCheckerboardDegreeTwoCheck (numericCheckerboardMoveTablesProgram.run S.numericCheckerboardMap)
      root.val dart.val = true ↔ S.DegreeTwoMove root dart := by
  rw [S.moveTables_eq]
  simp only [numericCheckerboardDegreeTwoCheck,numericCheckerboardTwoDartCheck,
    NumericCheckerboardMoveTables.rotation,NumericCheckerboardMoveTables.pairing,
    NumericCheckerboardMoveTables.vertexId,numericCheckerboardMap,numericSuccessorTable_getD,
    Bool.and_eq_true,not_decide_eq_true,decide_eq_true_eq,
    Fin.val_inj,permutationOrbitId_eq_iff_sameCycle,DegreeTwoMove,twoDartCycle_iff]
  tauto

/-- The numeric BG check uses the same face step and opposite faces. -/
theorem numericBigonCheck_correct :
    numericCheckerboardBigonCheck (numericCheckerboardMoveTablesProgram.run S.numericCheckerboardMap)
      root.val dart.val = true ↔ S.BigonMove root dart := by
  rw [S.moveTables_eq]
  simp only [numericCheckerboardBigonCheck,numericCheckerboardTwoDartCheck,
    NumericCheckerboardMoveTables.face,NumericCheckerboardMoveTables.pairing,
    NumericCheckerboardMoveTables.faceId,numericCheckerboardMap,numericSuccessorTable_getD,
    Bool.and_eq_true,not_decide_eq_true,decide_eq_true_eq,
    Fin.val_inj,permutationOrbitId_eq_iff_sameCycle,BigonMove,twoDartCycle_iff]
  tauto

/-- The numeric LF check identifies the specified bounded petal corner. -/
theorem numericLeafCheck_correct :
    numericCheckerboardLeafCheck (numericCheckerboardMoveTablesProgram.run S.numericCheckerboardMap)
      root.val dart.val = true ↔ S.LeafMove root dart := by
  rw [S.moveTables_eq]
  simp only [numericCheckerboardLeafCheck,numericCheckerboardTwoDartCheck,
    NumericCheckerboardMoveTables.rotation,NumericCheckerboardMoveTables.pairing,
    NumericCheckerboardMoveTables.vertexId,NumericCheckerboardMoveTables.faceId,
    numericCheckerboardMap,numericSuccessorTable_getD,Bool.and_eq_true,not_decide_eq_true,
    decide_eq_true_eq,Fin.val_inj,permutationOrbitId_eq_iff_sameCycle,
    LeafMove,twoDartCycle_iff]
  tauto

/-- Interpret a returned move tag at the same original dart. -/
def EligibleCheckerboardMove (kind : Fin 3) : Prop :=
  if kind = 0 then S.DegreeTwoMove root dart
  else if kind = 1 then S.BigonMove root dart else S.LeafMove root dart

/-- The numeric move check accepts exactly the eligible rooted moves. -/
theorem numericMoveCheck_correct (kind : Fin 3) :
    numericCheckerboardMoveCheck (numericCheckerboardMoveTablesProgram.run S.numericCheckerboardMap)
      root.val (kind,dart.val) = true ↔ S.EligibleCheckerboardMove root dart kind := by
  fin_cases kind
  · exact S.numericDegreeTwoCheck_correct root dart
  · exact S.numericBigonCheck_correct root dart
  · exact S.numericLeafCheck_correct root dart

omit dart in
/-- A failed scan excludes every eligible dart of the original
rotation, for all three kinds of rooted move. -/
theorem numericMoveSelector_none_iff :
    numericCheckerboardMoveSelectorProgram.run (S.numericCheckerboardMap,root.val) = none ↔
      ¬ ∃ d : Fin n, S.DegreeTwoMove root d ∨ S.BigonMove root d ∨ S.LeafMove root d := by
  rw [numericCheckerboardMoveSelectorProgram_none_iff]
  have bound (d : ℕ) : d < S.numericCheckerboardMap.1.length ↔ d < n := by
    rw [numericCheckerboardMap, numericSuccessorTable_length]
  constructor
  · rintro failed ⟨d,degreeTwo | bigon | leaf⟩
    · have accepted := (S.numericMoveCheck_correct root d 0).mpr degreeTwo
      rw [failed 0 d.val ((bound d.val).mpr d.isLt)] at accepted
      exact Bool.noConfusion accepted
    · have accepted := (S.numericMoveCheck_correct root d 1).mpr bigon
      rw [failed 1 d.val ((bound d.val).mpr d.isLt)] at accepted
      exact Bool.noConfusion accepted
    · have accepted := (S.numericMoveCheck_correct root d 2).mpr leaf
      rw [failed 2 d.val ((bound d.val).mpr d.isLt)] at accepted
      exact Bool.noConfusion accepted
  · intro absent kind d inRange
    let dart : Fin n := ⟨d,(bound d).mp inRange⟩
    apply Bool.eq_false_iff.mpr
    intro accepted
    have live := (S.numericMoveCheck_correct root dart kind).mp accepted
    apply absent
    refine ⟨dart,?_⟩
    fin_cases kind
    · exact Or.inl live
    · exact Or.inr (Or.inl live)
    · exact Or.inr (Or.inr live)

omit dart in
/-- A nonempty result identifies a literal original dart at which
the returned move is eligible. -/
theorem numericMoveSelector_some {kind : Fin 3} {d : ℕ}
    (selected : numericCheckerboardMoveSelectorProgram.run (S.numericCheckerboardMap,root.val) =
      some (kind,d)) :
    ∃ bound : d < n, S.EligibleCheckerboardMove root ⟨d,bound⟩ kind := by
  obtain ⟨inRange,passed⟩ := numericCheckerboardMoveSelectorProgram_some S.numericCheckerboardMap root.val selected
  have bound : d < n := by simpa only [numericCheckerboardMap,numericSuccessorTable_length] using inRange
  exact ⟨bound,(S.numericMoveCheck_correct root ⟨d,bound⟩ kind).mp passed⟩

end SymPlGH.Source.PermutationSystem

namespace SymPlGH.Source.MapCode

open SymPlGH.Algorithm.Pfaffian

/-- The public map tables use precisely the same rooted selector
test as their proof-side vertex and edge permutations. -/
theorem numericCheckerboardMoveSelector_none_iff (code : MapCode) (well : code.WellFormed)
    (root : Fin code.dartCount) :
    let S := code.componentPermutationSystem well
    numericCheckerboardMoveSelectorProgram.run
        ((numericSuccessorTable code.rotation,numericSuccessorTable code.pairing),root.val) = none ↔
      ¬ ∃ d : Fin code.dartCount, S.DegreeTwoMove root d ∨ S.BigonMove root d ∨ S.LeafMove root d :=
  (code.componentPermutationSystem well).numericMoveSelector_none_iff root

/-- A successful scan on the map rows gives a move on the displayed map. -/
theorem numericCheckerboardMoveSelector_some (code : MapCode) (well : code.WellFormed)
    (root : Fin code.dartCount) {kind : Fin 3} {dart : ℕ}
    (selected : numericCheckerboardMoveSelectorProgram.run
        ((numericSuccessorTable code.rotation,numericSuccessorTable code.pairing),root.val) =
        some (kind,dart)) :
    ∃ bound : dart < code.dartCount,
      (code.componentPermutationSystem well).EligibleCheckerboardMove root ⟨dart,bound⟩ kind :=
  (code.componentPermutationSystem well).numericMoveSelector_some root selected

end SymPlGH.Source.MapCode
