module

public import SymPlGH.Problem.BlackFace.BlackFaceCheckerboardProgram
public import SymPlGH.Source.Map.MapEvenVertexCheckerboard
public import SymPlGH.Core.Finite.FiniteBooleanFourthDifferenceDotSign

/-!
# Correctness of the computed face checkerboard

Successful elimination fixes the bit along every face and flips
it on each physical edge. Even vertex degrees on a plane map
give the required satisfiability certificate.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.Source.Permutation SymPlGH.Algorithm.Pfaffian
open PlanarHom.PlanarityParitySolver

/-- The numeric successor tables of a map. -/
abbrev numericCheckerboardTables (map : MapCode) : List ℕ × List ℕ :=
  (numericSuccessorTable map.rotation,numericSuccessorTable map.pairing)

/-- The parity solver's bit at an actual physical dart. -/
def computedCheckerboardBit (map : MapCode) (dart : Fin map.dartCount) : Bool :=
  lookup (numberedCheckerboardProgram.run (numericCheckerboardTables map)).2 dart.val

/-- Both restrictions hold for the printed assignment itself. -/
theorem computedCheckerboardBit_sound (map : MapCode)
    (success : (numberedCheckerboardProgram.run (numericCheckerboardTables map)).1 = true) :
    (∀ d, computedCheckerboardBit map (map.faceRotation d) = computedCheckerboardBit map d) ∧
      ∀ d, computedCheckerboardBit map (map.pairing d) ≠ computedCheckerboardBit map d := by
  have sound := computed_sound _ (by simpa only [numberedCheckerboardProgram_run] using success)
  constructor
  · intro d
    have read := sound (d.val,(map.faceRotation d).val,false) (by
      rw [checkerboardConstraintsProgram_exact]
      exact List.mem_append_left _ (List.mem_ofFn.mpr ⟨d,rfl⟩))
    change Bool.xor (computedCheckerboardBit map d) (computedCheckerboardBit map (map.faceRotation d)) = false at read
    cases atD : computedCheckerboardBit map d <;> cases atFace : computedCheckerboardBit map (map.faceRotation d) <;>
      simp_all
  · intro d
    have read := sound (d.val,(map.pairing d).val,true) (by
      rw [checkerboardConstraintsProgram_exact]
      exact List.mem_append_right _ (List.mem_ofFn.mpr ⟨d,rfl⟩))
    change Bool.xor (computedCheckerboardBit map d) (computedCheckerboardBit map (map.pairing d)) = true at read
    exact (Bool.xor_iff_ne.mp read).symm

/-- Any actual face potential with opposite paired values is a
certificate for the parity equations emitted by the program. -/
theorem numberedCheckerboardProgram_succeeds_of_potential (map : MapCode) (well : map.WellFormed)
    (potential : Fin map.dartCount → ZMod 2) (faces : potential ∈ map.modTwoFaceSubmodule well)
    (paired : map.modTwoDelta potential = 1) :
    (numberedCheckerboardProgram.run (numericCheckerboardTables map)).1 = true := by
  let bits (i : ℕ) := if valid : i < map.dartCount then decide (potential ⟨i,valid⟩ = 1) else false
  have atDart (d : Fin map.dartCount) : bits d.val = decide (potential d = 1) := by
    simp only [bits,dite_eq_left d.isLt]
  rw [numberedCheckerboardProgram_run,computed_complete,checkerboardConstraintsProgram_exact]
  refine ⟨bits,?_⟩
  intro constraint mem
  rcases List.mem_append.mp mem with h | h
  · obtain ⟨d,rfl⟩ := List.mem_ofFn.mp h
    have preserve := mem_invariantModTwoSubmodule.mp faces d
    rw [map.facePermutation_apply] at preserve
    simp [Holds,atDart,preserve]
  · obtain ⟨d,rfl⟩ := List.mem_ofFn.mp h
    have opposite : potential d + potential (map.pairing d) = 1 := congrFun paired d
    simp only [Holds,atDart]
    apply Bool.xor_iff_ne.mpr
    rcases SymPlGH.Core.booleanBit_zero_or_one (potential d) with a | a <;>
      rcases SymPlGH.Core.booleanBit_zero_or_one (potential (map.pairing d)) with b | b <;>
      simp_all

/-- A plane map of even degree makes the emitted parity system
satisfiable, including when there is no dart. -/
theorem numberedCheckerboardProgram_succeeds_of_even (map : MapCode) (plane : map.IsPlanar)
    (evenDegree : ∀ d : Fin map.dartCount,
      Even ((Finset.univ.filter ((map.rotationPermutation plane.1).SameCycle d)).card)) :
    (numberedCheckerboardProgram.run (numericCheckerboardTables map)).1 = true := by
  obtain ⟨potential,faces,paired⟩ := map.exists_checkerboard_of_even_vertex_orbits plane evenDegree
  exact numberedCheckerboardProgram_succeeds_of_potential map plane.1 potential faces paired

end SymPlGH.Record
