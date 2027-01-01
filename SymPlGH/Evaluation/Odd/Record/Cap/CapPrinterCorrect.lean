module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapPrinter

@[expose] public section

attribute [local simp] Function.swap

/-!
# The correctness of the printer of the tables of the cap system

Lemma 15.24.

On a shaped input read at every position whose two trees are actual, the entries printed for the compressed cup tree
`v′` are the preorder entries of its tree of the fold, and those of a label are the entries of the fold of the ambient
track of the label on the same tree (`relabel_preEntries`). When the capped folds return their roots, the fold of `v′`
computes the tables of the family of the corner at its keys and the vector tables of this family at `v′` and its
line multiples, and the fold of a label the vector tables of the same family at the ambient vector of the label
(`capRoots_eval`): the family depends only on the tables and labels, which do not depend on the track
(`forgetV_jvOfTrack`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Statement
open SymPlGH.Evaluation.Odd.Phase (PTree PhysTreeInput physTreeInputBits)
open RecordDatum JoinCore JoinProg KeyProg CombProg
open Bend
open scoped BigOperators

namespace VerificationData
open VerShared (classAverageOp opCoords)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

section Correct

variable (Fam : VerFamily V.toLetters) {M : ℕ} (eι : Fam.ι ≃ Fin M) (P : PhaseRecipe R laws) {dc : ℕ}
  (pc : R.Perms → Fin dc) (hpc : Function.Injective pc)

/-- **The node codes of the second tree of the tree input** of a shaped input whose two trees are actual: the root and
the flat preorder of the compressed cup tree. -/
theorem recordRaw_tokensV (x : ShapedInput R) (A : DTree (DNode R) × List (Option (Fin R.letters)))
    (hTA : R.treeOf laws x.tree x.treeLabels = some A)
    (B : DTree (DNode R) × List (Option (Fin R.letters))) (hTB : R.cupTreeOf laws x.caps x.capLabels = some B) :
    ((R.recordTreeEncodingV laws P pc hpc R.slotAct).raw x).2.1.map (R.physCodes pc hpc).dec =
      PNode.root true :: (DTree.flatOf (R.vPrimeTree laws (w := x.word) (treeVertices R.slotAct x.tree x.treeLabels)
        (List.finRange x.word.length) B).1 (R.vPrimeTree laws (w := x.word) (treeVertices R.slotAct x.tree x.treeLabels)
        (List.finRange x.word.length) B).2).map (R.physTok true) := by
  simp only [recordTreeEncodingV, rawTreesV, hTA, hTB]
  rw [PTree.preorder_map, List.map_map, preorder_physRootOf_flat]
  simp only [Function.comp_def, (R.physCodes pc hpc).dec_enc, List.map_id']

end Correct
end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}
section Correct
variable {M : ℕ} (P : PhaseRecipe R laws) {dc : ℕ} (pc : R.Perms → Fin dc) (hpc : Function.Injective pc)

/-- **The vectors carried by a node of one vector, with the identity first**: its vector, then the others. -/
theorem vTab_vops_one {t : ITree V.pieces} (S : V.VTrack t) (hS : S.dim = 1) {n : ℕ}
    (f : Fin n → Matrix (R.Reg × WordIdx R.letterDim (t.word.map V.base)) (R.Reg × Unit) L.K) :
    ∃ rest, vTab R f (S.vops ([1] ++ lineUnits R)) = vBlk R f (S.vec 0) :: rest := by
  refine ⟨vTab R f ((lineUnits R).map fun G => R.lineInsert (W := WordIdx R.letterDim (t.word.map V.base)) G *
    S.vec 0), ?_⟩
  rw [vops_of_dim_one S hS, List.singleton_append, List.map_cons, lineInsert_one, Matrix.one_mul]
  rfl

end Correct
end VerShared

namespace VerificationData
open VerShared (ambTrack_vec coeffs_ambTrack dim_ambTrack dim_trackU trackU_root vTab_vops_one)

open VerShared (classAverageOp opCoords)
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}
section Correct
variable (Fam : VerFamily V.toLetters) {M : ℕ} (eι : Fam.ι ≃ Fin M) (P : PhaseRecipe R laws) {dc : ℕ}
  (pc : R.Perms → Fin dc) (hpc : Function.Injective pc)

/-! ## The empty word -/

end Correct
end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}
section Correct
variable {M : ℕ} (P : PhaseRecipe R laws) {dc : ℕ} (pc : R.Perms → Fin dc) (hpc : Function.Injective pc)

/-- **The word of the tree of intervals of a represented tree is its word of pieces.** -/
theorem word_nestU_of_treeRep {w : List (Fin R.letters)} {M' : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K}
    (B' : DTree (DNode R) × List (Option (Fin R.letters))) (h : R.TreeRep laws M' (some B'))
    (ps : List (Fin V.pieces)) (hps : ps.map V.base = w) : (DTree.nestU B'.1 B'.2 ps).word = ps := by
  obtain ⟨T, ts⟩ := B'
  obtain ⟨s, hts, -, hlv, -⟩ := h
  exact DTree.word_nestU T ts ps hlv.symm (by rw [hts, countSome_slotTypes, ← hps, List.length_map])

end Correct
end VerShared

namespace VerificationData
open VerShared (colourPairsProgram_run word_nestU_of_treeRep)

open VerShared (classAverageOp opCoords)
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}
section Correct
variable (Fam : VerFamily V.toLetters) {M : ℕ} (eι : Fam.ι ≃ Fin M) (P : PhaseRecipe R laws) {dc : ℕ}
  (pc : R.Perms → Fin dc) (hpc : Function.Injective pc)

/-! ## The correctness of the printer -/

end Correct

end VerificationData

end SymPlGH.Evaluation.Odd.Record
