module

public import SymPlGH.Paper.Section14RecordMoveM2SubdivCrossings
public import SymPlGH.Paper.Section14RecordMoveM2RelabTrees

/-!
# The crossings and readouts of the subdivision, against the re-rooted record (Lemma 14.8, Lemma 14.23)

The crossings of the trees after the subdivision of the contraction (`m2Subdiv`) are those of the re-rooted record
(`Record.m2Relab`), with the new crossing `K₀` over the node `Y` when the moved interval has a piece
(`M2Run.m2Subdiv_crossings`, `M2Run.m2Subdiv_crossingsKI`); the readouts are those of the re-rooted record
(`M2Run.m2Subdiv_readouts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]
  {r : Record} {nm : Naming} {st : OState Dt} {d : ℕ}

/-- Two permutations with the same tail, the tail cancelled. -/
theorem perm_join_relab {α : Type} {A B ext X Y P Q T : List α} (h₁ : (A ++ X ++ Y).Perm (ext ++ P ++ Q ++ T))
    (h₂ : (B ++ X ++ Y).Perm (P ++ Q ++ T)) : A.Perm (ext ++ B) := by
  have h : (A ++ (X ++ Y)).Perm (ext ++ B ++ (X ++ Y)) := by
    rw [← List.append_assoc]
    refine h₁.trans ?_
    have := (h₂.append_left ext).symm
    simpa only [List.append_assoc] using this
  exact List.perm_append_right_iff _ |>.mp h

/-- **The crossings after the subdivision**: those of the re-rooted record, and the new crossing `K₀` over the node `Y`
when the interval has a piece. -/
theorem M2Run.m2Subdiv_crossings (hu : UInv Kt letters decs PM st) (hI : RunInv K r)
    (R : M2Run Kt K letters decs PM r nm d st) {rs : Record} (hs : m2Subdiv r d = some rs) :
    (rs.trees.flatMap RTree.crossingsKN).Perm
      ((if intervalPieces (r.m2Fz d) = [] then [] else [(2 * r.keyBound, (r.m2Wy d).2)]) ++
        (r.m2Relab d).trees.flatMap RTree.crossingsKN) :=
  perm_join_relab (R.m2Subdiv_crossings_split hu hI hs) (R.m2Relab_flatMap hu RTree.crossingsKN)

/-- **The crossings after the subdivision, with their inverse bits**: those of the re-rooted record, and the new
crossing `K₀`, not inverse, when the interval has a piece. -/
theorem M2Run.m2Subdiv_crossingsKI (hu : UInv Kt letters decs PM st) (hI : RunInv K r)
    (R : M2Run Kt K letters decs PM r nm d st) {rs : Record} (hs : m2Subdiv r d = some rs) :
    (rs.trees.flatMap RTree.crossingsKI).Perm
      ((if intervalPieces (r.m2Fz d) = [] then [] else [(2 * r.keyBound, false)]) ++
        (r.m2Relab d).trees.flatMap RTree.crossingsKI) :=
  perm_join_relab (R.m2Subdiv_crossingsKI_split hu hI hs) (R.m2Relab_flatMap hu RTree.crossingsKI)

/-- **The readouts after the subdivision** are those of the re-rooted record. -/
theorem M2Run.m2Subdiv_readouts (hu : UInv Kt letters decs PM st) (hI : RunInv K r)
    (R : M2Run Kt K letters decs PM r nm d st) {rs : Record} (hs : m2Subdiv r d = some rs) :
    (rs.trees.flatMap RTree.readoutsKND).Perm ((r.m2Relab d).trees.flatMap RTree.readoutsKND) := by
  have := perm_join_relab (ext := []) (R.m2Subdiv_readouts_split hu hI hs) (R.m2Relab_flatMap hu RTree.readoutsKND)
  simpa using this

end SymPlGH.Paper.Section14Record
