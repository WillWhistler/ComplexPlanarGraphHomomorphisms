module

public import SymPlGH.Paper.Section14RecordMoveWBClearRootSafe
public import SymPlGH.Paper.Section14RecordMoveWBTermStages
public import SymPlGH.Paper.Section14OpenUnmarkedLiftOpen

/-!
# The cleaning after the vacuum step of a term is similar to its canonical cleaned state (proof of Theorem 14.10)

For a clean state with the unmarked invariant, the strip of the state after the vacuum step of a term at a white bigon
of its lift has only safe roots (`wbVacOut_strip_rootSafe`), so its cleaning after a move is the removal of its ghosts,
and is similar to the canonical cleaned state (`wbVacOut_clean₃_similar_canon`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}
  {vac : Letter → ℕ → ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]

/-- **The strip of the state after the vacuum step of a term has only safe roots**, for a clean state with the
unmarked invariant. -/
theorem wbVacOut_strip_rootSafe (laws : KitLaws Kt letters decs) {st : OState Dt}
    (hu : UInv Kt letters decs PM st) (hcl : st.Clean) {ds : List Dt} (hp : st.pieces = [.face ds]) {c d : Dt}
    (spot : LiftSpot st ds c) (h : WBAt (st.liftAt c) d) (τ : NFTerm) :
    ∀ v ∈ (wbVacOut Kt vac st c d τ).1.strip.verts, v.tree.RootSafe := by
  have hoi := OState.openInv_liftAt hu hp spot
  have hc := h.wbClear_rootSafe laws hoi (liftAt_rootSafe hu hcl spot)
  obtain ⟨-, -, basec, -, cnamec, -, -, hY, -, -⟩ := h.wbClear_spec laws hoi
  have hS : ((st.liftAt c).wbClear Kt d).S = (st.liftAt c).S := OState.S_of_base basec
  refine OState.wbVacStage_rootSafe hc ?_
  rw [hS, cnamec]
  exact hY

/-- **The cleaning after the vacuum step of a term is similar to its canonical cleaned state**, for a clean state with
the unmarked invariant. -/
theorem wbVacOut_clean₃_similar_canon (laws : KitLaws Kt letters decs) {st : OState Dt}
    (hu : UInv Kt letters decs PM st) (hcl : st.Clean) {ds : List Dt} (hp : st.pieces = [.face ds]) {c d : Dt}
    (spot : LiftSpot st ds c) (h : WBAt (st.liftAt c) d) (τ : NFTerm)
    (hu' : UInv Kt letters decs PM (wbVacOut Kt vac st c d τ).1.strip) {ds' : List Dt}
    (hp' : (wbVacOut Kt vac st c d τ).1.pieces = [.face ds']) :
    ((wbVacOut Kt vac st c d τ).1.strip.clean₃ Kt).Similar Kt.dim ((wbVacOut Kt vac st c d τ).1.canon Kt) := by
  rw [clean₃_eq_dropGhosts Kt (wbVacOut_strip_rootSafe laws hu hcl hp spot h τ)]
  exact clean_similar_canon hu' hp'

end SymPlGH.Paper.Section14Record
