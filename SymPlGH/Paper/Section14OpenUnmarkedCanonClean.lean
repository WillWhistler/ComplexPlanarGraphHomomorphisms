module

public import SymPlGH.Paper.Section14OpenUnmarkedCanonUInv
public import SymPlGH.Paper.Section14RecordMoveCleanTransfer

/-!
# The cleaning after a move is similar to a canonical cleaned state (proof of Theorem 14.10)

The cleaning after a move (`OState.clean₃`: the ghosts removed, the ghost roots wrapped, the ghosts removed again)
is similar to the canonical state `OState.canon₃`: the ghosts removed, the ghost roots wrapped, and then every ghost
removed at once (`clean₃_similar_canon₃`). Both keep the unmarked invariant (`uinv_canon₃`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.Paper.Section14OpenUnmarked
open SymPlGH.Decision.Even (PlaneMaps)

variable {D : Type} [Fintype D] [DecidableEq D]

namespace OState

/-- **The canonical state of the cleaning after a move**: the ghosts removed, the ghost roots wrapped, and then
every ghost removed at once. -/
def canon₃ (Kt : OpenKit) (st : OState D) : OState D := ((st.dropGhosts Kt).wrapRoot).canonU Kt

end OState

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}

/-- The state with its ghosts removed and its ghost roots wrapped keeps the invariant and the face piece. -/
theorem uinv_wrapRoot_dropGhosts {st : OState D} (hu : UInv Kt letters decs PM st) {ds : List D}
    (hp : st.pieces = [.face ds]) :
    UInv Kt letters decs PM (st.dropGhosts Kt).wrapRoot ∧ (st.dropGhosts Kt).wrapRoot.pieces = [.face ds] :=
  ⟨uinv_wrapRoot (uinv_dropGhosts' hu hp), by rw [wrapRoot_pieces, dropGhosts_pieces]; exact hp⟩

/-- **The cleaning after a move is similar to its canonical state.** -/
theorem clean₃_similar_canon₃ {st : OState D} (hu : UInv Kt letters decs PM st) {ds : List D}
    (hp : st.pieces = [.face ds]) : (st.clean₃ Kt).Similar Kt.dim (st.canon₃ Kt) :=
  dropGhosts_similar_canonU (uinv_wrapRoot_dropGhosts hu hp).1 (uinv_wrapRoot_dropGhosts hu hp).2

/-- **The cleaning after a move keeps the invariant**, with no condition on the kit. -/
theorem uinv_clean₃' {st : OState D} (hu : UInv Kt letters decs PM st) {ds : List D}
    (hp : st.pieces = [.face ds]) : UInv Kt letters decs PM (st.clean₃ Kt) :=
  uinv_dropGhosts' (uinv_wrapRoot_dropGhosts hu hp).1 (uinv_wrapRoot_dropGhosts hu hp).2

/-- **The canonical state of the cleaning after a move keeps the invariant.** -/
theorem uinv_canon₃ {st : OState D} (hu : UInv Kt letters decs PM st) {ds : List D}
    (hp : st.pieces = [.face ds]) : UInv Kt letters decs PM (st.canon₃ Kt) :=
  uinv_canonU (uinv_wrapRoot_dropGhosts hu hp).1 (uinv_wrapRoot_dropGhosts hu hp).2

end SymPlGH.Decision.Even.Open
