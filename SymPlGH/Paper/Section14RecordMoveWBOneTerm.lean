module

public import SymPlGH.Paper.Section14RecordMoveWBPieces
public import SymPlGH.Paper.Section14OpenUnmarkedGhosts
public import SymPlGH.Paper.Section14RecordMoveCleanTransfer

/-!
# The unshaded bigon for one term, with the cleaned state

`WBOneTerm` (Theorem 14.10 for one term of the expansion of the cleared disk) holds with the clean
`fun s => (s.strip).clean₃ Kt`: the strip of the marks followed by the cleaning after a move (`OState.clean₃`: the
ghosts removed, the ghost roots wrapped, the ghosts removed again), which is clean (`clean_clean₃`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.Paper.Section14OpenUnmarked
open SymPlGH.Decision.Even (PlaneMaps)

variable {D : Type} [Fintype D] [DecidableEq D]
variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}

/-- On no darts, removing the ghosts and wrapping the ghost roots keep the state. -/
theorem wrapRoot_dropGhosts_of_isEmpty [IsEmpty D] (st : OState D) :
    st.dropGhosts Kt = st ∧ st.wrapRoot = st := by
  have hv : st.verts = [] := by
    cases h : st.verts with
    | nil => rfl
    | cons v _ => exact (IsEmpty.false v.root).elim
  refine ⟨?_, ?_⟩
  · unfold OState.dropGhosts
    apply Function.iterate_fixed
    unfold OState.dropGhost
    rw [hv]
    cases he : st.ghostEdge with
    | none => simp
    | some e => exact (IsEmpty.false e).elim
  · unfold OState.wrapRoot
    cases st
    simp only at hv
    subst hv
    rfl

/-- **The cleaning after a move keeps the invariant and the value of the state with its ghosts removed.** -/
theorem uinv_clean₃_of_dropGhosts (laws : KitLaws Kt letters decs) {st : OState D}
    (hu : UInv Kt letters decs PM (st.dropGhosts Kt)) :
    UInv Kt letters decs PM (st.clean₃ Kt) ∧
      ∀ m₁ m₂, (st.clean₃ Kt).value Kt m₁ m₂ = (st.dropGhosts Kt).value Kt m₁ m₂ := by
  unfold OState.clean₃
  rcases hu.pieces_face with ⟨ds, hp⟩ | ⟨-, hE⟩
  · have hp' : (st.dropGhosts Kt).wrapRoot.pieces = [.face ds] := by rw [wrapRoot_pieces]; exact hp
    obtain ⟨hU, hV⟩ := uinv_dropGhosts laws (uinv_wrapRoot hu) hp'
    exact ⟨hU, fun m₁ m₂ => by rw [hV m₁ m₂, value_wrapRoot]⟩
  · have := hE
    rw [(wrapRoot_dropGhosts_of_isEmpty (Kt := Kt) (st.dropGhosts Kt)).2,
      (wrapRoot_dropGhosts_of_isEmpty (Kt := Kt) (st.dropGhosts Kt)).1]
    exact ⟨hu, fun _ _ => rfl⟩

end SymPlGH.Decision.Even.Open

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.Decision.Even.Open

variable (Kt : OpenKit) (letters : List ℕ) (decs : Bool → List ℕ)
  (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ) (vac : Letter → ℕ → ℂ)

/-- **The unshaded bigon for one term holds with the cleaned state** (Theorem 14.10). -/
theorem wbOneTerm (bank : Bool → Letter → Prop) (GenMap : Word → Word → (List ℕ → List ℕ → ℂ) → Prop) :
    WBOneTerm Kt letters decs PM vac (fun s => (s.strip).clean₃ Kt) bank GenMap := by
  intro laws wl Dt _ _ st ds c d τ hu _ hp spot h hτ
  obtain ⟨hX, hv⟩ := wbOneTerm_clean laws wl st ds c d τ hu hp spot h hτ
  obtain ⟨hU, hV⟩ := uinv_clean₃_of_dropGhosts laws hX
  refine ⟨hU, ?_⟩
  unfold uvalue
  rw [hV 0 0]
  exact hv

end SymPlGH.Paper.Section14Record
