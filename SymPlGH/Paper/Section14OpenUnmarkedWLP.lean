module

public import SymPlGH.Paper.Section14OpenUnmarkedGhosts
public import SymPlGH.Decision.Even.Open.StateWLPStep

/-!
# The unshaded doubled leaf on the unmarked state

Lemma 14.11 on the unmarked state: for a white leaf petal of the lift at a spot of the outer face and a one-term
expansion of the map of its petal, the state after that term (`OState.wlpUNext`), stripped of the marks and of every
ghost, keeps the invariant and the number of black faces, and has the value (`wlpOneTerm_clean`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Paper.Section14OpenUnmarked
open SymPlGH.Decision.Even (PlaneMaps)

variable {D : Type} [Fintype D] [DecidableEq D]

theorem wlpUNext_pieces (Kt : OpenKit) (decs : Bool → List ℕ) (PM : PlaneMaps Kt.dim ℂ) (vac : Letter → ℕ → ℂ)
    {st : OState D} {d : D} (h : WLPAt st d) (τ : NFTerm) {ds : List D} (hp : st.pieces = [.face ds]) :
    (∃ ds', (st.wlpUNext d Kt decs PM vac h τ).pieces = [.face ds']) ∨
      (st.wlpUNext d Kt decs PM vac h τ).pieces = [] := by
  by_cases hm : LeafAt (st.wlpNorm d).S (st.wlpNorm d).OuterP (st.wlpNorm d).markedP d
  · left
    simp only [OState.wlpUNext, hm, ↓reduceDIte]
    dsimp only [OState.lpTermNext, OState.lpNext, OState.onCut, OState.lpData, OState.withDisk, OState.wlpNorm,
      OState.withRecords, OState.wlpBase, OState.rebase, OState.wlpClear, OState.graftOutNext, OState.graftOut,
      OState.wlpStage₂, OState.bigonRootNext, OState.rootBareNext, OState.vertCups, OState.vertCups₁,
      OState.wlpRooted, OState.reroot]
    exact pullTo_face _ hp
  · right
    simp only [OState.wlpUNext, hm, ↓reduceDIte]
    rfl

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {bank : Bool → Letter → Prop} {vac : Letter → ℕ → ℂ} {GenMap : Word → Word → (List ℕ → List ℕ → ℂ) → Prop}

/-- **The unshaded doubled leaf for one term, on the unmarked state** (Lemma 14.11): for a white leaf petal of the
lift at a spot of the outer face and a one-term expansion of the map of its petal, read from the cut just before the
stack of `P_i`, the state after that term, stripped of the marks and of every ghost, keeps the invariant and the
number of black faces, and has the value. -/
theorem wlpOneTerm_clean (laws : KitLaws Kt letters decs) (wl : WhiteLaws Kt decs PM bank vac GenMap)
    {Dt : Type} [Fintype Dt] [DecidableEq Dt] (st : OState Dt) (ds : List Dt) (c d : Dt) (τ : NFTerm)
    (hu : UInv Kt letters decs PM st) (hp : st.pieces = [.face ds]) (spot : LiftSpot st ds c)
    (h : WLPAt (st.liftAt c) d)
    (hτ : NFExpansion Kt.dim Kt.q Kt.pass bank vac GenMap
      (WordNode.dualWord (stackWord ((st.liftAt c).wlpPs d)) ++ intervalWord Kt ((st.liftAt c).wlpInterval d))
      (fun l => ((st.liftAt c).wlpPetal d).R (l.drop (WordNode.dualWord (stackWord ((st.liftAt c).wlpPs d))).length ++
        l.take (WordNode.dualWord (stackWord ((st.liftAt c).wlpPs d))).length)) [τ]) :
    UInv Kt letters decs PM (((st.liftAt c).wlpUNext d Kt decs PM vac h τ).strip.dropGhosts Kt) ∧
      (((st.liftAt c).wlpUNext d Kt decs PM vac h τ).strip.dropGhosts Kt).blacks.length = st.blacks.length ∧
      st.value Kt 0 0 = (((st.liftAt c).wlpUNext d Kt decs PM vac h τ).strip.dropGhosts Kt).value Kt 0 0 := by
  have hL : OpenInv Kt letters decs PM (st.liftAt c) := OState.openInv_liftAt hu hp spot
  obtain ⟨h₁, h₂⟩ := h.terms_spec laws wl hL [τ] fun _ => hτ
  obtain ⟨hs, hbl⟩ := h₁ τ (List.mem_singleton.mpr rfl)
  have hvalL : ∀ m₁ m₂, (st.liftAt c).value Kt m₁ m₂ =
      ((Kt.q : ℂ)⁻¹) ^ 0 * ((st.liftAt c).wlpUNext d Kt decs PM vac h τ).value Kt m₁ m₂ := fun m₁ m₂ => by
    rw [h₂ m₁ m₂, pow_zero, one_mul]
    simp
  obtain ⟨ds', hds'⟩ : ∃ ds', ((st.liftAt c).wlpUNext d Kt decs PM vac h τ).pieces = [.face ds'] := by
    rcases wlpUNext_pieces Kt decs PM vac h τ (show (st.liftAt c).pieces = [.face ds] from hp) with h' | hnil
    · exact h'
    · exfalso
      rcases hs.inv.pieces_shape with ⟨P, hP, -⟩ | ⟨P₁, P₂, hP, -⟩
      · exact absurd (hP.symm.trans hnil) (by simp)
      · exact absurd (hP.symm.trans hnil) (by simp)
  obtain ⟨hus, hvs⟩ := OState.step_strip hu hp spot hs hds' 0 fun m₁ m₂ _ _ => hvalL m₁ m₂
  obtain ⟨huc, hvc⟩ := uinv_dropGhosts laws hus
    (show ((st.liftAt c).wlpUNext d Kt decs PM vac h τ).strip.pieces = _ from hds')
  refine ⟨huc, ?_, ?_⟩
  · rw [(dropGhosts_kept Kt _).2.1]
    exact hbl
  · rw [hvs 0 0, pow_zero, one_mul, hvc 0 0]

end SymPlGH.Decision.Even.Open
