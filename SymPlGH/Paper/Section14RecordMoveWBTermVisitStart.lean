module

public import SymPlGH.Paper.Section14RecordMoveWBTermVacSpec

/-!
# The unshaded bigon on records: the state before the host visit (Theorem 14.10, `The diagram`)

The state after the vacuum step of a term, at a white bigon `d` of the lift of a clean unmarked state, keeps the open
invariant, the map and colouring, the corner names, the fringes, the black faces and the pieces of the cleared state;
`d` is still a white bigon, and the vertex of `φ d` holds the stack of the deleted `Q`, after the vacuum step, on the
leaf of its corner (`wbVacOut_start`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.Section14OpenUnmarked

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {vac : Letter → ℕ → ℂ}

theorem wbVacOut_pieces {Dt : Type} [Fintype Dt] [DecidableEq Dt] (st : OState Dt) (c d : Dt) (τ : NFTerm) :
    (wbVacOut Kt vac st c d τ).1.pieces = ((st.liftAt c).wbClear Kt d).pieces := by
  unfold wbVacOut OState.wbVacStage
  split <;> rfl

/-- **The state before the host visit.** -/
theorem wbVacOut_start (laws : KitLaws Kt letters decs) (wl : WhiteLaws Kt decs PM K.bank vac K.gen)
    {Dt : Type} [Fintype Dt] [DecidableEq Dt] {st : OState Dt} {ds : List Dt} {c d : Dt} {τ : NFTerm}
    (hu : UInv Kt letters decs PM st) (hcl : st.Clean) (hp : st.pieces = [.face ds]) (spot : LiftSpot st ds c)
    (hoi : OpenInv Kt letters decs PM (st.liftAt c)) (h : WBAt (st.liftAt c) d)
    (hexp : NFExpansion Kt.dim Kt.q Kt.pass K.bank vac K.gen
        (((st.liftAt c).wbClear Kt d).legWord
          (stackFirst ((st.liftAt c).wbPsX Kt d) ++ stackFirst ((st.liftAt c).wbPsY Kt d)))
        ((st.liftAt c).wbClearR Kt d) [τ]) :
    OpenInv Kt letters decs PM (wbVacOut Kt vac st c d τ).1 ∧
      (wbVacOut Kt vac st c d τ).1.base = (st.liftAt c).base ∧
      (wbVacOut Kt vac st c d τ).1.cname = (st.liftAt c).cname ∧
      (wbVacOut Kt vac st c d τ).1.fringes = ((st.liftAt c).wbClear Kt d).fringes ∧
      (wbVacOut Kt vac st c d τ).1.blacks = ((st.liftAt c).wbClear Kt d).blacks ∧
      WBAt (wbVacOut Kt vac st c d τ).1 d ∧
      (⟨facePerm (st.liftAt c).S d, (st.liftAt c).S.right d :: (st.liftAt c).S.left⁻¹ ((st.liftAt c).S.right d) ::
          ((st.liftAt c).wbRecY d).1, .copy (CForest.ofList
        (SymPlGH.Decision.Even.Open.stackOn (wbVacOut Kt vac st c d τ).2.1 (.leaf ((st.liftAt c).cname
          ((st.liftAt c).S.left⁻¹ ((st.liftAt c).S.right d)))) :: ((st.liftAt c).wbPartsY d).2.2))⟩ : VRec Dt) ∈
        (wbVacOut Kt vac st c d τ).1.verts ∧
      (⟨d, (st.liftAt c).S.left⁻¹ d :: (st.liftAt c).S.left⁻¹ ((st.liftAt c).S.left⁻¹ d) ::
          ((st.liftAt c).wbRecX d).1, .copy (CForest.ofList
        (SymPlGH.Decision.Even.Open.stackOn ((st.liftAt c).wbPsX Kt d) (.leaf ((st.liftAt c).cname
          ((st.liftAt c).S.left⁻¹ ((st.liftAt c).S.left⁻¹ d)))) :: ((st.liftAt c).wbPartsX d).2.2))⟩ : VRec Dt) ∈
        (wbVacOut Kt vac st c d τ).1.verts ∧
      (∃ D₅ : List ℕ → ℂ, (⟨[facePerm (st.liftAt c).S d, d], D₅⟩ : WRec Dt) ∈ (wbVacOut Kt vac st c d τ).1.whites) ∧
      ((st.liftAt c).wbClear Kt d).fringes ((st.liftAt c).S.right d) = [] ∧
      ((st.liftAt c).wbClear Kt d).fringes ((st.liftAt c).S.left⁻¹ d) = [] := by
  obtain ⟨hc, -, basec, -, cnamec, hwc, hxc, hyc, fr₁, fr₂⟩ := h.wbClear_spec laws hoi
  have hS : ((st.liftAt c).wbClear Kt d).S = (st.liftAt c).S := OState.S_of_base basec
  rw [OState.wbDsX] at hxc
  rw [OState.wbDsY] at hyc
  rw [← hS, ← cnamec] at hxc hyc
  rw [← hS] at hwc fr₁ fr₂
  have hcw : WBAt ((st.liftAt c).wbClear Kt d) d := h.of_base basec hc.inv ⟨_, hwc, by simp⟩
  obtain ⟨-, -, hread⟩ := hcw.clear_reading hc.inv hwc hxc hyc fr₁ fr₂
  obtain ⟨hB, hA, hg, -⟩ := hexp.2 _ List.mem_cons_self
  have hR' : PM.mem (((st.liftAt c).wbClear Kt d).legWord
      (itemLegs (((st.liftAt c).wbClear Kt d).deco.reading [facePerm ((st.liftAt c).wbClear Kt d).S d, d])))
      (τ.state Kt.dim vac) := by
    rw [hread, itemLegs_map_inl]
    exact nfState_mem wl.emitL wl.vacPlane hg hB hA
  have hsW := hc.withDisk hR'
  have hW' : WBAt (((st.liftAt c).wbClear Kt d).withDisk [facePerm ((st.liftAt c).wbClear Kt d).S d, d]
      (τ.state Kt.dim vac)) d := ⟨hcw.move, hcw.white, hcw.shoreL⟩
  have hwW : (⟨[facePerm ((st.liftAt c).wbClear Kt d).S d, d], τ.state Kt.dim vac⟩ : WRec Dt) ∈
      (((st.liftAt c).wbClear Kt d).withDisk [facePerm ((st.liftAt c).wbClear Kt d).S d, d]
        (τ.state Kt.dim vac)).whites :=
    List.mem_map.mpr ⟨_, hwc, by simp⟩
  rcases hM : τ.A with _ | M
  · have hout : wbVacOut Kt vac st c d τ =
        (((st.liftAt c).wbClear Kt d).withDisk [facePerm ((st.liftAt c).wbClear Kt d).S d, d]
          (τ.state Kt.dim vac), (st.liftAt c).wbPsY Kt d, τ.state Kt.dim vac) := by
      unfold wbVacOut OState.wbVacStage
      rw [hM]
    rw [hout]
    have hfr₁ := fr₁
    have hfr₂ := fr₂
    rw [hS] at hfr₁ hfr₂
    refine ⟨hsW, basec, cnamec, rfl, rfl, hW', ?_, ?_, ⟨_, by rw [← hS]; exact hwW⟩, hfr₁, hfr₂⟩
    · have := hyc
      rw [hS, cnamec] at this
      exact this
    · have := hxc
      rw [hS, cnamec] at this
      exact this
  · have hnames := VacNames.of_supply hsW.supply M
    obtain ⟨s', D₅, hs', -, hinv', -, hbase', hblacks', hcname', hfr', hx', hy', hw', -⟩ :=
      hW'.vacNext_spec laws wl hsW hM hxc hyc fr₁ fr₂ hwW hg hB hA hnames
    have hout : (wbVacOut Kt vac st c d τ).1 = s' ∧ (wbVacOut Kt vac st c d τ).2.1 =
        (st.liftAt c).wbPsY Kt d ++ [([M],
          [((((st.liftAt c).wbClear Kt d).withDisk [facePerm ((st.liftAt c).wbClear Kt d).S d, d]
            (τ.state Kt.dim vac)).vacNames M).1],
          [((((st.liftAt c).wbClear Kt d).withDisk [facePerm ((st.liftAt c).wbClear Kt d).S d, d]
            (τ.state Kt.dim vac)).vacNames M).2])] := by
      rw [hs']
      unfold wbVacOut OState.wbVacStage
      rw [hM]
      exact ⟨rfl, rfl⟩
    rw [hout.1, hout.2]
    have hb₁ : s'.base = (st.liftAt c).base := hbase'.trans basec
    have e₁ : (((st.liftAt c).wbClear Kt d).withDisk [facePerm ((st.liftAt c).wbClear Kt d).S d, d]
        (τ.state Kt.dim vac)).S = (st.liftAt c).S := hS
    have e₂ : (((st.liftAt c).wbClear Kt d).withDisk [facePerm ((st.liftAt c).wbClear Kt d).S d, d]
        (τ.state Kt.dim vac)).cname = (st.liftAt c).cname := cnamec
    rw [e₁, e₂] at hy' hx'
    have hfr₁ := fr₁
    have hfr₂ := fr₂
    rw [hS] at hfr₁ hfr₂
    refine ⟨hinv', hb₁, hcname'.trans cnamec, hfr', ?_, ?_, hy', hx', ⟨_, by rw [← hS]; exact hw'⟩, hfr₁, hfr₂⟩
    · exact hblacks'
    · exact hW'.of_base hbase' hinv'.inv ⟨_, hw', by simp⟩

end SymPlGH.Paper.Section14Record
