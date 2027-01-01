module

public import SymPlGH.Paper.Section14RecordMoveM2FacesNextState
public import SymPlGH.Paper.Section14RecordMoveM2FacesPieces
public import SymPlGH.Paper.Section14RecordMoveM2DenotesFringes

/-!
# The lengths of the new legs of the contraction (Lemma 14.8)

The old legs of the moved interval are the legs of the interval of the state, without repetition; the renamed legs
`yf` and the strip legs `ys` have their number (`M2Run.next_lens`). So an interval without a piece has no old legs
and no strip legs (`M2Run.next_lens_nil`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]
  {r : Record} {nm : Naming} {d : ℕ} {st : OState Dt}

/-- **The old legs of the moved interval and the new legs**: the old legs are the legs of the interval of the state,
distinct, and `yf` and `ys` have as many legs. -/
theorem M2Run.next_lens (hu : UInv Kt letters decs PM st) (hI : RunInvCore K r)
    (R : M2Run Kt K letters decs PM r nm d st) :
    r.m2OldLegs nm d = intervalLegs (((st.liftAt R.c).m2Norm R.x₀).m2Fz R.x₀) ∧
      R.yf.length = (r.m2OldLegs nm d).length ∧ R.ys.length = (r.m2OldLegs nm d).length ∧
      (r.m2OldLegs nm d).Nodup := by
  obtain ⟨u, -, hF, hM, -⟩ := R.z_tree hu
  have hzr : (r.treeAt (r.m2z d)).2 ∈ r.rtrees := by
    obtain ⟨v, -, -, hmem, -⟩ := R.treeAt_spec hu R.x₀
    rw [R.hx] at hmem
    exact List.mem_append_left _ (List.mem_map_of_mem (f := Prod.snd) hmem)
  have OL : r.m2OldLegs nm d = intervalLegs (((st.liftAt R.c).m2Norm R.x₀).m2Fz R.x₀) := by
    rw [hF]
    exact m2OldLegs_eq_intervalLegs (K := K) R.e R.hR R.hL R.hFr hI.fit d R.hx u.tree hM.1.legs (hI.fit _ hzr)
  have hst := OState.openInv_liftAt hu R.pieces R.spot
  have mv := R.spot.m2At hu R.move R.away
  have hd' : (st.liftAt R.c).black R.x₀ = true := R.black
  have inv₁ := hst.inv.m2Norm mv hd'
  have normal₁ := M2Normal.of_m2Norm hst.inv mv hd'
  have hd₁ : ((st.liftAt R.c).m2Norm R.x₀).black R.x₀ = true := R.black
  have hW := m2_intervalWord inv₁ R.move₁ hd₁ normal₁
  have hWl : (intervalWord Kt (((st.liftAt R.c).m2Norm R.x₀).m2Fz R.x₀)).length =
      (intervalLegs (((st.liftAt R.c).m2Norm R.x₀).m2Fz R.x₀)).length := by
    rw [hW]; simp [OState.legWord]
  have hyf := congrArg List.length R.fresh.letters_f
  have hys := congrArg List.length R.fresh.letters_s
  simp only [List.length_map] at hyf hys
  refine ⟨OL, by rw [hyf, hWl, OL], by rw [hys, hWl, OL], by rw [OL]; exact m2_interval_nodup inv₁ normal₁⟩

/-- **An interval without a piece** has no old legs and no strip legs. -/
theorem M2Run.next_lens_nil (hu : UInv Kt letters decs PM st) (hI : RunInvCore K r)
    (R : M2Run Kt K letters decs PM r nm d st) (hp : intervalPieces (r.m2Fz d) = []) :
    R.ys = [] ∧ r.m2OldLegs nm d = [] ∧ R.yf = [] := by
  obtain ⟨-, hyf, hys, -⟩ := R.next_lens hu hI
  have hO : r.m2OldLegs nm d = [] := by
    unfold Record.m2OldLegs
    have : intervalItems (r.m2Interval (r.m2z d)) = [] := intervalItems_nil_of_pieces hp
    rw [this]; rfl
  rw [hO] at hyf hys
  exact ⟨List.eq_nil_of_length_eq_zero hys, hO, List.eq_nil_of_length_eq_zero hyf⟩

end SymPlGH.Paper.Section14Record
