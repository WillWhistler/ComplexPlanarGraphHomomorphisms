module

public import SymPlGH.Paper.Section14RecordMoveShadedSetup

/-!
# The merged white face of the state after a shaded bigon (Lemma 14.9(a), proof of Lemma 14.23)

Both opposite faces inner, the library's state after the black bigon has the merged white face first among its white
faces, with the map `bbMap` (`SBCase.inner_whites`). With the marks stripped it reads the legs of the corner of `y` in
`W₂` and the run of `W₂`, the graft at `Q_y` (`zJ zpy zLy^r`), the legs of `W₁` after its interval, the graft at `P_x`
(`zI zLx zpx^r`) and the corner of `x` in `W₂` (`SBCase.inner_reading`); at every labelling the map reads the map of
`W₂` at `zJ b₂ a₂`, the map of `W₁` at `zI a₁` and the two cups (`SBCase.inner_value`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Paper.Section14OpenUnmarked
open SymPlGH.Decision.Even (PlaneMaps)

variable {D : Type} [Fintype D] [DecidableEq D] {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : PlaneMaps Kt.dim ℂ}

/-- **The white faces after the black bigon**, both opposite faces inner: the merged face first. -/
theorem SBCase.inner_whites (S₀ : OState D) (pl : BBPlan D) (move₁ : BigonAt S₀.S S₀.OuterP pl.e₁) :
    (SBCase.next Kt ⟨S₀, pl, move₁, ⟨pl.w₁ :: pl.L₁ ++ pl.w₂ :: pl.L₂, S₀.bbMap pl⟩ :: pl.restW, S₀.pieces,
        S₀.outerMap⟩).strip.whites =
      ⟨pullList (move₁.cut S₀.C).flag (pl.w₁ :: pl.L₁ ++ pl.w₂ :: pl.L₂), S₀.bbMap pl⟩ ::
        pl.restW.map fun w => ⟨pullList (move₁.cut S₀.C).flag w.ds, w.R⟩ := rfl

/-- **The reading of the merged face after the black bigon**, the marks stripped, item by item legs. -/
theorem SBCase.inner_reading {S₀ : OState D} (inv : StateInv Kt letters decs PM S₀) {pl : BBPlan D}
    (dat : BBData S₀ pl) (move₁ : BigonAt S₀.S S₀.OuterP pl.e₁) (fresh : BBFresh Kt S₀ pl) :
    itemLegs ((SBCase.next Kt ⟨S₀, pl, move₁, ⟨pl.w₁ :: pl.L₁ ++ pl.w₂ :: pl.L₂, S₀.bbMap pl⟩ :: pl.restW,
        S₀.pieces, S₀.outerMap⟩).strip.frame.dc.reading
          (pullList (move₁.cut S₀.C).flag (pl.w₁ :: pl.L₁ ++ pl.w₂ :: pl.L₂))) =
      S₀.bbA₂ pl ++ intervalLegs (S₀.bbJ pl) ++ pl.zpy ++ pl.zLy.reverse ++ S₀.bbA₁ pl ++
        intervalLegs (S₀.bbI pl) ++ pl.zLx ++ pl.zpx.reverse ++ itemLegs (S₀.seg (S₀.bbH₂ pl)) := by
  have hread : (SBCase.next Kt ⟨S₀, pl, move₁, ⟨pl.w₁ :: pl.L₁ ++ pl.w₂ :: pl.L₂, S₀.bbMap pl⟩ :: pl.restW,
      S₀.pieces, S₀.outerMap⟩).strip.frame.dc.reading
        (pullList (move₁.cut S₀.C).flag (pl.w₁ :: pl.L₁ ++ pl.w₂ :: pl.L₂)) =
      ((S₀.bbDeco pl Kt).reading (pl.w₁ :: pl.L₁ ++ pl.w₂ :: pl.L₂)).filter notMark := by
    show ((SBCase.next Kt _).deco.stripSeg).reading _ = _
    rw [Deco.stripSeg_reading]
    congr 1
    show (S₀.onCut (move₁.cut S₀.C) (S₀.bbDataG pl Kt (move₁.cut S₀.C) _ _ _)).deco.reading _ = _
    rw [OState.onCut_reading _ _ _ rfl, pullList_map_of_surv _ fun x hx => dat.surv_merged inv move₁ hx]
    rfl
  rw [hread, itemLegs_filter_notMark]
  exact (dat.readings inv move₁ fresh).2.2

/-- **The value of the merged face after the black bigon**: at every labelling, the map of `W₂` at `zJ b₂ a₂`, the map
of `W₁` at `zI a₁`, and the cups joining `zpx` to `zpy` and `zLx` to `zLy`. -/
theorem SBCase.inner_value {S₀ : OState D} (inv : StateInv Kt letters decs PM S₀) {pl : BBPlan D}
    (dat : BBData S₀ pl) (move₁ : BigonAt S₀.S S₀.OuterP pl.e₁) (fresh : BBFresh Kt S₀ pl) (ℓ : ℕ → ℕ) :
    S₀.bbMap pl ((itemLegs ((SBCase.next Kt ⟨S₀, pl, move₁, ⟨pl.w₁ :: pl.L₁ ++ pl.w₂ :: pl.L₂, S₀.bbMap pl⟩ ::
        pl.restW, S₀.pieces, S₀.outerMap⟩).strip.frame.dc.reading
          (pullList (move₁.cut S₀.C).flag (pl.w₁ :: pl.L₁ ++ pl.w₂ :: pl.L₂)))).map ℓ) =
      pl.R₂ ((intervalLegs (S₀.bbJ pl) ++ itemLegs (S₀.seg (S₀.bbH₂ pl)) ++ S₀.bbA₂ pl).map ℓ) *
        pl.R₁ ((intervalLegs (S₀.bbI pl) ++ S₀.bbA₁ pl).map ℓ) *
          (joinVal pl.zpx pl.zpy ℓ * joinVal pl.zLx pl.zLy ℓ) := by
  rw [SBCase.inner_reading inv dat move₁ fresh]
  unfold OState.bbMap
  have hp : pl.zpy.length = pl.zpx.length := by rw [fresh.len_py, fresh.len_px]
  have hL : pl.zLy.length = pl.zLx.length := by rw [fresh.len_Ly, fresh.len_Lx]
  exact bbMerge_value pl.R₁ pl.R₂ _ _ _ _ _ _ _ _ _ hp hL ℓ

end SymPlGH.Decision.Even.Open
