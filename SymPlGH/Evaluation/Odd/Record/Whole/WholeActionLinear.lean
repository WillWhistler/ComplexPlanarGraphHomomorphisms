module

public import SymPlGH.Evaluation.Odd.Record.PathAction

/-!
# The action of the whole lifts is linear; scalar cuts of neutral maps

Lemmas 15.16 and 15.17 (the neutral maps of the whole lifts and the scalars cutting them).

The action `act_U x` of a neutral state of the whole lifts along a word of pieces is linear in the state
(`WholeLifts.act_add`, `WholeLifts.act_smul`, `WholeLifts.actLinW`), and the cut of a neutral map by a scalar of the
whole lifts is neutral (`WholeLifts.neutralMap_ocut`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

namespace WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}
variable {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base}

/-- The action of a sum of states is the sum of their actions. -/
theorem act_add (Ch : W.LocalCharts rd) (U : List (Fin p)) (x y : R.OMap [] (W.wword (U.map Ch.ty))) :
    W.act Ch U (x + y) = W.act Ch U x + W.act Ch U y := by
  unfold act
  rw [ocomp_add_right, otensor_add_left, ocast_add, ocomp_add_right, ocast_add]

/-- The action of a multiple of a state is the multiple of its action. -/
theorem act_smul (Ch : W.LocalCharts rd) (U : List (Fin p)) (c : L.K) (x : R.OMap [] (W.wword (U.map Ch.ty))) :
    W.act Ch U (c • x) = c • W.act Ch U x := by
  unfold act
  rw [ocomp_smul_right, otensor_smul_left, ocast_smul, ocomp_smul_right, ocast_smul]

/-- **The action of the whole lifts along a word of pieces, as a linear map.** -/
def actLinW (Ch : W.LocalCharts rd) (U : List (Fin p)) :
    R.OMap [] (W.wword (U.map Ch.ty)) →ₗ[L.K] R.OMap (U.map base) (U.map base) where
  toFun := W.act Ch U
  map_add' := act_add Ch U
  map_smul' c y := act_smul Ch U c y

/-- **A neutral map cut by a scalar is neutral**: the scalar passes every whole type. -/
theorem neutralMap_ocut (hW : W.Laws) {z : R.Reg → L.K} (hz : W.Scalar z) {U U' : List W.T}
    {f : R.OMap (W.wword U) (W.wword U')} (hf : W.NeutralMap f) : W.NeutralMap (ocut R z f) := by
  refine ⟨obimod_ocut hz.1 hf.1, ?_, fun t => ?_⟩
  · rw [← ocut_ocomp, ocomp_ocut_right laws hz.1 _ _ (obimod_projWord hW U').1 (obimod_projWord hW U').2.1, hf.2.1]
  · have e1 : otensor laws (W.proj t) (ocut R z f) = ocut R z (otensor laws (W.proj t) f) := by
      rw [← otensor_rcut_left laws hz.1 _ _ hf.1.1, ← hz.2 t, otensor_ocut_left laws hz.1]
    have e2 : otensor laws (ocut R z f) (W.proj t) = ocut R z (otensor laws f (W.proj t)) :=
      otensor_ocut_left laws hz.1 _ _
    have hc := obimod_crossT hW t U'
    rw [e1, e2, ocomp_ocut_right laws hz.1 _ _ hc.1 hc.2.1, hf.2.2 t, ocut_ocomp]

end WholeLifts

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
