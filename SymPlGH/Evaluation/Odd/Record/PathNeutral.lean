module

public import SymPlGH.Evaluation.Odd.Record.PathAction
public import SymPlGH.Evaluation.Odd.Record.Whole.WholePasses

/-!
# The bend of an endomorphism passed by the whole types is neutral

Lemma 15.17 (the neutral maps are the maps the whole types pass; the actual maps are the
restrictions of actual maps, the neutral structure maps among them), Lemma 15.24 (the
passages are carried across the nested identifications and respect the caps).

* `WholeLifts.passes_cupWord`, `WholeLifts.passes_unbendMap`, `WholeLifts.passes_pathChart`: every whole type passes
  the nested cup of a word, the unbending of an endomorphism it passes, and the chart of a path.
* `WholeLifts.neutralMap_bend`: the bend `bend_U B = P_U^† unbend(B)` of a bimodule endomorphism `B` of a path passed
  by every whole type is a neutral state.
* `WholeLifts.neutralMap_bend_density`: the case of a density `v v^†`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

namespace WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}

/-! ### The whole types pass the nested cups and the unbendings -/

section Passes

variable (hW : W.Laws)
include hW

/-- **Every whole type passes the nested cup of a word.** -/
theorem passes_cupWord (s : W.T) : ∀ w : List (Fin R.letters), W.PassesMap s (cupWord laws w)
  | [] => passes_oid hW s []
  | a :: w => passes_ocast _ _ (passes_ocomp hW
      (obimod_otensor (obimod_oid laws _) (obimod_otensor (obimod_cupWord laws w) (obimod_oid laws _)))
      (obimod_ocup laws a)
      (passes_otensor hW (obimod_oid laws _) (obimod_otensor (obimod_cupWord laws w) (obimod_oid laws _))
        (passes_oid hW s _) (passes_otensor hW (obimod_cupWord laws w) (obimod_oid laws _) (passes_cupWord s w)
          (passes_oid hW s _)))
      (passes_ocup hW s a))

/-- **Every whole type passes the unbending of a bimodule endomorphism it passes.** -/
theorem passes_unbendMap (s : W.T) (T : List (Fin R.letters)) {B : R.OMap T T} (hB : R.OBimod laws B)
    (pB : W.PassesMap s B) : W.PassesMap s (unbendMap laws T B) :=
  passes_ocomp hW (obimod_otensor hB (obimod_oid laws _)) (obimod_cupWord laws T)
    (passes_otensor hW hB (obimod_oid laws _) pB (passes_oid hW s _)) (passes_cupWord hW s T)

end Passes

/-! ### The bend of a passed endomorphism -/

section Bend

variable {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base} {Ch : W.LocalCharts rd}
  (hW : W.Laws) (hC : Ch.Laws)
include hW hC

/-- **Every whole type passes the chart of a path.** -/
theorem passes_pathChart (s : W.T) : ∀ U : List (Fin p), W.PassesMap s (W.pathChart Ch U)
  | [] => passes_oid hW s []
  | a :: U => by
    have hPU := obimod_pathChart hW hC U
    have hr := obimod_passWord hW (R.dual (base a)) (U.map Ch.ty)
    have hT : R.OBimod laws (pathTail Ch a U) := obimod_pathTail hW hC a U
    have pT : W.PassesMap s (pathTail Ch a U) :=
      passes_ocomp hW (obimod_otensor hPU (obimod_oid laws _)) (obimod_oadj laws hr)
        (passes_otensor hW hPU (obimod_oid laws _) (passes_pathChart s U) (passes_oid hW s _))
        (passes_oadj hW hr (passes_passWord hW s _ _))
    exact passes_ocast _ _ (passes_ocomp hW (obimod_otensor (obimod_oid laws _) hT)
      (obimod_ocast _ _ (obimod_otensor (hC.obimod_chart a) (obimod_oid laws _)))
      (passes_otensor hW (obimod_oid laws _) hT (passes_oid hW s _) pT)
      (passes_ocast _ _ (passes_otensor hW (hC.obimod_chart a) (obimod_oid laws _) (passes_chart hW hC s a)
        (passes_oid hW s _))))

/-- **The bend of an endomorphism passed by the whole types is neutral** (for Lemma 15.23): for a bimodule endomorphism
`B` of a path that every whole type passes, `bend_U B = P_U^† unbend(B)` is a neutral state. -/
theorem neutralMap_bend (U : List (Fin p)) {B : R.OMap (U.map base) (U.map base)} (hB : R.OBimod laws B)
    (hBp : ∀ t, W.PassesMap t B) : W.NeutralMap (U := []) (W.bend Ch U B) := by
  have hP := obimod_pathChart hW hC U
  have hu : R.OBimod laws (ocast R rfl (nflat_map base U) (unbendMap laws (U.map base) B)) :=
    obimod_ocast _ _ (obimod_unbendMap laws _ hB)
  have hπP : ocomp laws (W.projWord (U.map Ch.ty)) (oadj laws (W.pathChart Ch U)) = oadj laws (W.pathChart Ch U) := by
    rw [← oadj_projWord hW, ← oadj_ocomp, pathChart_proj hW hC U]
  refine neutralMap_of_passes hW (obimod_ocomp (obimod_oadj laws hP) hu) ?_ ?_ fun s => ?_
  · show ocomp laws (W.projWord (U.map Ch.ty)) (ocomp laws (oadj laws (W.pathChart Ch U))
        (ocast R rfl (nflat_map base U) (unbendMap laws (U.map base) B))) =
      ocomp laws (oadj laws (W.pathChart Ch U)) (ocast R rfl (nflat_map base U) (unbendMap laws (U.map base) B))
    rw [ocomp_assoc, hπP]
  · exact ocomp_oid_right laws _
  · exact passes_ocomp hW (obimod_oadj laws hP) hu (passes_oadj hW hP (passes_pathChart hW hC s U))
      (passes_ocast _ _ (passes_unbendMap hW s _ hB (hBp s)))

/-- **The bent density of a state is neutral when every whole type passes the density**: `bend_U(v v^†)` is neutral
for a state `v` of a path whose density `v v^†` is a bimodule map passed by every whole type. -/
theorem neutralMap_bend_density (U : List (Fin p)) {v : R.OMap [] (U.map base)}
    (hvv : R.OBimod laws (ocomp laws v (oadj laws v))) (hp : ∀ t, W.PassesMap t (ocomp laws v (oadj laws v))) :
    W.NeutralMap (U := []) (W.bend Ch U (ocomp laws v (oadj laws v))) :=
  neutralMap_bend hW hC U hvv hp

end Bend

end WholeLifts

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
