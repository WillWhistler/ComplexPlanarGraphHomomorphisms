module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapWindowGlue
public import SymPlGH.Evaluation.Odd.Record.PathGap
public import SymPlGH.Evaluation.Odd.Record.PathNeutral
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeTransport
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeActionLinear

@[expose] public section

attribute [local simp] Function.swap

/-!
# The closure of the outside of the word action at the reached atom

Lemma 15.23 (the reduced operator closes the outside of `t t^*` by the positive bends of
the outside words, with the reader projections of the window kept), Lemmas 15.16 and 15.17 (the projections
of the whole neutral lifts; the transport through a piece, `e Y = Y k`), in the reading of the whole neutral letters
with transport along the selected word.

The closures of an endomorphism of a word `T_A T` by the nested cap of `T_A` on the left (`lTrC`) and by the nested
cup of `T` on the right (`rTrace`) are natural for the bimodule maps of the remaining word on both sides
(`ocomp_lTrC`, `lTrC_ocomp`, `ocomp_rTrace`, `rTrace_ocomp`), are bimodule maps, and are passed by every whole type
that passes the endomorphism (`passes_lTrC`, `passes_rTrace`).

The action of a neutral state is passed by every whole type (`WholeLifts.passes_act`). **The closure of the outside
of the action at the reached atom**
(`WholeLifts.closure_act_eq_act`): for a neutral state `x` at the atom `e` on `L M R'`, `k` reached after `L`, the
closure of the outside of the action of `x` at `e` by the bends of `L` and `R'` is the action at `k` of a neutral state
at `k`. The closure `C` is passed by every whole type, absorbs the readers `Θ_M` on both sides (the action absorbs the
readers of `L M R'`), and is cut by `k` (the cut of `e` meets the readers of `L` as the right cut of `k`, `e Θ_L =
Θ_L k`, which the left closure carries to the left cut of `k`); so `C = act_k(bend_M C)`, and the bend of an
endomorphism passed by every whole type is neutral.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open Matrix

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-! ### The closures are natural in the remaining word -/

/-- A bimodule map of the remaining word slides through the nested cap of the closed word. -/
theorem ocomp_capT (TA T : List (Fin R.letters)) (Y : R.OMap T T) (hY : R.OBimod laws Y) :
    ocomp laws Y (ocast R (List.append_assoc (R.revDual TA) TA T) rfl
        (otensor laws (capWord laws TA) (oid laws T)) : R.OMap (R.revDual TA ++ (TA ++ T)) ([] ++ T)) =
      ocomp laws (ocast R (List.append_assoc (R.revDual TA) TA T) rfl
          (otensor laws (capWord laws TA) (oid laws T)) : R.OMap (R.revDual TA ++ (TA ++ T)) ([] ++ T))
        (otensor laws (oid laws (R.revDual TA)) (otensor laws (oid laws TA) Y)) := by
  have hcw := obimod_capWord laws TA
  have e1 : ocomp laws Y (otensor laws (capWord laws TA) (oid laws T)) = otensor laws (capWord laws TA) Y := by
    have h := otensor_ocomp_obimod laws (oid laws []) Y (capWord laws TA) (oid laws T) hcw hY
    rw [ocomp_oid_left laws _ hcw.1, ocomp_oid_right, oid_nil_otensor laws Y hY.1] at h
    exact h
  have e2 : ocomp laws (otensor laws (capWord laws TA) (oid laws T))
      (otensor laws (oid laws (R.revDual TA ++ TA)) Y) = otensor laws (capWord laws TA) Y := by
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws T), ocomp_oid_right,
      ocomp_oid_left laws Y hY.1]
  have hT : HEq (otensor laws (oid laws (R.revDual TA)) (otensor laws (oid laws TA) Y))
      (otensor laws (oid laws (R.revDual TA ++ TA)) Y) := by
    refine (heq_otensor_assoc (laws := laws) (oid laws (R.revDual TA)) (oid laws TA) Y).symm.trans ?_
    rw [otensor_oid_oid]
  apply eq_of_heq
  refine (heq_ocomp (List.append_assoc (R.revDual TA) TA T).symm rfl rfl HEq.rfl (heq_ocast _ _ _)).trans ?_
  rw [e1, ← e2]
  exact (heq_ocomp (List.append_assoc (R.revDual TA) TA T) (by simp) rfl (heq_ocast _ _ _).symm hT.symm)

/-- **The left closure is natural on the left**: `Y ∘ lTrC_{T_A}(G) = lTrC_{T_A}((1 ⊗ Y) ∘ G)`. -/
theorem ocomp_lTrC (TA T : List (Fin R.letters)) (Y : R.OMap T T) (hY : R.OBimod laws Y)
    (G : R.OMap (TA ++ T) (TA ++ T)) :
    ocomp laws Y (lTrC laws TA T G) = lTrC laws TA T (ocomp laws (otensor laws (oid laws TA) Y) G) := by
  have h1Y : R.OBimod laws (otensor laws (oid laws TA) Y) := obimod_otensor (obimod_oid laws TA) hY
  unfold lTrC
  rw [oid_otensor_ocomp _ _ h1Y]
  simp only [ocomp_assoc]
  rw [ocomp_capT laws TA T Y hY]

/-- **The left closure is natural on the right**: `lTrC_{T_A}(G) ∘ Z = lTrC_{T_A}(G ∘ (1 ⊗ Z))`. -/
theorem lTrC_ocomp (TA T : List (Fin R.letters)) (Z : R.OMap T T) (hZ : R.OBimod laws Z)
    (G : R.OMap (TA ++ T) (TA ++ T)) (hG : R.OBimod laws G) :
    ocomp laws (lTrC laws TA T G) Z = lTrC laws TA T (ocomp laws G (otensor laws (oid laws TA) Z)) := by
  have hZa := obimod_oadj laws hZ
  have hcw := obimod_capWord laws TA
  have hA : R.OBimod laws (ocast R (List.append_assoc (R.revDual TA) TA T) rfl
      (otensor laws (capWord laws TA) (oid laws T)) : R.OMap (R.revDual TA ++ (TA ++ T)) ([] ++ T)) :=
    obimod_ocast _ _ (obimod_otensor hcw (obimod_oid laws T))
  have h1Z : R.OBimod laws (otensor laws (oid laws TA) Z) := obimod_otensor (obimod_oid laws TA) hZ
  -- the adjoint of the slide of `Z^*` through the cap
  have hslide : ocomp laws (oadj laws (ocast R (List.append_assoc (R.revDual TA) TA T) rfl
        (otensor laws (capWord laws TA) (oid laws T)) : R.OMap (R.revDual TA ++ (TA ++ T)) ([] ++ T))) Z =
      ocomp laws (otensor laws (oid laws (R.revDual TA)) (otensor laws (oid laws TA) Z))
        (oadj laws (ocast R (List.append_assoc (R.revDual TA) TA T) rfl
          (otensor laws (capWord laws TA) (oid laws T)) : R.OMap (R.revDual TA ++ (TA ++ T)) ([] ++ T))) := by
    have h := congrArg (oadj laws) (ocomp_capT laws TA T (oadj laws Z) hZa)
    rw [oadj_ocomp, oadj_ocomp, oadj_oadj laws Z hZ.1,
      oadj_otensor laws _ _ (olin_oid _) (obimod_otensor (obimod_oid laws TA) hZa).2.1, oadj_oid,
      oadj_otensor laws _ _ (olin_oid _) hZa.2.1, oadj_oid, oadj_oadj laws Z hZ.1] at h
    exact h
  unfold lTrC
  rw [oid_otensor_ocomp _ _ hG]
  simp only [← ocomp_assoc]
  rw [hslide]

/-- The identity of a word beside a map, as `(Y ⊗ 1_T) ⊗ 1_{T^v}` and `Y ⊗ 1_{T T^v}`. -/
theorem heq_otensor_oid_append {u v : List (Fin R.letters)} (Y : R.OMap u v) (T T' : List (Fin R.letters)) :
    HEq (otensor laws (otensor laws Y (oid laws T)) (oid laws T')) (otensor laws Y (oid laws (T ++ T'))) := by
  refine (heq_otensor_assoc (laws := laws) Y (oid laws T) (oid laws T')).trans ?_
  rw [otensor_oid_oid]

/-- **The right closure is natural on the left**: `Y ∘ tr_T(G) = tr_T((Y ⊗ 1_T) ∘ G)`. -/
theorem ocomp_rTrace (TA T : List (Fin R.letters)) (Y : R.OMap TA TA) (hY : R.OBimod laws Y)
    (G : R.OMap (TA ++ T) (TA ++ T)) (hG : R.OBimod laws G) :
    ocomp laws Y (rTrace laws TA T G) = rTrace laws TA T (ocomp laws (otensor laws Y (oid laws T)) G) := by
  have hc := obimod_cupWord laws T
  have hca := obimod_oadj laws hc
  -- `Y` slides past the adjoint cup
  have eP : ∀ X : R.OMap TA (TA ++ (T ++ R.revDual T)),
      ocomp laws (otensor laws Y (oid laws [])) (ocomp laws (otensor laws (oid laws TA)
        (oadj laws (cupWord laws T))) X) =
      ocomp laws (otensor laws (oid laws TA) (oadj laws (cupWord laws T)))
        (ocomp laws (otensor laws Y (oid laws (T ++ R.revDual T))) X) := by
    intro X
    have e : ocomp laws (otensor laws Y (oid laws [])) (otensor laws (oid laws TA) (oadj laws (cupWord laws T))) =
        ocomp laws (otensor laws (oid laws TA) (oadj laws (cupWord laws T)))
          (otensor laws Y (oid laws (T ++ R.revDual T))) := by
      rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws TA) (obimod_oid laws []),
        otensor_ocomp_obimod laws _ _ _ _ hY hca, ocomp_oid_right, ocomp_oid_left laws _ hY.1,
        ocomp_oid_left laws _ hca.1, ocomp_oid_right]
    rw [ocomp_assoc, e, ← ocomp_assoc]
  -- the operator beside `1_{T^v}`
  have eG : ocomp laws (otensor laws Y (oid laws (T ++ R.revDual T)))
        (ocast R (List.append_assoc TA T (R.revDual T)) (List.append_assoc TA T (R.revDual T))
          (otensor laws G (oid laws (R.revDual T)))) =
      ocast R (List.append_assoc TA T (R.revDual T)) (List.append_assoc TA T (R.revDual T))
        (otensor laws (ocomp laws (otensor laws Y (oid laws T)) G) (oid laws (R.revDual T))) := by
    apply eq_of_heq
    refine HEq.trans ?_ (heq_ocast _ _ _).symm
    rw [otensor_ocomp_oid _ _ hG]
    exact heq_ocomp (List.append_assoc TA T (R.revDual T)).symm (List.append_assoc TA T (R.revDual T)).symm
      (List.append_assoc TA T (R.revDual T)).symm (heq_otensor_oid_append laws Y T (R.revDual T)).symm
      (heq_ocast _ _ _)
  have hY0 : HEq Y (otensor laws Y (oid laws [])) := by
    rw [otensor_oid_nil laws Y hY.1]
    exact (heq_ocast _ _ _).symm
  apply eq_of_heq
  unfold rTrace
  refine (heq_ocomp rfl (List.append_nil TA).symm (List.append_nil TA).symm hY0 (heq_ocast _ _ _)).trans ?_
  refine HEq.trans ?_ (heq_ocast _ _ _).symm
  apply heq_of_eq
  rw [← eG, eP]
  simp only [← ocomp_assoc]

/-- **The right closure is natural on the right**: `tr_T(G) ∘ Z = tr_T(G ∘ (Z ⊗ 1_T))`. -/
theorem rTrace_ocomp (TA T : List (Fin R.letters)) (Z : R.OMap TA TA) (hZ : R.OBimod laws Z)
    (G : R.OMap (TA ++ T) (TA ++ T)) :
    ocomp laws (rTrace laws TA T G) Z = rTrace laws TA T (ocomp laws G (otensor laws Z (oid laws T))) := by
  have hc := obimod_cupWord laws T
  have hZT := obimod_otensor hZ (obimod_oid laws T)
  -- `Z` slides past the cup
  have eQ : ocomp laws (ocast R (List.append_nil TA) rfl (otensor laws (oid laws TA) (cupWord laws T))) Z =
      ocomp laws (otensor laws Z (oid laws (T ++ R.revDual T)))
        (ocast R (List.append_nil TA) rfl (otensor laws (oid laws TA) (cupWord laws T))) := by
    have e : ocomp laws (otensor laws (oid laws TA) (cupWord laws T)) (otensor laws Z (oid laws [])) =
        ocomp laws (otensor laws Z (oid laws (T ++ R.revDual T))) (otensor laws (oid laws TA) (cupWord laws T)) := by
      rw [otensor_ocomp_obimod laws _ _ _ _ hZ hc,
        otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws TA) (obimod_oid laws _), ocomp_oid_right,
        ocomp_oid_left laws _ hZ.1, ocomp_oid_left laws _ hc.1, ocomp_oid_right]
    have hZ0 : HEq Z (otensor laws Z (oid laws [])) := by
      rw [otensor_oid_nil laws Z hZ.1]
      exact (heq_ocast _ _ _).symm
    apply eq_of_heq
    refine (heq_ocomp (List.append_nil TA).symm (List.append_nil TA).symm rfl (heq_ocast _ _ _) hZ0).trans ?_
    rw [e]
    exact heq_ocomp (List.append_nil TA) rfl rfl HEq.rfl (heq_ocast _ _ _).symm
  have eG : ocomp laws (ocast R (List.append_assoc TA T (R.revDual T)) (List.append_assoc TA T (R.revDual T))
        (otensor laws G (oid laws (R.revDual T)))) (otensor laws Z (oid laws (T ++ R.revDual T))) =
      ocast R (List.append_assoc TA T (R.revDual T)) (List.append_assoc TA T (R.revDual T))
        (otensor laws (ocomp laws G (otensor laws Z (oid laws T))) (oid laws (R.revDual T))) := by
    apply eq_of_heq
    refine HEq.trans ?_ (heq_ocast _ _ _).symm
    rw [otensor_ocomp_oid _ _ hZT]
    exact heq_ocomp (List.append_assoc TA T (R.revDual T)).symm (List.append_assoc TA T (R.revDual T)).symm
      (List.append_assoc TA T (R.revDual T)).symm (heq_ocast _ _ _)
      (heq_otensor_oid_append laws Z T (R.revDual T)).symm
  apply eq_of_heq
  unfold rTrace
  refine (heq_ocomp rfl rfl (List.append_nil TA).symm (heq_ocast _ _ _) HEq.rfl).trans ?_
  refine HEq.trans ?_ (heq_ocast _ _ _).symm
  apply heq_of_eq
  rw [← eG]
  simp only [← ocomp_assoc]
  rw [eQ]

/-! ### The closures are bimodule maps -/

/-- The left trace of a bimodule map is a bimodule map. -/
theorem obimod_lTrC (TA T : List (Fin R.letters)) {G : R.OMap (TA ++ T) (TA ++ T)} (hG : R.OBimod laws G) :
    R.OBimod laws (lTrC laws TA T G) := by
  have hA : R.OBimod laws (ocast R (List.append_assoc (R.revDual TA) TA T) rfl
      (otensor laws (capWord laws TA) (oid laws T)) : R.OMap (R.revDual TA ++ (TA ++ T)) ([] ++ T)) :=
    obimod_ocast _ _ (obimod_otensor (obimod_capWord laws TA) (obimod_oid laws T))
  exact obimod_ocomp hA (obimod_ocomp (obimod_otensor (obimod_oid laws _) hG) (obimod_oadj laws hA))

/-- The right trace of a bimodule map is a bimodule map. -/
theorem obimod_rTrace (TA T : List (Fin R.letters)) {G : R.OMap (TA ++ T) (TA ++ T)} (hG : R.OBimod laws G) :
    R.OBimod laws (rTrace laws TA T G) := by
  have hc := obimod_cupWord laws T
  exact obimod_ocast _ _ (obimod_ocomp (obimod_otensor (obimod_oid laws TA) (obimod_oadj laws hc))
    (obimod_ocomp (obimod_ocast _ _ (obimod_otensor hG (obimod_oid laws _)))
      (obimod_ocast _ _ (obimod_otensor (obimod_oid laws TA) hc))))

/-! ### The closures are passed by the whole types -/

namespace WholeLifts

variable {laws} {W : R.WholeLifts laws} (hW : W.Laws) (t : W.T)
include hW

/-- **The nested cap of a word is passed by every whole type.** -/
theorem passes_capWord : ∀ w : List (Fin R.letters), W.PassesMap t (capWord laws w)
  | [] => passes_oid hW t []
  | a :: w => passes_ocomp hW (obimod_capWord laws w)
      (obimod_ocast _ _ (obimod_otensor (obimod_oid laws _) (obimod_otensor (obimod_ocap laws a) (obimod_oid laws w))))
      (passes_capWord w)
      (passes_ocast _ _ (passes_otensor hW (obimod_oid laws _)
        (obimod_otensor (obimod_ocap laws a) (obimod_oid laws w)) (passes_oid hW t _)
        (passes_otensor hW (obimod_ocap laws a) (obimod_oid laws w) (passes_ocap hW t a) (passes_oid hW t w))))

/-- **The left closure is passed by every whole type passing the endomorphism.** -/
theorem passes_lTrC (TA T : List (Fin R.letters)) {G : R.OMap (TA ++ T) (TA ++ T)} (hG : R.OBimod laws G)
    (pG : W.PassesMap t G) : W.PassesMap t (lTrC laws TA T G) := by
  have hcw := obimod_capWord laws TA
  have hA : R.OBimod laws (ocast R (List.append_assoc (R.revDual TA) TA T) rfl
      (otensor laws (capWord laws TA) (oid laws T)) : R.OMap (R.revDual TA ++ (TA ++ T)) ([] ++ T)) :=
    obimod_ocast _ _ (obimod_otensor hcw (obimod_oid laws T))
  have pA : W.PassesMap t (ocast R (List.append_assoc (R.revDual TA) TA T) rfl
      (otensor laws (capWord laws TA) (oid laws T)) : R.OMap (R.revDual TA ++ (TA ++ T)) ([] ++ T)) :=
    passes_ocast _ _ (passes_otensor hW hcw (obimod_oid laws T) (passes_capWord hW t TA) (passes_oid hW t T))
  have h1G := obimod_otensor (obimod_oid laws (R.revDual TA)) hG
  exact passes_ocomp hW hA (obimod_ocomp h1G (obimod_oadj laws hA)) pA
    (passes_ocomp hW h1G (obimod_oadj laws hA) (passes_otensor hW (obimod_oid laws _) hG (passes_oid hW t _) pG)
      (passes_oadj hW hA pA))

/-- **The right closure is passed by every whole type passing the endomorphism.** -/
theorem passes_rTrace (TA T : List (Fin R.letters)) {G : R.OMap (TA ++ T) (TA ++ T)} (hG : R.OBimod laws G)
    (pG : W.PassesMap t G) : W.PassesMap t (rTrace laws TA T G) := by
  have hc := obimod_cupWord laws T
  have hca := obimod_oadj laws hc
  have h1 : R.OBimod laws (otensor laws (oid laws TA) (oadj laws (cupWord laws T))) :=
    obimod_otensor (obimod_oid laws TA) hca
  have h2 : R.OBimod laws (ocast R (List.append_assoc TA T (R.revDual T)) (List.append_assoc TA T (R.revDual T))
      (otensor laws G (oid laws (R.revDual T)))) := obimod_ocast _ _ (obimod_otensor hG (obimod_oid laws _))
  have h3 : R.OBimod laws (ocast R (List.append_nil TA) rfl (otensor laws (oid laws TA) (cupWord laws T))) :=
    obimod_ocast _ _ (obimod_otensor (obimod_oid laws TA) hc)
  exact passes_ocast _ _ (passes_ocomp hW h1 (obimod_ocomp h2 h3)
    (passes_otensor hW (obimod_oid laws TA) hca (passes_oid hW t TA) (passes_oadj hW hc (passes_cupWord hW t T)))
    (passes_ocomp hW h2 h3 (passes_ocast _ _ (passes_otensor hW hG (obimod_oid laws _) pG (passes_oid hW t _)))
      (passes_ocast _ _ (passes_otensor hW (obimod_oid laws TA) hc (passes_oid hW t TA) (passes_cupWord hW t T)))))

/-! ### The action is passed by the whole types -/

section Path

variable {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base} {Ch : W.LocalCharts rd}
  (hC : Ch.Laws)
include hC

/-- **The action of a state passed by every whole type is passed by every whole type.** -/
theorem passes_act (U : List (Fin p)) {x : R.OMap [] (W.wword (U.map Ch.ty))} (hx : R.OBimod laws x)
    (px : W.PassesMap t x) : W.PassesMap t (W.act Ch U x) := by
  have hPx := obimod_ocomp (obimod_pathChart hW hC U) hx
  exact passes_ocast _ _ (passes_ocomp hW (obimod_otensor (obimod_oid laws _) (obimod_capWord laws _))
    (obimod_ocast _ _ (obimod_otensor hPx (obimod_oid laws _)))
    (passes_otensor hW (obimod_oid laws _) (obimod_capWord laws _) (passes_oid hW t _) (passes_capWord hW t _))
    (passes_ocast _ _ (passes_otensor hW hPx (obimod_oid laws _)
      (passes_ocomp hW (obimod_pathChart hW hC U) hx (passes_pathChart hW hC t U) px) (passes_oid hW t _))))

end Path

end WholeLifts

/-! ### The closure of the outside of the action at the reached atom -/

namespace WholeLifts

variable {laws} {W : R.WholeLifts laws} {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base}
  {Ch : W.LocalCharts rd}

/-- The letters of a word of pieces split in three. -/
theorem map_base_append3 (base : Fin p → Fin R.letters) (Lw M Rw : List (Fin p)) :
    (Lw ++ M ++ Rw).map base = (Lw.map base ++ M.map base) ++ Rw.map base := by
  simp only [List.map_append]

/-- **The closure of the outside of the action at the reached atom** (Lemma 15.23: the closure of the outside of the
operator of a state by the bends of the outside words; Lemma 15.17: `e Y_L = Y_L k`): for a neutral state `x` at the
atom `e` on `L M R'`, `k` reached after `L`, the closure of the outside of the action of `x` at `e` by the bends of `L`
and `R'` is the action at `k` of a neutral state at `k`. The closure `C` is passed by every whole type, absorbs the
readers of `M` on both sides, and is cut by `k`; so it is the action of `k (bend_M C)`, the bend of a bimodule
endomorphism passed by every whole type being neutral (Section 15). -/
theorem closure_act_eq_act (hW : W.Laws) (hC : Ch.Laws) (hR : W.ReaderLaws rd) (hrb : ∀ a, R.OBimod laws (rd a))
    (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a) (snake : R.Snake)
    (Lw M Rw : List (Fin p)) {e k : W.Atom} (htr : W.trm rd e Lw = some k)
    {x : R.OMap [] (W.wword ((Lw ++ M ++ Rw).map Ch.ty))} (hx : W.NeutralAt e (U := []) x) :
    ∃ B : R.OMap [] (W.wword (M.map Ch.ty)), W.NeutralAt k (U := []) B ∧
      R.capsAround (Lw.map base) (M.map base) (Rw.map base) *
          R.sandwich laws (R.revDual (Lw.map base)) (R.revDual (Rw.map base))
            (castM (map_base_append3 base Lw M Rw) (map_base_append3 base Lw M Rw)
              (atUnit (R.regAlgebra laws) (ocut R e.1 (W.act Ch (Lw ++ M ++ Rw) x)))) *
          R.adj (R.capsAround (Lw.map base) (M.map base) (Rw.map base)) =
        atUnit (R.regAlgebra laws) (ocut R k.1 (W.act Ch M B)) := by
  have h3 := map_base_append3 base Lw M Rw
  have hA : R.OBimod laws (W.act Ch (Lw ++ M ++ Rw) x) := obimod_act hW hC _ hx.1.1
  have hAe : ocut R e.1 (W.act Ch (Lw ++ M ++ Rw) x) = W.act Ch (Lw ++ M ++ Rw) x :=
    (act_ocut hW hC _ e.2.1.1 x).symm.trans (congrArg (W.act Ch _) hx.2)
  obtain ⟨G, hGdef⟩ : ∃ G : R.OMap ((Lw.map base ++ M.map base) ++ Rw.map base)
      ((Lw.map base ++ M.map base) ++ Rw.map base), ocast R h3 h3 (W.act Ch (Lw ++ M ++ Rw) x) = G := ⟨_, rfl⟩
  have hG : R.OBimod laws G := hGdef ▸ obimod_ocast _ _ hA
  have hGe : ocut R e.1 G = G := by
    rw [← hGdef, ocut_ocast, hAe]
  have pG : ∀ t, W.PassesMap t G := fun t => hGdef ▸ passes_ocast _ _
    (passes_act hW t hC _ hx.1.1 (passes_of_neutralMap hW hx.1 t))
  -- the readers of `L M R'` split, and absorb `G` on both sides
  have hΘL := obimod_readerWord_of laws hrb Lw
  have hΘM := obimod_readerWord_of laws hrb M
  have hΘR := obimod_readerWord_of laws hrb Rw
  have hsplit : ocast R h3 h3 (readerWord laws rd (Lw ++ M ++ Rw)) =
      otensor laws (otensor laws (readerWord laws rd Lw) (readerWord laws rd M)) (readerWord laws rd Rw) := by
    apply eq_of_heq
    refine (heq_ocast _ _ _).trans ((readerWord_append rd (Lw ++ M) Rw).trans ?_)
    exact heq_otensor (by simp) (by simp) rfl rfl (readerWord_append rd Lw M) HEq.rfl
  have hΘG : ocomp laws (otensor laws (otensor laws (readerWord laws rd Lw) (readerWord laws rd M))
      (readerWord laws rd Rw)) G = G := by
    rw [← hsplit, ← hGdef, ← ocast_ocomp, readerWord_act hW hC hrb hri snake _ hx.1.1]
  have hGΘ : ocomp laws G (otensor laws (otensor laws (readerWord laws rd Lw) (readerWord laws rd M))
      (readerWord laws rd Rw)) = G := by
    rw [← hsplit, ← hGdef, ← ocast_ocomp, act_readerWord hW hC hrb hR hri snake _ hx.1.1]
  -- `1_L ⊗ Θ_M ⊗ 1_R'` is absorbed on both sides
  have hY : R.OBimod laws (otensor laws (oid laws (Lw.map base)) (readerWord laws rd M)) :=
    obimod_otensor (obimod_oid laws _) hΘM
  have hYΘ : ocomp laws (otensor laws (otensor laws (oid laws (Lw.map base)) (readerWord laws rd M))
      (oid laws (Rw.map base))) (otensor laws (otensor laws (readerWord laws rd Lw) (readerWord laws rd M))
        (readerWord laws rd Rw)) =
      otensor laws (otensor laws (readerWord laws rd Lw) (readerWord laws rd M)) (readerWord laws rd Rw) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_otensor hΘL hΘM) (obimod_oid laws _),
      otensor_ocomp_obimod laws _ _ _ _ hΘL hΘM, ocomp_oid_left laws _ hΘL.1, readerWord_idem_of laws hrb hri M,
      ocomp_oid_left laws _ hΘR.1]
  have hΘY : ocomp laws (otensor laws (otensor laws (readerWord laws rd Lw) (readerWord laws rd M))
      (readerWord laws rd Rw)) (otensor laws (otensor laws (oid laws (Lw.map base)) (readerWord laws rd M))
        (oid laws (Rw.map base))) =
      otensor laws (otensor laws (readerWord laws rd Lw) (readerWord laws rd M)) (readerWord laws rd Rw) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ hY hΘR, otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) hΘM,
      ocomp_oid_right, readerWord_idem_of laws hrb hri M, ocomp_oid_right]
  have hYG : ocomp laws (otensor laws (otensor laws (oid laws (Lw.map base)) (readerWord laws rd M))
      (oid laws (Rw.map base))) G = G := by
    calc _ = ocomp laws (otensor laws (otensor laws (oid laws (Lw.map base)) (readerWord laws rd M))
          (oid laws (Rw.map base))) (ocomp laws (otensor laws (otensor laws (readerWord laws rd Lw)
            (readerWord laws rd M)) (readerWord laws rd Rw)) G) := by rw [hΘG]
      _ = G := by rw [ocomp_assoc, hYΘ, hΘG]
  have hGY : ocomp laws G (otensor laws (otensor laws (oid laws (Lw.map base)) (readerWord laws rd M))
      (oid laws (Rw.map base))) = G := by
    calc _ = ocomp laws (ocomp laws G (otensor laws (otensor laws (readerWord laws rd Lw)
          (readerWord laws rd M)) (readerWord laws rd Rw))) (otensor laws (otensor laws (oid laws (Lw.map base))
            (readerWord laws rd M)) (oid laws (Rw.map base))) := by rw [hGΘ]
      _ = G := by rw [← ocomp_assoc, hΘY, hGΘ]
  -- the cut by `k` after `L` is the cut by `e`: `Θ_L k = e Θ_L`
  have hk := obimod_ocut k.2.1.1 (obimod_oid laws (M.map base))
  have hYk : R.OBimod laws (otensor laws (oid laws (Lw.map base)) (ocut R k.1 (oid laws (M.map base)))) :=
    obimod_otensor (obimod_oid laws _) hk
  have hkΘ : ocomp laws (otensor laws (otensor laws (oid laws (Lw.map base)) (ocut R k.1 (oid laws (M.map base))))
      (oid laws (Rw.map base))) (otensor laws (otensor laws (readerWord laws rd Lw) (readerWord laws rd M))
        (readerWord laws rd Rw)) =
      ocut R e.1 (otensor laws (otensor laws (readerWord laws rd Lw) (readerWord laws rd M))
        (readerWord laws rd Rw)) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_otensor hΘL hΘM) (obimod_oid laws _),
      otensor_ocomp_obimod laws _ _ _ _ hΘL hk, ocomp_oid_left laws _ hΘL.1, ← ocut_ocomp,
      ocomp_oid_left laws _ hΘM.1, ocomp_oid_left laws _ hΘR.1,
      ← otensor_rcut_left laws k.2.1.1 _ _ hΘM.1, ← W.trm_some rd e Lw k htr,
      otensor_ocut_left laws e.2.1.1, otensor_ocut_left laws e.2.1.1]
  have hkG : ocomp laws (otensor laws (otensor laws (oid laws (Lw.map base)) (ocut R k.1 (oid laws (M.map base))))
      (oid laws (Rw.map base))) G = G := by
    calc _ = ocomp laws (otensor laws (otensor laws (oid laws (Lw.map base)) (ocut R k.1 (oid laws (M.map base))))
          (oid laws (Rw.map base))) (ocomp laws (otensor laws (otensor laws (readerWord laws rd Lw)
            (readerWord laws rd M)) (readerWord laws rd Rw)) G) := by rw [hΘG]
      _ = ocut R e.1 (ocomp laws (otensor laws (otensor laws (readerWord laws rd Lw) (readerWord laws rd M))
            (readerWord laws rd Rw)) G) := by rw [ocomp_assoc, hkΘ, ocut_ocomp]
      _ = G := by rw [hΘG, hGe]
  -- the closure: passed by every whole type, absorbing `Θ_M`, cut by `k`
  have hH := obimod_rTrace laws (Lw.map base ++ M.map base) (Rw.map base) hG
  have hCb := obimod_lTrC laws (Lw.map base) (M.map base) hH
  have hCp : ∀ t, W.PassesMap t (lTrC laws (Lw.map base) (M.map base)
      (rTrace laws (Lw.map base ++ M.map base) (Rw.map base) G)) := fun t =>
    passes_lTrC hW t _ _ hH (passes_rTrace hW t _ _ hG (pG t))
  have hCΘ : ocomp laws (readerWord laws rd M) (ocomp laws (lTrC laws (Lw.map base) (M.map base)
      (rTrace laws (Lw.map base ++ M.map base) (Rw.map base) G)) (readerWord laws rd M)) =
      lTrC laws (Lw.map base) (M.map base) (rTrace laws (Lw.map base ++ M.map base) (Rw.map base) G) := by
    rw [lTrC_ocomp laws _ _ _ hΘM _ hH, rTrace_ocomp laws _ _ _ hY, hGY, ocomp_lTrC laws _ _ _ hΘM,
      ocomp_rTrace laws _ _ _ hY _ hG, hYG]
  have hCk : ocut R k.1 (lTrC laws (Lw.map base) (M.map base)
      (rTrace laws (Lw.map base ++ M.map base) (Rw.map base) G)) =
      lTrC laws (Lw.map base) (M.map base) (rTrace laws (Lw.map base ++ M.map base) (Rw.map base) G) := by
    have e1 : ocut R k.1 (lTrC laws (Lw.map base) (M.map base)
        (rTrace laws (Lw.map base ++ M.map base) (Rw.map base) G)) =
        ocomp laws (ocut R k.1 (oid laws (M.map base))) (lTrC laws (Lw.map base) (M.map base)
          (rTrace laws (Lw.map base ++ M.map base) (Rw.map base) G)) := by
      rw [← ocut_ocomp, ocomp_oid_left laws _ hCb.1]
    rw [e1, ocomp_lTrC laws _ _ _ hk, ocomp_rTrace laws _ _ _ hYk _ hG, hkG]
  -- the neutral state at `k`
  have hbend := neutralMap_bend hW hC M hCb hCp
  refine ⟨ocut R k.1 (W.bend Ch M (lTrC laws (Lw.map base) (M.map base)
    (rTrace laws (Lw.map base ++ M.map base) (Rw.map base) G))),
    ⟨neutralMap_ocut hW k.2.1 hbend, (ocut_ocut laws k.1 k.1 _).trans
      (congrArg (fun z => ocut R z (W.bend Ch M (lTrC laws (Lw.map base) (M.map base)
        (rTrace laws (Lw.map base ++ M.map base) (Rw.map base) G)))) k.2.2.2.1)⟩, ?_⟩
  have hact : W.act Ch M (ocut R k.1 (W.bend Ch M (lTrC laws (Lw.map base) (M.map base)
      (rTrace laws (Lw.map base ++ M.map base) (Rw.map base) G)))) =
      lTrC laws (Lw.map base) (M.map base) (rTrace laws (Lw.map base ++ M.map base) (Rw.map base) G) := by
    rw [act_ocut hW hC M k.2.1.1, act_bend hW hC hR hrb snake M hCb, hCΘ, hCk]
  have hfin := capsAround_sandwich_atUnit laws (Lw.map base) (M.map base) (Rw.map base) G hG
  rw [hact, hCk, hAe, ← hfin, ← hGdef, atUnit_ocast]
  rfl

end WholeLifts

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
