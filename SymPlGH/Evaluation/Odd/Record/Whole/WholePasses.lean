module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeCables

@[expose] public section

attribute [local simp] Function.swap

/-!
# The whole types pass the maps between physical words

Lemma 15.16 (the passages of the whole types through the physical words; the projection rule for
the readers on targets), Lemma 15.17 (the passages respect the cups of the letters).

A whole type passes a map between physical words (`WholeLifts.PassesMap`) when its passages through the source and the
target intertwine the map. This is kept by composition, tensor products, casts and adjoints, and holds for the
readers, the passages of the other whole types through a letter (the mixed braid), the cups of the letters and the
charts of the pieces. On a map between words of whole types, compressed by their range projections, it is the
neutrality `s_{t,X'} (1 ⊗ f) = (f ⊗ 1) s_{t,X}` (`WholeLifts.cross_iff_passes`), through the crossing as the passage
on the ranges (`WholeLifts.crossT_eq_pass`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open Matrix

namespace RecordDatum

namespace WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}

variable (W) in
/-- **A whole type passes a map between physical words**: `r_{t,w'} (1 ⊗ g) = (g ⊗ 1) r_{t,w}` on the range of the
type. -/
def PassesMap (t : W.T) {w w' : List (Fin R.letters)} (g : R.OMap w w') : Prop :=
  ocomp laws (W.passPhys t w') (otensor laws (W.proj t) g) = ocomp laws (otensor laws g (W.proj t)) (W.passPhys t w)

/-- Passing a type is preserved by transport. -/
theorem passes_ocast {t : W.T} {w w' w₁ w₁' : List (Fin R.letters)} (hu : w = w₁) (hv : w' = w₁')
    {g : R.OMap w w'} (pg : W.PassesMap t g) : W.PassesMap t (ocast R hu hv g) := by
  subst hu hv
  exact pg

variable (hW : W.Laws)
include hW

/-- Passing a type is preserved by composition. -/
theorem passes_ocomp {t : W.T} {u v w : List (Fin R.letters)} {g : R.OMap v w} {f : R.OMap u v}
    (hg : R.OBimod laws g) (hf : R.OBimod laws f) (pg : W.PassesMap t g) (pf : W.PassesMap t f) :
    W.PassesMap t (ocomp laws g f) := by
  unfold PassesMap at *
  rw [otensor_proj_ocomp hW t g f hg, ocomp_assoc, pg, ← ocomp_assoc, pf, ocomp_assoc,
    ← otensor_ocomp_proj hW t g f hf]

/-- The identity passes every type. -/
theorem passes_oid (t : W.T) (w : List (Fin R.letters)) : W.PassesMap t (oid laws w) := by
  unfold PassesMap
  rw [passPhys_proj hW, passPhys_range hW]

/-- Passing a type is preserved by the adjoint. -/
theorem passes_oadj {t : W.T} {w w' : List (Fin R.letters)} {g : R.OMap w w'} (hg : R.OBimod laws g)
    (pg : W.PassesMap t g) : W.PassesMap t (oadj laws g) := by
  unfold PassesMap at *
  have hP := hW.obimod_proj t
  have hga := obimod_oadj laws hg
  have ha : ocomp laws (otensor laws (W.proj t) (oadj laws g)) (oadj laws (W.passPhys t w')) =
      ocomp laws (oadj laws (W.passPhys t w)) (otensor laws (oadj laws g) (W.proj t)) := by
    have h := congrArg (oadj laws) pg
    rwa [oadj_ocomp, oadj_ocomp, oadj_otensor laws _ _ hP.2.2 hg.2.1, oadj_otensor laws _ _ hg.2.2 hP.2.1,
      hW.proj_adj] at h
  have e1 : ocomp laws (otensor laws (W.proj t) (oadj laws g)) (otensor laws (W.proj t) (oid laws w')) =
      otensor laws (W.proj t) (oadj laws g) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ hP hga, hW.proj_idem, ocomp_oid_right]
  calc ocomp laws (W.passPhys t w) (otensor laws (W.proj t) (oadj laws g))
      = ocomp laws (W.passPhys t w) (ocomp laws (otensor laws (W.proj t) (oadj laws g))
          (ocomp laws (oadj laws (W.passPhys t w')) (W.passPhys t w'))) := by
        rw [(passPhys_unitary hW t w').1, e1]
    _ = ocomp laws (ocomp laws (W.passPhys t w) (ocomp laws (otensor laws (W.proj t) (oadj laws g))
          (oadj laws (W.passPhys t w')))) (W.passPhys t w') := by
        rw [ocomp_assoc laws (otensor laws (W.proj t) (oadj laws g)) (oadj laws (W.passPhys t w')) (W.passPhys t w'),
          ocomp_assoc laws (W.passPhys t w) (ocomp laws (otensor laws (W.proj t) (oadj laws g))
            (oadj laws (W.passPhys t w'))) (W.passPhys t w')]
    _ = ocomp laws (ocomp laws (W.passPhys t w) (ocomp laws (oadj laws (W.passPhys t w))
          (otensor laws (oadj laws g) (W.proj t)))) (W.passPhys t w') := by rw [ha]
    _ = ocomp laws (otensor laws (oadj laws g) (W.proj t)) (W.passPhys t w') := by
        rw [ocomp_assoc laws (W.passPhys t w) (oadj laws (W.passPhys t w)) (otensor laws (oadj laws g) (W.proj t)),
          (passPhys_unitary hW t w).2, otensor_ocomp_obimod laws _ _ _ _ hga hP, ocomp_oid_left laws _ hga.1,
          hW.proj_idem]

omit hW in
/-- Every reader passes every type. -/
theorem passes_reader {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base} (hW : W.Laws)
    (hR : W.ReaderLaws rd) (t : W.T) (a : Fin p) : W.PassesMap t (rd a) := by
  have e : W.passPhys t [base a] = W.pass t (base a) := eq_of_heq (heq_passPhys_single hW t (base a))
  unfold PassesMap
  rw [e]
  exact hR.pass_reader t a

/-- Every passage passes every type. -/
theorem passes_pass (s t : W.T) (c : Fin R.letters) : W.PassesMap s (W.pass t c) := by
  unfold PassesMap
  have e1 : otensor laws (W.proj s) (W.pass t c) = ocomp laws (otensor laws (W.proj s) (oid laws ([c] ++ W.word t)))
      (otensor laws (oid laws (W.word s)) (W.pass t c)) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _), ocomp_oid_right,
      ocomp_oid_left laws _ (hW.obimod_pass t c).1]
  have e2 : otensor laws (W.pass t c) (W.proj s) = ocomp laws (otensor laws (W.pass t c) (oid laws (W.word s)))
      (otensor laws (oid laws (W.word t ++ [c])) (W.proj s)) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _), ocomp_oid_right,
      ocomp_oid_left laws _ (hW.obimod_proj s).1]
  rw [e1, e2, ocomp_assoc, passPhys_proj hW, hW.pass_natural_pass, ← ocomp_assoc, passPhys_range hW]

/-- Every cup passes every type. -/
theorem passes_ocup (t : W.T) (c : Fin R.letters) : W.PassesMap t (ocup laws c) := by
  unfold PassesMap
  have hP := hW.obimod_proj t
  have hcup : R.OBimod laws (ocup laws c) := obimod_ocup laws c
  have e1 : otensor laws (W.proj t) (ocup laws c) = ocomp laws (otensor laws (oid laws (W.word t)) (ocup laws c))
      (otensor laws (W.proj t) (oid laws [])) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ hP hcup, ocomp_oid_left laws _ hP.1, ocomp_oid_right]
  rw [e1, ocomp_assoc, hW.pass_cup]
  apply eq_of_heq
  have e2 : HEq (otensor laws (W.proj t) (oid laws [])) (W.proj t) := by
    rw [otensor_oid_nil laws _ hP.1]
    exact heq_ocast _ _ _
  exact (heq_ocomp (List.append_nil _) (by simp) rfl (heq_ocast _ _ _) e2).trans
    (heq_ocomp (List.append_nil _).symm rfl rfl HEq.rfl (W.heq_passPhys_nil t).symm)

/-- Passing a type is preserved by tensor products. -/
theorem passes_otensor {t : W.T} {w₁ w₁' w₂ w₂' : List (Fin R.letters)} {g : R.OMap w₁ w₁'} {h : R.OMap w₂ w₂'}
    (hg : R.OBimod laws g) (hh : R.OBimod laws h) (pg : W.PassesMap t g) (ph : W.PassesMap t h) :
    W.PassesMap t (otensor laws g h) := by
  unfold PassesMap at *
  have hP := hW.obimod_proj t
  have hp1 := obimod_passPhys hW t w₁
  have hp2' := obimod_passPhys hW t w₂'
  have eR : HEq (ocomp laws (otensor laws (otensor laws g h) (W.proj t)) (W.passPhys t (w₁ ++ w₂)))
      (ocomp laws (otensor laws g (otensor laws h (W.proj t)))
        (ocomp laws (otensor laws (oid laws w₁) (W.passPhys t w₂))
          (ocast R (List.append_assoc (W.word t) w₁ w₂) (List.append_assoc w₁ (W.word t) w₂)
            (otensor laws (W.passPhys t w₁) (oid laws w₂))))) :=
    heq_ocomp rfl (List.append_assoc _ _ _) (List.append_assoc _ _ _) (heq_otensor_assoc _ _ _)
      (heq_passPhys_append hW t w₁ w₂)
  have e1 : ocomp laws (otensor laws (W.passPhys t w₁') (oid laws w₂')) (otensor laws (otensor laws (W.proj t) g) h) =
      ocomp laws (otensor laws (otensor laws g (W.proj t)) h) (otensor laws (W.passPhys t w₁) (oid laws w₂)) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_otensor hP hg) (obimod_oid laws _), pg, ocomp_oid_left laws _ hh.1,
      otensor_ocomp_obimod laws _ _ _ _ hp1 hh, ocomp_oid_right]
  have eI : HEq (ocomp laws (ocast R (List.append_assoc (W.word t) w₁' w₂') (List.append_assoc w₁' (W.word t) w₂')
        (otensor laws (W.passPhys t w₁') (oid laws w₂'))) (otensor laws (W.proj t) (otensor laws g h)))
      (ocomp laws (otensor laws g (otensor laws (W.proj t) h))
        (ocast R (List.append_assoc (W.word t) w₁ w₂) (List.append_assoc w₁ (W.word t) w₂)
          (otensor laws (W.passPhys t w₁) (oid laws w₂)))) := by
    refine (heq_ocomp (List.append_assoc _ _ _).symm (List.append_assoc _ _ _).symm (List.append_assoc _ _ _).symm
      (heq_ocast _ _ _) (heq_otensor_assoc _ _ _).symm).trans ?_
    rw [e1]
    exact heq_ocomp (List.append_assoc _ _ _) (List.append_assoc _ _ _) (List.append_assoc _ _ _)
      (heq_otensor_assoc _ _ _) (heq_ocast _ _ _).symm
  have eO : ocomp laws (otensor laws (oid laws w₁') (W.passPhys t w₂')) (otensor laws g (otensor laws (W.proj t) h)) =
      ocomp laws (otensor laws g (otensor laws h (W.proj t))) (otensor laws (oid laws w₁) (W.passPhys t w₂)) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ hg hp2', ocomp_oid_left laws _ hg.1, ph,
      otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_otensor hh hP), ocomp_oid_right]
  apply eq_of_heq
  refine (heq_ocomp rfl rfl (List.append_assoc _ _ _) (heq_passPhys_append hW t w₁' w₂') HEq.rfl).trans ?_
  rw [← ocomp_assoc]
  refine (heq_ocomp rfl rfl rfl HEq.rfl eI).trans ?_
  rw [ocomp_assoc, eO, ← ocomp_assoc]
  exact eR.symm

/-- Every word passage passes every type. -/
theorem passes_passWord (s : W.T) (c : Fin R.letters) : ∀ U : List W.T, W.PassesMap s (W.passWord c U)
  | [] => passes_ocast _ _ (passes_oid hW s [c])
  | t :: U => passes_ocast _ _ (passes_ocomp hW (obimod_otensor (hW.obimod_pass t c) (obimod_oid laws _))
      (obimod_ocast _ _ (obimod_otensor (obimod_oid laws _) (obimod_passWord hW c U)))
      (passes_otensor hW (hW.obimod_pass t c) (obimod_oid laws _) (passes_pass hW s t c) (passes_oid hW s _))
      (passes_ocast _ _ (passes_otensor hW (obimod_oid laws _) (obimod_passWord hW c U) (passes_oid hW s _)
        (passes_passWord s c U))))

omit hW in
/-- Every reader passage passes every type. -/
theorem passes_rpass {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base} (hW : W.Laws)
    (hR : W.ReaderLaws rd) (hrd : ∀ a, R.OBimod laws (rd a)) (s : W.T) (a : Fin p) (U : List W.T) :
    W.PassesMap s (W.rpass rd a U) :=
  passes_ocomp hW (obimod_otensor (hrd a) (obimod_oid laws _)) (obimod_passWord hW _ U)
    (passes_otensor hW (hrd a) (obimod_oid laws _) (passes_reader hW hR s a) (passes_oid hW s _))
    (passes_passWord hW s _ U)

omit hW in
/-- Every chart passes every type. -/
theorem passes_chart {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base} (hW : W.Laws)
    {Ch : W.LocalCharts rd} (hCh : Ch.Laws) (s : W.T) (a : Fin p) : W.PassesMap s (Ch.chart a) := by
  unfold PassesMap
  have hc := hCh.obimod_chart a
  have e1 : otensor laws (W.proj s) (Ch.chart a) = ocomp laws (otensor laws (oid laws (W.word s)) (Ch.chart a))
      (otensor laws (W.proj s) (oid laws (W.word (Ch.ty a)))) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ (hW.obimod_proj s) hc, ocomp_oid_left laws _ (hW.obimod_proj s).1,
      ocomp_oid_right]
  have e2 : otensor laws (Ch.chart a) (W.proj s) = ocomp laws (otensor laws (Ch.chart a) (oid laws (W.word s)))
      (otensor laws (oid laws (W.word (Ch.ty a))) (W.proj s)) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _), ocomp_oid_right,
      ocomp_oid_left laws _ (hW.obimod_proj s).1]
  rw [e1, ocomp_assoc, hCh.chart_pass a s, ← ocomp_assoc, cross_proj_left hW, cross_eq_pass' hW, ocomp_assoc,
    otensor_ocomp_obimod laws _ _ _ _ (hW.obimod_proj _) (obimod_oid laws _), hCh.chart_proj, ocomp_oid_right, e2,
    ← ocomp_assoc, passPhys_range hW]

/-- Every type projection passes every type. -/
theorem passes_proj (s t : W.T) : W.PassesMap s (W.proj t) := by
  unfold PassesMap
  have e : otensor laws (W.proj t) (W.proj s) = ocomp laws (otensor laws (W.proj t) (oid laws (W.word s)))
      (otensor laws (oid laws (W.word t)) (W.proj s)) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _), ocomp_oid_right,
      ocomp_oid_left laws _ (hW.obimod_proj s).1]
  rw [passPhys_proj_both hW, e, ← ocomp_assoc, passPhys_range hW]

/-- Every word projection passes every type. -/
theorem passes_projWord (s : W.T) : ∀ U : List W.T, W.PassesMap s (W.projWord U)
  | [] => passes_oid hW s []
  | t :: U => passes_ocast _ _ (passes_otensor hW (hW.obimod_proj t) (obimod_projWord hW U) (passes_proj hW s t)
      (passes_projWord s U))

/-- **The crossing with a word is the passage through its ambient word, on the ranges.** -/
theorem crossT_eq_pass (t : W.T) : ∀ U : List W.T,
    W.crossT t U = ocomp laws (W.passPhys t (W.wword U)) (otensor laws (W.proj t) (W.projWord U))
  | [] => by
    apply eq_of_heq
    have e1 : HEq (otensor laws (W.proj t) (W.projWord [])) (W.proj t) := by
      show HEq (otensor laws (W.proj t) (oid laws [])) (W.proj t)
      rw [otensor_oid_nil laws _ (hW.obimod_proj t).1]
      exact heq_ocast _ _ _
    refine (heq_ocast _ _ _).trans (HEq.trans ?_ (heq_ocomp (List.append_nil _).symm (List.append_nil _).symm rfl
      (W.heq_passPhys_nil t).symm e1.symm))
    exact heq_of_eq (hW.proj_idem t).symm
  | t' :: U => by
    have ih := crossT_eq_pass t U
    have hP := hW.obimod_proj t
    have hPU := obimod_projWord hW U
    have h1 : HEq (W.crossT t (t' :: U)) (ocomp laws (otensor laws (oid laws (W.word t'))
        (ocomp laws (W.passPhys t (W.wword U)) (otensor laws (W.proj t) (W.projWord U)))) (W.crossHead t t' U)) := by
      rw [crossT_cons, ih]
      exact heq_ocast _ _ _
    have h2 : ocomp laws (otensor laws (oid laws (W.word t'))
        (ocomp laws (W.passPhys t (W.wword U)) (otensor laws (W.proj t) (W.projWord U)))) (W.crossHead t t' U) =
        ocomp laws (otensor laws (oid laws (W.word t')) (W.passPhys t (W.wword U)))
          (ocomp laws (otensor laws (oid laws (W.word t')) (otensor laws (W.proj t) (W.projWord U)))
            (W.crossHead t t' U)) := by
      rw [otensor_oid_ocomp _ _ _ (obimod_passPhys hW t _), ← ocomp_assoc]
    have h3 : HEq (ocomp laws (otensor laws (oid laws (W.word t')) (otensor laws (W.proj t) (W.projWord U)))
        (W.crossHead t t' U))
        (ocomp laws (ocast R (List.append_assoc (W.word t) (W.word t') (W.wword U))
          (List.append_assoc (W.word t') (W.word t) (W.wword U))
          (otensor laws (W.passPhys t (W.word t')) (oid laws (W.wword U))))
          (otensor laws (W.proj t) (otensor laws (W.proj t') (W.projWord U)))) := by
      have e : ocomp laws (otensor laws (otensor laws (oid laws (W.word t')) (W.proj t)) (W.projWord U))
          (otensor laws (W.cross t t') (oid laws (W.wword U))) =
          ocomp laws (otensor laws (W.passPhys t (W.word t')) (oid laws (W.wword U)))
            (otensor laws (otensor laws (W.proj t) (W.proj t')) (W.projWord U)) := by
        rw [otensor_ocomp_obimod laws _ _ _ _ (hW.obimod_cross t t') hPU, proj_right_cross hW, ocomp_oid_right,
          otensor_ocomp_obimod laws _ _ _ _ (obimod_otensor hP (hW.obimod_proj t')) (obimod_oid laws _),
          ocomp_oid_left laws _ hPU.1,
          cross_eq_pass hW]
      refine (heq_ocomp (List.append_assoc _ _ _).symm (List.append_assoc _ _ _).symm (List.append_assoc _ _ _).symm
        (heq_otensor_assoc _ _ _).symm (W.heq_crossHead t t' U)).trans ?_
      rw [e]
      exact heq_ocomp (List.append_assoc _ _ _) (List.append_assoc _ _ _) (List.append_assoc _ _ _)
        (heq_ocast _ _ _).symm (heq_otensor_assoc _ _ _)
    apply eq_of_heq
    refine h1.trans ?_
    rw [h2]
    refine (heq_ocomp rfl rfl rfl HEq.rfl h3).trans ?_
    rw [ocomp_assoc]
    refine heq_ocomp (by simp [wword]) (by simp [wword]) (by simp [wword]) (heq_passPhys_append hW t _ _).symm ?_
    exact heq_otensor rfl rfl (by simp [wword]) (by simp [wword]) HEq.rfl (W.heq_projWord_cons t' U).symm

/-- **The crossing form of the neutrality is the passage form**: `s_{t,X'} (1 ⊗ f) = (f ⊗ 1) s_{t,X}` if and only if
`r_{t,X'} (1 ⊗ f) = (f ⊗ 1) r_{t,X}`, for a bimodule map compressed by the range projections. -/
theorem cross_iff_passes {U U' : List W.T} {f : R.OMap (W.wword U) (W.wword U')}
    (hl : ocomp laws (W.projWord U') f = f) (hr : ocomp laws f (W.projWord U) = f) (s : W.T) :
    ocomp laws (W.crossT s U') (otensor laws (W.proj s) f) = ocomp laws (otensor laws f (W.proj s)) (W.crossT s U) ↔
      W.PassesMap s f := by
  have hP := hW.obimod_proj s
  have eL : ocomp laws (W.crossT s U') (otensor laws (W.proj s) f) =
      ocomp laws (W.passPhys s (W.wword U')) (otensor laws (W.proj s) f) := by
    rw [crossT_eq_pass hW, ← ocomp_assoc, otensor_ocomp_obimod laws _ _ _ _ hP (obimod_projWord hW U'),
      hW.proj_idem, hl]
  have eR : ocomp laws (otensor laws f (W.proj s)) (W.crossT s U) =
      ocomp laws (otensor laws f (W.proj s)) (W.passPhys s (W.wword U)) := by
    rw [crossT_eq_pass hW, passes_projWord hW s U, ocomp_assoc,
      otensor_ocomp_obimod laws _ _ _ _ (obimod_projWord hW U) hP, hW.proj_idem, hr]
  unfold PassesMap
  rw [eL, eR]

/-- A neutral map passes every type. -/
theorem passes_of_neutralMap {U U' : List W.T} {f : R.OMap (W.wword U) (W.wword U')} (hf : W.NeutralMap f)
    (s : W.T) : W.PassesMap s f :=
  (cross_iff_passes hW (projWord_ocomp_of_neutral hW hf) (ocomp_projWord_of_neutral hW hf) s).1 (hf.2.2 s)

/-- A bimodule map that absorbs the word projections on both sides and passes every type is
    neutral. -/
theorem neutralMap_of_passes {U U' : List W.T} {f : R.OMap (W.wword U) (W.wword U')} (hf : R.OBimod laws f)
    (hl : ocomp laws (W.projWord U') f = f) (hr : ocomp laws f (W.projWord U) = f) (hp : ∀ s, W.PassesMap s f) :
    W.NeutralMap f :=
  ⟨hf, by rw [hr, hl], fun s => (cross_iff_passes hW hl hr s).2 (hp s)⟩

end WholeLifts

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
