module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeChart
public import SymPlGH.Evaluation.Odd.Record.Whole.WholePasses
public import SymPlGH.Evaluation.Odd.Record.PathAction

@[expose] public section

attribute [local simp] Function.swap

/-!
# The transport through a piece

Lemma 15.17 (the transport through a piece, `h Y = Y k`), Lemma 15.17 (the
operator algebra of a piece: the product chart `P_a m_a = μ_F (P_a ⊗ P_a)`, `P_a u_a = (Θ_a ⊗ 1) cup`, and the action of
the whole letter on the reader, `λ_a = (1 ⊗ cap)(P_a ⊗ 1)`).

The chart of a piece unbent is the action of its whole letter on the reader (`LocalCharts.act`); it is a module for the
product and the unit of the letter, lands in the reader and absorbs it, and every whole type passes it. The conjugate
`r^† (Θ ⊗ f) r` of a map of whole words by the reader passage (`WholeLifts.passConj`) commutes with the action of the
whole letter through the crossings with the words (`LocalCharts.passConj_actWord`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open Matrix

namespace RecordDatum

namespace WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}

/-- Every cap passes every type. -/
theorem passes_ocap (hW : W.Laws) (t : W.T) (c : Fin R.letters) : W.PassesMap t (ocap laws c) := by
  unfold PassesMap
  have hP := hW.obimod_proj t
  have hcap : R.OBimod laws (ocap laws c) := obimod_ocap laws c
  have e1 : otensor laws (ocap laws c) (W.proj t) = ocomp laws (otensor laws (ocap laws c) (oid laws (W.word t)))
      (otensor laws (oid laws [R.dual c, c]) (W.proj t)) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _), ocomp_oid_right,
      ocomp_oid_left laws _ hP.1]
  rw [e1, ← ocomp_assoc, passPhys_range hW, hW.pass_cap]
  apply eq_of_heq
  have e2 : HEq (otensor laws (W.proj t) (oid laws [])) (W.proj t) := by
    rw [otensor_oid_nil laws _ hP.1]
    exact heq_ocast _ _ _
  refine (heq_ocomp rfl rfl (by simp) ((W.heq_passPhys_nil t).trans e2.symm) HEq.rfl).trans ?_
  rw [otensor_ocomp_obimod laws _ _ _ _ hP (obimod_oid laws _), hW.proj_idem, ocomp_oid_left laws _ hcap.1]
  exact (heq_ocast _ _ _).symm

namespace LocalCharts

variable {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base}

variable (Ch : W.LocalCharts rd) in
/-- **The action of the whole letter of a piece on its reader**: the chart unbent, `λ_a = (1 ⊗ cap)(P_a ⊗ 1)`. -/
def act (a : Fin p) : R.OMap (W.word (Ch.ty a) ++ [base a]) [base a] :=
  ocomp laws (otensor laws (oid laws [base a]) (ocap laws (base a)))
    (ocast R (v' := [base a] ++ [R.dual (base a), base a]) rfl (by simp)
      (otensor laws (Ch.chart a) (oid laws [base a])))

variable {Ch : W.LocalCharts rd} (hW : W.Laws) (hCh : Ch.Laws)

omit hW in
include hCh in
/-- Every chart action is a bimodule map. -/
theorem obimod_act (a : Fin p) : R.OBimod laws (Ch.act a) :=
  obimod_ocomp (obimod_otensor (obimod_oid laws _) (obimod_ocap laws _))
    (obimod_ocast _ _ (obimod_otensor (hCh.obimod_chart a) (obimod_oid laws _)))

include hW hCh in
/-- Every chart action passes every type. -/
theorem passes_act (s : W.T) (a : Fin p) : W.PassesMap s (Ch.act a) :=
  passes_ocomp hW (obimod_otensor (obimod_oid laws _) (obimod_ocap laws _))
    (obimod_ocast _ _ (obimod_otensor (hCh.obimod_chart a) (obimod_oid laws _)))
    (passes_otensor hW (obimod_oid laws _) (obimod_ocap laws _) (passes_oid hW s _) (passes_ocap hW s _))
    (passes_ocast _ _ (passes_otensor hW (hCh.obimod_chart a) (obimod_oid laws _) (passes_chart hW hCh s a)
      (passes_oid hW s _)))

include hW hCh in
/-- **The action absorbs the range projection of the letter.** -/
theorem act_proj (a : Fin p) :
    ocomp laws (Ch.act a) (otensor laws (W.proj (Ch.ty a)) (oid laws [base a])) = Ch.act a := by
  rw [act, ← ocomp_assoc, ocomp_ocast_rfl_left, otensor_ocomp_obimod laws _ _ _ _ (hW.obimod_proj _)
    (obimod_oid laws _), hCh.chart_proj, ocomp_oid_right]

include hW hCh in
/-- **The unit of the letter acts as the reader** (Lemma 15.17, the unit law of the chart unbent): `λ (u ⊗ 1) = Θ`.
-/
theorem act_unit (snake : R.Snake) (hrd : ∀ a, R.OBimod laws (rd a)) (a : Fin p) :
    ocomp laws (Ch.act a) (otensor laws (W.unit (Ch.ty a)) (oid laws [base a])) = rd a := by
  rw [act, ← ocomp_assoc, ocomp_ocast_rfl_left, otensor_ocomp_obimod laws _ _ _ _ (hW.obimod_unit _)
    (obimod_oid laws _), hCh.chart_unit, ocomp_oid_right]
  exact unbend_letterBend snake (hrd a)

omit hW in
include hCh in
/-- **The product of `F_a` after the chart is the action** (the snake). -/
theorem pieceMul_chart (a : Fin p) :
    ocomp laws (pieceMul laws (base a)) (otensor laws (Ch.chart a) (oid laws [base a, R.dual (base a)])) =
      ocast R (List.append_assoc _ _ _) rfl (otensor laws (Ch.act a) (oid laws [R.dual (base a)])) := by
  have hc := hCh.obimod_chart a
  have hC : R.OBimod laws (ocast R (v' := [base a] ++ [R.dual (base a), base a]) rfl (by simp)
      (otensor laws (Ch.chart a) (oid laws [base a]))) := obimod_ocast _ _ (obimod_otensor hc (obimod_oid laws _))
  have e1 : HEq (pieceMul laws (base a)) (otensor laws (otensor laws (oid laws [base a]) (ocap laws (base a)))
      (oid laws [R.dual (base a)])) := (heq_ocast _ _ _).trans (heq_otensor_assoc _ _ _).symm
  have e2 : HEq (otensor laws (Ch.chart a) (oid laws [base a, R.dual (base a)]))
      (otensor laws (ocast R (v' := [base a] ++ [R.dual (base a), base a]) rfl (by simp)
        (otensor laws (Ch.chart a) (oid laws [base a]))) (oid laws [R.dual (base a)])) :=
    (heq_otensor_oid_cons (Ch.chart a) (base a) [R.dual (base a)]).trans
      (heq_otensor rfl (by simp) rfl rfl (heq_ocast _ _ _).symm HEq.rfl)
  rw [act]
  apply eq_of_heq
  refine (heq_ocomp (by simp) (by simp) rfl e1 e2).trans ?_
  refine (heq_of_eq (otensor_ocomp_oid _ _ _ hC).symm).trans ?_
  exact (heq_ocast _ _ _).symm

include hW hCh in
/-- **The action is a module for the product of the letter** (Lemma 15.17, the product law of the chart unbent):
`λ (m ⊗ 1) = λ (1 ⊗ λ)`. -/
theorem act_mul (a : Fin p) :
    ocomp laws (Ch.act a) (otensor laws (W.mul (Ch.ty a)) (oid laws [base a])) =
      ocomp laws (Ch.act a) (ocast R (List.append_assoc _ _ _).symm rfl
        (otensor laws (oid laws (W.word (Ch.ty a))) (Ch.act a))) := by
  have hc := hCh.obimod_chart a
  have hcap : R.OBimod laws (ocap laws (base a)) := obimod_ocap laws _
  have hact := obimod_act hCh a
  have hPP : otensor laws (Ch.chart a) (Ch.chart a) = ocomp laws (otensor laws (Ch.chart a)
      (oid laws [base a, R.dual (base a)])) (otensor laws (oid laws (W.word (Ch.ty a))) (Ch.chart a)) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _), ocomp_oid_right,
      ocomp_oid_left laws _ hc.1]
  have hK : ocomp laws (Ch.chart a) (W.mul (Ch.ty a)) = ocomp laws (ocast R (List.append_assoc _ _ _) rfl
      (otensor laws (Ch.act a) (oid laws [R.dual (base a)]))) (otensor laws (oid laws (W.word (Ch.ty a))) (Ch.chart a))
      := by
    rw [hCh.chart_mul, hPP, ocomp_assoc, pieceMul_chart hCh a]
  have hL1 : ocomp laws (Ch.act a) (otensor laws (W.mul (Ch.ty a)) (oid laws [base a])) =
      ocomp laws (otensor laws (oid laws [base a]) (ocap laws (base a)))
        (ocast R (v' := [base a] ++ [R.dual (base a), base a]) rfl (by simp)
          (otensor laws (ocomp laws (Ch.chart a) (W.mul (Ch.ty a))) (oid laws [base a]))) := by
    rw [act, ← ocomp_assoc, ocomp_ocast_rfl_left, otensor_ocomp_obimod laws _ _ _ _ (hW.obimod_mul _)
      (obimod_oid laws _), ocomp_oid_right]
  -- the action followed by the cap, in two bracketings
  have eX : HEq (ocomp laws (otensor laws (oid laws [base a]) (ocap laws (base a)))
        ((otensor laws (ocast R (List.append_assoc _ _ _) rfl (otensor laws (Ch.act a) (oid laws [R.dual (base a)])))
          (oid laws [base a]) : R.OMap _ (([base a] ++ [R.dual (base a)]) ++ [base a]))))
      (otensor laws (Ch.act a) (ocap laws (base a))) := by
    have e1 : HEq (otensor laws (ocast R (List.append_assoc _ _ _) rfl (otensor laws (Ch.act a)
        (oid laws [R.dual (base a)]))) (oid laws [base a]))
        (otensor laws (Ch.act a) (oid laws [R.dual (base a), base a])) :=
      (heq_otensor (List.append_assoc _ _ _).symm rfl rfl rfl (heq_ocast _ _ _) HEq.rfl).trans
        ((heq_otensor_assoc _ _ _).trans (heq_of_eq (congrArg (otensor laws (Ch.act a))
          (otensor_oid_oid laws [R.dual (base a)] [base a]))))
    refine (heq_ocomp (by simp) rfl rfl HEq.rfl e1).trans ?_
    rw [otensor_ocomp_obimod laws _ _ _ _ hact hcap, ocomp_oid_left laws _ hact.1, ocomp_oid_right]
  have eY : HEq (ocomp laws (Ch.act a) (otensor laws (oid laws (W.word (Ch.ty a)))
        (otensor laws (oid laws [base a]) (ocap laws (base a)))))
      (otensor laws (Ch.act a) (ocap laws (base a))) := by
    have e1 : HEq (otensor laws (oid laws (W.word (Ch.ty a))) (otensor laws (oid laws [base a]) (ocap laws (base a))))
        (otensor laws (oid laws (W.word (Ch.ty a) ++ [base a])) (ocap laws (base a))) :=
      (heq_otensor_assoc _ _ _).symm.trans (heq_of_eq (congrArg (fun F => otensor laws F (ocap laws (base a)))
        (otensor_oid_oid laws (W.word (Ch.ty a)) [base a])))
    have e2 : HEq (Ch.act a) (otensor laws (Ch.act a) (oid laws [])) := by
      rw [otensor_oid_nil laws _ hact.1]
      exact (heq_ocast _ _ _).symm
    refine (heq_ocomp (by simp) (by simp) (by simp) e2 e1).trans ?_
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _), ocomp_oid_right,
      ocomp_oid_left laws _ hcap.1]
  have eM : HEq (otensor laws (otensor laws (oid laws (W.word (Ch.ty a))) (Ch.chart a)) (oid laws [base a]))
      (otensor laws (oid laws (W.word (Ch.ty a))) (ocast R (v' := [base a] ++ [R.dual (base a), base a]) rfl
        (by simp) (otensor laws (Ch.chart a) (oid laws [base a])))) :=
    (heq_otensor_assoc _ _ _).trans (heq_otensor rfl rfl (by simp) (by simp) HEq.rfl (heq_ocast _ _ _).symm)
  apply eq_of_heq
  rw [hL1, hK]
  refine (heq_ocomp rfl rfl rfl HEq.rfl (heq_ocast _ _ _)).trans ?_
  rw [otensor_ocomp_oid _ _ _ (obimod_otensor (obimod_oid laws _) hc)]
  refine (heq_of_eq (ocomp_assoc laws _ _ _)).trans ?_
  refine (heq_ocomp (by simp) (by simp) rfl (eX.trans eY.symm) eM).trans ?_
  rw [← ocomp_assoc, ← otensor_oid_ocomp _ _ _ (obimod_otensor (obimod_oid laws _) hcap)]
  exact heq_ocomp (List.append_assoc _ _ _).symm rfl rfl HEq.rfl (heq_ocast _ _ _).symm

/-- The product after the identity beside the unit equals the product after the projection beside
    the unit. -/
theorem mul_oid_unit (hW : W.Laws) (t : W.T) :
    ocomp laws (W.mul t) (otensor laws (oid laws (W.word t)) (W.unit t)) = ocomp laws (W.mul t)
      (otensor laws (W.proj t) (W.unit t)) := by
  conv_lhs => rw [← hW.mul_proj t]
  rw [← ocomp_assoc, otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (hW.obimod_proj t), ocomp_oid_right,
    hW.proj_unit]

/-- The product after the unit beside the identity is the projection. -/
theorem mul_unit_oid (hW : W.Laws) (t : W.T) :
    ocomp laws (W.mul t) (otensor laws (W.unit t) (oid laws (W.word t))) = W.proj t := by
  conv_lhs => rw [← hW.mul_proj t]
  rw [← ocomp_assoc, otensor_ocomp_obimod laws _ _ _ _ (hW.obimod_unit t) (hW.obimod_proj t), ocomp_oid_right,
    hW.proj_unit, hW.unit_mul]

include hW hCh in
/-- **The action absorbs the reader on its source.** -/
theorem act_reader (snake : R.Snake) (hrd : ∀ a, R.OBimod laws (rd a)) (a : Fin p) :
    ocomp laws (Ch.act a) (otensor laws (oid laws (W.word (Ch.ty a))) (rd a)) = Ch.act a := by
  have hact := obimod_act hCh a
  have h1 : ocomp laws (Ch.act a) (otensor laws (oid laws (W.word (Ch.ty a))) (rd a)) =
      ocomp laws (ocomp laws (Ch.act a) (otensor laws (oid laws (W.word (Ch.ty a))) (Ch.act a)))
        (otensor laws (oid laws (W.word (Ch.ty a))) (otensor laws (W.unit (Ch.ty a)) (oid laws [base a]))) := by
    conv_lhs => rw [← act_unit hW hCh snake hrd a]
    rw [otensor_oid_ocomp _ _ _ hact, ocomp_assoc]
  have h2 : HEq (ocomp laws (Ch.act a) (otensor laws (oid laws (W.word (Ch.ty a))) (Ch.act a)))
      (ocomp laws (Ch.act a) (otensor laws (W.mul (Ch.ty a)) (oid laws [base a]))) := by
    rw [act_mul hW hCh a]
    exact heq_ocomp (List.append_assoc _ _ _).symm rfl rfl HEq.rfl (heq_ocast _ _ _).symm
  have e3 : HEq (ocomp laws (W.mul (Ch.ty a)) (otensor laws (W.proj (Ch.ty a)) (W.unit (Ch.ty a))))
      (W.proj (Ch.ty a)) :=
    (heq_ocomp (List.append_nil _) rfl rfl HEq.rfl (heq_ocast _ _ _).symm).trans (heq_of_eq (hW.mul_unit (Ch.ty a)))
  apply eq_of_heq
  rw [h1]
  refine (heq_ocomp (by simp) (by simp) rfl h2 (heq_otensor_assoc _ _ _).symm).trans ?_
  rw [← ocomp_assoc, ← otensor_ocomp_oid _ _ _ (obimod_otensor (obimod_oid laws _) (hW.obimod_unit _)),
    mul_oid_unit hW]
  refine (heq_ocomp (by simp) rfl rfl HEq.rfl (heq_otensor (List.append_nil _) rfl rfl rfl e3 HEq.rfl)).trans ?_
  rw [act_proj hW hCh a]

include hW hCh in
/-- **The action lands in the reader.** -/
theorem reader_act (snake : R.Snake) (hrd : ∀ a, R.OBimod laws (rd a)) (a : Fin p) :
    ocomp laws (rd a) (Ch.act a) = Ch.act a := by
  have hact := obimod_act hCh a
  have hu := hW.obimod_unit (Ch.ty a)
  have r1 : ocomp laws (otensor laws (W.unit (Ch.ty a)) (oid laws [base a])) (otensor laws (oid laws []) (Ch.act a)) =
      otensor laws (W.unit (Ch.ty a)) (Ch.act a) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _), ocomp_oid_right,
      ocomp_oid_left laws _ hact.1]
  have r2 : ocomp laws (otensor laws (oid laws (W.word (Ch.ty a))) (Ch.act a))
      (otensor laws (W.unit (Ch.ty a)) (oid laws (W.word (Ch.ty a) ++ [base a]))) =
      otensor laws (W.unit (Ch.ty a)) (Ch.act a) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ hu hact, ocomp_oid_left laws _ hu.1, ocomp_oid_right]
  have h1 : ocomp laws (otensor laws (W.unit (Ch.ty a)) (oid laws [base a])) (Ch.act a) =
      ocomp laws (otensor laws (oid laws (W.word (Ch.ty a))) (Ch.act a))
        (otensor laws (W.unit (Ch.ty a)) (oid laws (W.word (Ch.ty a) ++ [base a]))) := by
    apply eq_of_heq
    have e1 : HEq (Ch.act a) (otensor laws (oid laws []) (Ch.act a)) := by rw [oid_nil_otensor laws _ hact.1]
    exact (heq_ocomp rfl rfl rfl HEq.rfl e1).trans ((heq_of_eq r1).trans (heq_of_eq r2.symm))
  have h2 : HEq (ocomp laws (Ch.act a) (otensor laws (oid laws (W.word (Ch.ty a))) (Ch.act a)))
      (ocomp laws (Ch.act a) (otensor laws (W.mul (Ch.ty a)) (oid laws [base a]))) := by
    rw [act_mul hW hCh a]
    exact heq_ocomp (List.append_assoc _ _ _).symm rfl rfl HEq.rfl (heq_ocast _ _ _).symm
  have h3 : HEq (otensor laws (W.unit (Ch.ty a)) (oid laws (W.word (Ch.ty a) ++ [base a])))
      (otensor laws (otensor laws (W.unit (Ch.ty a)) (oid laws (W.word (Ch.ty a)))) (oid laws [base a])) := by
    refine HEq.trans ?_ (heq_otensor_assoc _ _ _).symm
    rw [otensor_oid_oid]
  apply eq_of_heq
  refine (heq_ocomp rfl rfl rfl (heq_of_eq (act_unit hW hCh snake hrd a).symm) HEq.rfl).trans ?_
  refine (heq_of_eq (ocomp_assoc laws _ _ _).symm).trans ?_
  rw [h1]
  refine (heq_of_eq (ocomp_assoc laws _ _ _)).trans ?_
  refine (heq_ocomp (by simp) (by simp) rfl h2 h3).trans ?_
  refine (heq_of_eq (ocomp_assoc laws _ _ _).symm).trans ?_
  rw [← otensor_ocomp_oid _ _ _ (obimod_otensor hu (obimod_oid laws _)), mul_unit_oid hW, act_proj hW hCh a]

include hW hCh in
/-- **The single action square** (Lemma 15.16, the passage square of the chart unbent): a whole type passes the
action of the letter through the reader, `r_s (1 ⊗ λ) (s_{A,s} ⊗ 1) = (λ ⊗ 1)(1 ⊗ r_s)`. -/
theorem pass_act_cross (s : W.T) (a : Fin p) :
    ocomp laws (W.pass s (base a)) (ocomp laws (otensor laws (oid laws (W.word s)) (Ch.act a))
      (ocast R (List.append_assoc _ _ _) (List.append_assoc _ _ _)
        (otensor laws (W.cross (Ch.ty a) s) (oid laws [base a])))) =
    ocomp laws (otensor laws (Ch.act a) (oid laws (W.word s)))
      (ocast R rfl (List.append_assoc _ _ _).symm
        (otensor laws (oid laws (W.word (Ch.ty a))) (W.pass s (base a)))) := by
  have hact := obimod_act hCh a
  have hP := hW.obimod_proj s
  have hPt := hW.obimod_proj (Ch.ty a)
  have hpass := hW.obimod_pass s (base a)
  have hps : W.passPhys s [base a] = W.pass s (base a) := eq_of_heq (heq_passPhys_single hW s _)
  have hPA : ocomp laws (W.pass s (base a)) (otensor laws (W.proj s) (Ch.act a)) =
      ocomp laws (otensor laws (Ch.act a) (W.proj s)) (W.passPhys s (W.word (Ch.ty a) ++ [base a])) := by
    have h := passes_act hW hCh s a
    unfold PassesMap at h
    rwa [hps] at h
  -- the crossing lands in the range of the passing type
  have e3 : ocomp laws (otensor laws (oid laws (W.word s)) (Ch.act a))
      (ocast R (List.append_assoc _ _ _) (List.append_assoc _ _ _)
        (otensor laws (W.cross (Ch.ty a) s) (oid laws [base a]))) =
      ocomp laws (otensor laws (W.proj s) (Ch.act a)) (ocast R (List.append_assoc _ _ _) (List.append_assoc _ _ _)
        (otensor laws (W.cross (Ch.ty a) s) (oid laws [base a]))) := by
    have e : otensor laws (W.proj s) (Ch.act a) = ocomp laws (otensor laws (oid laws (W.word s)) (Ch.act a))
        (otensor laws (W.proj s) (oid laws (W.word (Ch.ty a) ++ [base a]))) := by
      rw [otensor_ocomp_obimod laws _ _ _ _ hP hact, ocomp_oid_left laws _ hP.1, ocomp_oid_right]
    have e' : ocomp laws (otensor laws (W.proj s) (oid laws (W.word (Ch.ty a) ++ [base a])))
        (ocast R (List.append_assoc _ _ _) (List.append_assoc _ _ _)
          (otensor laws (W.cross (Ch.ty a) s) (oid laws [base a]))) =
        ocast R (List.append_assoc _ _ _) (List.append_assoc _ _ _)
          (otensor laws (W.cross (Ch.ty a) s) (oid laws [base a])) := by
      apply eq_of_heq
      have e1 : HEq (otensor laws (W.proj s) (oid laws (W.word (Ch.ty a) ++ [base a])))
          (otensor laws (otensor laws (W.proj s) (oid laws (W.word (Ch.ty a)))) (oid laws [base a])) :=
        (heq_otensor rfl rfl rfl rfl HEq.rfl (heq_oid_append _ _)).trans (heq_otensor_assoc _ _ _).symm
      refine (heq_ocomp (List.append_assoc _ _ _).symm (List.append_assoc _ _ _).symm (List.append_assoc _ _ _).symm
        e1 (heq_ocast _ _ _)).trans ?_
      rw [← otensor_ocomp_oid _ _ _ (hW.obimod_cross _ _), proj_left_cross hW]
      exact (heq_ocast _ _ _).symm
    rw [e, ← ocomp_assoc, e']
  -- the passage through the word of the letter after the crossing
  have e5 : HEq (ocomp laws (W.passPhys s (W.word (Ch.ty a) ++ [base a]))
        (ocast R (List.append_assoc _ _ _) (List.append_assoc _ _ _)
          (otensor laws (W.cross (Ch.ty a) s) (oid laws [base a]))))
      (ocast R rfl (List.append_assoc _ _ _).symm (otensor laws (W.proj (Ch.ty a)) (W.pass s (base a)))) := by
    have ec : ocomp laws (W.passPhys s (W.word (Ch.ty a))) (W.cross (Ch.ty a) s) =
        otensor laws (W.proj (Ch.ty a)) (W.proj s) := by
      rw [← proj_cross hW (Ch.ty a) s, ocomp_assoc, ← cross_eq_pass hW, hW.cross_inv]
    refine (heq_ocomp rfl rfl (by simp) (heq_passPhys_append hW s _ _) HEq.rfl).trans ?_
    refine (heq_of_eq (ocomp_assoc laws _ _ _).symm).trans ?_
    have e6 : HEq (ocomp laws (ocast R (List.append_assoc _ _ _) (List.append_assoc _ _ _)
          (otensor laws (W.passPhys s (W.word (Ch.ty a))) (oid laws [base a])))
          (ocast R (List.append_assoc _ _ _) (List.append_assoc _ _ _)
            (otensor laws (W.cross (Ch.ty a) s) (oid laws [base a]))))
        (otensor laws (W.proj (Ch.ty a)) (otensor laws (W.proj s) (oid laws [base a]))) := by
      refine (heq_ocomp (List.append_assoc _ _ _).symm (List.append_assoc _ _ _).symm
        (List.append_assoc _ _ _).symm (heq_ocast _ _ _) (heq_ocast _ _ _)).trans ?_
      rw [← otensor_ocomp_oid _ _ _ (hW.obimod_cross _ _), ec]
      exact heq_otensor_assoc _ _ _
    refine (heq_ocomp rfl rfl rfl HEq.rfl e6).trans ?_
    rw [otensor_ocomp_obimod laws _ _ _ _ hPt (obimod_passPhys hW s _), ocomp_oid_left laws _ hPt.1,
      passPhys_proj hW, hps]
    exact (heq_ocast _ _ _).symm
  -- the range projections on the right side
  have eB : ocomp laws (otensor laws (Ch.act a) (W.proj s))
      (ocast R rfl (List.append_assoc _ _ _).symm (otensor laws (W.proj (Ch.ty a)) (W.pass s (base a)))) =
      ocomp laws (otensor laws (Ch.act a) (oid laws (W.word s)))
        (ocast R rfl (List.append_assoc _ _ _).symm (otensor laws (oid laws (W.word (Ch.ty a))) (W.pass s (base a))))
      := by
    have f1 : otensor laws (W.proj (Ch.ty a)) (W.pass s (base a)) = ocomp laws (otensor laws (W.proj (Ch.ty a))
        (oid laws ([base a] ++ W.word s))) (otensor laws (oid laws (W.word (Ch.ty a))) (W.pass s (base a))) := by
      rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _), ocomp_oid_right,
        ocomp_oid_left laws _ hpass.1]
    have f2 : otensor laws (oid laws (W.word (Ch.ty a))) (W.pass s (base a)) = ocomp laws
        (otensor laws (oid laws (W.word (Ch.ty a))) (otensor laws (oid laws [base a]) (W.proj s)))
        (otensor laws (oid laws (W.word (Ch.ty a))) (W.pass s (base a))) := by
      rw [← otensor_oid_ocomp _ _ _ (obimod_otensor (obimod_oid laws _) hP), pass_range hW]
    have ga : HEq (ocomp laws (otensor laws (Ch.act a) (W.proj s)) (ocast R (v' := (W.word (Ch.ty a) ++ [base a]) ++
        W.word s) rfl (List.append_assoc _ _ _).symm
          (otensor laws (W.proj (Ch.ty a)) (oid laws ([base a] ++ W.word s)))))
        (otensor laws (Ch.act a) (W.proj s)) := by
      have g1 : HEq (ocast R (v' := (W.word (Ch.ty a) ++ [base a]) ++ W.word s) rfl (List.append_assoc _ _ _).symm
          (otensor laws (W.proj (Ch.ty a)) (oid laws ([base a] ++ W.word s))))
          (otensor laws (otensor laws (W.proj (Ch.ty a)) (oid laws [base a])) (oid laws (W.word s))) :=
        (heq_ocast _ _ _).trans ((heq_otensor rfl rfl rfl rfl HEq.rfl (heq_oid_append _ _)).trans
          (heq_otensor_assoc _ _ _).symm)
      refine (heq_ocomp (List.append_assoc _ _ _).symm rfl rfl HEq.rfl g1).trans ?_
      rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_otensor hPt (obimod_oid laws _)) (hW.obimod_proj s),
        act_proj hW hCh a, ocomp_oid_right]
    have gb : HEq (ocomp laws (otensor laws (Ch.act a) (oid laws (W.word s))) (ocast R (v' := (W.word (Ch.ty a) ++
        [base a]) ++ W.word s) rfl (List.append_assoc _ _ _).symm
        (otensor laws (oid laws (W.word (Ch.ty a))) (otensor laws (oid laws [base a]) (W.proj s)))))
        (otensor laws (Ch.act a) (W.proj s)) := by
      have g1 : HEq (ocast R (v' := (W.word (Ch.ty a) ++ [base a]) ++ W.word s) rfl (List.append_assoc _ _ _).symm
          (otensor laws (oid laws (W.word (Ch.ty a))) (otensor laws (oid laws [base a]) (W.proj s))))
          (otensor laws (oid laws (W.word (Ch.ty a) ++ [base a])) (W.proj s)) :=
        (heq_ocast _ _ _).trans ((heq_otensor_assoc _ _ _).symm.trans (heq_of_eq (congrArg
          (fun F => otensor laws F (W.proj s)) (otensor_oid_oid laws (W.word (Ch.ty a)) [base a]))))
      refine (heq_ocomp (List.append_assoc _ _ _).symm rfl rfl HEq.rfl g1).trans ?_
      rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _), ocomp_oid_right,
        ocomp_oid_left laws _ hP.1]
    apply eq_of_heq
    rw [f1]
    conv_rhs => rw [f2]
    rw [← ocomp_ocast_rfl_left, ← ocomp_ocast_rfl_left, ocomp_assoc, ocomp_assoc]
    exact heq_ocomp rfl rfl rfl (ga.trans gb.symm) HEq.rfl
  rw [e3, ocomp_assoc, hPA, ← ocomp_assoc]
  apply eq_of_heq
  refine (heq_ocomp rfl rfl rfl HEq.rfl e5).trans ?_
  exact heq_of_eq eB

include hW hCh in
/-- **The word action square**: the passage of a word of whole types through the letter of a piece passes its action,
`r_X (1 ⊗ λ)(s_{A,X} ⊗ 1) = (λ ⊗ 1)(1 ⊗ r_X)`, by cabling the single squares. -/
theorem passWord_act (a : Fin p) : ∀ U : List W.T,
    ocomp laws (W.passWord (base a) U) (ocomp laws (otensor laws (oid laws (W.wword U)) (Ch.act a))
      (ocast R (List.append_assoc _ _ _) (List.append_assoc _ _ _)
        (otensor laws (W.crossT (Ch.ty a) U) (oid laws [base a])))) =
    ocomp laws (otensor laws (Ch.act a) (oid laws (W.wword U)))
      (ocast R rfl (List.append_assoc _ _ _).symm
        (otensor laws (oid laws (W.word (Ch.ty a))) (W.passWord (base a) U)))
  | [] => by
    have hact := obimod_act hCh a
    have hPt := hW.obimod_proj (Ch.ty a)
    apply eq_of_heq
    have e1 : HEq (otensor laws (oid laws (W.wword [])) (Ch.act a)) (Ch.act a) := by
      show HEq (otensor laws (oid laws []) (Ch.act a)) (Ch.act a)
      rw [oid_nil_otensor laws _ hact.1]
    have e2 : HEq (ocast R (List.append_assoc _ _ _) (List.append_assoc _ _ _)
        (otensor laws (W.crossT (Ch.ty a) []) (oid laws [base a])))
        (otensor laws (W.proj (Ch.ty a)) (oid laws [base a])) :=
      (heq_ocast _ _ _).trans (heq_otensor (by simp [wword]) (by simp [wword]) rfl rfl (heq_ocast _ _ _) HEq.rfl)
    have eL : HEq (ocomp laws (otensor laws (oid laws (W.wword [])) (Ch.act a))
        (ocast R (List.append_assoc _ _ _) (List.append_assoc _ _ _)
          (otensor laws (W.crossT (Ch.ty a) []) (oid laws [base a])))) (Ch.act a) := by
      refine (heq_ocomp (by simp [wword]) (by simp [wword]) rfl e1 e2).trans ?_
      exact heq_of_eq (act_proj hW hCh a)
    refine (heq_ocomp rfl rfl (by simp [wword]) (heq_ocast _ _ _) eL).trans ?_
    refine (heq_of_eq (ocomp_oid_left laws _ hact.1)).trans ?_
    have e3 : HEq (otensor laws (Ch.act a) (oid laws (W.wword []))) (Ch.act a) := by
      show HEq (otensor laws (Ch.act a) (oid laws [])) (Ch.act a)
      rw [otensor_oid_nil laws _ hact.1]
      exact heq_ocast _ _ _
    have e4 : HEq (ocast R rfl (List.append_assoc _ _ _).symm
        (otensor laws (oid laws (W.word (Ch.ty a))) (W.passWord (base a) [])))
        (oid laws (W.word (Ch.ty a) ++ [base a])) := by
      refine (heq_ocast _ _ _).trans ((heq_otensor rfl rfl (by simp [wword]) (by simp [wword]) HEq.rfl
        (heq_ocast _ _ _)).trans ?_)
      rw [otensor_oid_oid]
    refine HEq.trans ?_ (heq_ocomp (by simp [wword]) (by simp [wword]) (by simp [wword]) e3 e4).symm
    exact heq_of_eq (ocomp_oid_right laws _).symm
  | t' :: V => by
    have ih := passWord_act a V
    have sq := pass_act_cross hW hCh t' a
    have hact := obimod_act hCh a
    have hpa := hW.obimod_pass t' (base a)
    have hcr := hW.obimod_cross (Ch.ty a) t'
    have hpwV := obimod_passWord hW (base a) V
    have hcrV := obimod_crossT hW (Ch.ty a) V
    -- the action after the crossing with the joined word: the tail first, then the head crossing
    have hA : HEq (ocomp laws (otensor laws (oid laws (W.wword (t' :: V))) (Ch.act a))
        (ocast R (List.append_assoc _ _ _) (List.append_assoc _ _ _)
          (otensor laws (W.crossT (Ch.ty a) (t' :: V)) (oid laws [base a]))))
        (ocomp laws (otensor laws (oid laws (W.word t')) (ocomp laws (otensor laws (oid laws (W.wword V)) (Ch.act a))
          (ocast R (List.append_assoc _ _ _) (List.append_assoc _ _ _)
            (otensor laws (W.crossT (Ch.ty a) V) (oid laws [base a])))))
          (ocast R (List.append_assoc (W.word (Ch.ty a)) (W.word t') (W.wword V ++ [base a]))
            (List.append_assoc (W.word t') (W.word (Ch.ty a)) (W.wword V ++ [base a]))
            (otensor laws (W.cross (Ch.ty a) t') (oid laws (W.wword V ++ [base a]))))) := by
      have hh : (W.word t' ++ (W.wword V ++ (W.word (Ch.ty a)))) ++ [base a] =
          W.word t' ++ (W.wword V ++ ((W.word (Ch.ty a)) ++ [base a])) := by
        simp
      have e1 : HEq (ocast R (List.append_assoc _ _ _) (List.append_assoc _ _ _)
          (otensor laws (W.crossT (Ch.ty a) (t' :: V)) (oid laws [base a])))
          (ocomp laws (ocast R rfl hh
              (otensor laws (otensor laws (oid laws (W.word t')) (W.crossT (Ch.ty a) V)) (oid laws [base a])))
            (otensor laws (ocast R (u' := (W.word (Ch.ty a)) ++ (W.word t' ++ W.wword V))
              (v' := W.word t' ++ ((W.word (Ch.ty a)) ++ W.wword V)) (by simp) (by simp)
              (otensor laws (W.cross (Ch.ty a) t') (oid laws (W.wword V)))) (oid laws [base a]))) := by
        refine (heq_ocast _ _ _).trans ?_
        refine (heq_otensor (by simp [wword]) (by simp [wword]) rfl rfl (W.heq_crossT_cons _ t' V) HEq.rfl).trans ?_
        refine (heq_of_eq (otensor_ocomp_oid _ _ _ (obimod_ocast _ _ (obimod_otensor hcr (obimod_oid laws _))))).trans
          ?_
        exact heq_ocomp rfl rfl hh (heq_ocast _ _ _).symm HEq.rfl
      have e2 : HEq (otensor laws (oid laws (W.wword (t' :: V))) (Ch.act a))
          (otensor laws (oid laws (W.word t')) (otensor laws (oid laws (W.wword V)) (Ch.act a))) :=
        (heq_otensor (W.wword_cons t' V) (W.wword_cons t' V) rfl rfl
          ((heq_oid (W.wword_cons t' V)).trans (heq_oid_append _ _)) HEq.rfl).trans (heq_otensor_assoc _ _ _)
      have e3 : HEq (ocomp laws (otensor laws (oid laws (W.word t')) (otensor laws (oid laws (W.wword V)) (Ch.act a)))
          (ocast R rfl hh
            (otensor laws (otensor laws (oid laws (W.word t')) (W.crossT (Ch.ty a) V)) (oid laws [base a]))))
          (otensor laws (oid laws (W.word t')) (ocomp laws (otensor laws (oid laws (W.wword V)) (Ch.act a))
            (ocast R (List.append_assoc _ _ _) (List.append_assoc _ _ _)
              (otensor laws (W.crossT (Ch.ty a) V) (oid laws [base a]))))) := by
        rw [otensor_oid_ocomp _ _ _ (obimod_otensor (obimod_oid laws _) hact)]
        exact heq_ocomp (by simp) rfl rfl HEq.rfl ((heq_ocast _ _ _).trans ((heq_otensor_assoc _ _ _).trans
          (heq_otensor rfl rfl (List.append_assoc _ _ _) (List.append_assoc _ _ _) HEq.rfl (heq_ocast _ _ _).symm)))
      have e4 : HEq (otensor laws (ocast R (u' := (W.word (Ch.ty a)) ++ (W.word t' ++ W.wword V))
            (v' := W.word t' ++ ((W.word (Ch.ty a)) ++ W.wword V)) (by simp) (by simp)
            (otensor laws (W.cross (Ch.ty a) t') (oid laws (W.wword V)))) (oid laws [base a]))
          (ocast R (List.append_assoc (W.word (Ch.ty a)) (W.word t') (W.wword V ++ [base a]))
            (List.append_assoc (W.word t') (W.word (Ch.ty a)) (W.wword V ++ [base a]))
            (otensor laws (W.cross (Ch.ty a) t') (oid laws (W.wword V ++ [base a])))) :=
        (heq_otensor (by simp) (by simp) rfl rfl (heq_ocast _ _ _) HEq.rfl).trans ((heq_otensor_assoc _ _ _).trans
          ((heq_otensor rfl rfl rfl rfl HEq.rfl (heq_oid_append _ _).symm).trans (heq_ocast _ _ _).symm))
      refine (heq_ocomp (by simp [wword]) (by simp [wword]) (by simp [wword]) e2 e1).trans ?_
      refine (heq_of_eq (ocomp_assoc laws _ _ _)).trans ?_
      exact heq_ocomp (by simp) (by simp) rfl e3 e4
    -- the swap of the passage of the tail with the head crossing
    have hS2 : HEq (ocomp laws (otensor laws (oid laws (W.word t')) (ocast R rfl (List.append_assoc _ _ _).symm
          (otensor laws (oid laws (W.word (Ch.ty a))) (W.passWord (base a) V))))
          (ocast R (List.append_assoc (W.word (Ch.ty a)) (W.word t') (W.wword V ++ [base a]))
            (List.append_assoc (W.word t') (W.word (Ch.ty a)) (W.wword V ++ [base a]))
            (otensor laws (W.cross (Ch.ty a) t') (oid laws (W.wword V ++ [base a])))))
        (ocomp laws (otensor laws (ocast R (List.append_assoc _ _ _) (List.append_assoc _ _ _)
            (otensor laws (W.cross (Ch.ty a) t') (oid laws [base a]))) (oid laws (W.wword V)))
          (ocast R (u' := ((W.word (Ch.ty a)) ++ W.word t') ++ (W.wword V ++ [base a]))
            (v' := ((W.word (Ch.ty a)) ++ (W.word t' ++ [base a])) ++ W.wword V) rfl (by simp)
            (otensor laws (oid laws ((W.word (Ch.ty a)) ++ W.word t')) (W.passWord (base a) V)))) := by
      have g1 : HEq (otensor laws (oid laws (W.word t')) (ocast R rfl (List.append_assoc _ _ _).symm
          (otensor laws (oid laws (W.word (Ch.ty a))) (W.passWord (base a) V))))
          (otensor laws (oid laws (W.word t' ++ (W.word (Ch.ty a)))) (W.passWord (base a) V)) :=
        (heq_otensor rfl rfl rfl (List.append_assoc _ _ _) HEq.rfl (heq_ocast _ _ _)).trans
          ((heq_otensor_assoc _ _ _).symm.trans (heq_of_eq (congrArg (fun F => otensor laws F (W.passWord (base a) V))
            (otensor_oid_oid laws (W.word t') (W.word (Ch.ty a))))))
      have g2 : HEq (otensor laws (ocast R (List.append_assoc _ _ _) (List.append_assoc _ _ _)
          (otensor laws (W.cross (Ch.ty a) t') (oid laws [base a]))) (oid laws (W.wword V)))
          (otensor laws (W.cross (Ch.ty a) t') (oid laws ([base a] ++ W.wword V))) :=
        (heq_otensor (List.append_assoc _ _ _).symm (List.append_assoc _ _ _).symm rfl rfl (heq_ocast _ _ _)
          HEq.rfl).trans ((heq_otensor_assoc _ _ _).trans (heq_of_eq (congrArg (otensor laws (W.cross (Ch.ty a) t'))
            (otensor_oid_oid laws [base a] (W.wword V)))))
      have i1 : ocomp laws (otensor laws (oid laws (W.word t' ++ (W.word (Ch.ty a)))) (W.passWord (base a) V))
          (otensor laws (W.cross (Ch.ty a) t') (oid laws (W.wword V ++ [base a]))) =
          otensor laws (W.cross (Ch.ty a) t') (W.passWord (base a) V) := by
        rw [otensor_ocomp_obimod laws _ _ _ _ hcr hpwV, ocomp_oid_left laws _ hcr.1, ocomp_oid_right]
      have i2 : ocomp laws (otensor laws (W.cross (Ch.ty a) t') (oid laws ([base a] ++ W.wword V)))
          (otensor laws (oid laws ((W.word (Ch.ty a)) ++ W.word t')) (W.passWord (base a) V)) =
          otensor laws (W.cross (Ch.ty a) t') (W.passWord (base a) V) := by
        rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _), ocomp_oid_right,
          ocomp_oid_left laws _ hpwV.1]
      refine (heq_ocomp (List.append_assoc _ _ _).symm (List.append_assoc _ _ _).symm (by simp) g1
        (heq_ocast _ _ _)).trans ?_
      rw [i1, ← i2]
      exact heq_ocomp rfl (by simp) (by simp) g2.symm (heq_ocast _ _ _).symm
    have hc : W.word t' ++ ([base a] ++ W.wword V) = (W.word t' ++ [base a]) ++ W.wword V := by simp
    have hd : ((W.word (Ch.ty a)) ++ W.word t') ++ ([base a] ++ W.wword V) =
        ((W.word (Ch.ty a)) ++ (W.word t' ++ [base a])) ++ W.wword V := by simp
    -- the left side, with the action passed through the tail
    have hC : ocomp laws (ocast R (v' := (W.word t' ++ [base a]) ++ W.wword V) rfl (by simp)
        (otensor laws (oid laws (W.word t')) (W.passWord (base a) V)))
        (otensor laws (oid laws (W.word t')) (ocomp laws (otensor laws (oid laws (W.wword V)) (Ch.act a))
          (ocast R (List.append_assoc _ _ _) (List.append_assoc _ _ _)
            (otensor laws (W.crossT (Ch.ty a) V) (oid laws [base a]))))) =
        ocast R rfl hc (ocomp laws (otensor laws (oid laws (W.word t'))
          (otensor laws (Ch.act a) (oid laws (W.wword V))))
          (otensor laws (oid laws (W.word t')) (ocast R rfl (List.append_assoc _ _ _).symm
            (otensor laws (oid laws (W.word (Ch.ty a))) (W.passWord (base a) V))))) := by
      rw [ocomp_ocast_rfl_left, ← otensor_oid_ocomp _ _ _ hpwV, ih,
        otensor_oid_ocomp _ _ _ (obimod_otensor hact (obimod_oid laws _))]
    have hL : HEq (ocomp laws (W.passWord (base a) (t' :: V)) (ocomp laws
        (otensor laws (oid laws (W.wword (t' :: V))) (Ch.act a))
        (ocast R (List.append_assoc _ _ _) (List.append_assoc _ _ _)
          (otensor laws (W.crossT (Ch.ty a) (t' :: V)) (oid laws [base a])))))
        (ocomp laws (otensor laws (W.pass t' (base a)) (oid laws (W.wword V))) (ocast R rfl hc
          (ocomp laws (otensor laws (oid laws (W.word t')) (otensor laws (Ch.act a) (oid laws (W.wword V))))
            (ocomp laws (otensor laws (oid laws (W.word t')) (ocast R rfl (List.append_assoc _ _ _).symm
              (otensor laws (oid laws (W.word (Ch.ty a))) (W.passWord (base a) V))))
              (ocast R (List.append_assoc (W.word (Ch.ty a)) (W.word t') (W.wword V ++ [base a]))
                (List.append_assoc (W.word t') (W.word (Ch.ty a)) (W.wword V ++ [base a]))
                (otensor laws (W.cross (Ch.ty a) t') (oid laws (W.wword V ++ [base a])))))))) := by
      refine (heq_ocomp (by simp [wword]) (by simp [wword]) (by simp [wword]) (W.heq_passWord_cons (base a) t' V)
        hA).trans ?_
      refine (heq_of_eq (ocomp_assoc laws _ _ _).symm).trans ?_
      rw [ocomp_assoc laws (ocast R (v' := (W.word t' ++ [base a]) ++ W.wword V) rfl (by simp)
        (otensor laws (oid laws (W.word t')) (W.passWord (base a) V))), hC, ocomp_ocast_rfl_left, ← ocomp_assoc]
    -- the right side, with the head passage after the tail
    have hR : HEq (ocomp laws (otensor laws (Ch.act a) (oid laws (W.wword (t' :: V))))
        (ocast R rfl (List.append_assoc _ _ _).symm
          (otensor laws (oid laws (W.word (Ch.ty a))) (W.passWord (base a) (t' :: V)))))
        (ocomp laws (otensor laws (ocomp laws (otensor laws (Ch.act a) (oid laws (W.word t')))
          (ocast R rfl (List.append_assoc _ _ _).symm
            (otensor laws (oid laws (W.word (Ch.ty a))) (W.pass t' (base a)))))
          (oid laws (W.wword V)))
          (ocast R rfl hd (otensor laws (oid laws ((W.word (Ch.ty a)) ++ W.word t')) (W.passWord (base a) V))))
        := by
      have r1 : HEq (otensor laws (Ch.act a) (oid laws (W.wword (t' :: V))))
          (otensor laws (otensor laws (Ch.act a) (oid laws (W.word t'))) (oid laws (W.wword V))) :=
        (heq_otensor rfl rfl (W.wword_cons t' V) (W.wword_cons t' V) HEq.rfl
          ((heq_oid (W.wword_cons t' V)).trans (heq_oid_append _ _))).trans (heq_otensor_assoc _ _ _).symm
      have r2 : HEq (ocast R rfl (List.append_assoc _ _ _).symm
          (otensor laws (oid laws (W.word (Ch.ty a))) (W.passWord (base a) (t' :: V))))
          (ocomp laws (otensor laws (ocast R rfl (List.append_assoc _ _ _).symm
            (otensor laws (oid laws (W.word (Ch.ty a))) (W.pass t' (base a)))) (oid laws (W.wword V)))
            (ocast R rfl hd (otensor laws (oid laws ((W.word (Ch.ty a)) ++ W.word t')) (W.passWord (base a) V)))) := by
        refine (heq_ocast _ _ _).trans ?_
        refine (heq_otensor rfl rfl (by simp [wword]) (by simp [wword]) HEq.rfl
          (W.heq_passWord_cons (base a) t' V)).trans ?_
        rw [otensor_oid_ocomp _ _ _ (obimod_otensor hpa (obimod_oid laws _))]
        have g2a : HEq (otensor laws (oid laws (W.word (Ch.ty a)))
            (otensor laws (W.pass t' (base a)) (oid laws (W.wword V))))
            (otensor laws (ocast R rfl (List.append_assoc _ _ _).symm
              (otensor laws (oid laws (W.word (Ch.ty a))) (W.pass t' (base a))))
              (oid laws (W.wword V))) :=
          (heq_otensor_assoc _ _ _).symm.trans
            (heq_otensor rfl (List.append_assoc _ _ _).symm rfl rfl (heq_ocast _ _ _).symm HEq.rfl)
        have g2b : HEq (otensor laws (oid laws (W.word (Ch.ty a)))
            (ocast R (v' := (W.word t' ++ [base a]) ++ W.wword V) rfl (by simp)
            (otensor laws (oid laws (W.word t')) (W.passWord (base a) V))))
            (ocast R rfl hd (otensor laws (oid laws ((W.word (Ch.ty a)) ++ W.word t')) (W.passWord (base a) V))) :=
          ((heq_otensor rfl rfl rfl (by simp) HEq.rfl (heq_ocast _ _ _)).trans ((heq_otensor_assoc _ _ _).symm.trans
            (heq_of_eq (congrArg (fun F => otensor laws F (W.passWord (base a) V))
              (otensor_oid_oid laws (W.word (Ch.ty a)) (W.word t')))))).trans (heq_ocast _ _ _).symm
        exact heq_ocomp (by simp) (by simp) (by simp) g2a g2b
      refine (heq_ocomp (by simp [wword]) (by simp [wword]) (by simp [wword]) r1 r2).trans ?_
      refine (heq_of_eq (ocomp_assoc laws _ _ _)).trans ?_
      rw [← otensor_ocomp_oid _ _ _ (obimod_ocast _ _ (obimod_otensor (obimod_oid laws _) hpa))]
    apply eq_of_heq
    refine hL.trans (HEq.trans ?_ hR.symm)
    rw [← sq, otensor_ocomp_oid _ _ _ (obimod_ocomp (obimod_otensor (obimod_oid laws _) hact) (obimod_ocast _ _
      (obimod_otensor hcr (obimod_oid laws _)))), otensor_ocomp_oid _ _ _ (obimod_ocast _ _
      (obimod_otensor hcr (obimod_oid laws _)))]
    refine HEq.trans ?_ (heq_of_eq (ocomp_assoc laws _ _ _))
    refine HEq.trans ?_ (heq_ocomp rfl rfl rfl HEq.rfl (heq_of_eq (ocomp_assoc laws _ _ _)))
    exact heq_ocomp (by simp) rfl rfl HEq.rfl ((heq_ocast _ _ _).trans (heq_ocomp (by simp) (by simp) (by simp)
      (heq_otensor_assoc _ _ _).symm hS2))

/-! ### The conjugate of a map by the reader passage -/

variable (rd) in
/-- **The conjugate of a map of whole words by the reader passage of a piece**: `N = r^† (Θ ⊗ f) r`. -/
def _root_.SymPlGH.Evaluation.Odd.Record.RecordDatum.WholeLifts.passConj (a : Fin p) {U U' : List W.T}
    (f : R.OMap (W.wword U) (W.wword U')) : R.OMap (W.wword U ++ [base a]) (W.wword U' ++ [base a]) :=
  ocomp laws (oadj laws (W.rpass rd a U')) (ocomp laws (otensor laws (rd a) f) (W.rpass rd a U))

variable (Ch) in
/-- **The action of the whole letter of a piece on its reader through a word**: `(1 ⊗ λ)(s_{A,X} ⊗ 1)`. -/
def actWord (a : Fin p) (U : List W.T) : R.OMap (W.word (Ch.ty a) ++ (W.wword U ++ [base a])) (W.wword U ++ [base a]) :=
  ocomp laws (otensor laws (oid laws (W.wword U)) (Ch.act a))
    (ocast R (List.append_assoc _ _ _) (List.append_assoc _ _ _)
      (otensor laws (W.crossT (Ch.ty a) U) (oid laws [base a])))

omit hCh in
include hW in
/-- The reader passage is a partial isometry whose source projection is the word projection beside
    the reader. -/
theorem rpass_isom (hR : W.ReaderLaws rd) (hrd : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
    (hra : ∀ a, oadj laws (rd a) = rd a) (a : Fin p) (U : List W.T) :
    ocomp laws (oadj laws (W.rpass rd a U)) (W.rpass rd a U) = otensor laws (W.projWord U) (rd a) := by
  have hpw := obimod_passWord hW (base a) U
  have hrU : R.OBimod laws (otensor laws (rd a) (oid laws (W.wword U))) := obimod_otensor (hrd a) (obimod_oid laws _)
  rw [rpass, oadj_ocomp, oadj_otensor laws _ _ (hrd a).2.2 (obimod_oid laws _).2.1, hra, oadj_oid, ← ocomp_assoc,
    ocomp_assoc laws (otensor laws (rd a) (oid laws (W.wword U))), otensor_ocomp_obimod laws _ _ _ _ (hrd a)
      (obimod_oid laws _), hri, ocomp_oid_right, ← passWord_reader hW hR hrd a U, ocomp_assoc,
    passWord_isom hW (base a) U, otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _),
    ocomp_oid_right, ocomp_oid_left laws _ (hrd a).1]

omit hCh in
include hW in
/-- The reader passage is a partial isometry whose range projection is the reader beside the word
    projection. -/
theorem rpass_coisom (hrd : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
    (hra : ∀ a, oadj laws (rd a) = rd a) (a : Fin p) (U : List W.T) :
    ocomp laws (W.rpass rd a U) (oadj laws (W.rpass rd a U)) = otensor laws (rd a) (W.projWord U) := by
  rw [rpass, oadj_ocomp, oadj_otensor laws _ _ (hrd a).2.2 (obimod_oid laws _).2.1, hra, oadj_oid, ← ocomp_assoc,
    ocomp_assoc laws (W.passWord (base a) U) (oadj laws (W.passWord (base a) U)),
    passWord_coisom hW (base a) U, otensor_ocomp_obimod laws _ _ _ _ (hrd a) (obimod_projWord hW U),
    ocomp_oid_left laws _ (hrd a).1, ocomp_oid_right,
    otensor_ocomp_obimod laws _ _ _ _ (hrd a) (obimod_oid laws _), hri, ocomp_oid_left laws _ (obimod_projWord hW U).1]

omit hCh in
include hW in
/-- **The crossing with a word lands in the range of the word.** -/
theorem projWord_crossT (t : W.T) (U : List W.T) :
    ocomp laws (otensor laws (W.projWord U) (oid laws (W.word t))) (W.crossT t U) = W.crossT t U := by
  have hPU := obimod_projWord hW U
  have hr : ocomp laws (otensor laws (W.projWord U) (W.proj t)) (W.crossT t U) = W.crossT t U := by
    rw [← (crossT_unitary hW t U).2, ← ocomp_assoc, (crossT_unitary hW t U).1, crossT_eq_pass hW, ← ocomp_assoc,
      otensor_ocomp_obimod laws _ _ _ _ (hW.obimod_proj t) hPU, hW.proj_idem, projWord_idem hW]
  conv_lhs => rw [← hr]
  rw [ocomp_assoc, otensor_ocomp_obimod laws _ _ _ _ hPU (obimod_oid laws _), projWord_idem hW,
    ocomp_oid_left laws _ (hW.obimod_proj t).1, hr]

include hW hCh in
/-- The action through a word lands in the range of the word and of the reader. -/
theorem actWord_range (snake : R.Snake) (hrd : ∀ a, R.OBimod laws (rd a)) (a : Fin p) (U : List W.T) :
    ocomp laws (otensor laws (W.projWord U) (rd a)) (Ch.actWord a U) = Ch.actWord a U := by
  have hact := obimod_act hCh a
  have hPU := obimod_projWord hW U
  have e1 : ocomp laws (otensor laws (W.projWord U) (rd a)) (otensor laws (oid laws (W.wword U)) (Ch.act a)) =
      ocomp laws (otensor laws (oid laws (W.wword U)) (Ch.act a))
        (otensor laws (W.projWord U) (oid laws ((W.word (Ch.ty a)) ++ [base a]))) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (hrd a), ocomp_oid_right,
      reader_act hW hCh snake hrd a, otensor_ocomp_obimod laws _ _ _ _ hPU hact, ocomp_oid_left laws _ hPU.1,
      ocomp_oid_right]
  have e2 : ocomp laws (otensor laws (W.projWord U) (oid laws ((W.word (Ch.ty a)) ++ [base a])))
      (ocast R (List.append_assoc _ _ _) (List.append_assoc _ _ _)
        (otensor laws (W.crossT (Ch.ty a) U) (oid laws [base a]))) =
      ocast R (List.append_assoc _ _ _) (List.append_assoc _ _ _)
        (otensor laws (W.crossT (Ch.ty a) U) (oid laws [base a])) := by
    apply eq_of_heq
    have g1 : HEq (otensor laws (W.projWord U) (oid laws ((W.word (Ch.ty a)) ++ [base a])))
        (otensor laws (otensor laws (W.projWord U) (oid laws (W.word (Ch.ty a)))) (oid laws [base a])) :=
      (heq_otensor rfl rfl rfl rfl HEq.rfl (heq_oid_append _ _)).trans (heq_otensor_assoc _ _ _).symm
    refine (heq_ocomp (List.append_assoc _ _ _).symm (List.append_assoc _ _ _).symm (List.append_assoc _ _ _).symm
      g1 (heq_ocast _ _ _)).trans ?_
    rw [← otensor_ocomp_oid _ _ _ (obimod_crossT hW _ U), projWord_crossT hW]
    exact (heq_ocast _ _ _).symm
  rw [actWord, ocomp_assoc, e1, ← ocomp_assoc, e2]

include hW hCh in
/-- **The conjugate by the reader passage commutes with the action** (Lemma 15.17): the action of `A` on `X Y` through
the symmetry, `N (1 ⊗ λ)(s ⊗ 1) = (1 ⊗ λ)(s ⊗ 1)(1 ⊗ N)` for `N = r^† (Θ ⊗ f) r`. -/
theorem passConj_actWord (snake : R.Snake) (hR : W.ReaderLaws rd) (hrd : ∀ a, R.OBimod laws (rd a))
    (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a) (hra : ∀ a, oadj laws (rd a) = rd a) (a : Fin p)
    {U U' : List W.T} {f : R.OMap (W.wword U) (W.wword U')} (hf : R.OBimod laws f)
    (hfl : ocomp laws (W.projWord U') f = f) :
    ocomp laws (W.passConj rd a f) (Ch.actWord a U) =
      ocomp laws (Ch.actWord a U') (otensor laws (oid laws (W.word (Ch.ty a))) (W.passConj rd a f)) := by
  have hact := obimod_act hCh a
  -- the reader passage after the conjugate
  have e1 : ∀ {V V' : List W.T} {g : R.OMap (W.wword V) (W.wword V')}, R.OBimod laws g →
      ocomp laws (W.projWord V') g = g →
      ocomp laws (W.rpass rd a V') (W.passConj rd a g) = ocomp laws (otensor laws (rd a) g) (W.rpass rd a V) := by
    intro V V' g hg hgl
    rw [passConj, ocomp_assoc, rpass_coisom hW hrd hri hra a V', ocomp_assoc,
      otensor_ocomp_obimod laws _ _ _ _ (hrd a) (obimod_projWord hW V'), hri, hgl]
  -- the reader passage after the action through a word
  have e2 : ∀ V : List W.T, ocomp laws (W.rpass rd a V) (Ch.actWord a V) =
      ocomp laws (otensor laws (Ch.act a) (oid laws (W.wword V)))
        (ocast R rfl (List.append_assoc _ _ _).symm (otensor laws (oid laws (W.word (Ch.ty a))) (W.rpass rd a V))) := by
    intro V
    have e2a : ocomp laws (W.rpass rd a V) (Ch.actWord a V) =
        ocomp laws (otensor laws (Ch.act a) (oid laws (W.wword V)))
          (ocast R rfl (List.append_assoc _ _ _).symm
            (otensor laws (oid laws (W.word (Ch.ty a))) (W.passWord (base a) V))) := by
      rw [rpass, ← ocomp_assoc, actWord, passWord_act hW hCh a V, ocomp_assoc,
        otensor_ocomp_obimod laws _ _ _ _ hact (obimod_oid laws _), reader_act hW hCh snake hrd a, ocomp_oid_right]
    have e2c : ocomp laws (otensor laws (Ch.act a) (oid laws (W.wword V)))
        (ocast R rfl (List.append_assoc _ _ _).symm
          (otensor laws (oid laws (W.word (Ch.ty a))) (otensor laws (rd a) (oid laws (W.wword V))))) =
        ocast R (List.append_assoc _ _ _) rfl (otensor laws (Ch.act a) (oid laws (W.wword V))) := by
      apply eq_of_heq
      refine (heq_ocomp (List.append_assoc _ _ _).symm rfl rfl HEq.rfl
        ((heq_ocast _ _ _).trans (heq_otensor_assoc _ _ _).symm)).trans ?_
      rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_otensor (obimod_oid laws _) (hrd a)) (obimod_oid laws _),
        act_reader hW hCh snake hrd a, ocomp_oid_right]
      exact (heq_ocast _ _ _).symm
    rw [e2a, rpass, otensor_oid_ocomp _ _ _ (obimod_otensor (hrd a) (obimod_oid laws _)), ← ocomp_ocast_rfl_left,
      ocomp_assoc, e2c]
    apply eq_of_heq
    exact heq_ocomp rfl (List.append_assoc _ _ _) rfl (heq_ocast _ _ _).symm (heq_ocast _ _ _)
  have hN := e1 hf hfl
  have hr' : R.OBimod laws (W.rpass rd a U') :=
    obimod_ocomp (obimod_otensor (hrd a) (obimod_oid laws _)) (obimod_passWord hW _ U')
  have l2c : ocomp laws (otensor laws (Ch.act a) (oid laws (W.wword U')))
      (ocast R rfl (List.append_assoc _ _ _).symm
        (otensor laws (oid laws (W.word (Ch.ty a))) (otensor laws (rd a) f))) =
      ocast R (List.append_assoc _ _ _) rfl (otensor laws (Ch.act a) f) := by
    apply eq_of_heq
    refine (heq_ocomp (List.append_assoc _ _ _).symm rfl rfl HEq.rfl
      ((heq_ocast _ _ _).trans (heq_otensor_assoc _ _ _).symm)).trans ?_
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_otensor (obimod_oid laws _) (hrd a)) (obimod_oid laws _),
      act_reader hW hCh snake hrd a, ocomp_oid_left laws _ hf.1]
    exact (heq_ocast _ _ _).symm
  have l1 : ocomp laws (W.rpass rd a U') (ocomp laws (W.passConj rd a f) (Ch.actWord a U)) =
      ocomp laws (otensor laws (Ch.act a) f)
        (ocast R rfl (List.append_assoc _ _ _).symm (otensor laws (oid laws (W.word (Ch.ty a))) (W.rpass rd a U))) := by
    rw [ocomp_assoc, hN, ← ocomp_assoc, e2 U, ocomp_assoc, otensor_ocomp_obimod laws _ _ _ _ hact hf,
      reader_act hW hCh snake hrd a, ocomp_oid_right]
  have l2 : ocomp laws (W.rpass rd a U') (ocomp laws (Ch.actWord a U')
      (otensor laws (oid laws (W.word (Ch.ty a))) (W.passConj rd a f))) =
      ocomp laws (ocast R (List.append_assoc _ _ _) rfl (otensor laws (Ch.act a) f))
        (otensor laws (oid laws (W.word (Ch.ty a))) (W.rpass rd a U)) := by
    rw [ocomp_assoc, e2 U', ← ocomp_assoc, ocomp_ocast_rfl_left, ← otensor_oid_ocomp _ _ _ hr', hN,
      otensor_oid_ocomp _ _ _ (obimod_otensor (hrd a) hf), ← ocomp_ocast_rfl_left, ocomp_assoc, l2c]
  have e34 : ocomp laws (W.rpass rd a U') (ocomp laws (W.passConj rd a f) (Ch.actWord a U)) =
      ocomp laws (W.rpass rd a U') (ocomp laws (Ch.actWord a U')
        (otensor laws (oid laws (W.word (Ch.ty a))) (W.passConj rd a f))) := by
    rw [l1, l2]
    apply eq_of_heq
    exact heq_ocomp rfl (List.append_assoc _ _ _) rfl (heq_ocast _ _ _).symm (heq_ocast _ _ _)
  have R1 : ocomp laws (oadj laws (W.rpass rd a U')) (ocomp laws (W.rpass rd a U') (W.passConj rd a f)) =
      W.passConj rd a f := by
    rw [hN]
    rfl
  calc ocomp laws (W.passConj rd a f) (Ch.actWord a U)
      = ocomp laws (ocomp laws (oadj laws (W.rpass rd a U')) (ocomp laws (W.rpass rd a U') (W.passConj rd a f)))
          (Ch.actWord a U) := by rw [R1]
    _ = ocomp laws (oadj laws (W.rpass rd a U'))
          (ocomp laws (W.rpass rd a U') (ocomp laws (W.passConj rd a f) (Ch.actWord a U))) := by
        rw [ocomp_assoc laws (W.rpass rd a U') (W.passConj rd a f) (Ch.actWord a U),
          ocomp_assoc laws (oadj laws (W.rpass rd a U')) (ocomp laws (W.rpass rd a U') (W.passConj rd a f))
            (Ch.actWord a U)]
    _ = ocomp laws (oadj laws (W.rpass rd a U'))
          (ocomp laws (W.rpass rd a U') (ocomp laws (Ch.actWord a U')
            (otensor laws (oid laws (W.word (Ch.ty a))) (W.passConj rd a f)))) := by rw [e34]
    _ = ocomp laws (Ch.actWord a U') (otensor laws (oid laws (W.word (Ch.ty a))) (W.passConj rd a f)) := by
        rw [ocomp_assoc, rpass_isom hW hR hrd hri hra a U', ocomp_assoc, actWord_range hW hCh snake hrd a U']

end LocalCharts

end WholeLifts

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
