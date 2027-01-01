module

public import SymPlGH.Evaluation.Odd.Record.OpenEndPath
public import SymPlGH.Evaluation.Odd.Record.PathNeutral
public import SymPlGH.Evaluation.Odd.Record.PhaseActionWhole
public import SymPlGH.Evaluation.Odd.Record.WindowFusedRed

/-!
# The moving word passes the action of a neutral state

Lemma 15.24 (passage preserves the receiving `D_I T_I`; naturality of the symmetry at this state is the unit
passage of the moving input, which gives commutation of the action with the moving passage; the restricted passage
of the moving list; the passages respect the physical caps), Lemma 15.17 (the passages of the whole types through
the physical words).

* `WholeLifts.passPhysWord_natural`: a bimodule map of physical words that every whole type passes is passed by every
  word of whole types, `pass_{U,w'} (π_U ⊗ g) = (g ⊗ π_U) pass_{U,w}`.
* `WholeLifts.passPhysWord_act`: every word of whole types passes the action of a neutral state, on its range.
* `WholeLifts.rpassWord_proj_act`: the moving word passes the action of a neutral state of the receiving word.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

namespace WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}

/-! ### The passage of a word through a physical word -/

section Cable

variable (hW : W.Laws)
include hW

/-- **The passage of a one-type word through a physical word on the range of the type** is the passage of the type. -/
theorem heq_passPhysWord_single_proj (t : W.T) : ∀ w : List (Fin R.letters),
    HEq (ocomp laws (W.passPhysWord [t] w) (otensor laws (W.projWord [t]) (oid laws w))) (W.passPhys t w)
  | [] => by
    have hP := obimod_projWord hW [t]
    have k : HEq (otensor laws (W.projWord [t]) (oid laws [])) (W.projWord [t]) := by
      rw [otensor_oid_nil laws _ hP.1]
      exact heq_ocast _ _ _
    refine (heq_ocomp (by simp) (by simp) (by simp) (heq_ocast _ _ _) k).trans ?_
    rw [ocomp_oid_left laws _ hP.1]
    exact (heq_projWord_single hW t).trans (W.heq_passPhys_nil t).symm
  | c :: w => by
    have ih := heq_passPhysWord_single_proj t w
    have hpw := obimod_passPhysWord hW [t] w
    have hpr := hW.obimod_proj t
    have hpt := hW.obimod_pass t c
    have kD : HEq (ocast R (u' := W.wword [t] ++ (c :: w)) (v' := [c] ++ (W.wword [t] ++ w)) (by simp) (by simp)
        (otensor laws (W.passWord c [t]) (oid laws w))) (otensor laws (W.pass t c) (oid laws w)) :=
      (heq_ocast _ _ _).trans (heq_otensor (by simp [wword]) (by simp [wword]) rfl rfl
        (heq_passWord_single hW c t) HEq.rfl)
    -- the projection on the type passes the passage through the first letter
    have eH : ocomp laws (ocast R (u' := W.wword [t] ++ (c :: w)) (v' := [c] ++ (W.wword [t] ++ w)) (by simp)
          (by simp) (otensor laws (W.passWord c [t]) (oid laws w)))
          (otensor laws (W.projWord [t]) (oid laws (c :: w))) =
        ocomp laws (otensor laws (oid laws [c]) (otensor laws (W.projWord [t]) (oid laws w)))
          (ocast R (u' := W.wword [t] ++ (c :: w)) (v' := [c] ++ (W.wword [t] ++ w)) (by simp) (by simp)
            (otensor laws (W.passWord c [t]) (oid laws w))) := by
      have kL : HEq (otensor laws (W.projWord [t]) (oid laws (c :: w)))
          (otensor laws (otensor laws (W.proj t) (oid laws [c])) (oid laws w)) :=
        (heq_otensor (by simp [wword]) (by simp [wword]) rfl rfl (heq_projWord_single hW t) HEq.rfl).trans
          (heq_otensor_oid_cons _ c w)
      have kR : HEq (otensor laws (oid laws [c]) (otensor laws (W.projWord [t]) (oid laws w)))
          (otensor laws (otensor laws (oid laws [c]) (W.proj t)) (oid laws w)) :=
        (heq_otensor rfl rfl (by simp [wword]) (by simp [wword]) HEq.rfl
          (heq_otensor (by simp [wword]) (by simp [wword]) rfl rfl (heq_projWord_single hW t) HEq.rfl)).trans
          (heq_otensor_assoc _ _ _).symm
      apply eq_of_heq
      refine (heq_ocomp (by simp [wword]) (by simp [wword]) (by simp [wword]) kD kL).trans ?_
      refine HEq.trans ?_ (heq_ocomp (by simp [wword]) (by simp [wword]) (by simp [wword]) kR kD).symm
      rw [← otensor_ocomp_oid _ _ _ (obimod_otensor hpr (obimod_oid laws _)), hW.pass_proj,
        ← otensor_ocomp_oid _ _ _ hpt, pass_range hW t c]
    refine (heq_ocomp rfl rfl (by simp [wword]) (W.heq_passPhysWord_cons [t] c w) HEq.rfl).trans ?_
    rw [← ocomp_assoc, eH, ocomp_assoc, ← oid_otensor_ocomp _ _ hpw]
    refine (heq_ocomp (by simp [wword]) (by simp [wword]) (by simp [wword])
      (heq_otensor rfl rfl (by simp [wword]) (by simp [wword]) HEq.rfl ih)
      (kD.trans (heq_ocast (u' := (W.word t ++ [c]) ++ w) (v' := [c] ++ (W.word t ++ w)) rfl (by simp)
        (otensor laws (W.pass t c) (oid laws w))).symm)).trans ?_
    exact (W.heq_passPhys_cons t c w).symm

/-! ### A map passed by every whole type is passed by every word of whole types -/

variable {w w' : List (Fin R.letters)} {g : R.OMap w w'}

/-- The passage of a word of whole types is natural for `g` on the range of the word. -/
abbrev PassesWord (g : R.OMap w w') (U : List W.T) : Prop :=
  ocomp laws (W.passPhysWord U w') (otensor laws (W.projWord U) g) =
    ocomp laws (otensor laws g (W.projWord U)) (W.passPhysWord U w)

omit hW in
/-- The empty word passes every bimodule map. -/
theorem passesWord_nil (hg : R.OBimod laws g) : PassesWord (W := W) g [] := by
  have k1 : HEq (otensor laws (W.projWord []) g) g := by
    show HEq (otensor laws (oid laws []) g) g
    rw [oid_nil_otensor laws g hg.1]
  have k2 : HEq (otensor laws g (W.projWord [])) g := by
    show HEq (otensor laws g (oid laws [])) g
    rw [otensor_oid_nil laws g hg.1]
    exact heq_ocast _ _ _
  apply eq_of_heq
  refine (heq_ocomp (by simp [wword]) (by simp [wword]) (by simp [wword]) (W.heq_passPhysWord_nil w') k1).trans ?_
  rw [ocomp_oid_left laws g hg.1]
  refine HEq.symm ((heq_ocomp (by simp [wword]) (by simp [wword]) (by simp [wword]) k2
    (W.heq_passPhysWord_nil w)).trans ?_)
  rw [ocomp_oid_right]

/-- A one-type word passes a map that its type passes. -/
theorem passesWord_single (hg : R.OBimod laws g) (t : W.T) (pg : W.PassesMap t g) : PassesWord (W := W) g [t] := by
  have hπ := obimod_projWord hW [t]
  have hp := obimod_passPhysWord hW [t] w
  have eL : otensor laws (W.projWord [t]) g =
      ocomp laws (otensor laws (W.projWord [t]) (oid laws w')) (otensor laws (W.projWord [t]) g) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ hπ (obimod_oid laws _), projWord_idem hW, ocomp_oid_left laws _ hg.1]
  have eR : otensor laws g (W.projWord [t]) =
      ocomp laws (otensor laws g (W.projWord [t])) (otensor laws (oid laws w) (W.projWord [t])) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) hπ, projWord_idem hW, ocomp_oid_right]
  have kL : HEq (otensor laws (W.projWord [t]) g) (otensor laws (W.proj t) g) :=
    heq_otensor (by simp [wword]) (by simp [wword]) rfl rfl (heq_projWord_single hW t) HEq.rfl
  have kR : HEq (otensor laws g (W.projWord [t])) (otensor laws g (W.proj t)) :=
    heq_otensor rfl rfl (by simp [wword]) (by simp [wword]) HEq.rfl (heq_projWord_single hW t)
  show ocomp laws (W.passPhysWord [t] w') (otensor laws (W.projWord [t]) g) =
    ocomp laws (otensor laws g (W.projWord [t])) (W.passPhysWord [t] w)
  apply eq_of_heq
  rw [eL, ocomp_assoc]
  refine (heq_ocomp (by simp [wword]) (by simp [wword]) (by simp [wword])
    (heq_passPhysWord_single_proj hW t w') kL).trans ?_
  rw [pg]
  rw [eR, ← ocomp_assoc, ← passPhysWord_proj hW [t] w]
  exact (heq_ocomp (by simp [wword]) (by simp [wword]) (by simp [wword]) kR
    (heq_passPhysWord_single_proj hW t w)).symm

/-- The passages of two words natural for `g` make the passage of the joined word natural for `g`. -/
theorem passesWord_append (hg : R.OBimod laws g) (U₁ U₂ : List W.T) (h₁ : PassesWord (W := W) g U₁)
    (h₂ : PassesWord (W := W) g U₂) : PassesWord (W := W) g (U₁ ++ U₂) := by
  have hπ₁ := obimod_projWord hW U₁
  have hπ₂ := obimod_projWord hW U₂
  have hp₁ := obimod_passPhysWord hW U₁ w
  have hp₂' := obimod_passPhysWord hW U₂ w'
  have hP : HEq (W.projWord (U₁ ++ U₂)) (otensor laws (W.projWord U₁) (W.projWord U₂)) := by
    rw [projWord_append hW]
    exact heq_ocast _ _ _
  -- the second part passes first
  have eA : ocomp laws (otensor laws (oid laws (W.wword U₁)) (W.passPhysWord U₂ w'))
      (otensor laws (W.projWord U₁) (otensor laws (W.projWord U₂) g)) =
      ocomp laws (otensor laws (W.projWord U₁) (otensor laws g (W.projWord U₂)))
        (otensor laws (oid laws (W.wword U₁)) (W.passPhysWord U₂ w)) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ hπ₁ hp₂', ocomp_oid_left laws _ hπ₁.1, h₂,
      otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_otensor hg hπ₂), ocomp_oid_right]
  -- then the first part
  have eB : ocomp laws (otensor laws (W.passPhysWord U₁ w') (oid laws (W.wword U₂)))
      (otensor laws (otensor laws (W.projWord U₁) g) (W.projWord U₂)) =
      ocomp laws (otensor laws (otensor laws g (W.projWord U₁)) (W.projWord U₂))
        (otensor laws (W.passPhysWord U₁ w) (oid laws (W.wword U₂))) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_otensor hπ₁ hg) (obimod_oid laws _), h₁,
      ocomp_oid_left laws _ hπ₂.1, otensor_ocomp_obimod laws _ _ _ _ hp₁ hπ₂, ocomp_oid_right]
  have L1 : HEq (ocomp laws (W.passPhysWord (U₁ ++ U₂) w') (otensor laws (W.projWord (U₁ ++ U₂)) g))
      (ocomp laws (otensor laws (W.passPhysWord U₁ w') (oid laws (W.wword U₂)))
        (ocomp laws (ocast R (u' := W.wword U₁ ++ (W.wword U₂ ++ w')) (v' := (W.wword U₁ ++ w') ++ W.wword U₂) rfl
          (by simp) (otensor laws (oid laws (W.wword U₁)) (W.passPhysWord U₂ w')))
          (otensor laws (W.projWord U₁) (otensor laws (W.projWord U₂) g)))) := by
    refine (heq_ocomp (by simp [wword]) (by simp [wword]) (by simp [wword])
      (heq_passPhysWord_append_left hW U₁ U₂ w')
      ((heq_otensor (by simp [wword]) (by simp [wword]) rfl rfl hP HEq.rfl).trans (heq_otensor_assoc _ _ _))).trans ?_
    exact heq_of_eq (ocomp_assoc laws _ _ _).symm
  have L2 : HEq (ocomp laws (ocast R (u' := W.wword U₁ ++ (W.wword U₂ ++ w')) (v' := (W.wword U₁ ++ w') ++ W.wword U₂)
        rfl (by simp) (otensor laws (oid laws (W.wword U₁)) (W.passPhysWord U₂ w')))
        (otensor laws (W.projWord U₁) (otensor laws (W.projWord U₂) g)))
      (ocomp laws (otensor laws (otensor laws (W.projWord U₁) g) (W.projWord U₂))
        (ocast R (u' := W.wword U₁ ++ (W.wword U₂ ++ w)) (v' := (W.wword U₁ ++ w) ++ W.wword U₂) rfl
          (by simp) (otensor laws (oid laws (W.wword U₁)) (W.passPhysWord U₂ w)))) := by
    refine (heq_ocomp rfl rfl (by simp) (heq_ocast (u' := W.wword U₁ ++ (W.wword U₂ ++ w'))
      (v' := (W.wword U₁ ++ w') ++ W.wword U₂) rfl (by simp)
      (otensor laws (oid laws (W.wword U₁)) (W.passPhysWord U₂ w'))) HEq.rfl).trans ?_
    rw [eA]
    exact heq_ocomp rfl (by simp) (by simp) (heq_otensor_assoc _ _ _).symm
      (heq_ocast (u' := W.wword U₁ ++ (W.wword U₂ ++ w))
      (v' := (W.wword U₁ ++ w) ++ W.wword U₂) rfl (by simp)
      (otensor laws (oid laws (W.wword U₁)) (W.passPhysWord U₂ w))).symm
  have L3 : HEq (ocomp laws (otensor laws g (W.projWord (U₁ ++ U₂))) (W.passPhysWord (U₁ ++ U₂) w))
      (ocomp laws (otensor laws (otensor laws g (W.projWord U₁)) (W.projWord U₂))
        (ocomp laws (otensor laws (W.passPhysWord U₁ w) (oid laws (W.wword U₂)))
          (ocast R (u' := W.wword U₁ ++ (W.wword U₂ ++ w)) (v' := (W.wword U₁ ++ w) ++ W.wword U₂) rfl
            (by simp) (otensor laws (oid laws (W.wword U₁)) (W.passPhysWord U₂ w))))) :=
    heq_ocomp (by simp [wword]) (by simp [wword]) (by simp [wword])
      ((heq_otensor rfl rfl (by simp [wword]) (by simp [wword]) HEq.rfl hP).trans (heq_otensor_assoc _ _ _).symm)
      (heq_passPhysWord_append_left hW U₁ U₂ w)
  show ocomp laws (W.passPhysWord (U₁ ++ U₂) w') (otensor laws (W.projWord (U₁ ++ U₂)) g) =
    ocomp laws (otensor laws g (W.projWord (U₁ ++ U₂))) (W.passPhysWord (U₁ ++ U₂) w)
  apply eq_of_heq
  refine L1.trans ((heq_ocomp rfl (by simp) rfl HEq.rfl L2).trans (HEq.trans ?_ L3.symm))
  rw [ocomp_assoc, eB, ← ocomp_assoc]

/-- **A bimodule map of physical words passed by every whole type is passed by every word of whole types**:
`pass_{U,w'} (π_U ⊗ g) = (g ⊗ π_U) pass_{U,w}`. -/
theorem passPhysWord_natural (hg : R.OBimod laws g) (pg : ∀ t, W.PassesMap t g) : ∀ U : List W.T,
    ocomp laws (W.passPhysWord U w') (otensor laws (W.projWord U) g) =
      ocomp laws (otensor laws g (W.projWord U)) (W.passPhysWord U w)
  | [] => passesWord_nil hg
  | t :: U => passesWord_append hW hg [t] U (passesWord_single hW hg t (pg t)) (passPhysWord_natural hg pg U)

end Cable

/-! ### The opened action of a state beside the wires and the restricted passage -/

section Path

variable {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base} {Ch : W.LocalCharts rd}
  (hW : W.Laws) (hC : Ch.Laws)
include hW hC

/-- **Every word of whole types passes the action of a neutral state**, on its range (Lemma 15.24: every whole
type passes the chart of the state, the state, the nested cap and the identities). -/
theorem passPhysWord_act (U : List (Fin p)) {x : R.OMap [] (W.wword (U.map Ch.ty))} (hx : W.NeutralMap (U := []) x)
    (B : List W.T) :
    ocomp laws (W.passPhysWord B (U.map base)) (otensor laws (W.projWord B) (W.act Ch U x)) =
      ocomp laws (otensor laws (W.act Ch U x) (W.projWord B)) (W.passPhysWord B (U.map base)) :=
  passPhysWord_natural hW (obimod_act hW hC U hx.1) (fun s => passes_act hW s hC U hx.1 (passes_of_neutralMap hW hx s))
    B

/-- **The moving word passes the action of a neutral state of the receiving word** (Lemma 15.24; OE4 at the whole
lifts): on the range of the moving word the passage through the readers of the path commutes with the action. -/
theorem rpassWord_proj_act (hrb : ∀ a, R.OBimod laws (rd a)) (hR : W.ReaderLaws rd)
    (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a) (snake : R.Snake) (I : List (Fin p))
    {x : R.OMap [] (W.wword (I.map Ch.ty))} (hx : W.NeutralMap (U := []) x) (B : List W.T) :
    ocomp laws (otensor laws (W.act Ch I x) (oid laws (W.wword B)))
        (ocomp laws (W.rpassWord rd I B) (otensor laws (W.projWord B) (oid laws (I.map base)))) =
      ocomp laws (ocomp laws (W.rpassWord rd I B) (otensor laws (W.projWord B) (oid laws (I.map base))))
        (otensor laws (oid laws (W.wword B)) (W.act Ch I x)) := by
  have hA := obimod_act hW hC I hx.1
  have hΘ := obimod_readerWord_of laws hrb I
  have hπ := obimod_projWord hW B
  have eL : ocomp laws (otensor laws (W.act Ch I x) (oid laws (W.wword B)))
      (otensor laws (readerWord laws rd I) (oid laws (W.wword B))) =
      otensor laws (W.act Ch I x) (oid laws (W.wword B)) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ hΘ (obimod_oid laws _), act_readerWord hW hC hrb hR hri snake I hx.1,
      ocomp_oid_right]
  have eR1 : ocomp laws (otensor laws (W.projWord B) (oid laws (I.map base)))
      (otensor laws (oid laws (W.wword B)) (W.act Ch I x)) = otensor laws (W.projWord B) (W.act Ch I x) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _), ocomp_oid_right,
      ocomp_oid_left laws _ hA.1]
  have eR2 : ocomp laws (otensor laws (readerWord laws rd I) (oid laws (W.wword B)))
      (otensor laws (W.act Ch I x) (W.projWord B)) =
      ocomp laws (otensor laws (W.act Ch I x) (oid laws (W.wword B)))
        (otensor laws (oid laws (I.map base)) (W.projWord B)) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ hA (obimod_oid laws _), readerWord_act hW hC hrb hri snake I hx.1,
      ocomp_oid_left laws _ hπ.1, otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _),
      ocomp_oid_right, ocomp_oid_left laws _ hπ.1]
  rw [rpassWord_eq hW hrb]
  calc ocomp laws (otensor laws (W.act Ch I x) (oid laws (W.wword B)))
        (ocomp laws (ocomp laws (otensor laws (readerWord laws rd I) (oid laws (W.wword B)))
          (W.passPhysWord B (I.map base))) (otensor laws (W.projWord B) (oid laws (I.map base))))
      = ocomp laws (ocomp laws (otensor laws (W.act Ch I x) (oid laws (W.wword B)))
          (otensor laws (readerWord laws rd I) (oid laws (W.wword B))))
          (ocomp laws (W.passPhysWord B (I.map base)) (otensor laws (W.projWord B) (oid laws (I.map base)))) := by
        simp only [ocomp_assoc]
    _ = ocomp laws (ocomp laws (otensor laws (W.act Ch I x) (oid laws (W.wword B)))
          (otensor laws (oid laws (I.map base)) (W.projWord B))) (W.passPhysWord B (I.map base)) := by
        rw [eL, passPhysWord_proj hW B (I.map base), ocomp_assoc]
    _ = ocomp laws (otensor laws (readerWord laws rd I) (oid laws (W.wword B)))
          (ocomp laws (otensor laws (W.act Ch I x) (W.projWord B)) (W.passPhysWord B (I.map base))) := by
        rw [← eR2, ocomp_assoc]
    _ = ocomp laws (otensor laws (readerWord laws rd I) (oid laws (W.wword B)))
          (ocomp laws (W.passPhysWord B (I.map base)) (otensor laws (W.projWord B) (W.act Ch I x))) := by
        rw [passPhysWord_act hW hC I hx B]
    _ = _ := by
        rw [← eR1]
        simp only [ocomp_assoc]

end Path

end WholeLifts

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
