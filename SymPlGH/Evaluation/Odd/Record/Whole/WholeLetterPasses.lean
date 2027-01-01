module

public import SymPlGH.Evaluation.Odd.Record.PathSplit
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeReading
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeSyntax
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeDiagNeutral

@[expose] public section

attribute [local simp] Function.swap

/-!
# The passage of a letter through the structural maps of the whole lifts

Lemma 15.17, the checking rule (the passages of the whole lifts through the letters, natural for the
products, units and passages of the types), Lemma 15.17 (the structural maps pass by their original
whole-lift equations).

A map `g` of whole words is passed by a letter `c` (`LetterPasses c g`) when the passage of the words through `c`
carries it across: `r_{V'} (g ⊗ 1) = (1 ⊗ g) r_V`. The range projections, the products and the units pass by the
laws of the whole lifts; the crossings pass by the mixed braid, cabled. The passed maps are closed under composition,
tensor products and adjoints, so the word products pass as well.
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
/-- **A map of whole words passed by a letter**: `r_{V'} (g ⊗ 1) = (1 ⊗ g) r_V`, `r` the passage through the letter. -/
def LetterPasses (c : Fin R.letters) {V V' : List W.T} (g : R.OMap (W.wword V) (W.wword V')) : Prop :=
  ocomp laws (W.passWord c V') (otensor laws g (oid laws [c])) =
    ocomp laws (otensor laws (oid laws [c]) g) (W.passWord c V)

/-- Passing a letter is preserved along heterogeneous equality. -/
theorem letterPasses_of_heq {c : Fin R.letters} {V₁ V₁' V₂ V₂' : List W.T} (h1 : V₁ = V₂) (h2 : V₁' = V₂')
    {g : R.OMap (W.wword V₁) (W.wword V₁')} {g' : R.OMap (W.wword V₂) (W.wword V₂')} (hgg : HEq g g')
    (pg : W.LetterPasses c g) : W.LetterPasses c g' := by
  subst h1 h2
  cases eq_of_heq hgg
  exact pg

section Passes

variable (hW : W.Laws) (c : Fin R.letters)
include hW

omit hW in
/-- Passing a letter is preserved by composition. -/
theorem letterPasses_ocomp {V V' V'' : List W.T} {g : R.OMap (W.wword V) (W.wword V')}
    {h : R.OMap (W.wword V') (W.wword V'')} (hg : R.OBimod laws g) (hh : R.OBimod laws h) (pg : W.LetterPasses c g)
    (ph : W.LetterPasses c h) : W.LetterPasses c (ocomp laws h g) := by
  unfold LetterPasses at *
  rw [otensor_ocomp_oid _ _ _ hg, ocomp_assoc, ph, ← ocomp_assoc, pg, ocomp_assoc, ← otensor_oid_ocomp _ _ _ hh]

/-- The word projection passes every letter. -/
theorem letterPasses_projWord (V : List W.T) : W.LetterPasses c (W.projWord V) := by
  unfold LetterPasses
  rw [passWord_in hW c V, passWord_out hW c V]

/-- The passage of a single whole type through a letter. -/
theorem heq_passWord_singleton (t : W.T) : HEq (W.passWord c [t]) (W.pass t c) := by
  have hp := hW.obimod_pass t c
  refine (W.heq_passWord_cons c t []).trans ?_
  have e1 : HEq (otensor laws (W.pass t c) (oid laws (W.wword []))) (W.pass t c) :=
    (heq_of_eq (otensor_oid_nil laws _ hp.1)).trans (heq_ocast _ _ _)
  have e2 : HEq (ocast R (v' := (W.word t ++ [c]) ++ W.wword []) rfl (by simp)
      (otensor laws (oid laws (W.word t)) (W.passWord c []))) (oid laws (W.word t ++ [c])) := by
    refine (heq_ocast _ _ _).trans ?_
    refine (heq_otensor rfl rfl (by simp [wword]) (by simp [wword]) HEq.rfl (W.heq_passWord_nil c)).trans ?_
    rw [otensor_oid_oid]
  refine (heq_ocomp (by simp [wword]) (by simp [wword]) (by simp [wword]) e1 e2).trans ?_
  rw [ocomp_oid_right]

/-- **The product of a whole type is passed by every letter** (the whole-lift law `pass_mul`). -/
theorem letterPasses_mul (t : W.T) :
    W.LetterPasses c (ocast R (wword_pair t t).symm (wword_single t).symm (W.mul t)) := by
  unfold LetterPasses
  apply eq_of_heq
  refine (heq_ocomp (by simp [wword]) (by simp [wword]) (by simp [wword]) (heq_passWord_singleton hW c t)
    (heq_otensor (wword_pair t t) (wword_single t) rfl rfl (heq_ocast _ _ _) HEq.rfl)).trans ?_
  rw [hW.pass_mul t c]
  exact heq_ocomp (by simp [wword]) (by simp [wword]) (by simp [wword])
    (heq_otensor rfl rfl (wword_pair t t).symm (wword_single t).symm HEq.rfl (heq_ocast _ _ _).symm) (heq_ocast _ _ _)

/-- **The unit of a whole type is passed by every letter** (the whole-lift law `pass_unit`). -/
theorem letterPasses_unit (t : W.T) :
    W.LetterPasses (V := []) (V' := [t]) c (ocast R rfl (wword_single t).symm (W.unit t)) := by
  unfold LetterPasses
  apply eq_of_heq
  refine (heq_ocomp (by simp [wword]) (by simp [wword]) (by simp [wword]) (heq_passWord_singleton hW c t)
    (heq_otensor rfl (wword_single t) rfl rfl (heq_ocast _ _ _) HEq.rfl)).trans ?_
  refine (heq_of_eq (hW.pass_unit t c)).trans ?_
  refine (heq_ocast _ _ _).trans ?_
  have e3 : HEq (ocomp laws (otensor laws (oid laws [c]) (ocast R rfl (wword_single t).symm (W.unit t)))
      (W.passWord c [])) (ocomp laws (otensor laws (oid laws [c]) (W.unit t)) (oid laws [c])) :=
    heq_ocomp (by simp [wword]) (by simp) (by simp [wword])
      (heq_otensor rfl rfl rfl (wword_single t) HEq.rfl (heq_ocast _ _ _)) (W.heq_passWord_nil c)
  refine HEq.trans ?_ e3.symm
  exact (heq_of_eq (ocomp_oid_right laws _)).symm

/-- **The passage of a whole type through the word of another is passed by every letter** (the mixed braid, cabled):
`r_{t' t} (X ⊗ 1) = (1 ⊗ X) r_{t t'}` for `X = s_{t, t'}` the uncompressed passage. -/
theorem letterPasses_passPhys (t t' : W.T) :
    W.LetterPasses c (ocast R (wword_pair t t').symm (wword_pair t' t).symm (W.passPhys t (W.word t'))) := by
  unfold LetterPasses
  have key := hW.pass_natural_pass t t' c
  -- the right side: the letter passes `t` first, then the crossing
  have A : HEq (ocomp laws (ocast R (List.append_assoc _ _ _) (List.append_assoc _ _ _)
      (otensor laws (W.passPhys t [c]) (oid laws (W.word t')))) (otensor laws (oid laws (W.word t)) (W.pass t' c)))
      (ocomp laws (otensor laws (W.pass t c) (oid laws (W.wword [t'])))
        (ocast R (v' := (W.word t ++ [c]) ++ W.wword [t']) rfl (by simp)
          (otensor laws (oid laws (W.word t)) (W.passWord c [t'])))) :=
    heq_ocomp (by simp [wword]) (by simp [wword]) (by simp [wword])
      ((heq_ocast _ _ _).trans (heq_otensor rfl rfl (by simp [wword]) (by simp [wword])
        (heq_passPhys_single hW t c) (heq_oid (by simp [wword]))))
      ((heq_otensor rfl rfl (by simp [wword]) (by simp [wword]) HEq.rfl
        (heq_passWord_singleton hW c t').symm).trans (heq_ocast _ _ _).symm)
  have eR : HEq (ocomp laws (otensor laws (oid laws [c])
      (ocast R (wword_pair t t').symm (wword_pair t' t).symm (W.passPhys t (W.word t')))) (W.passWord c [t, t']))
      (ocomp laws (W.passPhys t ([c] ++ W.word t')) (otensor laws (oid laws (W.word t)) (W.pass t' c))) := by
    refine (heq_ocomp (by simp [wword]) (by simp [wword]) (by simp [wword])
      (heq_otensor rfl rfl (wword_pair t t') (wword_pair t' t) HEq.rfl (heq_ocast _ _ _))
      ((W.heq_passWord_cons c t [t']).trans A.symm)).trans ?_
    rw [ocomp_assoc]
    exact heq_ocomp rfl rfl rfl (heq_passPhys_append hW t [c] (W.word t')).symm HEq.rfl
  -- the left side: the crossing first, then the letter passes `t`
  have h2 : (W.word t' ++ W.word t) ++ [c] = W.word t' ++ (W.wword [t] ++ [c]) := by simp [wword]
  have I3 : HEq (ocomp laws (ocast R (v' := (W.word t' ++ [c]) ++ W.wword [t]) rfl (by simp)
      (otensor laws (oid laws (W.word t')) (W.passWord c [t])))
      (ocast R (List.append_assoc _ _ _) h2 (otensor laws (W.passPhys t (W.word t')) (oid laws [c]))))
      (W.passPhys t (W.word t' ++ [c])) :=
    (heq_ocomp rfl (by simp [wword]) (by simp [wword])
      ((heq_ocast _ _ _).trans (heq_otensor rfl rfl (by simp [wword]) (by simp [wword]) HEq.rfl
        ((heq_passWord_singleton hW c t).trans (heq_passPhys_single hW t c).symm)))
      ((heq_ocast _ _ _).trans (heq_ocast (List.append_assoc _ _ _) (List.append_assoc _ _ _) _).symm)).trans
      (heq_passPhys_append hW t (W.word t') [c]).symm
  have eL : HEq (ocomp laws (W.passWord c [t', t])
      (otensor laws (ocast R (wword_pair t t').symm (wword_pair t' t).symm (W.passPhys t (W.word t'))) (oid laws [c])))
      (ocomp laws (otensor laws (W.pass t' c) (oid laws (W.word t))) (W.passPhys t (W.word t' ++ [c]))) := by
    refine (heq_ocomp (by simp [wword]) (by simp [wword]) (by simp [wword]) (W.heq_passWord_cons c t' [t])
      ((heq_otensor (wword_pair t t') (wword_pair t' t) rfl rfl (heq_ocast _ _ _) HEq.rfl).trans
        (heq_ocast (List.append_assoc _ _ _) h2 _).symm)).trans ?_
    rw [← ocomp_assoc]
    exact heq_ocomp rfl (by simp [wword]) (by simp [wword])
      (heq_otensor rfl rfl (by simp [wword]) (by simp [wword]) HEq.rfl (heq_oid (by simp [wword]))) I3
  exact eq_of_heq (eL.trans ((heq_of_eq key).symm.trans eR.symm))

/-- **The crossing of two whole types is passed by every letter**: the crossing is the passage of the first type
through the word of the second, between the range projections. -/
theorem letterPasses_cross (t t' : W.T) :
    W.LetterPasses c (ocast R (wword_pair t t').symm (wword_pair t' t).symm (W.cross t t')) := by
  have hX := obimod_passPhys hW t (W.word t')
  have hXc : R.OBimod laws (ocast R (wword_pair t t').symm (wword_pair t' t).symm (W.passPhys t (W.word t'))) :=
    obimod_ocast _ _ hX
  have p1 := letterPasses_ocomp c (obimod_projWord hW [t, t']) hXc (letterPasses_projWord hW c [t, t'])
    (letterPasses_passPhys hW c t t')
  have p2 := letterPasses_ocomp c (obimod_ocomp hXc (obimod_projWord hW [t, t'])) (obimod_projWord hW [t', t]) p1
    (letterPasses_projWord hW c [t', t])
  refine letterPasses_of_heq rfl rfl ?_ p2
  rw [hW.cross_eq t t']
  refine HEq.trans ?_ (heq_ocast _ _ _).symm
  exact heq_ocomp (wword_pair t t') (wword_pair t' t) (wword_pair t' t) (heq_projWord_pair hW t' t)
    (heq_ocomp (wword_pair t t') (wword_pair t t') (wword_pair t' t) (heq_ocast _ _ _) (heq_projWord_pair hW t t'))

/-- **The maps passed by a letter are closed under tensor products** (the two cabled steps). -/
theorem letterPasses_otensor {V V' X X' : List W.T} {g : R.OMap (W.wword V) (W.wword V')}
    {h : R.OMap (W.wword X) (W.wword X')} (hg : R.OBimod laws g) (hh : R.OBimod laws h) (pg : W.LetterPasses c g)
    (ph : W.LetterPasses c h) :
    W.LetterPasses c (ocast R (W.wword_append V X).symm (W.wword_append V' X').symm (otensor laws g h)) := by
  unfold LetterPasses at *
  have I1 : ocomp laws (otensor laws (oid laws (W.wword V')) (W.passWord c X'))
      (otensor laws g (otensor laws h (oid laws [c]))) =
      ocomp laws (otensor laws g (otensor laws (oid laws [c]) h)) (otensor laws (oid laws (W.wword V)) (W.passWord c X))
      := by
    rw [otensor_ocomp_obimod laws _ _ _ _ hg (obimod_passWord hW c X'), ocomp_oid_left laws _ hg.1, ph,
      otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_otensor (obimod_oid laws _) hh), ocomp_oid_right]
  have I2 : ocomp laws (otensor laws (W.passWord c V') (oid laws (W.wword X')))
      (otensor laws (otensor laws g (oid laws [c])) h) =
      ocomp laws (otensor laws (otensor laws (oid laws [c]) g) h) (otensor laws (W.passWord c V) (oid laws (W.wword X)))
      := by
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_otensor hg (obimod_oid laws _)) (obimod_oid laws _),
      ocomp_oid_left laws _ hh.1, pg, otensor_ocomp_obimod laws _ _ _ _ (obimod_passWord hW c V) hh, ocomp_oid_right]
  apply eq_of_heq
  refine (heq_ocomp (by simp [wword]) (by simp [wword]) (by simp [wword]) (heq_passWord_append hW c V' X')
    ((heq_otensor (W.wword_append V X) (W.wword_append V' X') rfl rfl (heq_ocast _ _ _) HEq.rfl).trans
      (heq_otensor_assoc _ _ _))).trans ?_
  unfold passStep
  rw [← ocomp_assoc, ocomp_ocast_rfl_left, I1]
  refine (heq_ocomp rfl rfl rfl HEq.rfl ((heq_ocast _ _ _).trans (heq_ocomp rfl (List.append_assoc _ _ _).symm
    (List.append_assoc _ _ _).symm (heq_otensor_assoc _ _ _).symm
    (heq_ocast rfl (List.append_assoc (W.wword V) [c] (W.wword X)).symm _).symm))).trans ?_
  rw [ocomp_assoc, I2, ← ocomp_assoc]
  exact heq_ocomp (by simp [wword]) (by simp [wword]) (by simp [wword])
    ((heq_otensor_assoc _ _ _).trans (heq_otensor rfl rfl (W.wword_append V X).symm (W.wword_append V' X').symm
      HEq.rfl (heq_ocast _ _ _).symm)) (heq_passWord_append hW c V X).symm

/-- **The maps passed by a letter are closed under adjoints**, on the range projections (unitarity of the passage). -/
theorem letterPasses_oadj {V V' : List W.T} {g : R.OMap (W.wword V) (W.wword V')} (hg : R.OBimod laws g)
    (hgl : ocomp laws (W.projWord V') g = g) (hgr : ocomp laws g (W.projWord V) = g) (pg : W.LetterPasses c g) :
    W.LetterPasses c (oadj laws g) := by
  unfold LetterPasses at *
  have h1 : ocomp laws (oadj laws g) (W.projWord V') = oadj laws g := by
    conv_lhs => rw [← oadj_projWord hW V']
    rw [← oadj_ocomp, hgl]
  have h2 : ocomp laws (W.projWord V) (oadj laws g) = oadj laws g := by
    conv_lhs => rw [← oadj_projWord hW V]
    rw [← oadj_ocomp, hgr]
  have hadj := congrArg (oadj laws) pg
  rw [oadj_ocomp, oadj_ocomp, oadj_otensor laws _ _ hg.2.2 (obimod_oid laws _).2.1,
    oadj_otensor laws _ _ (obimod_oid laws _).2.2 hg.2.1, oadj_oid] at hadj
  have eL : otensor laws (oadj laws g) (oid laws [c]) = ocomp laws (otensor laws (oadj laws g) (oid laws [c]))
      (ocomp laws (oadj laws (W.passWord c V')) (W.passWord c V')) := by
    rw [passWord_isom hW c V', otensor_ocomp_obimod laws _ _ _ _ (obimod_projWord hW V') (obimod_oid laws _), h1,
      ocomp_oid_right]
  rw [eL, ocomp_assoc laws (otensor laws (oadj laws g) (oid laws [c])), hadj,
    ← ocomp_assoc laws (oadj laws (W.passWord c V)), ocomp_assoc laws (W.passWord c V), passWord_coisom hW c V,
    ocomp_assoc, ← otensor_oid_ocomp _ _ _ (obimod_projWord hW V), h2]

/-- **The unit of a word of whole types is passed by every letter.** -/
theorem letterPasses_unitWord (U : List W.T) : W.LetterPasses (V := []) c (W.unitWord U) := by
  unfold LetterPasses
  apply eq_of_heq
  refine (heq_of_eq (passWord_unit hW c U)).trans ((heq_ocast _ _ _).trans ?_)
  exact ((heq_ocomp (by simp [wword]) (by simp [wword]) rfl HEq.rfl (W.heq_passWord_nil c)).trans
    (heq_of_eq (ocomp_oid_right laws _))).symm

omit c in
/-- **A predicate closed under composition and the tensor product, true of the range projections and the
crossings, holds for the moves of a type to the front of a word.** -/
theorem moveLeftW_closed (Q : ∀ {V V' : List W.T}, R.OMap (W.wword V) (W.wword V') → Prop)
    (hcomp : ∀ {V V' V'' : List W.T} {g : R.OMap (W.wword V) (W.wword V')} {h : R.OMap (W.wword V') (W.wword V'')},
      Q g → Q h → Q (ocomp laws h g))
    (htens : ∀ {V V' X X' : List W.T} {g : R.OMap (W.wword V) (W.wword V')} {h : R.OMap (W.wword X) (W.wword X')},
      Q g → Q h → Q (ocast R (W.wword_append V X).symm (W.wword_append V' X').symm (otensor laws g h)))
    (hproj : ∀ V, Q (W.projWord V))
    (hcross : ∀ t t', Q (ocast R (wword_pair t t').symm (wword_pair t' t).symm (W.cross t t'))) (t : W.T) :
    ∀ U V : List W.T, Q (W.moveLeftW t U V)
  | [], V => hproj (t :: V)
  | t' :: U, V => by
    have hA := htens (hcross t' t) (hproj (U ++ V))
    have hB := htens (hproj [t']) (moveLeftW_closed @Q @hcomp @htens hproj hcross t U V)
    have hC := hcomp hB hA
    have e : ocomp laws (ocast R (W.wword_append [t', t] (U ++ V)).symm (W.wword_append [t, t'] (U ++ V)).symm
        (otensor laws (ocast R (wword_pair t' t).symm (wword_pair t t').symm (W.cross t' t)) (W.projWord (U ++ V))))
        (ocast R (W.wword_append [t'] (U ++ t :: V)).symm (W.wword_append [t'] (t :: (U ++ V))).symm
          (otensor laws (W.projWord [t']) (W.moveLeftW t U V))) = W.moveLeftW t (t' :: U) V := by
      apply eq_of_heq
      rw [moveLeftW]
      exact heq_ocomp rfl (by simp [wword]) rfl
        ((heq_ocast _ _ _).trans ((heq_otensor (wword_pair t' t) (wword_pair t t') rfl rfl (heq_ocast _ _ _)
          HEq.rfl).trans (heq_ocast _ _ _).symm))
        ((heq_ocast _ _ _).trans ((heq_otensor (wword_single t') (wword_single t') rfl rfl
          (heq_projWord_single hW t') HEq.rfl).trans (heq_ocast _ _ _).symm))
    rw [← e]
    exact hC

omit c in
/-- **The same predicate, true of the products of the types, holds for the products of the words**
`mulWord U` (read as a map from the doubled word). -/
theorem mulWord_closed (Q : ∀ {V V' : List W.T}, R.OMap (W.wword V) (W.wword V') → Prop)
    (hcomp : ∀ {V V' V'' : List W.T} {g : R.OMap (W.wword V) (W.wword V')} {h : R.OMap (W.wword V') (W.wword V'')},
      Q g → Q h → Q (ocomp laws h g))
    (htens : ∀ {V V' X X' : List W.T} {g : R.OMap (W.wword V) (W.wword V')} {h : R.OMap (W.wword X) (W.wword X')},
      Q g → Q h → Q (ocast R (W.wword_append V X).symm (W.wword_append V' X').symm (otensor laws g h)))
    (hproj : ∀ V, Q (W.projWord V))
    (hcross : ∀ t t', Q (ocast R (wword_pair t t').symm (wword_pair t' t).symm (W.cross t t')))
    (hmul : ∀ t, Q (ocast R (wword_pair t t).symm (wword_single t).symm (W.mul t))) :
    ∀ U : List W.T, Q (ocast R (W.wword_append U U).symm rfl (W.mulWord U))
  | [] => hproj []
  | t :: U => by
    have hA := htens (hmul t) (mulWord_closed @Q @hcomp @htens hproj hcross hmul U)
    have hB := htens (hproj [t]) (moveLeftW_closed hW @Q @hcomp @htens hproj hcross t U U)
    have hC := hcomp hB hA
    have e : ocomp laws (ocast R (W.wword_append [t, t] (U ++ U)).symm (W.wword_append [t] U).symm
        (otensor laws (ocast R (wword_pair t t).symm (wword_single t).symm (W.mul t))
          (ocast R (W.wword_append U U).symm rfl (W.mulWord U))))
        (ocast R (W.wword_append [t] (U ++ t :: U)).symm (W.wword_append [t] (t :: (U ++ U))).symm
          (otensor laws (W.projWord [t]) (W.moveLeftW t U U))) =
        ocast R (W.wword_append (t :: U) (t :: U)).symm rfl (W.mulWord (t :: U)) := by
      apply eq_of_heq
      refine HEq.trans ?_ (heq_ocast _ _ _).symm
      rw [mulWord]
      exact heq_ocomp (by simp [wword]) (by simp [wword]) (by simp [wword])
        ((heq_ocast _ _ _).trans ((heq_otensor (wword_pair t t) (wword_single t) (W.wword_append U U) rfl
          (heq_ocast _ _ _) (heq_ocast _ _ _)).trans (heq_ocast _ _ _).symm))
        ((heq_ocast _ _ _).trans ((heq_otensor (wword_single t) (wword_single t) rfl rfl
          (heq_projWord_single hW t) HEq.rfl).trans (heq_ocast _ _ _).symm))
    rw [← e]
    exact hC

omit c in
/-- **The product of a word of whole types is neutral.** -/
theorem neutralMap_mulWord (U : List W.T) : W.NeutralMap (ocast R (W.wword_append U U).symm rfl (W.mulWord U)) :=
  mulWord_closed hW (fun {V V'} g => W.NeutralMap (U := V) (U' := V') g) (fun hg hh => neutralMap_ocomp hW hg hh)
    (fun hg hh => neutralMap_otensor hW hg hh) (neutralMap_projWord hW) (neutralMap_cross hW) (neutralMap_mul hW) U

/-- **The product of a word of whole types is passed by every letter.** -/
theorem letterPasses_mulWord (U : List W.T) :
    R.OBimod laws (ocast R (W.wword_append U U).symm rfl (W.mulWord U)) ∧
      W.LetterPasses c (ocast R (W.wword_append U U).symm rfl (W.mulWord U)) :=
  mulWord_closed hW (fun {V V'} g => R.OBimod laws g ∧ W.LetterPasses (V := V) (V' := V') c g)
    (fun hg hh => ⟨obimod_ocomp hh.1 hg.1, letterPasses_ocomp c hg.1 hh.1 hg.2 hh.2⟩)
    (fun hg hh => ⟨obimod_ocast _ _ (obimod_otensor hg.1 hh.1), letterPasses_otensor hW c hg.1 hh.1 hg.2 hh.2⟩)
    (fun V => ⟨obimod_projWord hW V, letterPasses_projWord hW c V⟩)
    (fun t t' => ⟨obimod_ocast _ _ (hW.obimod_cross t t'), letterPasses_cross hW c t t'⟩)
    (fun t => ⟨obimod_ocast _ _ (hW.obimod_mul t), letterPasses_mul hW c t⟩) U

/-- **The adjoint unit of a word of whole types is passed by every letter.** -/
theorem letterPasses_oadj_unitWord (U : List W.T) : W.LetterPasses (V' := []) c (oadj laws (W.unitWord U)) :=
  letterPasses_oadj hW c (obimod_unitWord hW U) (projWord_unitWord hW U)
    (show ocomp laws (W.unitWord U) (oid laws []) = W.unitWord U from ocomp_oid_right laws _)
    (letterPasses_unitWord hW c U)

end Passes

end WholeLifts

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
