module

public import SymPlGH.Evaluation.Odd.Record.Wire.WireOps
public import SymPlGH.Evaluation.Odd.Record.PassNaturalTensor
public import SymPlGH.Evaluation.Odd.Record.PassCompress

@[expose] public section

attribute [local simp] Function.swap

/-!
# The action of moving inputs splits at a cut

Lemma 15.24 (the remaining inputs pass the earlier letters by their supplied
passages; each entry is computed down the tree, a moving neutral input passing every ordinary letter by a
fixed map and meeting its action at its letter), Lemma 15.16.

* `passWord_adj_natural_of`: a bimodule map whose adjoint passes the physical letters is carried past the adjoint
  passages.
* `passWord_adj_idTensor`: `1_{H_{I₁}} ⊗ z` is carried past the adjoint passages for a neutral (uncut) `z`.
* `capBack_natural`: the cap of a dual letter against its input letter after the adjoint passage commutes with
  such maps.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace VerificationData

open RecordDatum

/-- Equalities of words of letters, by the flattening rules. -/
scoped macro "jsimp" : tactic => `(tactic| simp [jflat_cons, jflat_append, jflat_nil])

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

/-- **The adjoint passages are natural for a bimodule map whose adjoint passes the letters**:
`pass_W^* (1_b ⊗ f) = (f ⊗ 1_b) pass_U^*`. -/
theorem passWord_adj_natural_of {U W : List (Fin V.pieces)} (f : R.OMap (R.jflat V.base U) (R.jflat V.base W))
    (hf : R.OBimod laws f) (hn : R.PassNatural laws V.pass (oadj laws f)) (b : Fin R.letters) :
    ocomp laws (oadj laws (passWord laws V.pass b W)) (otensor laws (oid laws [b]) f) =
      ocomp laws (otensor laws f (oid laws [b])) (oadj laws (passWord laws V.pass b U)) := by
  have hba := obimod_oadj laws hf
  have h' := congrArg (oadj laws) (hn b)
  rw [oadj_ocomp, oadj_ocomp, oadj_otensor laws _ _ hba.2.2 (leftComm_oid laws _),
    oadj_otensor laws _ _ (olin_oid _) hba.2.1, oadj_oadj laws f hf.1, oadj_oid] at h'
  exact h'.symm

/-- The identity passes the physical letters. -/
theorem passNatural_oid (U : List (Fin V.pieces)) :
    R.PassNatural laws V.pass (oid laws (R.jflat V.base U)) := by
  intro b
  have hP := obimod_passWord laws V.pass V.obimod_pass b U
  rw [otensor_oid_oid, otensor_oid_oid, ocomp_oid_right, ocomp_oid_left laws _ hP.1]

/-- `1_{H_{I₁}} ⊗ z` as a map of the words of pieces `I₁ W → I₁ W'`. -/
abbrev idTensor (I₁ : List (Fin V.pieces)) {W W' : List (Fin V.pieces)}
    (z : R.OMap (R.jflat V.base W) (R.jflat V.base W')) :
    R.OMap (R.jflat V.base (I₁ ++ W)) (R.jflat V.base (I₁ ++ W')) :=
  ocast R (jflat_append V.base I₁ W).symm (jflat_append V.base I₁ W').symm
    (otensor laws (oid laws (R.jflat V.base I₁)) z)

/-- The identity tensor of a bimodule map is a bimodule map. -/
theorem obimod_idTensor (I₁ : List (Fin V.pieces)) {W W' : List (Fin V.pieces)}
    {z : R.OMap (R.jflat V.base W) (R.jflat V.base W')} (hz : R.OBimod laws z) :
    R.OBimod laws (V.idTensor I₁ z) :=
  obimod_ocast _ _ (obimod_otensor (obimod_oid laws _) hz)

/-- **`1_{H_{I₁}} ⊗ z` is carried past the adjoint passages** for a neutral uncut `z` (Section 15). -/
theorem passWord_adj_idTensor (I₁ : List (Fin V.pieces)) {W W' : List (Fin V.pieces)}
    (z : R.OMap (R.jflat V.base W) (R.jflat V.base W')) (hz : z ∈ V.neutral W W') (b : Fin R.letters) :
    ocomp laws (oadj laws (passWord laws V.pass b (I₁ ++ W'))) (otensor laws (oid laws [b]) (V.idTensor I₁ z)) =
      ocomp laws (otensor laws (V.idTensor I₁ z) (oid laws [b])) (oadj laws (passWord laws V.pass b (I₁ ++ W))) := by
  have hzb := V.obimod_neutral hz
  have hza := V.neutral_adj z hz
  refine V.passWord_adj_natural_of _ (V.obimod_idTensor I₁ hzb) ?_ b
  have e : oadj laws (V.idTensor I₁ z) =
      ocast R (jflat_append V.base I₁ W').symm (jflat_append V.base I₁ W).symm
        (otensor laws (oid laws (R.jflat V.base I₁)) (oadj laws z)) := by
    rw [idTensor, ← ocast_oadj, oadj_otensor laws _ _ (olin_oid _) hzb.2.1, oadj_oid]
  rw [e]
  exact passNatural_otensor V.pass V.obimod_pass _ _ (obimod_oid laws _) (V.obimod_neutral hza)
    (V.passNatural_oid I₁) (fun b => V.pass_natural (oadj laws z) b hza)

omit V in
/-- Composing a target-transported map is transporting the composite. -/
alias ocomp_ocast_left' := SymPlGH.Evaluation.Odd.Record.RecordDatum.ocomp_ocast_rfl_left

/-- **The cap of a dual letter after its adjoint passage commutes with a map carried past the adjoint passages**:
`capBack_{U'} ((1 ⊗ f) ⊗ 1) = (f ⊗ 1) capBack_U`. -/
theorem capBack_natural (a : Fin V.pieces) {U U' : List (Fin V.pieces)}
    (f : R.OMap (R.jflat V.base U) (R.jflat V.base U')) (hf : R.OBimod laws f)
    (hA : ocomp laws (oadj laws (passWord laws V.pass (R.dual (V.base a)) U'))
        (otensor laws (oid laws [R.dual (V.base a)]) f) =
      ocomp laws (otensor laws f (oid laws [R.dual (V.base a)]))
        (oadj laws (passWord laws V.pass (R.dual (V.base a)) U))) :
    ocomp laws (V.capBack a U') (otensor laws (otensor laws (oid laws [R.dual (V.base a)]) f) (oid laws [V.base a])) =
      ocomp laws (otensor laws f (oid laws [])) (V.capBack a U) := by
  have hP := obimod_oadj laws (obimod_passWord laws V.pass V.obimod_pass (R.dual (V.base a)) U)
  have h1f := obimod_otensor (obimod_oid laws [R.dual (V.base a)]) hf
  unfold capBack
  rw [← ocomp_assoc, ocomp_ocast_left', ← otensor_ocomp_oid _ _ h1f, hA, otensor_ocomp_oid _ _ hP]
  have hT : HEq (otensor laws (otensor laws f (oid laws [R.dual (V.base a)])) (oid laws [V.base a]))
      (otensor laws f (oid laws ([R.dual (V.base a)] ++ [V.base a]))) :=
    (heq_otensor_assoc _ _ _).trans (heq_otensor rfl rfl rfl rfl HEq.rfl (heq_of_eq (otensor_oid_oid laws _ _)))
  have hL : HEq (ocast R rfl (List.append_assoc (R.jflat V.base U') [R.dual (V.base a)] [V.base a])
        (ocomp laws (otensor laws (otensor laws f (oid laws [R.dual (V.base a)])) (oid laws [V.base a]))
          (otensor laws (oadj laws (passWord laws V.pass (R.dual (V.base a)) U)) (oid laws [V.base a]))))
      (ocomp laws (otensor laws f (oid laws ([R.dual (V.base a)] ++ [V.base a])))
        (ocast R rfl (List.append_assoc (R.jflat V.base U) [R.dual (V.base a)] [V.base a])
          (otensor laws (oadj laws (passWord laws V.pass (R.dual (V.base a)) U)) (oid laws [V.base a])))) :=
    (heq_ocast _ _ _).trans (heq_ocomp rfl (List.append_assoc _ _ _) (List.append_assoc _ _ _) hT
      (heq_ocast _ _ _).symm)
  rw [eq_of_heq hL, ocomp_assoc, ocomp_assoc, otensor_ocomp_obimod laws _ _ _ _ hf (obimod_ocap laws _),
    otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _), ocomp_oid_left laws f hf.1,
    ocomp_oid_right, ocomp_oid_right, ocomp_oid_left laws _ (obimod_ocap laws _).1]

variable (W I₂ W₂ : List (Fin V.pieces)) (z : R.OMap (R.jflat V.base W) (R.jflat V.base (I₂ ++ W₂)))

/-- The left side of `bendW_append`: `bendW (I₁ I₂) W₂ ∘ ((1_{H_{I₁}} ⊗ z) ⊗ 1_T)`. -/
def appendLHS (I₁ : List (Fin V.pieces)) :
    R.OMap (R.jflat V.base (I₁ ++ W) ++ (I₁ ++ I₂).map V.base) ((I₁ ++ I₂).map V.base ++ R.jflat V.base W₂) :=
  ocomp laws (V.bendW (I₁ ++ I₂) W₂)
    (ocast R rfl (by simp [jflat_append]) (otensor laws (V.idTensor I₁ z) (oid laws ((I₁ ++ I₂).map V.base))))

/-- The right side of `bendW_append`: `(1_{T₁} ⊗ wireOp W I₂ W₂ z) ∘ (bendW I₁ W ⊗ 1_{T₂})`. -/
def appendRHS (I₁ : List (Fin V.pieces)) :
    R.OMap (((R.jflat V.base I₁ ++ R.jflat V.base W) ++ I₁.map V.base) ++ I₂.map V.base)
      (I₁.map V.base ++ (I₂.map V.base ++ R.jflat V.base W₂)) :=
  ocomp laws (ocast R (by simp) rfl (otensor laws (oid laws (I₁.map V.base)) (V.wireOp W I₂ W₂ z)))
    (ocast R rfl (List.append_assoc _ _ _) (otensor laws (V.bendW I₁ W) (oid laws (I₂.map V.base))))

/-- The common form of the two sides of the step of `bendW_append` at `a I₁`. -/
def appendMid (a : Fin V.pieces) (I₁ : List (Fin V.pieces)) :=
  otensor laws (oid laws [V.base a])
    (ocomp laws (V.appendRHS W I₂ W₂ z I₁) (ocast R rfl (by simp [jflat_cons, jflat_append, jflat_nil])
      (otensor laws (V.capBack a (I₁ ++ W)) (oid laws ((I₁ ++ I₂).map V.base)))))

/-- The right-hand side of the append law for `a :: I₁` in terms of the middle term. -/
theorem appendRHS_cons (hz : z ∈ V.neutral W (I₂ ++ W₂)) (a : Fin V.pieces) (I₁ : List (Fin V.pieces)) :
    HEq (V.appendRHS W I₂ W₂ z (a :: I₁)) (V.appendMid W I₂ W₂ z a I₁) := by
  have hzb := V.obimod_neutral hz
  have hwO := V.obimod_wireOp W I₂ W₂ hzb
  have hf := V.obimod_idTensor I₁ hzb
  have hB := V.obimod_bendW (I₁ ++ I₂) W₂
  have hbW := V.obimod_bendW I₁ W
  have hcb := V.obimod_capBack a (I₁ ++ W)
  unfold appendRHS appendMid
  have r1 : HEq (ocast R (u' := (a :: I₁).map V.base ++ (R.jflat V.base W ++ I₂.map V.base)) (by simp) rfl
        (otensor laws (oid laws ((a :: I₁).map V.base)) (V.wireOp W I₂ W₂ z)))
      (otensor laws (oid laws [V.base a])
        (ocast R (u' := (I₁.map V.base ++ R.jflat V.base W) ++ I₂.map V.base) (by simp) rfl
          (otensor laws (oid laws (I₁.map V.base)) (V.wireOp W I₂ W₂ z)))) :=
    (heq_ocast _ _ _).trans ((heq_otensor rfl rfl rfl rfl
      (heq_of_eq (otensor_oid_oid laws [V.base a] (I₁.map V.base)).symm) HEq.rfl).trans
        ((heq_otensor_assoc _ _ _).trans (heq_otensor rfl rfl (by simp) rfl HEq.rfl (heq_ocast _ _ _).symm)))
  have hCb : R.OBimod laws (otensor laws (oid laws [V.base a])
      (ocast R (v' := (R.jflat V.base I₁ ++ R.jflat V.base W) ++ I₁.map V.base) rfl (by jsimp)
        (otensor laws (V.capBack a (I₁ ++ W)) (oid laws (I₁.map V.base))))) :=
    obimod_otensor (obimod_oid laws _) (obimod_ocast _ _ (obimod_otensor hcb (obimod_oid laws _)))
  have r2 : HEq (V.bendW (a :: I₁) W)
      (ocomp laws (otensor laws (oid laws [V.base a]) (V.bendW I₁ W))
        (otensor laws (oid laws [V.base a])
          (ocast R (v' := (R.jflat V.base I₁ ++ R.jflat V.base W) ++ I₁.map V.base) rfl (by jsimp)
            (otensor laws (V.capBack a (I₁ ++ W)) (oid laws (I₁.map V.base)))))) := by
    rw [bendW]
    exact heq_ocast _ _ _
  have r3 : HEq (ocast R rfl (List.append_assoc _ _ _)
        (otensor laws (V.bendW (a :: I₁) W) (oid laws (I₂.map V.base))))
      (ocomp laws (otensor laws (oid laws [V.base a]) (otensor laws (V.bendW I₁ W) (oid laws (I₂.map V.base))))
        (otensor laws (oid laws [V.base a]) (otensor laws
          (ocast R (v' := (R.jflat V.base I₁ ++ R.jflat V.base W) ++ I₁.map V.base) rfl (by jsimp)
            (otensor laws (V.capBack a (I₁ ++ W)) (oid laws (I₁.map V.base)))) (oid laws (I₂.map V.base))))) := by
    refine (heq_ocast _ _ _).trans ((heq_otensor (by jsimp) rfl rfl rfl r2 HEq.rfl).trans ?_)
    rw [otensor_ocomp_oid _ _ hCb]
    exact heq_ocomp (by jsimp) (by jsimp) (by jsimp) (heq_otensor_assoc _ _ _) (heq_otensor_assoc _ _ _)
  refine (heq_ocomp ?e1 ?e2 ?e3 r1 r3).trans ?body
  case body =>
    rw [← oid_otensor_ocomp _ _ (obimod_otensor hbW (obimod_oid laws _)),
      ← oid_otensor_ocomp _ _ (obimod_ocast _ _ (obimod_otensor (obimod_oid laws _) hwO))]
    refine heq_otensor rfl rfl (by jsimp) (by jsimp) HEq.rfl ?_
    rw [appendRHS, ← ocomp_assoc]
    refine heq_ocomp (by jsimp) (by jsimp) (by jsimp) ((heq_ocast _ _ _).trans (heq_ocast _ _ _).symm)
      (heq_ocomp (by jsimp) (by jsimp) (by jsimp) (heq_ocast _ _ _).symm ?_)
    refine (heq_otensor (by jsimp) (by jsimp) rfl rfl (heq_ocast _ _ _) HEq.rfl).trans ?_
    refine (heq_otensor_assoc _ _ _).trans ?_
    refine HEq.trans ?_ (heq_ocast _ _ _).symm
    refine heq_otensor rfl rfl (by simp) (by simp) HEq.rfl ?_
    exact (heq_of_eq (otensor_oid_oid laws _ _)).trans (heq_oid (List.map_append ..).symm)
  all_goals jsimp

/-- The left-hand side of the append law for `a :: I₁` in terms of the middle term. -/
theorem appendLHS_cons (hz : z ∈ V.neutral W (I₂ ++ W₂)) (a : Fin V.pieces) (I₁ : List (Fin V.pieces))
    (ih : HEq (V.appendLHS W I₂ W₂ z I₁) (V.appendRHS W I₂ W₂ z I₁)) :
    HEq (V.appendLHS W I₂ W₂ z (a :: I₁)) (V.appendMid W I₂ W₂ z a I₁) := by
  have hzb := V.obimod_neutral hz
  have hwO := V.obimod_wireOp W I₂ W₂ hzb
  have hf := V.obimod_idTensor I₁ hzb
  have hB := V.obimod_bendW (I₁ ++ I₂) W₂
  have hbW := V.obimod_bendW I₁ W
  have hcb := V.obimod_capBack a (I₁ ++ W)
  unfold appendLHS appendMid
  have hCbL : R.OBimod laws (ocast R (v' := (R.jflat V.base (I₁ ++ I₂) ++ R.jflat V.base W₂) ++ (I₁ ++ I₂).map V.base)
      rfl (by jsimp) (otensor laws (V.capBack a (I₁ ++ (I₂ ++ W₂))) (oid laws ((I₁ ++ I₂).map V.base)))) :=
    obimod_ocast _ _ (obimod_otensor (V.obimod_capBack a _) (obimod_oid laws _))
  have hM : R.OBimod laws (otensor laws (otensor laws (oid laws [R.dual (V.base a)]) (V.idTensor I₁ z))
      (oid laws [V.base a])) :=
    obimod_otensor (obimod_otensor (obimod_oid laws _) hf) (obimod_oid laws _)
  have l1 : HEq (V.bendW (a :: (I₁ ++ I₂)) W₂)
      (ocomp laws (otensor laws (oid laws [V.base a]) (V.bendW (I₁ ++ I₂) W₂))
        (otensor laws (oid laws [V.base a])
          (ocast R (v' := (R.jflat V.base (I₁ ++ I₂) ++ R.jflat V.base W₂) ++ (I₁ ++ I₂).map V.base) rfl
            (by jsimp) (otensor laws (V.capBack a (I₁ ++ (I₂ ++ W₂))) (oid laws ((I₁ ++ I₂).map V.base)))))) := by
    rw [bendW]
    refine (heq_ocast _ _ _).trans (heq_ocomp ?b1 rfl rfl HEq.rfl (heq_otensor rfl rfl ?b2 rfl HEq.rfl
      ((heq_ocast _ _ _).trans ((heq_otensor ?b3 ?b4 rfl rfl (V.heq_capBack a (List.append_assoc I₁ I₂ W₂))
        HEq.rfl).trans (heq_ocast _ _ _).symm))))
    all_goals jsimp
  have lE : HEq (otensor laws (oid laws ([R.dual (V.base a)] ++ R.jflat V.base I₁)) z)
      (otensor laws (oid laws [R.dual (V.base a)]) (V.idTensor I₁ z)) :=
    (heq_otensor rfl rfl rfl rfl (heq_of_eq (otensor_oid_oid laws _ _).symm) HEq.rfl).trans
      ((heq_otensor_assoc _ _ _).trans (heq_otensor rfl rfl (by jsimp) (by jsimp) HEq.rfl (heq_ocast _ _ _).symm))
  have l2 : HEq (ocast R (v' := (R.jflat V.base (a :: (I₁ ++ I₂)) ++ R.jflat V.base W₂) ++
        (a :: (I₁ ++ I₂)).map V.base) rfl (by jsimp)
        (otensor laws (V.idTensor (a :: I₁) z) (oid laws ((a :: (I₁ ++ I₂)).map V.base))))
      (otensor laws (oid laws [V.base a])
        (otensor laws (otensor laws (otensor laws (oid laws [R.dual (V.base a)]) (V.idTensor I₁ z))
          (oid laws [V.base a])) (oid laws ((I₁ ++ I₂).map V.base)))) := by
    have lA : HEq (V.idTensor (a :: I₁) z)
        (otensor laws (oid laws [V.base a]) (otensor laws (oid laws ([R.dual (V.base a)] ++ R.jflat V.base I₁)) z)) :=
      (heq_ocast _ _ _).trans ((heq_otensor (by jsimp) (by jsimp) rfl rfl (heq_oid (by jsimp))
        HEq.rfl).trans ((heq_otensor rfl rfl rfl rfl (heq_of_eq (otensor_oid_oid laws _ _).symm)
          HEq.rfl).trans (heq_otensor_assoc _ _ _)))
    refine (heq_ocast _ _ _).trans ?_
    refine (heq_otensor (by jsimp) (by jsimp) rfl rfl lA
      (heq_of_eq (otensor_oid_oid laws [V.base a] ((I₁ ++ I₂).map V.base)).symm)).trans ?_
    refine (heq_otensor_assoc _ _ _).trans (heq_otensor rfl rfl (by jsimp) (by jsimp) HEq.rfl ?_)
    refine (heq_otensor_assoc _ _ _).symm.trans ?_
    exact heq_otensor (by jsimp) (by jsimp) rfl rfl (heq_otensor (by jsimp) (by jsimp) rfl rfl lE HEq.rfl) HEq.rfl
  refine (heq_ocomp ?a1 ?a2 ?a3 l1 l2).trans ?amain
  case amain =>
    rw [← ocomp_assoc, ← oid_otensor_ocomp _ _ hCbL, ← oid_otensor_ocomp _ _ hB]
    refine heq_otensor rfl rfl ?a4 ?a5 HEq.rfl ?inner
    case inner =>
      rw [ocomp_ocast_left', ← otensor_ocomp_oid _ _ hM]
      have e1 : otensor laws (ocomp laws (V.capBack a (I₁ ++ (I₂ ++ W₂)))
            (otensor laws (otensor laws (oid laws [R.dual (V.base a)]) (V.idTensor I₁ z)) (oid laws [V.base a])))
            (oid laws ((I₁ ++ I₂).map V.base)) =
          ocomp laws (otensor laws (otensor laws (V.idTensor I₁ z) (oid laws [])) (oid laws ((I₁ ++ I₂).map V.base)))
            (otensor laws (V.capBack a (I₁ ++ W)) (oid laws ((I₁ ++ I₂).map V.base))) := by
        rw [V.capBack_natural a _ hf (V.passWord_adj_idTensor I₁ z hz _), otensor_ocomp_oid _ _ hcb]
      have k2 : HEq (otensor laws (otensor laws (V.idTensor I₁ z) (oid laws [])) (oid laws ((I₁ ++ I₂).map V.base)))
          (ocast R (v' := (R.jflat V.base (I₁ ++ I₂) ++ R.jflat V.base W₂) ++ (I₁ ++ I₂).map V.base) rfl (by jsimp)
            (otensor laws (V.idTensor I₁ z) (oid laws ((I₁ ++ I₂).map V.base)))) :=
        (heq_otensor_assoc _ _ _).trans ((heq_otensor rfl rfl rfl rfl HEq.rfl
          (heq_of_eq (otensor_oid_oid laws [] _))).trans (heq_ocast _ _ _).symm)
      have ih' : HEq (ocomp laws (V.bendW (I₁ ++ I₂) W₂)
          (ocast R (v' := (R.jflat V.base (I₁ ++ I₂) ++ R.jflat V.base W₂) ++ (I₁ ++ I₂).map V.base) rfl (by jsimp)
            (otensor laws (V.idTensor I₁ z) (oid laws ((I₁ ++ I₂).map V.base))))) (V.appendRHS W I₂ W₂ z I₁) := by
        unfold appendLHS at ih
        exact ih
      have s2 : HEq (ocomp laws (V.bendW (I₁ ++ I₂) W₂)
          (ocast R (v' := (R.jflat V.base (I₁ ++ I₂) ++ R.jflat V.base W₂) ++ (I₁ ++ I₂).map V.base) rfl (by jsimp)
            (otensor laws (otensor laws (V.idTensor I₁ z) (oid laws [])) (oid laws ((I₁ ++ I₂).map V.base)))))
          (V.appendRHS W I₂ W₂ z I₁) :=
        (heq_ocomp ?c0 rfl rfl HEq.rfl ((heq_ocast _ _ _).trans k2)).trans ih'
      have s1 : ocast R (v' := (R.jflat V.base (I₁ ++ I₂) ++ R.jflat V.base W₂) ++ (I₁ ++ I₂).map V.base) rfl (by jsimp)
          (otensor laws (ocomp laws (V.capBack a (I₁ ++ (I₂ ++ W₂)))
            (otensor laws (otensor laws (oid laws [R.dual (V.base a)]) (V.idTensor I₁ z)) (oid laws [V.base a])))
            (oid laws ((I₁ ++ I₂).map V.base))) =
          ocomp laws (ocast R (v' := (R.jflat V.base (I₁ ++ I₂) ++ R.jflat V.base W₂) ++ (I₁ ++ I₂).map V.base) rfl
            (by jsimp)
            (otensor laws (otensor laws (V.idTensor I₁ z) (oid laws [])) (oid laws ((I₁ ++ I₂).map V.base))))
            (otensor laws (V.capBack a (I₁ ++ W)) (oid laws ((I₁ ++ I₂).map V.base))) := by
        rw [e1, ocomp_ocast_left']
      rw [s1, ocomp_assoc]
      refine heq_ocomp ?d2 ?d3 ?d4 s2 (heq_ocast _ _ _).symm
      all_goals jsimp
    all_goals jsimp
  all_goals jsimp

/-- **The bend with leaving wires splits at a cut** (Section 15): for a neutral uncut
`z : H_W → H_{I₂} H_{W₂}`,
`bendW (I₁ I₂) W₂ ∘ ((1_{H_{I₁}} ⊗ z) ⊗ 1_T) = (1_{T₁} ⊗ wireOp W I₂ W₂ z) ∘ (bendW I₁ W ⊗ 1_{T₂})`. -/
theorem bendW_append (hz : z ∈ V.neutral W (I₂ ++ W₂)) :
    ∀ I₁ : List (Fin V.pieces), HEq (V.appendLHS W I₂ W₂ z I₁) (V.appendRHS W I₂ W₂ z I₁)
  | [] => by
    unfold appendLHS appendRHS
    have hzb := V.obimod_neutral hz
    have hwO := V.obimod_wireOp W I₂ W₂ hzb
    have hz0 : HEq (V.idTensor [] z) z :=
      (heq_ocast _ _ _).trans (heq_of_eq (oid_nil_otensor laws z hzb.1))
    refine HEq.trans (b := V.wireOp W I₂ W₂ z) ?_ ?_
    · unfold wireOp
      refine heq_ocomp (by simp [jflat_nil]) rfl rfl HEq.rfl ?_
      refine (heq_ocast _ _ _).trans (HEq.trans ?_ (heq_ocast _ _ _).symm)
      exact heq_otensor (by simp [jflat_nil]) rfl rfl rfl hz0 HEq.rfl
    · have k1 : HEq (ocast R (u' := ([] : List (Fin V.pieces)).map V.base ++ (R.jflat V.base W ++ I₂.map V.base))
            (by simp) rfl (otensor laws (oid laws (([] : List (Fin V.pieces)).map V.base))
            (V.wireOp W I₂ W₂ z))) (V.wireOp W I₂ W₂ z) :=
        (heq_ocast _ _ _).trans (heq_of_eq (oid_nil_otensor laws _ hwO.1))
      have k0 : HEq (V.bendW [] W) (oid laws (R.jflat V.base W)) := heq_ocast _ _ _
      have k2 : HEq (ocast R rfl (List.append_assoc _ _ _) (otensor laws (V.bendW [] W) (oid laws (I₂.map V.base))))
          (oid laws (R.jflat V.base W ++ I₂.map V.base)) :=
        (heq_ocast _ _ _).trans ((heq_otensor (by simp [jflat_nil]) (by simp) rfl rfl k0 HEq.rfl).trans
          (heq_of_eq (otensor_oid_oid laws _ _)))
      refine HEq.symm ((heq_ocomp (by simp [jflat_nil]) (by simp) rfl k1 k2).trans ?_)
      exact heq_of_eq (ocomp_oid_right laws _)
  | a :: I₁ => (V.appendLHS_cons W I₂ W₂ z hz a I₁ (bendW_append hz I₁)).trans
      (V.appendRHS_cons W I₂ W₂ z hz a I₁).symm

variable {W I₂ W₂ z} in
/-- **The action with moving inputs splits at a cut** (Section 15): for wires `W` crossing the cut between
`I₁` and `I₂`, a bimodule map `z₁ : H_{W₁} → H_{I₁} H_W` and a neutral uncut map `z₂ : H_W → H_{I₂} H_{W₂}`,
`wireOp W₁ (I₁ I₂) W₂ ((1_{H_{I₁}} ⊗ z₂) z₁) = (1_{T₁} ⊗ wireOp W I₂ W₂ z₂)(wireOp W₁ I₁ W z₁ ⊗ 1_{T₂})`. -/
theorem wireOp_append (hz : z ∈ V.neutral W (I₂ ++ W₂)) (W₁ I₁ : List (Fin V.pieces))
    (z₁ : R.OMap (R.jflat V.base W₁) (R.jflat V.base (I₁ ++ W))) (hz₁ : R.OBimod laws z₁) :
    HEq (V.wireOp W₁ (I₁ ++ I₂) W₂ (ocast R (v' := R.jflat V.base ((I₁ ++ I₂) ++ W₂)) rfl (by rw [List.append_assoc])
          (ocomp laws (V.idTensor I₁ z) z₁)))
      (ocomp laws (ocast R (by simp) rfl (otensor laws (oid laws (I₁.map V.base)) (V.wireOp W I₂ W₂ z)))
        (ocast R rfl (List.append_assoc _ _ _) (otensor laws (V.wireOp W₁ I₁ W z₁) (oid laws (I₂.map V.base))))) := by
  have hbW := V.obimod_bendW I₁ W
  have hzt : R.OBimod laws (ocast R (v' := (R.jflat V.base I₁ ++ R.jflat V.base W) ++ I₁.map V.base) rfl (by jsimp)
      (otensor laws z₁ (oid laws (I₁.map V.base)))) := obimod_ocast _ _ (obimod_otensor hz₁ (obimod_oid laws _))
  have hA := V.bendW_append W I₂ W₂ z hz I₁
  unfold appendLHS appendRHS at hA
  -- the left side
  have l1 : HEq (ocast R (v' := (R.jflat V.base (I₁ ++ I₂) ++ R.jflat V.base W₂) ++ (I₁ ++ I₂).map V.base) rfl
        (by jsimp) (otensor laws (ocast R (v' := R.jflat V.base ((I₁ ++ I₂) ++ W₂)) rfl (by rw [List.append_assoc])
          (ocomp laws (V.idTensor I₁ z) z₁))
          (oid laws ((I₁ ++ I₂).map V.base))))
      (ocomp laws (ocast R (v' := (R.jflat V.base (I₁ ++ I₂) ++ R.jflat V.base W₂) ++ (I₁ ++ I₂).map V.base) rfl
        (by jsimp) (otensor laws (V.idTensor I₁ z) (oid laws ((I₁ ++ I₂).map V.base))))
        (otensor laws z₁ (oid laws ((I₁ ++ I₂).map V.base)))) := by
    rw [ocomp_ocast_left']
    refine ((heq_ocast _ _ _).trans ((heq_otensor rfl ?e0 rfl rfl (heq_ocast _ _ _) HEq.rfl).trans
      (heq_of_eq (otensor_ocomp_oid _ _ hz₁ _)))).trans (heq_ocast _ _ _).symm
    all_goals jsimp
  unfold wireOp
  refine (heq_ocomp ?a0 ?a1 ?a2 HEq.rfl l1).trans ?am
  case am =>
    rw [ocomp_assoc]
    refine (heq_ocomp ?b0 ?b1 ?b2 hA (heq_ocast rfl ?b3 _).symm).trans ?bm
    case bm =>
      rw [← ocomp_assoc]
      refine heq_ocomp ?c0 ?c1 ?c2 HEq.rfl ?cm
      case cm =>
        rw [otensor_ocomp_oid _ _ hzt, ← ocomp_ocast_left']
        refine heq_ocomp ?k0 ?k1 ?k2 HEq.rfl ?km
        case km =>
          refine (heq_ocast _ _ _).trans <| HEq.symm ((heq_otensor ?k3 ?k4 rfl rfl (heq_ocast _ _ _) HEq.rfl).trans
            ((heq_otensor_assoc _ _ _).trans (heq_otensor rfl rfl ?k5 ?k6 HEq.rfl
              ((heq_of_eq (otensor_oid_oid laws _ _)).trans (heq_oid (List.map_append ..).symm)))))
          all_goals jsimp
        all_goals jsimp
      all_goals jsimp
    all_goals jsimp
  all_goals jsimp

end VerificationData

end SymPlGH.Evaluation.Odd.Record
