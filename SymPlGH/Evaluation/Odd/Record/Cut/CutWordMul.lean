module

public import SymPlGH.Evaluation.Odd.Record.Cut.CutPassExpands
public import SymPlGH.Evaluation.Odd.Record.NeutralActMul
public import SymPlGH.Evaluation.Odd.Record.WordMulCross
public import SymPlGH.Evaluation.Odd.Record.Wire.WireRight

@[expose] public section

attribute [local simp] Function.swap

/-!
# Products of placed open-end elements, and the passage of a moving letter past cut neutral states

Lemma 15.24 (the restricted passage keeps the receiving corner; the action of a
generating three-cycle is bent to a neutral state of `H_I`. Naturality of symmetry at this state is
the unit passage of the
moving input. It is unbent by the mate equation), Lemma 15.24 (the endomorphism algebra of a
word is the ordered product of the letter algebras, acting by composition), Lemma 15.16.

* `RecordDatum.unbend_bendMapW`, `bentW_injective`: **a map `F : u → w H_μ` with `(1_w ⊗ P_μ) F = F` is determined
  by its bending `(1_w ⊗ bend_μ)(F ⊗ 1_{T_μ})`** (the mate equation with passive words; the nesting is an isometry on
  the neutral range).
* `UnitLaws U`: the unit laws `m_U (P_U ⊗ u_U) = P_U = m_U (u_U ⊗ P_U)` of the neutral product, with their state
  forms `UnitLaws.mul_unit`, `UnitLaws.unit_mul`; under them the unit state acts trivially against the bend
  (`bend_unit_right`, `bend_unit_left`, `bentW_unit_right`, `bentW_unit_left`).
* `act_placed_mul_right` (L4a′): **for open-end elements `x` of `ν` and `y` of `μ`,
  `act (x ⊗ y) = act (x ⊗ u_μ) ∘ act (unitLeft ν μ ∘ y)`**, from `(x ⊗ u_μ)(u_ν ⊗ y) = x ⊗ y` (`wordMul0_placed`) and
  `act_wordMul0_right`.
* `passN_stIn_comm_act_cut` (L3b): **for a neutral state `s₀` of the receiving word `ν`, cut by `e`, and an open-end
  element `g` of the moving letter `b`, `passN ν [b] ∘ stIn g` commutes with `act (e s₀)`**: the products
  `(s ⊗ u_b)(u_ν ⊗ g)` and `(u_ν ⊗ g)(s ⊗ u_b)` are both `s ⊗ g`, the latter by the involution of the cabled symmetry
  at `e` (`wordMul0_cross_cut`); unbending gives the commutation (`passN_stIn_comm_of_cross`). Hence
  `readPi_comm_act_cut`, `passExpands_comm_act_cut`.
* `passExpands_cut`: a family of cut neutral states expands diagonally into the uncut states.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum
open scoped BigOperators Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

variable (laws) in
/-- The bending `(1_{w T} ⊗ cap_T)(N ⊗ 1_T) : u T → w T` of a map `N : u → w T T^v`. -/
def bendMapW (u w T : List (Fin R.letters)) (N : R.OMap u (w ++ (T ++ R.revDual T))) :
    R.OMap (u ++ T) ((w ++ T) ++ []) :=
  ocomp laws (otensor laws (oid laws (w ++ T)) (capWord laws T))
    (ocast R rfl (by simp) (otensor laws N (oid laws T)))

variable (laws) in
/-- The unbending `(G ⊗ 1_{T^v})(1_u ⊗ cup_T) : u → w T T^v` of a map `G : u T → w T`. -/
def unbendMapW (u w T : List (Fin R.letters)) (G : R.OMap (u ++ T) ((w ++ T) ++ [])) :
    R.OMap u (((w ++ T) ++ []) ++ R.revDual T) :=
  ocomp laws (otensor laws G (oid laws (R.revDual T)))
    (ocast R (List.append_nil u) (List.append_assoc u T (R.revDual T)).symm
      (otensor laws (oid laws u) (cupWord laws T)))

variable (laws) in
/-- **A map is recovered from its bending** (Lemma 15.24, the mate equation): for a left-linear, right-linear map
`N : u → w T T^v`, `((1_{w T} ⊗ cap_T)(N ⊗ 1_T) ⊗ 1_{T^v})(1_u ⊗ cup_T) = N`, by the snake identity on `T^v`. -/
theorem unbend_bendMapW (snake : R.Snake) (u w T : List (Fin R.letters)) (N : R.OMap u (w ++ (T ++ R.revDual T)))
    (hN : R.LeftLinear N ∧ R.OLin laws N) : HEq (unbendMapW laws u w T (bendMapW laws u w T N)) N := by
  have hC := obimod_capWord laws T
  have hD := obimod_cupWord laws T
  have hNt : R.OLin laws (ocast R rfl (by simp) (otensor laws N (oid laws T)) :
      R.OMap (u ++ T) ((w ++ T) ++ (R.revDual T ++ T))) :=
    olin_ocast _ _ (olin_otensor hN.2 (olin_oid T))
  have hW : (w ++ (T ++ R.revDual T)) ++ (T ++ R.revDual T) = ((w ++ T) ++ (R.revDual T ++ T)) ++ R.revDual T := by
    simp
  -- the cup of `T` tensored after the identity of `w T T^v`
  let Y : R.OMap (w ++ (T ++ R.revDual T)) (((w ++ T) ++ (R.revDual T ++ T)) ++ R.revDual T) :=
    ocast R (List.append_nil _) hW (otensor laws (oid laws (w ++ (T ++ R.revDual T))) (cupWord laws T))
  -- the map slides past the cup
  have slide : ocomp laws (otensor laws (ocast R rfl (by simp) (otensor laws N (oid laws T)) :
        R.OMap (u ++ T) ((w ++ T) ++ (R.revDual T ++ T))) (oid laws (R.revDual T)))
        (ocast R (List.append_nil u) (List.append_assoc u T (R.revDual T)).symm
          (otensor laws (oid laws u) (cupWord laws T))) = ocomp laws Y N := by
    apply eq_of_heq
    have s1 : ocomp laws (otensor laws N (oid laws (T ++ R.revDual T))) (otensor laws (oid laws u) (cupWord laws T)) =
        otensor laws N (cupWord laws T) := by
      rw [otensor_ocomp laws N (oid laws (T ++ R.revDual T)) (oid laws u) (cupWord laws T) (olin_oid u)
        (leftComm_oid laws _), ocomp_oid_right, ocomp_oid_left laws _ hD.1]
    have s2 : ocomp laws (otensor laws (oid laws (w ++ (T ++ R.revDual T))) (cupWord laws T))
        (otensor laws N (oid laws [])) = otensor laws N (cupWord laws T) := by
      rw [otensor_ocomp laws (oid laws (w ++ (T ++ R.revDual T))) (cupWord laws T) N (oid laws []) hN.2 hD.2.1,
        ocomp_oid_left laws N hN.1, ocomp_oid_right]
    have hNT : HEq (otensor laws (ocast R rfl (by simp) (otensor laws N (oid laws T)) :
          R.OMap (u ++ T) ((w ++ T) ++ (R.revDual T ++ T))) (oid laws (R.revDual T)))
        (otensor laws N (oid laws (T ++ R.revDual T))) := by
      refine (heq_otensor rfl (by simp) rfl rfl (heq_ocast _ _ _) HEq.rfl).trans ?_
      refine (heq_otensor_assoc _ _ _).trans ?_
      rw [otensor_oid_oid]
    refine (heq_ocomp (List.append_nil u).symm (List.append_assoc u T (R.revDual T)) hW.symm hNT
      (heq_ocast _ _ _)).trans ?_
    rw [s1, ← s2]
    refine heq_ocomp (List.append_nil u) (List.append_nil _) hW (heq_ocast _ _ _).symm ?_
    rw [otensor_oid_nil laws N hN.1]
    exact heq_ocast _ _ _
  -- the head is the identity of `w T T^v`
  have head : HEq (ocomp laws (otensor laws (otensor laws (oid laws (w ++ T)) (capWord laws T))
      (oid laws (R.revDual T))) Y) (oid laws (w ++ (T ++ R.revDual T))) := by
    have hs := snakeWord_right laws snake T
    have hCI := obimod_otensor hC (obimod_oid laws (R.revDual T))
    have hmid : HEq Y
        (otensor laws (oid laws (w ++ T)) (ocast R rfl (List.append_assoc (R.revDual T) T (R.revDual T)).symm
          (otensor laws (oid laws (R.revDual T)) (cupWord laws T)))) := by
      refine (heq_ocast _ _ _).trans ?_
      have e0 : HEq (oid laws (w ++ (T ++ R.revDual T))) (oid laws ((w ++ T) ++ R.revDual T)) := by
        rw [List.append_assoc]
      refine (heq_otensor (by simp) (by simp) rfl rfl e0 HEq.rfl).trans ?_
      rw [← otensor_oid_oid]
      refine (heq_otensor_assoc _ _ _).trans ?_
      exact heq_otensor rfl rfl rfl (List.append_assoc _ _ _).symm HEq.rfl (heq_ocast _ _ _).symm
    refine (heq_ocomp (by simp) (by simp) (by simp) (heq_otensor_assoc _ _ _) hmid).trans ?_
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws (w ++ T)) hCI, ocomp_oid_right, hs]
    refine (heq_otensor rfl rfl (List.append_nil _) rfl HEq.rfl (heq_ocast _ _ _)).trans ?_
    rw [otensor_oid_oid]
    exact heq_oid (List.append_assoc _ _ _)
  unfold unbendMapW bendMapW
  rw [tensor_post _ _ hNt, ← ocomp_assoc, slide, ocomp_assoc]
  refine (heq_ocomp rfl rfl (by simp) head HEq.rfl).trans ?_
  rw [ocomp_oid_left laws N hN.1]

end RecordDatum

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

/-- The bending of `F : u → w H_μ` against the physical word of `μ`: `(1_w ⊗ bend_μ)(F ⊗ 1_{T_μ})`. -/
def bentW {u w : List (Fin R.letters)} (μ : List (Fin V.pieces)) (F : R.OMap u (w ++ R.jflat V.base μ)) :
    R.OMap (u ++ μ.map V.base) (w ++ μ.map V.base) :=
  ocomp laws (otensor laws (oid laws w) (V.bend μ))
    (ocast R rfl (List.append_assoc w (R.jflat V.base μ) (μ.map V.base)) (otensor laws F (oid laws (μ.map V.base))))

/-- The bending through `bend_μ` is the bending of the nested map. -/
theorem bentW_heq {u w : List (Fin R.letters)} (μ : List (Fin V.pieces)) {F : R.OMap u (w ++ R.jflat V.base μ)}
    (hF : R.OLin laws F) :
    HEq (V.bentW μ F) (bendMapW laws u w (μ.map V.base)
      (ocomp laws (otensor laws (oid laws w) (nest laws V.pass μ)) F)) := by
  have hT1 : R.OBimod laws (otensor laws (oid laws (μ.map V.base)) (capWord laws (μ.map V.base))) :=
    obimod_otensor (obimod_oid laws _) (obimod_capWord laws _)
  have hN := obimod_nest laws V.pass V.obimod_pass μ
  -- the bend as the cap after the nesting
  have e1 : HEq (otensor laws (oid laws w) (V.bend μ))
      (ocomp laws (otensor laws (oid laws w) (otensor laws (oid laws (μ.map V.base)) (capWord laws (μ.map V.base))))
        (otensor laws (oid laws w) (ocast R rfl (by simp [nflat])
          (otensor laws (nest laws V.pass μ) (oid laws (μ.map V.base))) :
            R.OMap (R.jflat V.base μ ++ μ.map V.base)
              (μ.map V.base ++ (R.revDual (μ.map V.base) ++ μ.map V.base))))) := by
    rw [← oid_otensor_ocomp _ _ hT1]
    unfold bend
    exact heq_otensor rfl rfl rfl (List.append_nil _).symm HEq.rfl (heq_ocast _ _ _)
  -- the identity of `w` and the cap
  have eA : HEq (otensor laws (oid laws w) (otensor laws (oid laws (μ.map V.base)) (capWord laws (μ.map V.base))))
      (otensor laws (oid laws (w ++ μ.map V.base)) (capWord laws (μ.map V.base))) := by
    refine (heq_otensor_assoc _ _ _).symm.trans ?_
    rw [otensor_oid_oid]
  -- the nesting after the map
  have eB : HEq (ocomp laws (otensor laws (oid laws w) (ocast R rfl (by simp [nflat])
          (otensor laws (nest laws V.pass μ) (oid laws (μ.map V.base))) :
            R.OMap (R.jflat V.base μ ++ μ.map V.base)
              (μ.map V.base ++ (R.revDual (μ.map V.base) ++ μ.map V.base))))
        (ocast R rfl (List.append_assoc w (R.jflat V.base μ) (μ.map V.base)) (otensor laws F (oid laws (μ.map V.base)))))
      (ocast R rfl (by simp [nflat]) (otensor laws (ocomp laws (otensor laws (oid laws w) (nest laws V.pass μ)) F)
        (oid laws (μ.map V.base))) :
          R.OMap (u ++ μ.map V.base) ((w ++ μ.map V.base) ++ (R.revDual (μ.map V.base) ++ μ.map V.base))) := by
    have k1 : HEq (otensor laws (oid laws w) (ocast R rfl (by simp [nflat])
          (otensor laws (nest laws V.pass μ) (oid laws (μ.map V.base))) :
            R.OMap (R.jflat V.base μ ++ μ.map V.base)
              (μ.map V.base ++ (R.revDual (μ.map V.base) ++ μ.map V.base))))
        (otensor laws (otensor laws (oid laws w) (nest laws V.pass μ)) (oid laws (μ.map V.base))) :=
      (heq_otensor rfl rfl rfl (by simp [nflat]) HEq.rfl (heq_ocast _ _ _)).trans (heq_otensor_assoc _ _ _).symm
    refine (heq_ocomp rfl (List.append_assoc _ _ _).symm (by simp [nflat]) k1 (heq_ocast _ _ _)).trans ?_
    rw [← tensor_post _ _ hF]
    exact (heq_ocast _ _ _).symm
  unfold bentW bendMapW
  refine (heq_ocomp rfl rfl (by simp) e1 HEq.rfl).trans ?_
  rw [← ocomp_assoc]
  exact heq_ocomp rfl (by simp [nflat]) (by simp) eA eB

/-- **Unbending with a passive word** (Lemma 15.24, the mate equation): a left-linear, right-linear map
`F : u → w H_μ` fixed by `1_w ⊗ P_μ` is determined by its bending `(1_w ⊗ bend_μ)(F ⊗ 1_{T_μ})`. -/
theorem bentW_injective (snake : R.Snake) {u w : List (Fin R.letters)} (μ : List (Fin V.pieces))
    {F₁ F₂ : R.OMap u (w ++ R.jflat V.base μ)} (h₁ : R.LeftLinear F₁ ∧ R.OLin laws F₁)
    (h₂ : R.LeftLinear F₂ ∧ R.OLin laws F₂)
    (hP₁ : ocomp laws (otensor laws (oid laws w) (projWord laws V.proj μ)) F₁ = F₁)
    (hP₂ : ocomp laws (otensor laws (oid laws w) (projWord laws V.proj μ)) F₂ = F₂)
    (h : V.bentW μ F₁ = V.bentW μ F₂) : F₁ = F₂ := by
  have hN := obimod_nest laws V.pass V.obimod_pass μ
  have hNa := obimod_oadj laws hN
  have hP := V.obimod_projWord0 μ
  have hwN := obimod_otensor (obimod_oid laws w) hN
  have hN₁ : R.LeftLinear (ocomp laws (otensor laws (oid laws w) (nest laws V.pass μ)) F₁) ∧
      R.OLin laws (ocomp laws (otensor laws (oid laws w) (nest laws V.pass μ)) F₁) :=
    ⟨R.leftLinear_compNode laws hwN.1 _, olin_ocomp hwN.2.2 h₁.2⟩
  have hN₂ : R.LeftLinear (ocomp laws (otensor laws (oid laws w) (nest laws V.pass μ)) F₂) ∧
      R.OLin laws (ocomp laws (otensor laws (oid laws w) (nest laws V.pass μ)) F₂) :=
    ⟨R.leftLinear_compNode laws hwN.1 _, olin_ocomp hwN.2.2 h₂.2⟩
  have e : bendMapW laws u w (μ.map V.base) (ocomp laws (otensor laws (oid laws w) (nest laws V.pass μ)) F₁) =
      bendMapW laws u w (μ.map V.base) (ocomp laws (otensor laws (oid laws w) (nest laws V.pass μ)) F₂) :=
    eq_of_heq ((V.bentW_heq μ h₁.2).symm.trans ((heq_of_eq h).trans (V.bentW_heq μ h₂.2)))
  have eN : ocomp laws (otensor laws (oid laws w) (nest laws V.pass μ)) F₁ =
      ocomp laws (otensor laws (oid laws w) (nest laws V.pass μ)) F₂ :=
    eq_of_heq ((unbend_bendMapW laws snake u w _ _ hN₁).symm.trans
      ((heq_of_eq (congrArg (unbendMapW laws u w (μ.map V.base)) e)).trans (unbend_bendMapW laws snake u w _ _ hN₂)))
  -- the map is read back through the adjoint of the nesting
  have hread : ∀ F : R.OMap u (w ++ R.jflat V.base μ),
      ocomp laws (otensor laws (oid laws w) (projWord laws V.proj μ)) F = F →
        F = ocomp laws (otensor laws (oid laws w) (oadj laws (nest laws V.pass μ)))
          (ocomp laws (otensor laws (oid laws w) (nest laws V.pass μ)) F) := by
    intro F hPF
    calc F = ocomp laws (otensor laws (oid laws w) (projWord laws V.proj μ)) F := hPF.symm
      _ = ocomp laws (otensor laws (oid laws w) (ocomp laws (oadj laws (nest laws V.pass μ))
            (ocomp laws (nest laws V.pass μ) (projWord laws V.proj μ)))) F := by rw [V.nest_isom_uncut μ]
      _ = ocomp laws (otensor laws (oid laws w) (oadj laws (nest laws V.pass μ)))
            (ocomp laws (otensor laws (oid laws w) (nest laws V.pass μ))
              (ocomp laws (otensor laws (oid laws w) (projWord laws V.proj μ)) F)) := by
          rw [oid_otensor_ocomp _ _ hNa, oid_otensor_ocomp _ _ hN, ← ocomp_assoc, ← ocomp_assoc]
      _ = _ := by rw [hPF]
  calc F₁ = _ := hread F₁ hP₁
    _ = _ := by rw [eN]
    _ = F₂ := (hread F₂ hP₂).symm

/-! ### The unit laws of the neutral product -/

/-- The uncut unit state of a word, a state of the neutral algebra from the empty word of letter algebras. -/
def unitJ (U : List (Fin V.pieces)) : R.OMap (R.jflat V.base []) (R.jflat V.base U) :=
  RecordDatum.unitState laws V.proj U

/-- The unit of a word is neutral. -/
theorem unitJ_neutral (U : List (Fin V.pieces)) : V.unitJ U ∈ V.neutral [] U := V.unitState_neutral U

/-- **The unit laws of the neutral algebra of a word** (Lemma 15.24: `u_U` is the unit of `H_U`), as maps:
`m_U (P_U ⊗ u_U) = P_U` and `m_U (u_U ⊗ P_U) = P_U`. -/
def UnitLaws (U : List (Fin V.pieces)) : Prop :=
  ocomp laws (V.wordMul0 U) (V.tensJ (X := U) (Y := U ++ U) (List.append_nil U) rfl (projWord laws V.proj U)
      (V.unitJ U)) = projWord laws V.proj U ∧
    ocomp laws (V.wordMul0 U) (V.tensJ (X := U) (Y := U ++ U) rfl rfl (V.unitJ U) (projWord laws V.proj U)) =
      projWord laws V.proj U

/-- The right unit law on an open-end element: `x u = x`. -/
theorem UnitLaws.mul_unit {U : List (Fin V.pieces)} (hU : V.UnitLaws U)
    {x : R.OMap (R.jflat V.base []) (R.jflat V.base U)} (hx : V.IsOE U x) :
    ocomp laws (V.wordMul0 U) (V.tensJ (X := [] ++ []) (Y := U ++ U) rfl rfl x (V.unitJ U)) = x := by
  replace hx : R.LeftLinear x ∧ R.OLin laws x ∧ ocomp laws (projWord laws V.proj U) x = x := hx
  have hu := V.obimod_neutral (V.unitJ_neutral U)
  have k : V.tensJ (X := [] ++ []) (Y := U ++ U) rfl rfl x (V.unitJ U) =
      ocomp laws (V.tensJ (X := U) (Y := U ++ U) (List.append_nil U) rfl (projWord laws V.proj U) (V.unitJ U)) x := by
    apply eq_of_heq
    have e : ocomp laws (otensor laws (projWord laws V.proj U) (V.unitJ U))
        (otensor laws x (oid laws (R.jflat V.base []))) = otensor laws x (V.unitJ U) := by
      rw [otensor_ocomp laws _ _ _ _ hx.2.1 hu.2.1, ocomp_oid_right, hx.2.2]
    refine (V.heq_tensJ _ _ _ _).trans ((heq_of_eq e).symm.trans ?_)
    have h1 : HEq (otensor laws (projWord laws V.proj U) (V.unitJ U))
        (V.tensJ (X := U) (Y := U ++ U) (List.append_nil U) rfl (projWord laws V.proj U) (V.unitJ U)) :=
      (V.heq_tensJ _ _ _ _).symm
    have h2 : HEq (otensor laws x (oid laws (R.jflat V.base []))) x := by
      show HEq (otensor laws x (oid laws ([] : List (Fin R.letters)))) x
      rw [otensor_oid_nil laws _ hx.1]
      exact heq_ocast _ _ _
    exact heq_ocomp (by simp [jflat]) (by simp [jflat]) (by simp [jflat]) h1 h2
  rw [k, ocomp_assoc, hU.1, hx.2.2]

/-- The left unit law on an open-end element: `u x = x`. -/
theorem UnitLaws.unit_mul {U : List (Fin V.pieces)} (hU : V.UnitLaws U)
    {x : R.OMap (R.jflat V.base []) (R.jflat V.base U)} (hx : V.IsOE U x) :
    ocomp laws (V.wordMul0 U) (V.tensJ (X := [] ++ []) (Y := U ++ U) rfl rfl (V.unitJ U) x) = x := by
  have hxl : R.LeftLinear x := hx.1
  have hPx : ocomp laws (projWord laws V.proj U) x = x := hx.2.2
  have hP := V.obimod_projWord0 U
  have k : V.tensJ (X := [] ++ []) (Y := U ++ U) rfl rfl (V.unitJ U) x =
      ocomp laws (V.tensJ (X := U) (Y := U ++ U) rfl rfl (V.unitJ U) (projWord laws V.proj U)) x := by
    apply eq_of_heq
    have e : ocomp laws (otensor laws (V.unitJ U) (projWord laws V.proj U))
        (otensor laws (oid laws (R.jflat V.base [])) x) = otensor laws (V.unitJ U) x := by
      rw [otensor_ocomp laws _ _ _ _ (olin_oid _) hP.2.1, ocomp_oid_right, hPx]
    refine (V.heq_tensJ _ _ _ _).trans ((heq_of_eq e).symm.trans ?_)
    have h1 : HEq (otensor laws (V.unitJ U) (projWord laws V.proj U))
        (V.tensJ (X := U) (Y := U ++ U) rfl rfl (V.unitJ U) (projWord laws V.proj U)) := (V.heq_tensJ _ _ _ _).symm
    have h2 : HEq (otensor laws (oid laws (R.jflat V.base [])) x) x := by
      show HEq (otensor laws (oid laws ([] : List (Fin R.letters))) x) x
      rw [oid_nil_otensor laws _ hxl]
    exact heq_ocomp (by simp [jflat]) (by simp [jflat]) (by simp [jflat]) h1 h2
  rw [k, ocomp_assoc, hU.2, hPx]

/-! ### The action of the unit state against the bend -/

/-- A map of the input word passes the bending. -/
theorem bentW_ocomp_right (μ : List (Fin V.pieces)) {u u' w : List (Fin R.letters)}
    (F : R.OMap u (w ++ R.jflat V.base μ)) {A : R.OMap u' u} (hAb : R.OBimod laws A) :
    ocomp laws (V.bentW μ F) (otensor laws A (oid laws (μ.map V.base))) = V.bentW μ (ocomp laws F A) := by
  unfold bentW
  rw [← ocomp_assoc, VerificationData.ocomp_ocast_left', ← otensor_ocomp_oid _ _ hAb]

/-- A map of the passive output word passes the bending. -/
theorem bentW_ocomp_left (μ : List (Fin V.pieces)) {u w w' : List (Fin R.letters)}
    (F : R.OMap u (w ++ R.jflat V.base μ)) (hFb : R.OLin laws F) {A : R.OMap w w'} (hAb : R.OBimod laws A) :
    ocomp laws (otensor laws A (oid laws (μ.map V.base))) (V.bentW μ F) =
      V.bentW μ (ocomp laws (otensor laws A (oid laws (R.jflat V.base μ))) F) := by
  have hB := V.obimod_bend μ
  have e1 : ocomp laws (otensor laws A (oid laws (μ.map V.base))) (otensor laws (oid laws w) (V.bend μ)) =
      ocomp laws (otensor laws (oid laws w') (V.bend μ))
        (otensor laws A (oid laws (R.jflat V.base μ ++ μ.map V.base))) := by
    rw [ocomp_otensor_oid_oid_otensor A (V.bend μ) hB, ocomp_oid_otensor_otensor_oid A (V.bend μ) hAb hB]
  unfold bentW
  rw [ocomp_assoc, e1, ← ocomp_assoc]
  refine congrArg (ocomp laws (otensor laws (oid laws w') (V.bend μ))) ?_
  apply eq_of_heq
  have k : HEq (otensor laws A (oid laws (R.jflat V.base μ ++ μ.map V.base)))
      (otensor laws (otensor laws A (oid laws (R.jflat V.base μ))) (oid laws (μ.map V.base))) := by
    rw [← otensor_oid_oid]
    exact (heq_otensor_assoc _ _ _).symm
  refine (heq_ocomp rfl (by simp) (by simp) k (heq_ocast _ _ _)).trans ?_
  rw [← tensor_post _ _ hFb]
  exact (heq_ocast _ _ _).symm

/-- **The unit state acts as a right unit against the bend** (Lemma 15.24, the module identity `bend_mul0` and the
right unit law): `bend_U (P_U ⊗ act u_U) = bend_U (P_U ⊗ 1)`. -/
theorem bend_unit_right (snake : R.Snake) {U : List (Fin V.pieces)} (hU : V.UnitLaws U) :
    ocomp laws (V.bend U) (otensor laws (projWord laws V.proj U) (RecordDatum.act laws V.pass U (V.unitJ U))) =
      ocomp laws (V.bend U) (otensor laws (projWord laws V.proj U) (oid laws (U.map V.base))) := by
  have hBM := V.bend_mul0 snake U
  unfold BendMul0 at hBM
  have hu := V.obimod_neutral (V.unitJ_neutral U)
  have hP := V.obimod_projWord0 U
  have hB := V.obimod_bend U
  have hX := V.obimod_tensJ (X := U) (Y := U ++ U) (List.append_nil U) rfl hP hu
  have hPX : ocomp laws (projWord laws V.proj (U ++ U))
      (V.tensJ (X := U) (Y := U ++ U) (List.append_nil U) rfl (projWord laws V.proj U) (V.unitJ U)) =
      V.tensJ (X := U) (Y := U ++ U) (List.append_nil U) rfl (projWord laws V.proj U) (V.unitJ U) := by
    rw [← V.tensJ_proj (U := U) (U' := U) rfl, ← V.tensJ_comp (List.append_nil U) rfl rfl hP.2.2 hP.2.1, V.projWord_idem',
      V.projWord_ocomp_neutral (V.unitJ_neutral U)]
  have e := congrArg (fun Z => ocomp laws Z (otensor laws (V.tensJ (X := U) (Y := U ++ U) (List.append_nil U) rfl
    (projWord laws V.proj U) (V.unitJ U)) (oid laws (U.map V.base)))) hBM
  rw [← ocomp_assoc, ← otensor_ocomp_oid _ _ hX, hU.1, ← ocomp_assoc, ← ocomp_assoc,
    VerificationData.ocomp_ocast_left', ← otensor_ocomp_oid _ _ hX, hPX] at e
  rw [e]
  refine congrArg (ocomp laws (V.bend U)) ?_
  apply eq_of_heq
  have e2 : ocomp laws (otensor laws (oid laws (R.jflat V.base U)) (V.bend U))
      (otensor laws (projWord laws V.proj U) (otensor laws (V.unitJ U) (oid laws (U.map V.base)))) =
      otensor laws (projWord laws V.proj U) (ocomp laws (V.bend U) (otensor laws (V.unitJ U) (oid laws (U.map V.base)))) := by
    rw [otensor_ocomp laws _ _ _ _ hP.2.2 hB.2.1, ocomp_oid_left laws _ hP.1]
  have k : HEq (ocast R rfl (by simp [jflat_append]) (otensor laws (V.tensJ (X := U) (Y := U ++ U) (List.append_nil U) rfl
        (projWord laws V.proj U) (V.unitJ U)) (oid laws (U.map V.base))) :
        R.OMap (R.jflat V.base U ++ U.map V.base) (R.jflat V.base U ++ (R.jflat V.base U ++ U.map V.base)))
      (otensor laws (projWord laws V.proj U) (otensor laws (V.unitJ U) (oid laws (U.map V.base)))) := by
    refine (heq_ocast _ _ _).trans ?_
    refine (heq_otensor (by simp [jflat]) (by simp [jflat_append]) rfl rfl (V.heq_tensJ _ _ _ _) HEq.rfl).trans ?_
    exact heq_otensor_assoc _ _ _
  refine HEq.trans ?_ (heq_ocomp (by simp [jflat]) rfl rfl HEq.rfl k).symm
  refine HEq.trans ?_ (heq_of_eq e2).symm
  exact heq_otensor rfl rfl (by simp [jflat]) rfl HEq.rfl (V.act_heq_bend U (V.unitJ U) hu)

/-- **The unit state acts as a left unit against the bend** (Lemma 15.24, the module identity and the left unit
law): `act u_U ∘ bend_U (P_U ⊗ 1) = bend_U (P_U ⊗ 1)`. -/
theorem bend_unit_left (snake : R.Snake) {U : List (Fin V.pieces)} (hU : V.UnitLaws U) :
    ocomp laws (RecordDatum.act laws V.pass U (V.unitJ U))
        (ocomp laws (V.bend U) (otensor laws (projWord laws V.proj U) (oid laws (U.map V.base)))) =
      ocomp laws (V.bend U) (otensor laws (projWord laws V.proj U) (oid laws (U.map V.base))) := by
  have hBM := V.bend_mul0 snake U
  unfold BendMul0 at hBM
  have hu := V.obimod_neutral (V.unitJ_neutral U)
  have hP := V.obimod_projWord0 U
  have hB := V.obimod_bend U
  have hY := obimod_ocomp hB (obimod_otensor hP (obimod_oid laws (U.map V.base)))
  have hX := V.obimod_tensJ (X := U) (Y := U ++ U) rfl rfl hu hP
  have hPX : ocomp laws (projWord laws V.proj (U ++ U))
      (V.tensJ (X := U) (Y := U ++ U) rfl rfl (V.unitJ U) (projWord laws V.proj U)) =
      V.tensJ (X := U) (Y := U ++ U) rfl rfl (V.unitJ U) (projWord laws V.proj U) := by
    rw [← V.tensJ_proj (U := U) (U' := U) rfl, ← V.tensJ_comp rfl rfl rfl hu.2.2 hP.2.1, V.projWord_idem',
      V.projWord_ocomp_neutral (V.unitJ_neutral U)]
  have e := congrArg (fun Z => ocomp laws Z (otensor laws (V.tensJ (X := U) (Y := U ++ U) rfl rfl
    (V.unitJ U) (projWord laws V.proj U)) (oid laws (U.map V.base)))) hBM
  rw [← ocomp_assoc, ← otensor_ocomp_oid _ _ hX, hU.2, ← ocomp_assoc, ← ocomp_assoc,
    VerificationData.ocomp_ocast_left', ← otensor_ocomp_oid _ _ hX, hPX] at e
  refine Eq.trans ?_ e.symm
  -- `(1 ⊗ bend)(u ⊗ P ⊗ 1) = u ⊗ bend (P ⊗ 1)`, then `bend (u ⊗ Y) = act u ∘ Y`
  have e2 : ocomp laws (otensor laws (oid laws (R.jflat V.base U)) (V.bend U))
      (otensor laws (V.unitJ U) (otensor laws (projWord laws V.proj U) (oid laws (U.map V.base)))) =
      otensor laws (V.unitJ U) (ocomp laws (V.bend U) (otensor laws (projWord laws V.proj U) (oid laws (U.map V.base)))) := by
    rw [otensor_ocomp laws _ _ _ _ hu.2.2 hB.2.1, ocomp_oid_left laws _ hu.1]
  have e3 : ocomp laws (otensor laws (V.unitJ U) (oid laws (U.map V.base)))
      (otensor laws (oid laws (R.jflat V.base [])) (ocomp laws (V.bend U) (otensor laws (projWord laws V.proj U)
        (oid laws (U.map V.base))))) =
      otensor laws (V.unitJ U) (ocomp laws (V.bend U) (otensor laws (projWord laws V.proj U) (oid laws (U.map V.base)))) := by
    rw [otensor_ocomp laws _ _ _ _ (olin_oid _) (leftComm_oid laws _), ocomp_oid_right, ocomp_oid_left laws _ hY.1]
  have k : HEq (ocast R rfl (by simp [jflat_append]) (otensor laws (V.tensJ (X := U) (Y := U ++ U) rfl rfl
        (V.unitJ U) (projWord laws V.proj U)) (oid laws (U.map V.base))) :
        R.OMap (R.jflat V.base U ++ U.map V.base) (R.jflat V.base U ++ (R.jflat V.base U ++ U.map V.base)))
      (otensor laws (V.unitJ U) (otensor laws (projWord laws V.proj U) (oid laws (U.map V.base)))) := by
    refine (heq_ocast _ _ _).trans ?_
    refine (heq_otensor (by simp [jflat]) (by simp [jflat_append]) rfl rfl (V.heq_tensJ _ _ _ _) HEq.rfl).trans ?_
    exact heq_otensor_assoc _ _ _
  have kY : HEq (otensor laws (oid laws (R.jflat V.base [])) (ocomp laws (V.bend U) (otensor laws (projWord laws V.proj U)
      (oid laws (U.map V.base))))) (ocomp laws (V.bend U) (otensor laws (projWord laws V.proj U)
        (oid laws (U.map V.base)))) := by
    show HEq (otensor laws (oid laws ([] : List (Fin R.letters))) _) _
    rw [oid_nil_otensor laws _ hY.1]
  have hR : ocomp laws (otensor laws (oid laws (R.jflat V.base U)) (V.bend U))
      (ocast R rfl (by simp [jflat_append]) (otensor laws (V.tensJ (X := U) (Y := U ++ U) rfl rfl
        (V.unitJ U) (projWord laws V.proj U)) (oid laws (U.map V.base))) :
        R.OMap (R.jflat V.base U ++ U.map V.base) (R.jflat V.base U ++ (R.jflat V.base U ++ U.map V.base))) =
      ocomp laws (otensor laws (V.unitJ U) (oid laws (U.map V.base)))
        (ocomp laws (V.bend U) (otensor laws (projWord laws V.proj U) (oid laws (U.map V.base)))) := by
    apply eq_of_heq
    refine (heq_ocomp (by simp [jflat]) rfl rfl HEq.rfl k).trans ((heq_of_eq e2).trans ?_)
    rw [← e3]
    exact (heq_ocomp (by simp [jflat]) rfl rfl HEq.rfl kY)
  rw [hR]
  conv_rhs => rw [ocomp_assoc]
  exact eq_of_heq (heq_ocomp rfl (by simp [jflat]) rfl (V.act_heq_bend U (V.unitJ U) hu) HEq.rfl)

/-- The bend after the neutral projection: `bend_μ (P_μ ⊗ 1)`. -/
def bendP (μ : List (Fin V.pieces)) : R.OMap (R.jflat V.base μ ++ μ.map V.base) (μ.map V.base) :=
  ocomp laws (V.bend μ) (otensor laws (projWord laws V.proj μ) (oid laws (μ.map V.base)))

/-- The bent passage is a bimodule map. -/
theorem obimod_bendP (μ : List (Fin V.pieces)) : R.OBimod laws (V.bendP μ) :=
  obimod_ocomp (V.obimod_bend μ) (obimod_otensor (V.obimod_projWord0 μ) (obimod_oid laws _))

/-- `bendP (1 ⊗ act u) = bendP`. -/
theorem bendP_unit_right (snake : R.Snake) {μ : List (Fin V.pieces)} (hμ : V.UnitLaws μ) :
    ocomp laws (V.bendP μ) (otensor laws (oid laws (R.jflat V.base μ)) (RecordDatum.act laws V.pass μ (V.unitJ μ))) =
      V.bendP μ := by
  have hP := V.obimod_projWord0 μ
  unfold bendP
  rw [← ocomp_assoc, otensor_ocomp laws _ _ _ _ (olin_oid _) (leftComm_oid laws _), ocomp_oid_right,
    ocomp_oid_left laws _ (V.obimod_act_state' μ (V.obimod_neutral (V.unitJ_neutral μ))).1]
  exact V.bend_unit_right snake hμ

/-- `act u ∘ bendP = bendP`. -/
theorem bendP_unit_left (snake : R.Snake) {μ : List (Fin V.pieces)} (hμ : V.UnitLaws μ) :
    ocomp laws (RecordDatum.act laws V.pass μ (V.unitJ μ)) (V.bendP μ) = V.bendP μ :=
  V.bend_unit_left snake hμ

/-- The bending through the projected bend, for a map fixed by the neutral projection of `μ`. -/
theorem bentW_eq_bendP (μ : List (Fin V.pieces)) {u w : List (Fin R.letters)} {F : R.OMap u (w ++ R.jflat V.base μ)}
    (hFb : R.OLin laws F) (hPF : ocomp laws (otensor laws (oid laws w) (projWord laws V.proj μ)) F = F) :
    V.bentW μ F = ocomp laws (otensor laws (oid laws w) (V.bendP μ))
      (ocast R rfl (List.append_assoc w (R.jflat V.base μ) (μ.map V.base)) (otensor laws F (oid laws (μ.map V.base)))) := by
  have hP := V.obimod_projWord0 μ
  have hB := V.obimod_bend μ
  have hwP := obimod_otensor (obimod_oid laws w) hP
  unfold bentW bendP
  conv_lhs => rw [← hPF]
  rw [tensor_post _ _ hFb, ocast_ocomp laws rfl (List.append_assoc _ _ _) (List.append_assoc _ _ _),
    ocomp_assoc]
  refine congrArg (fun Z => ocomp laws Z _) ?_
  apply eq_of_heq
  rw [oid_otensor_ocomp _ _ hB]
  refine heq_ocomp rfl rfl rfl HEq.rfl ?_
  exact (heq_ocast _ _ _).trans (heq_otensor_assoc _ _ _)

/-- **The unit state acts trivially after the bending** of a map fixed by the neutral projection:
`(1_w ⊗ act u_μ) ∘ bentW F = bentW F`. -/
theorem bentW_unit_left (snake : R.Snake) {μ : List (Fin V.pieces)} (hμ : V.UnitLaws μ) {u w : List (Fin R.letters)}
    {F : R.OMap u (w ++ R.jflat V.base μ)} (hFb : R.OLin laws F)
    (hPF : ocomp laws (otensor laws (oid laws w) (projWord laws V.proj μ)) F = F) :
    ocomp laws (otensor laws (oid laws w) (RecordDatum.act laws V.pass μ (V.unitJ μ))) (V.bentW μ F) = V.bentW μ F := by
  have hBP := V.obimod_bendP μ
  rw [V.bentW_eq_bendP μ hFb hPF, ocomp_assoc, ← oid_otensor_ocomp _ _ (V.obimod_act_state' μ
    (V.obimod_neutral (V.unitJ_neutral μ))), V.bendP_unit_left snake hμ]

/-- **The unit state acts trivially before the bending** of a map fixed by the neutral projection:
`bentW F ∘ (1_u ⊗ act u_μ) = bentW F`. -/
theorem bentW_unit_right (snake : R.Snake) {μ : List (Fin V.pieces)} (hμ : V.UnitLaws μ) {u w : List (Fin R.letters)}
    {F : R.OMap u (w ++ R.jflat V.base μ)} (hFb : R.LeftLinear F ∧ R.OLin laws F)
    (hPF : ocomp laws (otensor laws (oid laws w) (projWord laws V.proj μ)) F = F) :
    ocomp laws (V.bentW μ F) (otensor laws (oid laws u) (RecordDatum.act laws V.pass μ (V.unitJ μ))) = V.bentW μ F := by
  have hθ := V.obimod_act_state' μ (V.obimod_neutral (V.unitJ_neutral μ))
  have hBP := V.obimod_bendP μ
  have e1 : ocomp laws (otensor laws F (oid laws (μ.map V.base)))
      (otensor laws (oid laws u) (RecordDatum.act laws V.pass μ (V.unitJ μ))) =
      ocomp laws (otensor laws (oid laws (w ++ R.jflat V.base μ)) (RecordDatum.act laws V.pass μ (V.unitJ μ)))
        (otensor laws F (oid laws (μ.map V.base))) := by
    rw [otensor_ocomp laws _ _ _ _ (olin_oid u) (leftComm_oid laws _), ocomp_oid_right, ocomp_oid_left laws _ hθ.1,
      otensor_ocomp laws _ _ _ _ hFb.2 hθ.2.1, ocomp_oid_left laws _ hFb.1, ocomp_oid_right]
  rw [V.bentW_eq_bendP μ hFb.2 hPF, ← ocomp_assoc, VerificationData.ocomp_ocast_left', e1,
    ocast_ocomp laws rfl (List.append_assoc _ _ _) (List.append_assoc _ _ _), ocomp_assoc]
  refine congrArg (fun Z => ocomp laws Z _) ?_
  apply eq_of_heq
  have k : HEq (ocast R (List.append_assoc w (R.jflat V.base μ) (μ.map V.base))
      (List.append_assoc w (R.jflat V.base μ) (μ.map V.base))
      (otensor laws (oid laws (w ++ R.jflat V.base μ)) (RecordDatum.act laws V.pass μ (V.unitJ μ))))
      (otensor laws (oid laws w) (otensor laws (oid laws (R.jflat V.base μ)) (RecordDatum.act laws V.pass μ (V.unitJ μ)))) := by
    refine (heq_ocast _ _ _).trans ?_
    rw [← otensor_oid_oid]
    exact heq_otensor_assoc _ _ _
  refine (heq_ocomp rfl rfl rfl HEq.rfl k).trans ?_
  rw [← oid_otensor_ocomp _ _ hBP, V.bendP_unit_right snake hμ]

/-! ### Products of placed states -/

/-- An uncut unit state is an open-end element. -/
theorem isOE_unitJ (U : List (Fin V.pieces)) : V.IsOE U (V.unitJ U) :=
  ⟨(V.obimod_neutral (V.unitJ_neutral U)).1, (V.obimod_neutral (V.unitJ_neutral U)).2.2,
    V.projWord_ocomp_neutral (V.unitJ_neutral U)⟩

/-- **The product of the two placements** (Section 15): `(x ⊗ u_μ)(u_ν ⊗ y) = x ⊗ y` for open-end
elements `x` of `ν` and `y` of `μ`, the units crossing each other unchanged (`moveBlock0_states`). -/
theorem wordMul0_placed {ν μ : List (Fin V.pieces)} (hν : V.UnitLaws ν) (hμ : V.UnitLaws μ)
    {x : R.OMap (R.jflat V.base []) (R.jflat V.base ν)} {y : R.OMap (R.jflat V.base []) (R.jflat V.base μ)}
    (hx : V.IsOE ν x) (hy : V.IsOE μ y) :
    ocomp laws (V.wordMul0 (ν ++ μ)) (V.tensJ (X := [] ++ []) (Y := (ν ++ μ) ++ (ν ++ μ)) rfl rfl
        (V.tensJ (X := [] ++ []) (Y := ν ++ μ) rfl rfl x (V.unitJ μ))
        (V.tensJ (X := [] ++ []) (Y := ν ++ μ) rfl rfl (V.unitJ ν) y)) =
      V.tensJ (X := [] ++ []) (Y := ν ++ μ) rfl rfl x y := by
  have huμ := V.unitJ_neutral μ
  have hxo : R.OLin laws x := hx.2.1
  have hPx : ocomp laws (projWord laws V.proj ν) x = x := hx.2.2
  have hPy : ocomp laws (projWord laws V.proj μ) y = y := hy.2.2
  have hcross := V.moveBlock0_states ν μ (V.obimod_neutral huμ) (V.projWord_ocomp_neutral huμ)
    (fun a => V.passLetter_state_neutral a huμ) (V.isOE_unitJ ν)
  rw [V.wordMul0_append_states ν μ hxo (V.isOE_unitJ ν).2.1 (V.isOE_unitJ μ).2.1 hPx hPy hcross,
    UnitLaws.mul_unit V hν hx, UnitLaws.unit_mul V hμ hy]

/-- A neutral state cut by `e` is an open-end element. -/
theorem isOE_ocut_neutral {ν : List (Fin V.pieces)} {s₀ : R.OMap (R.jflat V.base []) (R.jflat V.base ν)}
    (hs₀ : s₀ ∈ V.neutral [] ν) :
    V.IsOE ν (ocut R V.comp s₀ : R.OMap (R.jflat V.base []) (R.jflat V.base ν)) := by
  have hb := obimod_ocut V.comp_central (V.obimod_neutral hs₀)
  have hP : ocomp laws (projWord laws V.proj ν) (ocut R V.comp s₀) = ocut R V.comp s₀ := by
    rw [ocomp_ocut_right laws V.comp_central _ _ (V.obimod_projWord0 ν).1 (V.obimod_projWord0 ν).2.1,
      V.projWord_ocomp_neutral hs₀]
  exact ⟨hb.1, hb.2.2, hP⟩

/-- **The product for the passage of a moving letter past a cut neutral state** (Section 15):
`(u_ν ⊗ g)(e s₀ ⊗ u_b) = e s₀ ⊗ g` for a neutral state `s₀` of `ν` and an open-end element `g` of `b`, the element
`g` crossing `e s₀` by the involution of the cabled symmetry at `e` (`moveBlock0_cross_cut`). -/
theorem wordMul0_cross_cut {ν : List (Fin V.pieces)} {b : Fin V.pieces} (hν : V.UnitLaws ν) (hb : V.UnitLaws [b])
    {s₀ : R.OMap (R.jflat V.base []) (R.jflat V.base ν)} (hs₀ : s₀ ∈ V.neutral [] ν)
    {g : R.OMap (R.jflat V.base []) (R.jflat V.base [b])} (hg : V.IsOE [b] g) :
    ocomp laws (V.wordMul0 (ν ++ [b])) (V.tensJ (X := [] ++ []) (Y := (ν ++ [b]) ++ (ν ++ [b])) rfl rfl
        (V.tensJ (X := [] ++ []) (Y := ν ++ [b]) rfl rfl (V.unitJ ν) g)
        (V.tensJ (X := [] ++ []) (Y := ν ++ [b]) rfl rfl (ocut R V.comp s₀) (V.unitJ [b]))) =
      V.tensJ (X := [] ++ []) (Y := ν ++ [b]) rfl rfl (ocut R V.comp s₀) g := by
  have hs' := V.isOE_ocut_neutral hs₀
  have hso : R.OLin laws (ocut R V.comp s₀) := hs'.2.1
  have hgo : R.OLin laws g := hg.2.1
  rw [V.wordMul0_append_states ν [b] (V.isOE_unitJ ν).2.1 hso hgo (V.isOE_unitJ ν).2.2
      (V.isOE_unitJ [b]).2.2 (V.moveBlock0_cross_cut ν b hs₀ hg),
    UnitLaws.unit_mul V hν hs', UnitLaws.mul_unit V hb hg]

/-- The right placement of an open-end element is its tensor product with the uncut unit state:
`unitLeft ν μ ∘ y = u_ν ⊗ y`. -/
theorem unitLeft_comp_isOE (ν μ : List (Fin V.pieces)) {y : R.OMap [] (R.jflat V.base μ)} (hy : V.IsOE μ y) :
    ocomp laws (V.unitLeft ν μ) y = V.tensJ (X := [] ++ []) (Y := ν ++ μ) rfl rfl (V.unitJ ν) y := by
  have hP := V.obimod_projWord0 μ
  have e : ocomp laws (otensor laws (RecordDatum.unitState laws V.proj ν) (projWord laws V.proj μ))
      (otensor laws (oid laws []) y) = otensor laws (RecordDatum.unitState laws V.proj ν) y := by
    rw [otensor_ocomp laws _ _ _ _ (olin_oid []) hP.2.1, ocomp_oid_right, hy.2.2]
  have hy0 : HEq y (otensor laws (oid laws []) y) := (heq_of_eq (oid_nil_otensor laws y hy.1)).symm
  apply eq_of_heq
  unfold unitLeft
  refine (heq_ocomp (by simp) (by simp) (jflat_append V.base ν μ) (heq_ocast _ _ _) hy0).trans
    ((heq_of_eq e).trans ?_)
  exact (V.heq_tensJ (U := []) (W := ν) (U' := []) (W' := μ) _ _ _ _).symm

/-- **(L4a′) The product of the two placements of open-end elements** (Section 15): for open-end elements
`x` of `ν` and `y` of `μ`, under the unit laws of `ν` and `μ`, the action of `x ⊗ y` is the action of the left
placement `x ⊗ u_μ` after the action of the right placement `unitLeft ν μ ∘ y`. -/
theorem act_placed_mul_right (snake : R.Snake) (ν μ : List (Fin V.pieces)) (x : V.St laws ν) (hx : V.IsOE ν x)
    (y : V.St laws μ) (hy : V.IsOE μ y) (hν : V.UnitLaws ν) (hμ : V.UnitLaws μ) :
    RecordDatum.act laws V.pass (ν ++ μ) (V.sTen x y) =
      ocomp laws (RecordDatum.act laws V.pass (ν ++ μ) (V.sTen x (RecordDatum.unitState laws V.proj μ)))
        (RecordDatum.act laws V.pass (ν ++ μ) (ocomp laws (V.unitLeft ν μ) y)) := by
  have h := V.act_wordMul0_right snake (ν ++ μ) _ _ (V.isOE_sTen ν μ x (V.unitJ μ) hx (V.isOE_unitJ μ))
    (V.isOE_sTen ν μ (V.unitJ ν) y (V.isOE_unitJ ν) hy)
  have e1 : V.sTen x y = V.tensJ (X := [] ++ []) (Y := ν ++ μ) rfl rfl x y :=
    eq_of_heq ((heq_ocast _ _ _).trans (V.heq_tensJ (U := []) (W := ν) (U' := []) (W' := μ) _ _ _ _).symm)
  have e2 : V.sTen x (RecordDatum.unitState laws V.proj μ) =
      V.tensJ (X := [] ++ []) (Y := ν ++ μ) rfl rfl x (V.unitJ μ) :=
    eq_of_heq ((heq_ocast _ _ _).trans (V.heq_tensJ (U := []) (W := ν) (U' := []) (W' := μ) _ _ _ _).symm)
  rw [e1, e2, V.unitLeft_comp_isOE ν μ hy]
  refine Eq.trans ?_ h
  exact congrArg (RecordDatum.act laws V.pass (ν ++ μ)) (V.wordMul0_placed hν hμ hx hy).symm

/-! ### (L3b) for a moving open-end element and a cut neutral receiving state -/

/-- **(L3b) The passage of a moving letter commutes with the action of a cut neutral state of the receiving word**
(Lemma 15.24: bend the action to a state of `H_I`, naturality of the symmetry at the state, unbend): for a
neutral state `s₀` of `H_ν` and its cut `s = e s₀` (such as a placed class three-cycle or the class average
`D_ν = e D′_ν`) and an open-end element `g` of the moving letter `b`, under the unit laws of `ν` and of `b`,
`passN ν [b] ∘ stIn g ∘ act s = (act s ⊗ 1) ∘ passN ν [b] ∘ stIn g`. The two products `(s ⊗ u_b)(u_ν ⊗ g)` and
`(u_ν ⊗ g)(s ⊗ u_b)` are both `s ⊗ g` (`wordMul0_placed`, `wordMul0_cross_cut`, the latter by the involution of the
cabled symmetry at `e`); their actions are the two composites of the actions of the placements
(`act_wordMul0_right`, `act_rightPlaced_heq_right`); the unit state of `b` acts trivially against the bend
(`bentW_unit_left`, `bentW_unit_right`), and the bending is injective on the neutral range (`bentW_injective`). -/
theorem passN_stIn_comm_of_cross (snake : R.Snake) (ν : List (Fin V.pieces)) (b : Fin V.pieces)
    {s : R.OMap (R.jflat V.base []) (R.jflat V.base ν)} (hsb : R.OBimod laws s) (hs' : V.IsOE ν s)
    {g : R.OMap [] (R.jflat V.base [b])} (hg' : V.IsOE [b] g) (hν : V.UnitLaws ν) (hb : V.UnitLaws [b])
    (hcross : ocomp laws (V.wordMul0 (ν ++ [b])) (V.tensJ (X := [] ++ []) (Y := (ν ++ [b]) ++ (ν ++ [b])) rfl rfl
        (V.tensJ (X := [] ++ []) (Y := ν ++ [b]) rfl rfl (V.unitJ ν) g)
        (V.tensJ (X := [] ++ []) (Y := ν ++ [b]) rfl rfl s (V.unitJ [b]))) =
      V.tensJ (X := [] ++ []) (Y := ν ++ [b]) rfl rfl s g) :
    ocomp laws (ocomp laws (V.passN ν [b]) (V.stIn ν g)) (RecordDatum.act laws V.pass ν s) =
      ocomp laws (otensor laws (RecordDatum.act laws V.pass ν s) (oid laws (R.jflat V.base [b])))
        (ocomp laws (V.passN ν [b]) (V.stIn ν g)) := by
  have hgl : R.LeftLinear g := hg'.1
  have hgo : R.OLin laws g := hg'.2.1
  have hub := V.unitJ_neutral [b]
  have hAs := V.obimod_act_state' ν hsb
  have hθ := V.obimod_act_state' [b] (V.obimod_neutral hub)
  have hP := V.obimod_projWord0 [b]
  obtain ⟨F, hF⟩ : ∃ F : R.OMap (ν.map V.base) (ν.map V.base ++ R.jflat V.base [b]),
      F = ocomp laws (V.passN ν [b]) (V.stIn ν g) := ⟨_, rfl⟩
  rw [← hF]
  have hFb : R.LeftLinear F ∧ R.OLin laws F := by
    rw [hF]
    exact ⟨R.leftLinear_compNode laws (V.obimod_passN ν [b]).1 _,
      olin_ocomp (V.obimod_passN ν [b]).2.2 (olin_ocast _ _ (olin_otensor hgo (olin_oid _)))⟩
  have hPF : ocomp laws (otensor laws (oid laws (ν.map V.base)) (projWord laws V.proj [b])) F = F := by
    rw [hF, ocomp_assoc, V.passN_projWord_out]
  -- the action of the right placement is the bending of `F`
  have hA : HEq (RecordDatum.act laws V.pass (ν ++ [b]) (ocomp laws (V.unitLeft ν [b]) g)) (V.bentW [b] F) := by
    rw [hF]
    exact V.act_rightPlaced_heq_right ν [b] g hgo
  -- the action of the left placement of the unit of `b`
  have hS : HEq (RecordDatum.act laws V.pass (ν ++ [b])
      (ocast R rfl (jflat_append V.base ν [b]).symm (otensor laws s (RecordDatum.unitState laws V.proj [b]))))
      (otensor laws (RecordDatum.act laws V.pass ν s) (RecordDatum.act laws V.pass [b] (V.unitJ [b]))) :=
    V.act_tensor_core s hsb _ hub
  -- the two products
  have p1 := V.act_placed_mul_right snake ν [b] s hs' g hg' hν hb
  have p2 : RecordDatum.act laws V.pass (ν ++ [b]) (V.sTen s g) =
      ocomp laws (RecordDatum.act laws V.pass (ν ++ [b]) (ocomp laws (V.unitLeft ν [b]) g))
        (RecordDatum.act laws V.pass (ν ++ [b]) (V.sTen s (RecordDatum.unitState laws V.proj [b]))) := by
    have h := V.act_wordMul0_right snake (ν ++ [b]) _ _ (V.isOE_sTen ν [b] (V.unitJ ν) g (V.isOE_unitJ ν) hg')
      (V.isOE_sTen ν [b] s (V.unitJ [b]) hs' (V.isOE_unitJ [b]))
    have e1 : V.sTen s g =
        V.tensJ (U := []) (W := ν) (U' := []) (W' := [b]) (X := [] ++ []) (Y := ν ++ [b]) rfl rfl s g :=
      eq_of_heq ((heq_ocast _ _ _).trans (V.heq_tensJ (U := []) (W := ν) (U' := []) (W' := [b]) _ _ _ _).symm)
    have e2 : V.sTen s (RecordDatum.unitState laws V.proj [b]) =
        V.tensJ (U := []) (W := ν) (U' := []) (W' := [b]) (X := [] ++ []) (Y := ν ++ [b]) rfl rfl s (V.unitJ [b]) :=
      eq_of_heq ((heq_ocast _ _ _).trans (V.heq_tensJ (U := []) (W := ν) (U' := []) (W' := [b]) _ _ _ _).symm)
    rw [e1, e2, V.unitLeft_comp_isOE ν [b] hg']
    refine Eq.trans ?_ h
    exact congrArg (RecordDatum.act laws V.pass (ν ++ [b])) hcross.symm
  have hcomm := p2.symm.trans p1
  -- in the bent form
  have hbent : ocomp laws (V.bentW [b] F)
      (otensor laws (RecordDatum.act laws V.pass ν s) (RecordDatum.act laws V.pass [b] (V.unitJ [b]))) =
      ocomp laws (otensor laws (RecordDatum.act laws V.pass ν s) (RecordDatum.act laws V.pass [b] (V.unitJ [b])))
        (V.bentW [b] F) :=
    eq_of_heq ((heq_ocomp (V.mapAppend ν [b]) (V.mapAppend ν [b]) (V.mapAppend ν [b]) hA hS).symm.trans
      ((heq_of_eq hcomm).trans (heq_ocomp (V.mapAppend ν [b]) (V.mapAppend ν [b]) (V.mapAppend ν [b]) hS hA)))
  have eR : ocomp laws (V.bentW [b] F)
      (otensor laws (RecordDatum.act laws V.pass ν s) (RecordDatum.act laws V.pass [b] (V.unitJ [b]))) =
      V.bentW [b] (ocomp laws F (RecordDatum.act laws V.pass ν s)) := by
    have e : otensor laws (RecordDatum.act laws V.pass ν s) (RecordDatum.act laws V.pass [b] (V.unitJ [b])) =
        ocomp laws (otensor laws (oid laws (ν.map V.base)) (RecordDatum.act laws V.pass [b] (V.unitJ [b])))
          (otensor laws (RecordDatum.act laws V.pass ν s) (oid laws ([b].map V.base))) := by
      rw [otensor_ocomp laws _ _ _ _ hAs.2.2 hθ.2.1, ocomp_oid_left laws _ hAs.1, ocomp_oid_right]
    rw [e, ocomp_assoc, V.bentW_unit_right snake hb hFb hPF, V.bentW_ocomp_right [b] F hAs]
  have eL : ocomp laws (otensor laws (RecordDatum.act laws V.pass ν s) (RecordDatum.act laws V.pass [b] (V.unitJ [b])))
      (V.bentW [b] F) =
      V.bentW [b] (ocomp laws (otensor laws (RecordDatum.act laws V.pass ν s) (oid laws (R.jflat V.base [b]))) F) := by
    have e : otensor laws (RecordDatum.act laws V.pass ν s) (RecordDatum.act laws V.pass [b] (V.unitJ [b])) =
        ocomp laws (otensor laws (RecordDatum.act laws V.pass ν s) (oid laws ([b].map V.base)))
          (otensor laws (oid laws (ν.map V.base)) (RecordDatum.act laws V.pass [b] (V.unitJ [b]))) := by
      rw [otensor_ocomp laws _ _ _ _ (olin_oid _) (leftComm_oid laws _), ocomp_oid_right,
        ocomp_oid_left laws _ hθ.1]
    rw [e, ← ocomp_assoc, V.bentW_unit_left snake hb hFb.2 hPF, V.bentW_ocomp_left [b] F hFb.2 hAs]
  have hAt := obimod_otensor hAs (obimod_oid laws (R.jflat V.base [b]))
  have hAFb : R.LeftLinear (ocomp laws (otensor laws (RecordDatum.act laws V.pass ν s)
      (oid laws (R.jflat V.base [b]))) F) ∧ R.OLin laws (ocomp laws (otensor laws (RecordDatum.act laws V.pass ν s)
      (oid laws (R.jflat V.base [b]))) F) := ⟨R.leftLinear_compNode laws hAt.1 _, olin_ocomp hAt.2.2 hFb.2⟩
  refine V.bentW_injective snake [b] ⟨R.leftLinear_compNode laws hFb.1 _, olin_ocomp hFb.2 hAs.2.2⟩ hAFb ?_ ?_
    (eR.symm.trans (hbent.trans eL))
  · rw [ocomp_assoc, hPF]
  · rw [ocomp_assoc, ocomp_oid_otensor_otensor_oid _ _ hAs hP,
      ← ocomp_otensor_oid_oid_otensor _ _ hP, ← ocomp_assoc, hPF]

/-- **(L3b) for a neutral state cut by `e`**: `passN ν [b] ∘ stIn g` commutes with `act (e s₀)` for a neutral state
`s₀` of `ν` and an open-end element `g` of `b` (`passN_stIn_comm_of_cross`, `wordMul0_cross_cut`). -/
theorem passN_stIn_comm_act_cut (snake : R.Snake) (ν : List (Fin V.pieces)) (b : Fin V.pieces)
    {s₀ : R.OMap (R.jflat V.base []) (R.jflat V.base ν)} (hs₀ : s₀ ∈ V.neutral [] ν)
    {g : R.OMap [] (R.jflat V.base [b])} (hg : V.IsOE [b] g) (hν : V.UnitLaws ν) (hb : V.UnitLaws [b]) :
    ocomp laws (ocomp laws (V.passN ν [b]) (V.stIn ν g)) (RecordDatum.act laws V.pass ν (ocut R V.comp s₀)) =
      ocomp laws (otensor laws (RecordDatum.act laws V.pass ν (ocut R V.comp s₀)) (oid laws (R.jflat V.base [b])))
        (ocomp laws (V.passN ν [b]) (V.stIn ν g)) :=
  V.passN_stIn_comm_of_cross snake ν b (obimod_ocut V.comp_central (V.obimod_neutral hs₀))
    (V.isOE_ocut_neutral hs₀) hg hν hb (V.wordMul0_cross_cut hν hb hs₀ hg)

end VerificationData

end SymPlGH.Evaluation.Odd.Record
