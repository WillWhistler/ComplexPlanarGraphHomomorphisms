module

public import SymPlGH.Evaluation.Odd.Record.PhysicalActionMul

/-!
# The module identity of the bend

See Section 21.

`VerificationData.bend_mul0`: `bend_U (μ_U ⊗ 1) = bend_U (1 ⊗ bend_U)(Q_{UU} ⊗ 1)` for every word `U`, on the
uncut neutral range (`μ_U = wordMul0`, `Q = ⊗Q`), by induction on `U`; the cut form `bend_mul` follows with the
cut by `e` at the left end, hence (P1) `VerificationData.actMul` for actual states.

The step from `U` to `a :: U` compares the two sides on the neutral range of `U`:
* `bend_E`: the bend of `a U` there is `(ρ ⊗ bend_U)(1 ⊗ A ⊗ 1)`, `ρ = 1_Y ⊗ cap`, `A = B_Y (P_U ⊗ 1)`;
* `cap_natural`, `heq_passModule`: the module letter passes `ρ` through `U`;
* `passE_wmul`: it passes the product of `U` (`pass_natural`, the append law of the passages);
* `wordMul_cons_val`: `μ_{aU} = (m_a ⊗ μ_U)(1 ⊗ passTwo ⊗ 1)` on the neutral range;
* `heq_core`: both sides reduce to `(ρ (1 ⊗ ρ) ⊗ bend_U (1 ⊗ bend_U))` after the passages, using the letter
  module law (`letter_module`) and the module identity of `U`. The lemmas `heq_*` are stated over abstract
  words, so that only reassociations of words appear in them.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace VerificationData

open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

/-- The bend of the empty word is the identity. -/
theorem bend_nil : HEq (V.bend []) (oid laws ([] : List (Fin R.letters))) := by
  unfold bend
  refine (heq_ocast _ _ _).trans ?_
  refine (heq_ocomp rfl rfl rfl (heq_of_eq (otensor_oid_oid laws [] []))
    ((heq_ocast _ _ _).trans (heq_of_eq (otensor_oid_oid laws [] [])))).trans ?_
  exact heq_of_eq (ocomp_oid_left laws _ (leftLinear_oid laws _))

/-- The module identity for the empty word. -/
theorem bendMul_nil : V.BendMul0 [] := by
  unfold BendMul0
  have hE := V.obimod_projWord0 []
  apply eq_of_heq
  have hb := V.bend_nil
  have hL : HEq (ocomp laws (V.bend []) (otensor laws (V.wordMul0 []) (oid laws (([] : List (Fin V.pieces)).map V.base))))
      (otensor laws (projWord laws V.proj []) (oid laws [])) := by
    refine (heq_ocomp rfl rfl rfl hb HEq.rfl).trans ?_
    exact heq_of_eq (ocomp_oid_left laws _ (leftLinear_otensor laws _ _))
  refine hL.trans ?_
  refine HEq.symm ((heq_ocomp rfl rfl rfl hb HEq.rfl).trans ?_)
  refine (heq_of_eq (ocomp_oid_left laws _ (R.leftLinear_compNode laws (leftLinear_otensor laws (oid laws (R.jflat V.base [])) (V.bend [])) _))).trans ?_
  refine (heq_ocomp rfl ?n1 rfl ((heq_otensor rfl rfl rfl rfl HEq.rfl hb).trans
    (heq_of_eq (otensor_oid_oid laws _ _))) (heq_ocast _ _ _)).trans ?_
  case n1 => simp [jflat]
  exact heq_of_eq (ocomp_oid_left laws _ (leftLinear_otensor laws _ _))

/-- The letter product of a piece is a bimodule map. -/
theorem obimod_letterMul (a : Fin V.pieces) : R.OBimod laws (letterMul laws (base := V.base) a) :=
  obimod_ocast _ _ (obimod_otensor (obimod_oid laws _) (obimod_otensor (obimod_ocap laws _) (obimod_oid laws _)))

/-- The product of a letter algebra on the neutral range: `μ_a = m ∘ P_{aa}` (`proj_mul`). -/
theorem mul_val (a : Fin V.pieces) :
    V.mul0 a = ocomp laws (letterMul laws (base := V.base) a) (projWord laws V.proj [a, a]) :=
  V.proj_mul a

/-- **The module law of a letter**: `ρ (m ⊗ 1) = ρ (1 ⊗ ρ)` for `ρ = 1_Y ⊗ cap : Y Y^v Y → Y`. -/
theorem letter_module (a : Fin V.pieces) :
    HEq (ocomp laws (otensor laws (oid laws [V.base a]) (ocap laws (V.base a)))
        (ocast R (v' := [V.base a] ++ [R.dual (V.base a), V.base a]) rfl (by simp [jflat])
          (otensor laws (letterMul laws (base := V.base) a) (oid laws [V.base a]))))
      (ocomp laws (otensor laws (oid laws [V.base a]) (ocap laws (V.base a)))
        (ocast R (v' := [V.base a] ++ [R.dual (V.base a), V.base a]) rfl (by simp [jflat])
          (otensor laws (oid laws (R.jflat V.base [a])) (otensor laws (oid laws [V.base a]) (ocap laws (V.base a)))))) := by
  have hcap := obimod_ocap laws (V.base a)
  -- both sides are `1_Y ⊗ (cap ⊗ cap)`
  have hT : HEq (ocomp laws (ocap laws (V.base a)) (otensor laws (ocap laws (V.base a))
      (oid laws [R.dual (V.base a), V.base a]))) (otensor laws (ocap laws (V.base a)) (ocap laws (V.base a))) := by
    exact (heq_ocomp rfl rfl rfl (heq_of_eq (oid_nil_otensor laws (ocap laws (V.base a)) hcap.1)).symm
      HEq.rfl).trans (heq_of_eq (ocomp_oid_otensor_otensor_oid _ _ hcap hcap))
  have hT2 : HEq (ocomp laws (ocap laws (V.base a)) (otensor laws (oid laws [R.dual (V.base a), V.base a])
      (ocap laws (V.base a)))) (otensor laws (ocap laws (V.base a)) (ocap laws (V.base a))) :=
    (heq_ocomp rfl rfl rfl ((heq_of_eq (otensor_oid_nil laws (ocap laws (V.base a)) hcap.1)).trans
      (heq_ocast _ _ _)).symm HEq.rfl).trans (heq_of_eq (ocomp_otensor_oid_oid_otensor _ _ hcap))
  have hL : HEq (ocast R (v' := [V.base a] ++ [R.dual (V.base a), V.base a]) rfl (by simp [jflat])
      (otensor laws (letterMul laws (base := V.base) a) (oid laws [V.base a])))
      (otensor laws (oid laws [V.base a]) (otensor laws (ocap laws (V.base a)) (oid laws [R.dual (V.base a), V.base a]))) := by
    refine (heq_ocast _ _ _).trans ((heq_otensor ?l1 ?l2 rfl rfl (heq_ocast _ _ _) HEq.rfl).trans
      ((heq_otensor_assoc _ _ _).trans (heq_otensor rfl rfl ?l3 ?l4 HEq.rfl ((heq_otensor_assoc _ _ _).trans
        (heq_otensor rfl rfl ?l5 ?l6 HEq.rfl (heq_of_eq (otensor_oid_oid laws _ _)))))))
    all_goals simp [jflat]
  have hR : HEq (ocast R (v' := [V.base a] ++ [R.dual (V.base a), V.base a]) rfl (by simp [jflat])
          (otensor laws (oid laws (R.jflat V.base [a])) (otensor laws (oid laws [V.base a]) (ocap laws (V.base a)))))
      (otensor laws (oid laws [V.base a]) (otensor laws (oid laws [R.dual (V.base a), V.base a]) (ocap laws (V.base a)))) := by
    refine (heq_ocast _ _ _).trans ((heq_otensor ?r1 ?r2 rfl rfl
      ((heq_oid (by simp [jflat])).trans (heq_of_eq (otensor_oid_oid laws [V.base a] [R.dual (V.base a)])).symm)
      HEq.rfl).trans ((heq_otensor_assoc _ _ _).trans (heq_otensor rfl rfl ?r3 ?r4 HEq.rfl
        ((heq_otensor_assoc _ _ _).symm.trans (heq_otensor ?r5 ?r6 rfl rfl
          (heq_of_eq (otensor_oid_oid laws _ _)) HEq.rfl)))))
    all_goals simp [jflat]
  refine (heq_ocomp rfl ?s1 rfl HEq.rfl hL).trans ?_
  case s1 => simp
  refine HEq.trans ?_ (heq_ocomp rfl ?s2 rfl HEq.rfl hR).symm
  case s2 => simp
  refine (heq_of_eq (oid_otensor_ocomp (ocap laws (V.base a))
    (otensor laws (ocap laws (V.base a)) (oid laws [R.dual (V.base a), V.base a])) hcap [V.base a]).symm).trans ?_
  refine HEq.trans ?_ (heq_of_eq (oid_otensor_ocomp (ocap laws (V.base a))
    (otensor laws (oid laws [R.dual (V.base a), V.base a]) (ocap laws (V.base a))) hcap [V.base a]))
  refine heq_otensor rfl rfl ?s3 ?s4 HEq.rfl (hT.trans hT2.symm)
  all_goals simp

/-- The tensor layout of the neutral range of a word `a U`. -/
theorem heq_rangeLayout {Y Yv : Fin R.letters} {J m : List (Fin R.letters)} (I : R.OMap J J) :
    HEq (otensor laws (otensor laws (oid laws [Y, Yv]) I) (oid laws (Y :: m)))
      (otensor laws (oid laws [Y]) (otensor laws (otensor laws (otensor laws (oid laws [Yv]) I) (oid laws [Y]))
        (oid laws m))) := by
  refine (heq_otensor ?a1 ?a2 ?a3 ?a4 (heq_otensor ?a5 ?a6 rfl rfl
    (heq_of_eq (otensor_oid_oid laws [Y] [Yv])).symm HEq.rfl) (heq_of_eq (otensor_oid_oid laws [Y] m)).symm).trans ?_
  case a1 => simp
  case a2 => simp
  case a3 => simp
  case a4 => simp
  case a5 => simp
  case a6 => simp
  refine (heq_otensor_assoc _ _ _).trans ((heq_otensor_assoc _ _ _).trans (heq_otensor rfl rfl ?b1 ?b2 HEq.rfl
    ((heq_otensor_assoc _ _ _).symm.trans (heq_otensor_assoc _ _ _).symm)))
  all_goals simp

/-- The bend step in the abstract: `(1 ⊗ b)(1 ⊗ (C ⊗ 1))` on the range, when `C` is the capped passage
`(cap ⊗ 1)(1 ⊗ X)` there. -/
theorem heq_bend_step {Y Yv : Fin R.letters} {J m : List (Fin R.letters)} (bU : R.OMap (J ++ m) m)
    (C : R.OMap (([Yv] ++ J) ++ [Y]) (J ++ [])) (I : R.OMap J J) (X : R.OMap (J ++ [Y]) ([Y] ++ J))
    (cap : R.OMap [Yv, Y] []) (hbU : R.OBimod laws bU) (hC : R.OBimod laws C) (hI : R.OBimod laws I)
    (hX : R.OBimod laws X) (hcap : R.OBimod laws cap)
    (hCX : HEq (ocomp laws C (otensor laws (otensor laws (oid laws [Yv]) I) (oid laws [Y])))
      (ocomp laws (otensor laws cap (oid laws J))
        (ocast R (v' := [Yv, Y] ++ J) rfl (by simp) (otensor laws (oid laws [Yv]) X)))) :
    HEq (ocomp laws (ocomp laws (otensor laws (oid laws [Y]) bU)
        (otensor laws (oid laws [Y]) (ocast R (v' := J ++ m) rfl (by simp) (otensor laws C (oid laws m)))))
        (ocast R (u' := [Y] ++ ((([Yv] ++ J) ++ [Y]) ++ m)) (v' := [Y] ++ ((([Yv] ++ J) ++ [Y]) ++ m))
          (by simp) (by simp) (otensor laws (otensor laws (oid laws [Y, Yv]) I) (oid laws (Y :: m)))))
      (ocomp laws (otensor laws (otensor laws (oid laws [Y]) cap) bU)
        (ocast R (v' := ([Y] ++ [Yv, Y]) ++ (J ++ m)) rfl (by simp)
          (otensor laws (oid laws [Y, Yv]) (otensor laws X (oid laws m))))) := by
  have hZ : R.OBimod laws (otensor laws (otensor laws (oid laws [Yv]) I) (oid laws [Y])) :=
    obimod_otensor (obimod_otensor (obimod_oid laws _) hI) (obimod_oid laws _)
  have hCc : R.OBimod laws (ocast R (v' := J ++ m) rfl (by simp) (otensor laws C (oid laws m))) :=
    obimod_ocast _ _ (obimod_otensor hC (obimod_oid laws _))
  have hXc : R.OBimod laws (ocast R (v' := [Yv, Y] ++ J) rfl (by simp) (otensor laws (oid laws [Yv]) X)) :=
    obimod_ocast _ _ (obimod_otensor (obimod_oid laws _) hX)
  have hK : R.OBimod laws (otensor laws (otensor laws cap (oid laws J)) (oid laws m)) :=
    obimod_otensor (obimod_otensor hcap (obimod_oid laws _)) (obimod_oid laws _)
  -- the inner composite
  have hin : HEq (ocomp laws (ocast R (v' := J ++ m) rfl (by simp) (otensor laws C (oid laws m)))
        (otensor laws (otensor laws (otensor laws (oid laws [Yv]) I) (oid laws [Y])) (oid laws m)))
      (ocomp laws (otensor laws (otensor laws cap (oid laws J)) (oid laws m))
        (otensor laws (ocast R (v' := [Yv, Y] ++ J) rfl (by simp) (otensor laws (oid laws [Yv]) X)) (oid laws m))) := by
    refine (heq_ocomp rfl rfl ?w1 (heq_ocast _ _ _) HEq.rfl).trans ?_
    case w1 => simp
    refine (heq_of_eq (otensor_ocomp_oid C _ hZ m).symm).trans ?_
    refine (heq_otensor ?w0 ?w2 rfl rfl hCX HEq.rfl).trans ?_
    case w0 => simp
    case w2 => simp
    exact heq_of_eq (otensor_ocomp_oid _ _ hXc m)
  -- the first factor
  have hfirst : HEq (ocomp laws (otensor laws (oid laws [Y]) bU)
        (otensor laws (oid laws [Y]) (otensor laws (otensor laws cap (oid laws J)) (oid laws m))))
      (otensor laws (otensor laws (oid laws [Y]) cap) bU) := by
    refine (heq_of_eq (oid_otensor_ocomp bU _ hbU [Y]).symm).trans ?_
    refine HEq.trans ?_ (heq_otensor_assoc _ _ _).symm
    refine heq_otensor rfl rfl ?f1 rfl HEq.rfl ?_
    case f1 => simp
    refine (heq_ocomp ?f2 rfl rfl HEq.rfl ((heq_otensor_assoc cap (oid laws J) (oid laws m)).trans
      (heq_of_eq (congrArg (otensor laws cap) (otensor_oid_oid laws J m))))).trans ?_
    case f2 => simp
    refine (heq_ocomp rfl rfl rfl (heq_of_eq (oid_nil_otensor laws bU hbU.1)).symm HEq.rfl).trans ?_
    exact heq_of_eq (ocomp_oid_otensor_otensor_oid cap bU hcap hbU)
  -- the second factor
  have hsecond : HEq (otensor laws (oid laws [Y])
        (otensor laws (ocast R (v' := [Yv, Y] ++ J) rfl (by simp) (otensor laws (oid laws [Yv]) X)) (oid laws m)))
      (ocast R (v' := ([Y] ++ [Yv, Y]) ++ (J ++ m)) rfl (by simp)
          (otensor laws (oid laws [Y, Yv]) (otensor laws X (oid laws m)))) := by
    have hs1 : HEq (otensor laws (ocast R (v' := [Yv, Y] ++ J) rfl (by simp) (otensor laws (oid laws [Yv]) X))
        (oid laws m)) (otensor laws (oid laws [Yv]) (otensor laws X (oid laws m))) :=
      (heq_otensor (f₂ := otensor laws (oid laws [Yv]) X) (g₂ := oid laws m) rfl ?e4 rfl rfl
        (heq_ocast _ _ _) HEq.rfl).trans (heq_otensor_assoc (oid laws [Yv]) X (oid laws m))
    have hs2 : HEq (otensor laws (oid laws [Y]) (otensor laws (oid laws [Yv]) (otensor laws X (oid laws m))))
        (otensor laws (oid laws [Y, Yv]) (otensor laws X (oid laws m))) :=
      (heq_otensor_assoc (oid laws [Y]) (oid laws [Yv]) (otensor laws X (oid laws m))).symm.trans
        (heq_of_eq (congrArg (fun z => otensor laws z (otensor laws X (oid laws m)))
          (otensor_oid_oid laws [Y] [Yv])))
    refine HEq.trans ?_ (heq_ocast _ _ _).symm
    refine (heq_otensor (f₂ := oid laws [Y]) rfl rfl ?e1 ?e2 HEq.rfl hs1).trans hs2
    case e1 => simp
    case e2 => simp
    case e4 => simp
  refine (heq_of_eq (ocomp_assoc laws _ _ _).symm).trans ?_
  refine (heq_ocomp rfl rfl rfl HEq.rfl ((heq_ocomp ?g1 rfl rfl HEq.rfl ((heq_ocast _ _ _).trans (heq_rangeLayout I))).trans
    ((heq_of_eq (oid_otensor_ocomp _ _ hCc [Y]).symm).trans (heq_otensor rfl rfl ?g2 ?g3 HEq.rfl hin)))).trans ?_
  case g1 => simp
  case g2 => simp
  case g3 => simp
  refine (heq_ocomp rfl ?g4 rfl HEq.rfl (heq_of_eq (oid_otensor_ocomp _ _ hK [Y]))).trans ?_
  case g4 => simp
  refine (heq_of_eq (ocomp_assoc laws _ _ _)).trans ?_
  refine heq_ocomp rfl ?g5 rfl hfirst hsecond
  all_goals simp

/-- **The bend of `a U` on the neutral range of `U`**: `H_a` acts on the input letter after it has passed
`H_U`, and `H_U` acts on the rest (`bend_cons` with the cap compatibility `capBack_range`). -/
theorem bend_E (snake : R.Snake) (a : Fin V.pieces) (U : List (Fin V.pieces)) :
    HEq (ocomp laws (V.bend (a :: U)) (otensor laws (otensor laws (oid laws [V.base a, R.dual (V.base a)])
        (projWord laws V.proj U)) (oid laws (V.base a :: U.map V.base))))
      (ocomp laws (otensor laws (otensor laws (oid laws [V.base a]) (ocap laws (V.base a))) (V.bend U))
        (ocast R (v' := ([V.base a] ++ [R.dual (V.base a), V.base a]) ++ (R.jflat V.base U ++ U.map V.base)) rfl
          (by simp) (otensor laws (oid laws [V.base a, R.dual (V.base a)])
            (otensor laws (ocomp laws (passWord laws V.pass (V.base a) U)
              (otensor laws (projWord laws V.proj U) (oid laws [V.base a]))) (oid laws (U.map V.base)))))) := by
  have hstep := heq_bend_step (V.bend U) (V.capBack a U) (projWord laws V.proj U)
    (ocomp laws (passWord laws V.pass (V.base a) U) (otensor laws (projWord laws V.proj U) (oid laws [V.base a])))
    (ocap laws (V.base a)) (V.obimod_bend U) (V.obimod_capBack a U) (V.obimod_projWord0 U)
    (obimod_ocomp (obimod_passWord laws V.pass V.obimod_pass _ U) (obimod_otensor (V.obimod_projWord0 U) (obimod_oid laws _)))
    (obimod_ocap laws _) (V.capBack_range snake a U)
  refine HEq.trans ?_ hstep
  refine heq_ocomp ?h1 ?h2 rfl (V.bend_cons a U) (heq_ocast _ _ _).symm
  all_goals simp [jflat]

/-- The passage of a letter keeps the neutral range: `(1 ⊗ P)(B (P ⊗ 1)) = B (P ⊗ 1)`. -/
theorem passWord_range (b : Fin R.letters) (U : List (Fin V.pieces)) :
    ocomp laws (otensor laws (oid laws [b]) (projWord laws V.proj U))
        (ocomp laws (passWord laws V.pass b U) (otensor laws (projWord laws V.proj U) (oid laws [b]))) =
      ocomp laws (passWord laws V.pass b U) (otensor laws (projWord laws V.proj U) (oid laws [b])) := by
  rw [V.pass_natural (projWord laws V.proj U) b (V.neutral_id U), ocomp_assoc, ← oid_otensor_ocomp _ _ (V.obimod_projWord0 U),
    V.projWord_idem']

/-- **The cap of a letter is natural for the passages on the neutral range** (from `capBack_range`):
`(1_J ⊗ cap)((P ⊗ 1) ⊗ 1) = (cap ⊗ 1_J)(1 ⊗ A)(A^v ⊗ 1)`, `A = B_Y (P ⊗ 1)`, `A^v = B_{Y^v} (P ⊗ 1)`. -/
theorem cap_natural (snake : R.Snake) (a : Fin V.pieces) (U : List (Fin V.pieces)) :
    HEq (ocomp laws (otensor laws (oid laws (R.jflat V.base U)) (ocap laws (V.base a)))
        (ocast R (v' := R.jflat V.base U ++ [R.dual (V.base a), V.base a]) rfl (by simp)
          (otensor laws (otensor laws (projWord laws V.proj U) (oid laws [R.dual (V.base a)])) (oid laws [V.base a]))))
      (ocomp laws (otensor laws (ocap laws (V.base a)) (oid laws (R.jflat V.base U)))
        (ocast R (v' := [R.dual (V.base a), V.base a] ++ R.jflat V.base U) rfl (by simp)
          (ocomp laws (otensor laws (oid laws [R.dual (V.base a)])
              (ocomp laws (passWord laws V.pass (V.base a) U) (otensor laws (projWord laws V.proj U) (oid laws [V.base a]))))
            (ocast R (v' := [R.dual (V.base a)] ++ (R.jflat V.base U ++ [V.base a])) rfl (by simp)
              (otensor laws (ocomp laws (passWord laws V.pass (R.dual (V.base a)) U)
                (otensor laws (projWord laws V.proj U) (oid laws [R.dual (V.base a)]))) (oid laws [V.base a])))))) := by
  have hE := V.obimod_projWord0 U
  have hBv := obimod_passWord laws V.pass V.obimod_pass (R.dual (V.base a)) U
  have hAv : R.OBimod laws (ocomp laws (passWord laws V.pass (R.dual (V.base a)) U)
      (otensor laws (projWord laws V.proj U) (oid laws [R.dual (V.base a)]))) :=
    obimod_ocomp hBv (obimod_otensor hE (obimod_oid laws _))
  have hR := V.capBack_range snake a U
  -- precompose the cap compatibility with `A^v ⊗ 1`
  have h1 := heq_ocomp (laws := laws) (f := otensor laws (ocomp laws (passWord laws V.pass (R.dual (V.base a)) U)
      (otensor laws (projWord laws V.proj U) (oid laws [R.dual (V.base a)]))) (oid laws [V.base a]))
    (f' := ocast R (v' := [R.dual (V.base a)] ++ (R.jflat V.base U ++ [V.base a])) rfl (by simp)
      (otensor laws (ocomp laws (passWord laws V.pass (R.dual (V.base a)) U)
      (otensor laws (projWord laws V.proj U) (oid laws [R.dual (V.base a)]))) (oid laws [V.base a])))
    rfl (by simp) (by simp) hR (heq_ocast _ _ _).symm
  -- the left side
  have hL : ocomp laws (ocomp laws (V.capBack a U) (otensor laws (otensor laws (oid laws [R.dual (V.base a)])
        (projWord laws V.proj U)) (oid laws [V.base a])))
        (otensor laws (ocomp laws (passWord laws V.pass (R.dual (V.base a)) U)
          (otensor laws (projWord laws V.proj U) (oid laws [R.dual (V.base a)]))) (oid laws [V.base a])) =
      ocomp laws (V.capBack a U) (otensor laws (ocomp laws (passWord laws V.pass (R.dual (V.base a)) U)
          (otensor laws (projWord laws V.proj U) (oid laws [R.dual (V.base a)]))) (oid laws [V.base a])) := by
    rw [← ocomp_assoc, ← otensor_ocomp_oid _ _ hAv, V.passWord_range]
  have hL2 : HEq (ocomp laws (V.capBack a U) (otensor laws (ocomp laws (passWord laws V.pass (R.dual (V.base a)) U)
          (otensor laws (projWord laws V.proj U) (oid laws [R.dual (V.base a)]))) (oid laws [V.base a])))
      (ocomp laws (otensor laws (oid laws (R.jflat V.base U)) (ocap laws (V.base a)))
        (ocast R (v' := R.jflat V.base U ++ [R.dual (V.base a), V.base a]) rfl (by simp)
          (otensor laws (otensor laws (projWord laws V.proj U) (oid laws [R.dual (V.base a)])) (oid laws [V.base a])))) := by
    unfold capBack
    rw [← ocomp_assoc]
    refine heq_ocomp rfl rfl rfl HEq.rfl ?_
    refine (heq_ocomp_ocast_left _ _ _ _).trans ?_
    refine HEq.trans ?_ (heq_ocast _ _ _).symm
    refine (heq_ocomp rfl rfl rfl HEq.rfl (heq_ocast _ _ _)).trans ?_
    rw [← otensor_ocomp_oid _ _ hAv, V.passWord_isom_uncut]
  refine hL2.symm.trans ((heq_of_eq hL).symm.trans (h1.trans ?_))
  refine (heq_of_eq (ocomp_assoc laws _ _ _).symm).trans ?_
  refine heq_ocomp rfl rfl rfl HEq.rfl ?_
  refine HEq.trans ?_ (heq_ocast _ _ _).symm
  refine heq_ocomp rfl rfl ?w1 (heq_ocast _ _ _) HEq.rfl
  all_goals simp

/-- Tensoring with an identity on the left respects heterogeneous equality. -/
theorem heq_oid_otensor (x : List (Fin R.letters)) {u v u' v' : List (Fin R.letters)} {f : R.OMap u v}
    {g : R.OMap u' v'} (hu : u = u') (hv : v = v') (h : HEq f g) :
    HEq (otensor laws (oid laws x) f) (otensor laws (oid laws x) g) :=
  heq_otensor rfl rfl hu hv HEq.rfl h

/-- Tensoring with a fixed map on the left respects heterogeneous equality. -/
theorem heq_oid_otensor' {x x' : List (Fin R.letters)} (f : R.OMap x x') {u v u' v' : List (Fin R.letters)}
    {g : R.OMap u v} {g' : R.OMap u' v'} (hu : u = u') (hv : v = v') (h : HEq g g') :
    HEq (otensor laws f g) (otensor laws f g') :=
  heq_otensor rfl rfl hu hv HEq.rfl h

/-- **The passage of a letter through the module map of a letter** (abstract form): with the cap
naturality `CN`, `A (1_J ⊗ (1_Y ⊗ cap)) = ((1_Y ⊗ cap) ⊗ 1_J)(1_{Y Y^v} ⊗ A)(P' ⊗ 1_Y)` where
`P' = (1_Y ⊗ A^v)(A ⊗ 1_{Y^v})` passes `Y Y^v` through `J`. -/
theorem heq_passModule {Y Yv : Fin R.letters} {J : List (Fin R.letters)} (E : R.OMap J J)
    (A : R.OMap (J ++ [Y]) ([Y] ++ J)) (Av : R.OMap (J ++ [Yv]) ([Yv] ++ J)) (cap : R.OMap [Yv, Y] [])
    (hA : R.OBimod laws A) (hcap : R.OBimod laws cap)
    (hEA : ocomp laws (otensor laws (oid laws [Y]) E) A = A)
    (hCN : HEq (ocomp laws (otensor laws (oid laws J) cap)
        (ocast R (v' := J ++ [Yv, Y]) rfl (by simp) (otensor laws (otensor laws E (oid laws [Yv])) (oid laws [Y]))))
      (ocomp laws (otensor laws cap (oid laws J))
        (ocast R (v' := [Yv, Y] ++ J) rfl (by simp)
          (ocomp laws (otensor laws (oid laws [Yv]) A)
            (ocast R (v' := [Yv] ++ (J ++ [Y])) rfl (by simp) (otensor laws Av (oid laws [Y]))))))) :
    HEq (ocomp laws A (otensor laws (oid laws J) (otensor laws (oid laws [Y]) cap)))
      (ocomp laws (otensor laws (otensor laws (oid laws [Y]) cap) (oid laws J))
        (ocast R (v' := ([Y] ++ [Yv, Y]) ++ J) rfl (by simp)
          (ocomp laws (otensor laws (oid laws [Y, Yv]) A)
            (ocast R (v' := [Y, Yv] ++ (J ++ [Y])) rfl (by simp)
              (otensor laws (ocomp laws (otensor laws (oid laws [Y]) Av)
                (ocast R rfl (List.append_assoc _ _ _) (otensor laws A (oid laws [Yv])))) (oid laws [Y])))))) := by
  have hc1 : R.OBimod laws (otensor laws (oid laws J) cap) := obimod_otensor (obimod_oid laws _) hcap
  -- (a) `A (1 ⊗ cap) = (1 ⊗ cap)(A ⊗ 1)`
  have sa : HEq (ocomp laws A (otensor laws (oid laws J) (otensor laws (oid laws [Y]) cap)))
      (ocomp laws (otensor laws (oid laws ([Y] ++ J)) cap) (otensor laws A (oid laws [Yv, Y]))) := by
    refine (heq_ocomp ?a1 ?a2 ?a0 ((heq_of_eq (otensor_oid_nil laws A hA.1)).trans (heq_ocast _ _ _)).symm
      ((heq_otensor_assoc (oid laws J) (oid laws [Y]) cap).symm.trans
        (heq_otensor rfl rfl rfl rfl (heq_of_eq (otensor_oid_oid laws J [Y])) HEq.rfl))).trans ?_
    case a1 => simp
    case a2 => simp
    case a0 => simp
    rw [ocomp_otensor_oid_oid_otensor A cap hcap, ← ocomp_oid_otensor_otensor_oid A cap hA hcap]
  -- (b) the neutral identity on the passed word
  have sb : otensor laws A (oid laws [Yv, Y]) =
      ocomp laws (otensor laws (otensor laws (oid laws [Y]) E) (oid laws [Yv, Y])) (otensor laws A (oid laws [Yv, Y])) := by
    conv_lhs => rw [← hEA]
    exact otensor_ocomp_oid _ _ hA _
  -- (c) the cap past the neutral identity, under `1_Y`
  have sc : HEq (ocomp laws (otensor laws (oid laws ([Y] ++ J)) cap)
        (otensor laws (otensor laws (oid laws [Y]) E) (oid laws [Yv, Y])))
      (otensor laws (oid laws [Y]) (ocomp laws (otensor laws (oid laws J) cap)
        (ocast R (v' := J ++ [Yv, Y]) rfl (by simp) (otensor laws (otensor laws E (oid laws [Yv])) (oid laws [Y]))))) := by
    rw [oid_otensor_ocomp _ _ hc1]
    have g1 : HEq (otensor laws (oid laws ([Y] ++ J)) cap) (otensor laws (oid laws [Y]) (otensor laws (oid laws J) cap)) :=
      (heq_otensor rfl rfl rfl rfl (heq_of_eq (otensor_oid_oid laws [Y] J)).symm HEq.rfl).trans
        (heq_otensor_assoc _ _ _)
    have g2 : HEq (otensor laws E (oid laws [Yv, Y]))
        (ocast R (v' := J ++ [Yv, Y]) rfl (by simp) (otensor laws (otensor laws E (oid laws [Yv])) (oid laws [Y]))) :=
      HEq.trans ((heq_otensor rfl rfl rfl rfl HEq.rfl (heq_of_eq (otensor_oid_oid laws [Yv] [Y])).symm).trans
        (heq_otensor_assoc _ _ _).symm) (heq_ocast _ _ _).symm
    have g3 : HEq (otensor laws (otensor laws (oid laws [Y]) E) (oid laws [Yv, Y]))
        (otensor laws (oid laws [Y]) (ocast R (v' := J ++ [Yv, Y]) rfl (by simp)
          (otensor laws (otensor laws E (oid laws [Yv])) (oid laws [Y])))) :=
      (heq_otensor_assoc _ _ _).trans (heq_otensor rfl rfl ?c1 rfl HEq.rfl g2)
    refine heq_ocomp ?c2 ?c3 ?c4 g1 g3
    all_goals simp
  have hc2 : R.OBimod laws (otensor laws cap (oid laws J)) := obimod_otensor hcap (obimod_oid laws _)
  have hA1 : R.OBimod laws (otensor laws (oid laws [Yv]) A) := obimod_otensor (obimod_oid laws _) hA
  have hAc : R.OBimod laws (ocast R rfl (List.append_assoc [Y] J [Yv])
      (otensor laws A (oid laws [Yv]))) := obimod_ocast _ _ (obimod_otensor hA (obimod_oid laws _))
  -- (e) the passages, carried under `1_Y`
  have se : HEq (ocomp laws (otensor laws (oid laws [Y]) (ocast R (v' := [Yv] ++ (J ++ [Y])) rfl (by simp)
        (otensor laws Av (oid laws [Y])))) (ocast R (v' := [Y] ++ ((J ++ [Yv]) ++ [Y])) rfl (by simp)
          (otensor laws A (oid laws [Yv, Y]))))
      (otensor laws (ocomp laws (otensor laws (oid laws [Y]) Av)
        (ocast R rfl (List.append_assoc _ _ _) (otensor laws A (oid laws [Yv])))) (oid laws [Y])) := by
    have Hg : HEq (otensor laws (oid laws [Y]) (ocast R (v' := [Yv] ++ (J ++ [Y])) rfl (by simp)
        (otensor laws Av (oid laws [Y])))) (otensor laws (otensor laws (oid laws [Y]) Av) (oid laws [Y])) :=
      (heq_otensor rfl rfl rfl ?e1 HEq.rfl (heq_ocast _ _ _)).trans (heq_otensor_assoc _ _ _).symm
    have Hf : HEq (ocast R (v' := [Y] ++ ((J ++ [Yv]) ++ [Y])) rfl (by simp) (otensor laws A (oid laws [Yv, Y])))
        (otensor laws (ocast R rfl (List.append_assoc _ _ _) (otensor laws A (oid laws [Yv]))) (oid laws [Y])) :=
      (heq_ocast _ _ _).trans <| (heq_otensor rfl rfl rfl rfl HEq.rfl (heq_of_eq (otensor_oid_oid laws [Yv] [Y])).symm).trans
        ((heq_otensor_assoc _ _ _).symm.trans (heq_otensor rfl ?e2 rfl rfl (heq_ocast _ _ _).symm HEq.rfl))
    refine (heq_ocomp ?e3 ?e4 ?e5 Hg Hf).trans (heq_of_eq (otensor_ocomp_oid _ _ hAc _).symm)
    all_goals simp
  refine sa.trans ?_
  rw [sb, ocomp_assoc]
  refine (heq_ocomp rfl ?f1 ?f12 (sc.trans (heq_oid_otensor (laws := laws) [Y] ?f11 ?f2 hCN))
    (heq_ocast (v' := [Y] ++ ((J ++ [Yv]) ++ [Y])) rfl (by simp) (otensor laws A (oid laws [Yv, Y]))).symm).trans ?_
  case f1 => simp
  case f2 => simp
  case f11 => rfl
  case f12 => simp
  rw [oid_otensor_ocomp _ _ hc2, ← ocomp_assoc]
  refine heq_ocomp ?f3 ?f4 ?f5 (heq_otensor_assoc (oid laws [Y]) cap (oid laws J)).symm ?hmid
  case hmid =>
    refine HEq.trans ?h1 (heq_ocast _ _ _).symm
    case h1 =>
      refine (heq_ocomp rfl ?f6 rfl ((heq_otensor rfl rfl rfl ?f7 HEq.rfl (heq_ocast _ _ _)).trans
        (heq_of_eq (oid_otensor_ocomp _ _ hA1 [Y]))) HEq.rfl).trans ?h2
      case h2 =>
        rw [← ocomp_assoc]
        refine heq_ocomp (laws := laws) ?f10 ?f8 ?f9 ((heq_otensor_assoc (oid laws [Y]) (oid laws [Yv]) A).symm.trans
          (heq_otensor (u₂ := [Y, Yv]) (v₂ := [Y, Yv]) rfl rfl rfl rfl
            ((heq_of_eq (otensor_oid_oid laws [Y] [Yv])).trans (heq_oid rfl)) HEq.rfl)) ?h3
        case h3 => exact se.trans (heq_ocast _ _ _).symm
        all_goals simp
      all_goals simp
  all_goals simp

/-- The passage of the outer action through the inner one (abstract form): with
`A (1_J ⊗ ρ) = (ρ ⊗ 1_J) T`, `(1_H ⊗ A ⊗ 1_m)(1_{HJ} ⊗ ρ ⊗ b) = (1_H ⊗ ρ ⊗ 1_J ⊗ b)(1_H ⊗ T ⊗ 1_{Jm})`. -/
theorem heq_actPass {H y J m : List (Fin R.letters)} (A : R.OMap (J ++ y) (y ++ J)) (ρ : R.OMap (H ++ y) y)
    (bU : R.OMap (J ++ m) m) (T : R.OMap ((J ++ H) ++ y) ((H ++ y) ++ J))
    (hA : R.OBimod laws A) (hρ : R.OBimod laws ρ) (hbU : R.OBimod laws bU) (hT : R.OBimod laws T)
    (hK : HEq (ocomp laws A (otensor laws (oid laws J) ρ)) (ocomp laws (otensor laws ρ (oid laws J)) T)) :
    HEq (ocomp laws (otensor laws (oid laws H) (otensor laws A (oid laws m)))
        (ocast R (v' := H ++ ((J ++ y) ++ m)) rfl (by simp) (otensor laws (oid laws (H ++ J)) (otensor laws ρ bU))))
      (ocomp laws (otensor laws (oid laws H) (otensor laws ρ (otensor laws (oid laws J) bU)))
        (ocast R (v' := H ++ ((H ++ y) ++ (J ++ (J ++ m)))) rfl (by simp)
          (otensor laws (oid laws H) (otensor laws T (oid laws (J ++ m)))))) := by
  have hAc : R.OBimod laws (ocast R (u' := J ++ (y ++ m)) (by simp) rfl (otensor laws A (oid laws m))) :=
    obimod_ocast _ _ (obimod_otensor hA (obimod_oid laws _))
  have h1ρ : R.OBimod laws (otensor laws (oid laws J) ρ) := obimod_otensor (obimod_oid laws _) hρ
  have hρ1b : R.OBimod laws (otensor laws ρ (otensor laws (oid laws J) bU)) :=
    obimod_otensor hρ (obimod_otensor (obimod_oid laws _) hbU)
  -- the inner composite
  have hin : HEq (ocomp laws (ocast R (u' := J ++ (y ++ m)) (by simp) rfl (otensor laws A (oid laws m)))
        (otensor laws (oid laws J) (otensor laws ρ bU)))
      (ocomp laws (otensor laws ρ (otensor laws (oid laws J) bU))
        (ocast R (v' := (H ++ y) ++ (J ++ (J ++ m))) rfl (by simp) (otensor laws T (oid laws (J ++ m))))) := by
    refine (heq_ocomp (laws := laws) ?i1 ?i2 rfl (heq_ocast _ _ _) (heq_otensor_assoc (oid laws J) ρ bU).symm).trans ?i3
    case i3 =>
      rw [otensor_ocomp_obimod laws _ _ _ _ h1ρ (obimod_oid laws m), ocomp_oid_left laws bU hbU.1]
      refine (heq_otensor (laws := laws) ?i4 rfl rfl rfl hK HEq.rfl).trans ?i6
      case i6 =>
        have e : otensor laws (ocomp laws (otensor laws ρ (oid laws J)) T) bU =
            ocomp laws (otensor laws (otensor laws ρ (oid laws J)) bU) (otensor laws T (oid laws (J ++ m))) := by
          rw [otensor_ocomp_obimod laws _ _ _ _ hT hbU, ocomp_oid_right]
        refine (heq_of_eq e).trans ?i10
        case i10 =>
        refine heq_ocomp (laws := laws) rfl ?i8 ?i9 (heq_otensor_assoc ρ (oid laws J) bU) (heq_ocast _ _ _).symm
        all_goals simp
      all_goals simp
    all_goals simp
  have hf : HEq (ocast R (v' := H ++ ((J ++ y) ++ m)) rfl (by simp)
        (otensor laws (oid laws (H ++ J)) (otensor laws ρ bU)))
      (otensor laws (oid laws H) (otensor laws (oid laws J) (otensor laws ρ bU))) :=
    (heq_ocast _ _ _).trans ((heq_otensor rfl rfl rfl rfl (heq_of_eq (otensor_oid_oid laws H J)).symm
      HEq.rfl).trans (heq_otensor_assoc _ _ _))
  refine (heq_ocomp (laws := laws) ?j1 ?j2 rfl (heq_oid_otensor (laws := laws) H ?j3 rfl
    (heq_ocast (u' := J ++ (y ++ m)) (by simp) rfl (otensor laws A (oid laws m))).symm) hf).trans ?j4
  case j4 =>
    rw [← oid_otensor_ocomp _ _ hAc]
    refine (heq_oid_otensor (laws := laws) H ?j7 ?j8 hin).trans ?j9
    case j9 =>
      rw [oid_otensor_ocomp _ _ hρ1b]
      refine heq_ocomp (laws := laws) rfl rfl rfl HEq.rfl
        ((heq_oid_otensor (laws := laws) H rfl ?j10 (heq_ocast _ _ _)).trans (heq_ocast _ _ _).symm)
      all_goals simp
    all_goals simp
  all_goals simp

/-- The two actions combined (abstract form). -/
theorem heq_actCombine {H y J m : List (Fin R.letters)} (ρ : R.OMap (H ++ y) y) (bU : R.OMap (J ++ m) m)
    (hρ : R.OBimod laws ρ) (hbU : R.OBimod laws bU) :
    HEq (ocomp laws (otensor laws ρ bU) (ocast R (v' := (H ++ y) ++ (J ++ m)) rfl (by simp)
        (otensor laws (oid laws H) (otensor laws ρ (otensor laws (oid laws J) bU)))))
      (otensor laws (ocomp laws ρ (otensor laws (oid laws H) ρ)) (ocomp laws bU (otensor laws (oid laws J) bU))) := by
  have h1ρ : R.OBimod laws (otensor laws (oid laws H) ρ) := obimod_otensor (obimod_oid laws _) hρ
  refine (heq_ocomp (laws := laws) ?k1 rfl rfl HEq.rfl ((heq_ocast _ _ _).trans
    (heq_otensor_assoc (oid laws H) ρ (otensor laws (oid laws J) bU)).symm)).trans ?k5
  case k5 => exact heq_of_eq (otensor_ocomp_obimod laws _ _ _ _ h1ρ hbU)
  all_goals simp

/-- **Two bends on the neutral range** (abstract form): `bend_{aU} (1 ⊗ bend_{aU})` on the range of the
neutral identities of `U` is `(ρ (1 ⊗ ρ) ⊗ b (1 ⊗ b))(1_H ⊗ T ⊗ 1)(1 ⊗ A ⊗ 1)`. -/
theorem heq_bendBend {H y J m : List (Fin R.letters)} (bW : R.OMap ((H ++ J) ++ (y ++ m)) (y ++ m))
    (bU : R.OMap (J ++ m) m) (E : R.OMap J J) (A : R.OMap (J ++ y) (y ++ J)) (ρ : R.OMap (H ++ y) y)
    (T : R.OMap ((J ++ H) ++ y) ((H ++ y) ++ J))
    (hbW : R.OBimod laws bW) (hbU : R.OBimod laws bU) (hE : R.OBimod laws E) (hA : R.OBimod laws A)
    (hρ : R.OBimod laws ρ) (hT : R.OBimod laws T)
    (hbE : HEq (ocomp laws bW (otensor laws (otensor laws (oid laws H) E) (oid laws (y ++ m))))
      (ocomp laws (otensor laws ρ bU) (ocast R (v' := (H ++ y) ++ (J ++ m)) rfl (by simp)
        (otensor laws (oid laws H) (otensor laws A (oid laws m))))))
    (hK : HEq (ocomp laws A (otensor laws (oid laws J) ρ)) (ocomp laws (otensor laws ρ (oid laws J)) T)) :
    HEq (ocomp laws bW (ocomp laws (otensor laws (oid laws (H ++ J)) bW)
        (ocast R (v' := (H ++ J) ++ ((H ++ J) ++ (y ++ m))) rfl (by simp)
          (otensor laws (otensor laws (otensor laws (oid laws H) E) (otensor laws (oid laws H) E)) (oid laws (y ++ m))))))
      (ocomp laws (otensor laws (ocomp laws ρ (otensor laws (oid laws H) ρ)) (ocomp laws bU (otensor laws (oid laws J) bU)))
        (ocast R (v' := (H ++ (H ++ y)) ++ (J ++ (J ++ m))) rfl (by simp)
          (ocomp laws (otensor laws (oid laws H) (otensor laws T (oid laws (J ++ m))))
            (ocast R (v' := H ++ (((J ++ H) ++ y) ++ (J ++ m))) rfl (by simp)
              (otensor laws (oid laws ((H ++ J) ++ H)) (otensor laws A (oid laws m))))))) := by
  have hX : R.OBimod laws (otensor laws (oid laws H) E) := obimod_otensor (obimod_oid laws _) hE
  have hZ : R.OBimod laws (otensor laws (otensor laws (oid laws H) E) (oid laws (y ++ m))) :=
    obimod_otensor hX (obimod_oid laws _)
  have hbWZ := obimod_ocomp hbW hZ
  have hρb := obimod_otensor hρ hbU
  have hP := heq_actPass A ρ bU T hA hρ hbU hT hK
  have hCmb := heq_actCombine (J := J) ρ bU hρ hbU
  -- the neutral identities pass to the two bends
  have e2 : ocomp laws (otensor laws (oid laws (H ++ J)) bW)
        (otensor laws (otensor laws (oid laws H) E) (otensor laws (otensor laws (oid laws H) E) (oid laws (y ++ m)))) =
      ocomp laws (otensor laws (otensor laws (oid laws H) E) (oid laws (y ++ m)))
        (otensor laws (oid laws (H ++ J)) (ocomp laws bW (otensor laws (otensor laws (oid laws H) E) (oid laws (y ++ m))))) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ hX hbW, ocomp_oid_left laws _ hX.1]
    exact (ocomp_otensor_oid_oid_otensor _ _ hbWZ).symm
  refine (heq_ocomp (laws := laws) ?r0 rfl rfl HEq.rfl ((heq_ocomp (laws := laws) ?r1 rfl rfl HEq.rfl
    ((heq_ocast _ _ _).trans (heq_otensor_assoc _ _ _))).trans (heq_of_eq e2))).trans ?s1
  case r0 => simp
  case r1 => simp
  case s1 =>
  rw [ocomp_assoc]
  -- both bends on the range
  refine (heq_ocomp (laws := laws) ?r2 ?r3 rfl hbE ((heq_oid_otensor (laws := laws) (H ++ J) ?r4 rfl hbE).trans
    (heq_ocast (v' := H ++ ((J ++ y) ++ m)) rfl (by simp) _).symm)).trans ?s2
  case r2 => simp
  case r3 => simp
  case r4 => simp
  case s2 =>
  -- the inner action passes the outer one
  rw [oid_otensor_ocomp _ _ hρb, ← ocomp_assoc]
  refine (heq_ocomp (laws := laws) rfl rfl rfl HEq.rfl (heq_ocomp_ocast_assoc _ _ _ _)).trans ?s3
  case s3 =>
  have hD : HEq (ocomp laws (ocomp laws (ocast R (v' := (H ++ y) ++ (J ++ m)) rfl (by simp)
        (otensor laws (oid laws H) (otensor laws A (oid laws m))))
        (ocast R (v' := H ++ ((J ++ y) ++ m)) rfl (by simp)
          (otensor laws (oid laws (H ++ J)) (otensor laws ρ bU))))
        (otensor laws (oid laws (H ++ J)) (ocast R (v' := (H ++ y) ++ (J ++ m)) rfl (by simp)
          (otensor laws (oid laws H) (otensor laws A (oid laws m))))))
      (ocomp laws (ocast R (v' := (H ++ y) ++ (J ++ m)) rfl (by simp)
          (otensor laws (oid laws H) (otensor laws ρ (otensor laws (oid laws J) bU))))
        (ocomp laws (ocast R (v' := H ++ ((H ++ y) ++ (J ++ (J ++ m)))) rfl (by simp)
            (otensor laws (oid laws H) (otensor laws T (oid laws (J ++ m)))))
          (ocast R (v' := H ++ (((J ++ H) ++ y) ++ (J ++ m))) rfl (by simp)
            (otensor laws (oid laws (H ++ J)) (ocast R (v' := (H ++ y) ++ (J ++ m)) rfl (by simp)
              (otensor laws (oid laws H) (otensor laws A (oid laws m)))))))) := by
    refine (heq_ocomp (laws := laws) ?d1 ?d2 ?d0 ((heq_ocomp (laws := laws) rfl rfl ?d3 (heq_ocast _ _ _) HEq.rfl).trans hP)
      (heq_ocast (v' := H ++ (((J ++ H) ++ y) ++ (J ++ m))) rfl (by simp) _).symm).trans ?d4
    case d4 =>
      rw [← ocomp_assoc]
      refine heq_ocomp (laws := laws) rfl rfl ?d5 (heq_ocast _ _ _).symm HEq.rfl
      all_goals simp
    all_goals simp
  refine (heq_ocomp (laws := laws) rfl ?t1 rfl HEq.rfl hD).trans ?s4
  case t1 => simp
  case s4 =>
  rw [ocomp_assoc]
  have hY2 : HEq (otensor laws (oid laws (H ++ J)) (ocast R (v' := (H ++ y) ++ (J ++ m)) rfl (by simp)
        (otensor laws (oid laws H) (otensor laws A (oid laws m)))))
      (otensor laws (oid laws ((H ++ J) ++ H)) (otensor laws A (oid laws m))) :=
    (heq_oid_otensor (laws := laws) (H ++ J) rfl ?q1 (heq_ocast _ _ _)).trans
      ((heq_otensor_assoc (oid laws (H ++ J)) (oid laws H) (otensor laws A (oid laws m))).symm.trans
        (heq_otensor rfl rfl rfl rfl (heq_of_eq (otensor_oid_oid laws (H ++ J) H)) HEq.rfl))
  refine heq_ocomp (laws := laws) ?u1 ?u2 ?u3 hCmb ?s5
  case s5 =>
    refine HEq.trans ?s6 (heq_ocast _ _ _).symm
    case s6 =>
      refine heq_ocomp (laws := laws) ?q2 ?q3 ?q4 (heq_ocast _ _ _)
        ((heq_ocast _ _ _).trans (hY2.trans (heq_ocast _ _ _).symm))
      all_goals simp
  all_goals simp

/-- The passage of the module letter through the product of `U` (abstract form). -/
theorem heq_passMul {H y J m : List (Fin R.letters)} (A : R.OMap (J ++ y) (y ++ J)) (μ : R.OMap (J ++ J) J)
    (mA : R.OMap (H ++ H) H) (C2 : R.OMap ((J ++ J) ++ y) (y ++ (J ++ J)))
    (hA : R.OBimod laws A) (hμ : R.OBimod laws μ) (hmA : R.OBimod laws mA) (hC2 : R.OBimod laws C2)
    (hNA : HEq (ocomp laws A (otensor laws μ (oid laws y))) (ocomp laws (otensor laws (oid laws y) μ) C2)) :
    HEq (ocomp laws (otensor laws (oid laws H) (otensor laws A (oid laws m)))
        (ocast R (v' := H ++ ((J ++ y) ++ m)) rfl (by simp) (otensor laws (otensor laws mA μ) (oid laws (y ++ m)))))
      (ocomp laws (otensor laws mA (otensor laws (otensor laws (oid laws y) μ) (oid laws m)))
        (ocast R (v' := (H ++ H) ++ ((y ++ (J ++ J)) ++ m)) rfl (by simp)
          (otensor laws (oid laws (H ++ H)) (otensor laws C2 (oid laws m))))) := by
  have hA1 : R.OBimod laws (otensor laws A (oid laws m)) := obimod_otensor hA (obimod_oid laws _)
  have hμ1 : R.OBimod laws (otensor laws μ (oid laws y)) := obimod_otensor hμ (obimod_oid laws _)
  have hyμ : R.OBimod laws (otensor laws (otensor laws (oid laws y) μ) (oid laws m)) :=
    obimod_otensor (obimod_otensor (obimod_oid laws _) hμ) (obimod_oid laws _)
  have hX : HEq (ocast R (v' := H ++ ((J ++ y) ++ m)) rfl (by simp) (otensor laws (otensor laws mA μ) (oid laws (y ++ m))))
      (otensor laws mA (otensor laws (otensor laws μ (oid laws y)) (oid laws m))) :=
    (heq_ocast _ _ _).trans ((heq_otensor_assoc mA μ (oid laws (y ++ m))).trans (heq_oid_otensor' mA ?x0 ?x1
      ((heq_otensor rfl rfl rfl rfl HEq.rfl (heq_of_eq (otensor_oid_oid laws y m)).symm).trans
        (heq_otensor_assoc μ (oid laws y) (oid laws m)).symm)))
  refine (heq_ocomp (laws := laws) ?x7 ?x2 rfl HEq.rfl hX).trans ?x3
  case x3 =>
    rw [otensor_ocomp_obimod laws _ _ _ _ hmA hA1, ocomp_oid_left laws mA hmA.1, ← otensor_ocomp_oid _ _ hμ1]
    refine (heq_otensor (laws := laws) rfl rfl ?x4 rfl HEq.rfl (heq_otensor (laws := laws) ?x5 rfl rfl rfl hNA HEq.rfl)).trans ?x6
    case x6 =>
      rw [otensor_ocomp_oid _ _ hC2]
      have e : otensor laws mA (ocomp laws (otensor laws (otensor laws (oid laws y) μ) (oid laws m))
          (otensor laws C2 (oid laws m))) =
          ocomp laws (otensor laws mA (otensor laws (otensor laws (oid laws y) μ) (oid laws m)))
            (otensor laws (oid laws (H ++ H)) (otensor laws C2 (oid laws m))) := by
        rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) hyμ, ocomp_oid_right]
      rw [e]
      exact heq_ocomp (laws := laws) rfl rfl rfl HEq.rfl (heq_ocast _ _ _).symm
    all_goals simp
  all_goals simp

/-- The letter module law and the module identity of `U` together (abstract form). -/
theorem heq_mulCombine {H y J m : List (Fin R.letters)} (ρ : R.OMap (H ++ y) y) (bU : R.OMap (J ++ m) m)
    (E : R.OMap J J) (μ : R.OMap (J ++ J) J) (mA : R.OMap (H ++ H) H)
    (hbU : R.OBimod laws bU) (hmA : R.OBimod laws mA)
    (hLM : HEq (ocomp laws ρ (otensor laws mA (oid laws y))) (ocomp laws ρ (otensor laws (oid laws H) ρ)))
    (hIH : HEq (ocomp laws bU (otensor laws μ (oid laws m)))
      (ocomp laws bU (ocomp laws (otensor laws (oid laws J) bU)
        (ocast R (v' := J ++ (J ++ m)) rfl (by simp) (otensor laws (otensor laws E E) (oid laws m)))))) :
    HEq (ocomp laws (otensor laws ρ bU) (ocast R (v' := (H ++ y) ++ (J ++ m)) rfl (by simp)
        (otensor laws mA (otensor laws (otensor laws (oid laws y) μ) (oid laws m)))))
      (ocomp laws (otensor laws (ocomp laws ρ (otensor laws (oid laws H) ρ)) (ocomp laws bU (otensor laws (oid laws J) bU)))
        (otensor laws (oid laws (H ++ (H ++ y)))
          (ocast R (v' := J ++ (J ++ m)) rfl (by simp) (otensor laws (otensor laws E E) (oid laws m))))) := by
  have hm1 : R.OBimod laws (otensor laws mA (oid laws y)) := obimod_otensor hmA (obimod_oid laws _)
  have hbb : R.OBimod laws (ocomp laws bU (otensor laws (oid laws J) bU)) :=
    obimod_ocomp hbU (obimod_otensor (obimod_oid laws _) hbU)
  have hX : HEq (ocast R (v' := (H ++ y) ++ (J ++ m)) rfl (by simp)
        (otensor laws mA (otensor laws (otensor laws (oid laws y) μ) (oid laws m))))
      (otensor laws (otensor laws mA (oid laws y)) (otensor laws μ (oid laws m))) :=
    (heq_ocast _ _ _).trans ((heq_oid_otensor' mA ?a1 ?a2 (heq_otensor_assoc (oid laws y) μ (oid laws m))).trans
      (heq_otensor_assoc mA (oid laws y) (otensor laws μ (oid laws m))).symm)
  refine (heq_ocomp (laws := laws) ?a3 rfl rfl HEq.rfl hX).trans ?a4
  case a4 =>
    rw [otensor_ocomp_obimod laws _ _ _ _ hm1 hbU]
    refine (heq_otensor (laws := laws) ?a5 rfl ?a6 rfl hLM hIH).trans ?a7
    case a7 =>
      rw [ocomp_assoc]
      exact heq_of_eq (by rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) hbb, ocomp_oid_right])
    all_goals simp
  all_goals simp

/-- The neutral identities of `U U` are absorbed by the passage of the module letter (abstract form). -/
theorem heq_rangeC2 {H y J m : List (Fin R.letters)} (E : R.OMap J J) (C2 : R.OMap ((J ++ J) ++ y) (y ++ (J ++ J)))
    (hE : R.OBimod laws E) (hC2 : R.OBimod laws C2)
    (hEC2 : ocomp laws (otensor laws (oid laws y) (otensor laws E E)) C2 = C2) :
    HEq (ocomp laws (otensor laws (oid laws (H ++ (H ++ y)))
          (ocast R (v' := J ++ (J ++ m)) rfl (by simp) (otensor laws (otensor laws E E) (oid laws m))))
        (ocast R (v' := (H ++ (H ++ y)) ++ ((J ++ J) ++ m)) rfl (by simp)
          (otensor laws (oid laws (H ++ H)) (otensor laws C2 (oid laws m)))))
      (otensor laws (oid laws (H ++ H)) (otensor laws C2 (oid laws m))) := by
  have hEE := obimod_otensor hE hE
  have hyEE : R.OBimod laws (otensor laws (otensor laws (oid laws y) (otensor laws E E)) (oid laws m)) :=
    obimod_otensor (obimod_otensor (obimod_oid laws _) hEE) (obimod_oid laws _)
  have hg : HEq (otensor laws (oid laws (H ++ (H ++ y)))
        (ocast R (v' := J ++ (J ++ m)) rfl (by simp) (otensor laws (otensor laws E E) (oid laws m))))
      (otensor laws (oid laws (H ++ H)) (otensor laws (otensor laws (oid laws y) (otensor laws E E)) (oid laws m))) := by
    refine (heq_otensor (laws := laws) (f₂ := otensor laws (oid laws (H ++ H)) (oid laws y)) ?b1 ?b2 rfl ?b3
      ((heq_oid ?b4).trans (heq_of_eq (otensor_oid_oid laws (H ++ H) y)).symm) (heq_ocast _ _ _)).trans ?b5
    case b5 =>
      refine (heq_otensor_assoc _ _ _).trans (heq_oid_otensor (laws := laws) (H ++ H) ?b6 ?b7 ?b8)
      case b8 => exact (heq_otensor_assoc (oid laws y) (otensor laws E E) (oid laws m)).symm
      all_goals simp
    all_goals simp
  refine (heq_ocomp (laws := laws) rfl ?c1 ?c2 hg (heq_ocast _ _ _)).trans ?c3
  case c3 =>
    rw [← oid_otensor_ocomp _ _ hyEE, ← otensor_ocomp_oid _ _ hC2, hEC2]
  all_goals simp

/-- Composition with a transported factor is associative up to heterogeneous equality. -/
theorem heq_ocast_ocomp_assoc {t u v w w' : List (Fin R.letters)} (M : R.OMap v w) (X : R.OMap u v)
    (Y : R.OMap t u) (h : w = w') :
    HEq (ocomp laws (ocast R rfl h (ocomp laws M X)) Y) (ocomp laws (ocast R rfl h M) (ocomp laws X Y)) := by
  subst h
  exact heq_of_eq (ocomp_assoc laws M X Y).symm

/-- **The bend of a product on the neutral range** (abstract form): `bend_{aU}((m_a ⊗ μ_U) Q ⊗ 1)` is
`(ρ (1 ⊗ ρ) ⊗ b (1 ⊗ b))(1 ⊗ C₂ ⊗ 1)(Q ⊗ 1)`, `C₂` the passage of the module letter through `U U`. -/
theorem heq_bendMul {H y J m K : List (Fin R.letters)} (bW : R.OMap ((H ++ J) ++ (y ++ m)) (y ++ m))
    (bU : R.OMap (J ++ m) m) (E : R.OMap J J) (A : R.OMap (J ++ y) (y ++ J)) (ρ : R.OMap (H ++ y) y)
    (μ : R.OMap (J ++ J) J) (mA : R.OMap (H ++ H) H) (C2 : R.OMap ((J ++ J) ++ y) (y ++ (J ++ J)))
    (Q : R.OMap K ((H ++ H) ++ (J ++ J)))
    (hbU : R.OBimod laws bU) (hE : R.OBimod laws E) (hA : R.OBimod laws A)
    (hμ : R.OBimod laws μ) (hmA : R.OBimod laws mA) (hC2 : R.OBimod laws C2)
    (hQ : R.OBimod laws Q) (hEμ : ocomp laws E μ = μ)
    (hbE : HEq (ocomp laws bW (otensor laws (otensor laws (oid laws H) E) (oid laws (y ++ m))))
      (ocomp laws (otensor laws ρ bU) (ocast R (v' := (H ++ y) ++ (J ++ m)) rfl (by simp)
        (otensor laws (oid laws H) (otensor laws A (oid laws m))))))
    (hNA : HEq (ocomp laws A (otensor laws μ (oid laws y))) (ocomp laws (otensor laws (oid laws y) μ) C2))
    (hEC2 : ocomp laws (otensor laws (oid laws y) (otensor laws E E)) C2 = C2)
    (hLM : HEq (ocomp laws ρ (otensor laws mA (oid laws y))) (ocomp laws ρ (otensor laws (oid laws H) ρ)))
    (hIH : HEq (ocomp laws bU (otensor laws μ (oid laws m)))
      (ocomp laws bU (ocomp laws (otensor laws (oid laws J) bU)
        (ocast R (v' := J ++ (J ++ m)) rfl (by simp) (otensor laws (otensor laws E E) (oid laws m)))))) :
    HEq (ocomp laws bW (otensor laws (ocomp laws (otensor laws mA μ) Q) (oid laws (y ++ m))))
      (ocomp laws (otensor laws (ocomp laws ρ (otensor laws (oid laws H) ρ)) (ocomp laws bU (otensor laws (oid laws J) bU)))
        (ocast R (v' := (H ++ (H ++ y)) ++ (J ++ (J ++ m))) rfl (by simp)
          (ocomp laws (otensor laws (oid laws (H ++ H)) (otensor laws C2 (oid laws m)))
            (ocast R (v' := (H ++ H) ++ (((J ++ J) ++ y) ++ m)) rfl (by simp) (otensor laws Q (oid laws (y ++ m))))))) := by
  have hX : R.OBimod laws (otensor laws (oid laws H) E) := obimod_otensor (obimod_oid laws _) hE
  have hmμ := obimod_otensor hmA hμ
  have hW := obimod_ocomp hmμ hQ
  have hmμ1 : R.OBimod laws (otensor laws (otensor laws mA μ) (oid laws (y ++ m))) := obimod_otensor hmμ (obimod_oid laws _)
  have hPM := heq_passMul (m := m) A μ mA C2 hA hμ hmA hC2 hNA
  have hMC := heq_mulCombine ρ bU E μ mA hbU hmA hLM hIH
  have hRC := heq_rangeC2 (H := H) (m := m) E C2 hE hC2 hEC2
  have e1 : ocomp laws (otensor laws (oid laws H) E) (ocomp laws (otensor laws mA μ) Q) = ocomp laws (otensor laws mA μ) Q := by
    rw [ocomp_assoc, otensor_ocomp_obimod laws _ _ _ _ hmA hE, ocomp_oid_left laws mA hmA.1, hEμ]
  -- (a) the neutral identity of `U` on the product, then `bend_E`
  conv_lhs => rw [← e1, otensor_ocomp_oid _ _ hW, ocomp_assoc]
  refine (heq_ocomp (laws := laws) rfl ?a1 rfl hbE (heq_ocast (v' := H ++ ((J ++ y) ++ m)) rfl (by simp)
    (otensor laws (ocomp laws (otensor laws mA μ) Q) (oid laws (y ++ m)))).symm).trans ?a2
  case a1 => simp
  case a2 =>
  rw [otensor_ocomp_oid _ _ hQ, ← ocomp_assoc]
  refine (heq_ocomp (laws := laws) rfl rfl rfl HEq.rfl (heq_ocomp_ocast_assoc _ _ _ _)).trans ?a3
  case a3 =>
  -- (b) the module letter passes the product of `U`
  refine (heq_ocomp (laws := laws) rfl rfl rfl HEq.rfl (heq_ocomp (laws := laws) ?b2 ?b3 rfl
    (((heq_ocomp (laws := laws) rfl rfl ?b4 (heq_ocast _ _ _) HEq.rfl).trans hPM).trans
      (heq_ocast (v' := (H ++ y) ++ (J ++ m)) rfl (by simp) _).symm)
    (heq_ocast (v' := (H ++ H) ++ (((J ++ J) ++ y) ++ m)) rfl (by simp) _).symm)).trans ?b5
  case b2 => simp
  case b3 => simp
  case b4 => simp
  case b5 =>
  -- (c) the letter module law and the module identity of `U`
  refine (heq_ocomp (laws := laws) rfl rfl rfl HEq.rfl (heq_ocast_ocomp_assoc _ _ _ _)).trans ?c3
  case c3 =>
  rw [ocomp_assoc]
  refine (heq_ocomp (laws := laws) rfl ?c6 rfl hMC
    (heq_ocast (v' := (H ++ (H ++ y)) ++ ((J ++ J) ++ m)) rfl (by simp) _).symm).trans ?c4
  case c6 => simp
  case c4 =>
  rw [← ocomp_assoc]
  refine heq_ocomp (laws := laws) rfl rfl rfl HEq.rfl ?c5
  case c5 =>
  refine (heq_ocomp_ocast_assoc _ _ _ _).trans ?c7
  case c7 =>
  refine (heq_ocomp (laws := laws) rfl ?d1 ?d2 ((heq_ocomp (laws := laws) rfl rfl rfl HEq.rfl
    ((heq_ocast _ _ _).trans ((heq_ocast _ _ _).trans (heq_ocast _ _ _).symm))).trans hRC) HEq.rfl).trans
    (heq_ocast _ _ _).symm
  all_goals simp

/-- The passages on the right side of the module identity, in normal form (abstract form). -/
theorem heq_middleRight {H y J m : List (Fin R.letters)} (A : R.OMap (J ++ y) (y ++ J)) (Pp : R.OMap (J ++ H) (H ++ J))
    (T : R.OMap ((J ++ H) ++ y) ((H ++ y) ++ J)) (hA : R.OBimod laws A) (hPp : R.OBimod laws Pp)
    (hTP : HEq T (ocomp laws (otensor laws (oid laws H) A)
      (ocast R (v' := H ++ (J ++ y)) rfl (by simp) (otensor laws Pp (oid laws y))))) :
    HEq (ocomp laws (otensor laws T (oid laws (J ++ m)))
        (ocast R (v' := ((J ++ H) ++ y) ++ (J ++ m)) rfl (by simp)
          (otensor laws (oid laws (J ++ H)) (otensor laws A (oid laws m)))))
      (ocomp laws (otensor laws (otensor laws (oid laws H) (otensor laws A (oid laws J))) (oid laws m)) (ocast R (v' := (H ++ ((J ++ y) ++ J)) ++ m) rfl (by simp) (otensor laws (otensor laws Pp A) (oid laws m)))) := by
  have hPc : R.OBimod laws (ocast R (v' := H ++ (J ++ y)) rfl (by simp) (otensor laws Pp (oid laws y))) :=
    obimod_ocast _ _ (obimod_otensor hPp (obimod_oid laws _))
  have h1 : HEq (otensor laws T (oid laws (J ++ m)))
      (ocomp laws (otensor laws (otensor laws (oid laws H) A) (oid laws (J ++ m)))
        (otensor laws (ocast R (v' := H ++ (J ++ y)) rfl (by simp) (otensor laws Pp (oid laws y))) (oid laws (J ++ m)))) :=
    (heq_otensor (laws := laws) rfl ?h1a rfl rfl hTP HEq.rfl).trans (heq_of_eq (otensor_ocomp_oid _ _ hPc _))
  -- the disjoint passages
  have h2 : HEq (ocomp laws (otensor laws (ocast R (v' := H ++ (J ++ y)) rfl (by simp) (otensor laws Pp (oid laws y)))
        (oid laws (J ++ m)))
        (ocast R (v' := ((J ++ H) ++ y) ++ (J ++ m)) rfl (by simp)
          (otensor laws (oid laws (J ++ H)) (otensor laws A (oid laws m)))))
      (otensor laws Pp (otensor laws A (oid laws m))) := by
    have g1 : HEq (otensor laws (ocast R (v' := H ++ (J ++ y)) rfl (by simp) (otensor laws Pp (oid laws y)))
        (oid laws (J ++ m))) (otensor laws Pp (oid laws ((y ++ J) ++ m))) :=
      (heq_otensor (laws := laws) rfl ?g2 rfl rfl (heq_ocast _ _ _) HEq.rfl).trans ((heq_otensor_assoc _ _ _).trans
        (heq_oid_otensor' Pp ?g7 ?g8 ((heq_of_eq (otensor_oid_oid laws y (J ++ m))).trans (heq_oid ?g3))))
    refine (heq_ocomp (laws := laws) rfl ?g4 ?g5 g1 (heq_ocast _ _ _)).trans ?g6
    case g6 => exact heq_of_eq (ocomp_otensor_oid_oid_otensor Pp _ (obimod_otensor hA (obimod_oid laws _)))
    all_goals simp
  refine (heq_ocomp (laws := laws) rfl rfl ?r0 h1 HEq.rfl).trans ?r1
  case r0 => simp
  case h1a => simp
  case r1 =>
  rw [← ocomp_assoc]
  refine heq_ocomp (laws := laws) ?r2 ?r3 ?r4 ((heq_oid_otensor' (otensor laws (oid laws H) A) rfl ?r5
      (heq_of_eq (otensor_oid_oid laws J m)).symm).trans ((heq_otensor_assoc _ _ _).symm.trans
        (heq_otensor (laws := laws) ?r6 ?r7 rfl rfl (heq_otensor_assoc (oid laws H) A (oid laws J)) HEq.rfl)))
    (h2.trans ((heq_otensor_assoc Pp A (oid laws m)).symm.trans (heq_ocast _ _ _).symm))
  all_goals simp

/-- The passages on the left side of the module identity, in normal form (abstract form). -/
theorem heq_middleLeft {H y J m : List (Fin R.letters)} (A : R.OMap (J ++ y) (y ++ J)) (Pp : R.OMap (J ++ H) (H ++ J))
    (E : R.OMap J J) (C2 : R.OMap ((J ++ J) ++ y) (y ++ (J ++ J))) (hA : R.OBimod laws A) (hPp : R.OBimod laws Pp)
    (hE : R.OBimod laws E) (hAE : ocomp laws A (otensor laws E (oid laws y)) = A)
    (hC2 : HEq C2 (ocomp laws (otensor laws A (oid laws J))
      (ocast R (v' := (J ++ y) ++ J) rfl (by simp) (otensor laws (oid laws J) A)))) :
    HEq (ocomp laws (otensor laws (oid laws H) (otensor laws C2 (oid laws m)))
        (ocast R (v' := H ++ (((J ++ J) ++ y) ++ m)) rfl (by simp)
          (otensor laws (otensor laws Pp E) (oid laws (y ++ m)))))
      (ocomp laws (otensor laws (otensor laws (oid laws H) (otensor laws A (oid laws J))) (oid laws m)) (ocast R (v' := (H ++ ((J ++ y) ++ J)) ++ m) rfl (by simp) (otensor laws (otensor laws Pp A) (oid laws m)))) := by
  have hA1 : R.OBimod laws (otensor laws A (oid laws J)) := obimod_otensor hA (obimod_oid laws _)
  have hA1c : R.OBimod laws (ocast R (v' := (J ++ y) ++ J) rfl (by simp) (otensor laws (oid laws J) A)) :=
    obimod_ocast _ _ (obimod_otensor (obimod_oid laws _) hA)
  have hA1m : R.OBimod laws (otensor laws (otensor laws A (oid laws J)) (oid laws m)) :=
    obimod_otensor hA1 (obimod_oid laws _)
  have h1 : HEq (otensor laws (oid laws H) (otensor laws C2 (oid laws m)))
      (ocomp laws (otensor laws (oid laws H) (otensor laws (otensor laws A (oid laws J)) (oid laws m)))
        (otensor laws (oid laws H) (otensor laws (ocast R (v' := (J ++ y) ++ J) rfl (by simp)
          (otensor laws (oid laws J) A)) (oid laws m)))) := by
    refine (heq_oid_otensor (laws := laws) H ?k1a ?k1b (heq_otensor (laws := laws) ?k1c ?k1d rfl rfl hC2 HEq.rfl)).trans ?k1
    case k1 => rw [otensor_ocomp_oid _ _ hA1c, oid_otensor_ocomp _ _ hA1m]
    all_goals simp
  -- the neutral identity is absorbed by the passage of the module letter
  have h2 : HEq (ocomp laws (otensor laws (oid laws H) (otensor laws (ocast R (v' := (J ++ y) ++ J) rfl (by simp)
          (otensor laws (oid laws J) A)) (oid laws m)))
        (ocast R (v' := H ++ ((J ++ (J ++ y)) ++ m)) rfl (by simp)
          (otensor laws (otensor laws Pp E) (oid laws (y ++ m)))))
      (otensor laws (otensor laws Pp A) (oid laws m)) := by
    have g1 : HEq (otensor laws (oid laws H) (otensor laws (ocast R (v' := (J ++ y) ++ J) rfl (by simp)
          (otensor laws (oid laws J) A)) (oid laws m)))
        (otensor laws (otensor laws (oid laws (H ++ J)) A) (oid laws m)) :=
      (heq_oid_otensor (laws := laws) H ?k2 ?k3 (heq_otensor (laws := laws) ?k4 ?k5 rfl rfl (heq_ocast _ _ _) HEq.rfl)).trans
        ((heq_otensor_assoc _ _ _).symm.trans (heq_otensor (laws := laws) ?k6 ?k7 rfl rfl
          ((heq_otensor_assoc _ _ _).symm.trans (heq_otensor (laws := laws) rfl rfl rfl rfl
            (heq_of_eq (otensor_oid_oid laws H J)) HEq.rfl)) HEq.rfl))
    have g2 : HEq (ocast R (v' := H ++ ((J ++ (J ++ y)) ++ m)) rfl (by simp)
          (otensor laws (otensor laws Pp E) (oid laws (y ++ m))))
        (otensor laws (otensor laws Pp (otensor laws E (oid laws y))) (oid laws m)) :=
      (heq_ocast _ _ _).trans ((heq_oid_otensor' (otensor laws Pp E) rfl rfl
        (heq_of_eq (otensor_oid_oid laws y m)).symm).trans ((heq_otensor_assoc _ _ _).symm.trans
          (heq_otensor (laws := laws) ?k8 ?k9 rfl rfl (heq_otensor_assoc Pp E (oid laws y)) HEq.rfl)))
    refine (heq_ocomp (laws := laws) ?k10 ?k11 ?k12 g1 g2).trans ?k13
    case k13 =>
      rw [← otensor_ocomp_oid _ _ (obimod_otensor hPp (obimod_otensor hE (obimod_oid laws _))),
        otensor_ocomp_obimod laws _ _ _ _ hPp hA, ocomp_oid_left laws Pp hPp.1, hAE]
    all_goals simp
  refine (heq_ocomp (laws := laws) rfl ?m0 ?m00 h1 ((heq_ocast _ _ _).trans
    (heq_ocast (v' := H ++ ((J ++ (J ++ y)) ++ m)) rfl (by simp) _).symm)).trans ?m1
  case m0 => simp
  case m00 => simp
  case m1 =>
  rw [← ocomp_assoc]
  refine heq_ocomp (laws := laws) ?m2 ?m3 ?m4 ((heq_oid_otensor (laws := laws) H rfl ?m5 HEq.rfl).trans
      (heq_otensor_assoc (oid laws H) (otensor laws A (oid laws J)) (oid laws m)).symm)
    (h2.trans (heq_ocast _ _ _).symm)
  all_goals simp

/-- The two middles of the module identity agree (abstract form). -/
theorem heq_middle {H y J m : List (Fin R.letters)} (A : R.OMap (J ++ y) (y ++ J)) (Pp : R.OMap (J ++ H) (H ++ J))
    (E : R.OMap J J) (C2 : R.OMap ((J ++ J) ++ y) (y ++ (J ++ J))) (Q : R.OMap ((H ++ J) ++ (H ++ J)) ((H ++ H) ++ (J ++ J)))
    (T : R.OMap ((J ++ H) ++ y) ((H ++ y) ++ J))
    (hA : R.OBimod laws A) (hPp : R.OBimod laws Pp) (hE : R.OBimod laws E) (hC2o : R.OBimod laws C2)
    (hTo : R.OBimod laws T) (hAE : ocomp laws A (otensor laws E (oid laws y)) = A)
    (hC2 : HEq C2 (ocomp laws (otensor laws A (oid laws J))
      (ocast R (v' := (J ++ y) ++ J) rfl (by simp) (otensor laws (oid laws J) A))))
    (hQ : HEq Q (otensor laws (oid laws H) (otensor laws Pp E)))
    (hTP : HEq T (ocomp laws (otensor laws (oid laws H) A)
      (ocast R (v' := H ++ (J ++ y)) rfl (by simp) (otensor laws Pp (oid laws y))))) :
    HEq (ocomp laws (otensor laws (oid laws (H ++ H)) (otensor laws C2 (oid laws m)))
        (ocast R (v' := (H ++ H) ++ (((J ++ J) ++ y) ++ m)) rfl (by simp) (otensor laws Q (oid laws (y ++ m)))))
      (ocomp laws (otensor laws (oid laws H) (otensor laws T (oid laws (J ++ m))))
        (ocast R (v' := H ++ (((J ++ H) ++ y) ++ (J ++ m))) rfl (by simp)
          (otensor laws (oid laws ((H ++ J) ++ H)) (otensor laws A (oid laws m))))) := by
  have hL := heq_middleLeft (H := H) (m := m) A Pp E C2 hA hPp hE hAE hC2
  have hR := heq_middleRight (m := m) A Pp T hA hPp hTP
  have hC2m : R.OBimod laws (otensor laws (oid laws H) (otensor laws C2 (oid laws m))) :=
    obimod_otensor (obimod_oid laws _) (obimod_otensor hC2o (obimod_oid laws _))
  have hT1 : R.OBimod laws (otensor laws T (oid laws (J ++ m))) := obimod_otensor hTo (obimod_oid laws _)
  -- the left side under `1_H`
  have gL : HEq (otensor laws (oid laws (H ++ H)) (otensor laws C2 (oid laws m)))
      (otensor laws (oid laws H) (otensor laws (oid laws H) (otensor laws C2 (oid laws m)))) :=
    (heq_otensor (laws := laws) rfl rfl rfl rfl (heq_of_eq (otensor_oid_oid laws H H)).symm HEq.rfl).trans
      (heq_otensor_assoc _ _ _)
  have fL : HEq (ocast R (v' := (H ++ H) ++ (((J ++ J) ++ y) ++ m)) rfl (by simp) (otensor laws Q (oid laws (y ++ m))))
      (otensor laws (oid laws H) (ocast R (v' := H ++ (((J ++ J) ++ y) ++ m)) rfl (by simp)
        (otensor laws (otensor laws Pp E) (oid laws (y ++ m))))) :=
    (heq_ocast _ _ _).trans ((heq_otensor (laws := laws) ?l0 ?l1 rfl rfl hQ HEq.rfl).trans
      ((heq_otensor_assoc (oid laws H) (otensor laws Pp E) (oid laws (y ++ m))).trans
        (heq_oid_otensor (laws := laws) H rfl ?l2 (heq_ocast _ _ _).symm)))
  refine (heq_ocomp (laws := laws) ?l13 ?l3 ?l4 gL fL).trans ?l5
  case l13 => simp
  case l3 => simp
  case l4 => simp
  case l0 => simp
  case l1 => simp
  case l2 => simp
  case l5 =>
  rw [← oid_otensor_ocomp _ _ hC2m]
  refine (heq_oid_otensor (laws := laws) H ?l15 ?l6 hL).trans ?l7
  case l15 => simp
  case l6 => simp
  case l7 =>
  -- the right side under `1_H`
  have fR : HEq (ocast R (v' := H ++ (((J ++ H) ++ y) ++ (J ++ m))) rfl (by simp)
        (otensor laws (oid laws ((H ++ J) ++ H)) (otensor laws A (oid laws m))))
      (otensor laws (oid laws H) (ocast R (v' := ((J ++ H) ++ y) ++ (J ++ m)) rfl (by simp)
        (otensor laws (oid laws (J ++ H)) (otensor laws A (oid laws m))))) :=
    (heq_ocast _ _ _).trans ((heq_otensor (laws := laws) ?l8 ?l9 rfl rfl
      ((heq_oid ?l10).trans (heq_of_eq (otensor_oid_oid laws H (J ++ H))).symm) HEq.rfl).trans
        ((heq_otensor_assoc (oid laws H) (oid laws (J ++ H)) (otensor laws A (oid laws m))).trans
          (heq_oid_otensor (laws := laws) H rfl ?l11 (heq_ocast _ _ _).symm)))
  refine HEq.symm ((heq_ocomp (laws := laws) ?l14 rfl rfl HEq.rfl fR).trans ?l12)
  case l12 =>
    rw [← oid_otensor_ocomp _ _ hT1]
    refine heq_oid_otensor (laws := laws) H ?l16 ?l17 hR
    all_goals simp
  all_goals simp


/-- **The module identity on the neutral range** (abstract form): both sides of `BendMul (a :: U)`, after
the neutral identities of `U` on both factors, are the same composite. -/
theorem heq_core {H y J m : List (Fin R.letters)} (bW : R.OMap ((H ++ J) ++ (y ++ m)) (y ++ m))
    (bU : R.OMap (J ++ m) m) (E : R.OMap J J) (A : R.OMap (J ++ y) (y ++ J)) (ρ : R.OMap (H ++ y) y)
    (μ : R.OMap (J ++ J) J) (mA : R.OMap (H ++ H) H) (C2 : R.OMap ((J ++ J) ++ y) (y ++ (J ++ J)))
    (Q : R.OMap ((H ++ J) ++ (H ++ J)) ((H ++ H) ++ (J ++ J))) (T : R.OMap ((J ++ H) ++ y) ((H ++ y) ++ J))
    (Pp : R.OMap (J ++ H) (H ++ J))
    (hbW : R.OBimod laws bW) (hbU : R.OBimod laws bU) (hE : R.OBimod laws E) (hA : R.OBimod laws A)
    (hρ : R.OBimod laws ρ) (hμ : R.OBimod laws μ) (hmA : R.OBimod laws mA) (hC2o : R.OBimod laws C2)
    (hQo : R.OBimod laws Q) (hTo : R.OBimod laws T) (hPp : R.OBimod laws Pp) (hEμ : ocomp laws E μ = μ)
    (hbE : HEq (ocomp laws bW (otensor laws (otensor laws (oid laws H) E) (oid laws (y ++ m))))
      (ocomp laws (otensor laws ρ bU) (ocast R (v' := (H ++ y) ++ (J ++ m)) rfl (by simp)
        (otensor laws (oid laws H) (otensor laws A (oid laws m))))))
    (hNA : HEq (ocomp laws A (otensor laws μ (oid laws y))) (ocomp laws (otensor laws (oid laws y) μ) C2))
    (hEC2 : ocomp laws (otensor laws (oid laws y) (otensor laws E E)) C2 = C2)
    (hLM : HEq (ocomp laws ρ (otensor laws mA (oid laws y))) (ocomp laws ρ (otensor laws (oid laws H) ρ)))
    (hIH : HEq (ocomp laws bU (otensor laws μ (oid laws m)))
      (ocomp laws bU (ocomp laws (otensor laws (oid laws J) bU)
        (ocast R (v' := J ++ (J ++ m)) rfl (by simp) (otensor laws (otensor laws E E) (oid laws m))))))
    (hK : HEq (ocomp laws A (otensor laws (oid laws J) ρ)) (ocomp laws (otensor laws ρ (oid laws J)) T))
    (hAE : ocomp laws A (otensor laws E (oid laws y)) = A)
    (hC2 : HEq C2 (ocomp laws (otensor laws A (oid laws J))
      (ocast R (v' := (J ++ y) ++ J) rfl (by simp) (otensor laws (oid laws J) A))))
    (hQ : HEq Q (otensor laws (oid laws H) (otensor laws Pp E)))
    (hTP : HEq T (ocomp laws (otensor laws (oid laws H) A)
      (ocast R (v' := H ++ (J ++ y)) rfl (by simp) (otensor laws Pp (oid laws y))))) :
    HEq (ocomp laws bW (otensor laws (ocomp laws (otensor laws mA μ) Q) (oid laws (y ++ m))))
      (ocomp laws bW (ocomp laws (otensor laws (oid laws (H ++ J)) bW)
        (ocast R (v' := (H ++ J) ++ ((H ++ J) ++ (y ++ m))) rfl (by simp)
          (otensor laws (otensor laws (otensor laws (oid laws H) E) (otensor laws (oid laws H) E))
            (oid laws (y ++ m)))))) := by
  have hL := heq_bendMul bW bU E A ρ μ mA C2 Q hbU hE hA hμ hmA hC2o hQo hEμ hbE hNA hEC2 hLM hIH
  have hR := heq_bendBend bW bU E A ρ T hbW hbU hE hA hρ hTo hbE hK
  have hM := heq_middle (m := m) A Pp E C2 Q T hA hPp hE hC2o hTo hAE hC2 hQ hTP
  refine hL.trans (HEq.trans ?c1 hR.symm)
  refine heq_ocomp (laws := laws) ?c2 rfl rfl HEq.rfl ((heq_ocast _ _ _).trans (hM.trans (heq_ocast _ _ _).symm))
  simp

/-- The neutral identities after two passages of a letter (abstract form): with `(1 ⊗ E) B = B (E ⊗ 1)`,
`(1_y ⊗ E ⊗ E)(B ⊗ 1)(1 ⊗ B) = (A ⊗ 1)(1 ⊗ A)` for `A = B (E ⊗ 1)`. -/
theorem heq_EEpass {y J : List (Fin R.letters)} (B : R.OMap (J ++ y) (y ++ J)) (E : R.OMap J J)
    (hB : R.OBimod laws B) (hE : R.OBimod laws E)
    (hBE : ocomp laws (otensor laws (oid laws y) E) B = ocomp laws B (otensor laws E (oid laws y))) :
    HEq (ocomp laws (otensor laws (oid laws y) (otensor laws E E))
        (ocast R (v' := y ++ (J ++ J)) rfl (by simp) (ocomp laws (otensor laws B (oid laws J))
          (ocast R (v' := (J ++ y) ++ J) rfl (by simp) (otensor laws (oid laws J) B)))))
      (ocomp laws (otensor laws (ocomp laws B (otensor laws E (oid laws y))) (oid laws J))
        (ocast R (v' := (J ++ y) ++ J) rfl (by simp) (otensor laws (oid laws J) (ocomp laws B (otensor laws E (oid laws y)))))) := by
  have hyE : R.OBimod laws (otensor laws (oid laws y) E) := obimod_otensor (obimod_oid laws _) hE
  have hA : R.OBimod laws (ocomp laws B (otensor laws E (oid laws y))) :=
    obimod_ocomp hB (obimod_otensor hE (obimod_oid laws _))
  have hJE : R.OBimod laws (otensor laws (oid laws J) (otensor laws (oid laws y) E)) :=
    obimod_otensor (obimod_oid laws _) hyE
  refine (heq_ocomp (laws := laws) rfl ?a1 ?a2 (heq_otensor_assoc (oid laws y) E E).symm (heq_ocast _ _ _)).trans ?a3
  case a1 => simp
  case a2 => simp
  case a3 =>
  rw [ocomp_assoc, otensor_ocomp_obimod laws _ _ _ _ hB hE, ocomp_oid_right, hBE,
    ← ocomp_otensor_oid_oid_otensor _ E hE, ← ocomp_assoc]
  refine heq_ocomp (laws := laws) rfl rfl rfl HEq.rfl ?a4
  case a4 =>
  have g1 : HEq (otensor laws (oid laws (J ++ y)) E) (otensor laws (oid laws J) (otensor laws (oid laws y) E)) :=
    (heq_otensor (laws := laws) rfl rfl rfl rfl (heq_of_eq (otensor_oid_oid laws J y)).symm HEq.rfl).trans
      (heq_otensor_assoc _ _ _)
  refine (heq_ocomp (laws := laws) ?a5 ?a6 ?a7 g1 (heq_ocast _ _ _)).trans ?a8
  case a8 =>
    rw [← oid_otensor_ocomp _ _ hyE, hBE]
    exact (heq_ocast _ _ _).symm
  all_goals simp

/-! ### The data of the module identity for `a :: U` -/

/-- The passage of a letter through a word on its neutral range: `A_b = B_b (P_U ⊗ 1)`. -/
def passE (b : Fin R.letters) (U : List (Fin V.pieces)) : R.OMap (R.jflat V.base U ++ [b]) ([b] ++ R.jflat V.base U) :=
  ocomp laws (passWord laws V.pass b U) (otensor laws (projWord laws V.proj U) (oid laws [b]))

/-- The product of the neutral algebra of a word, on the juxtaposed word. -/
def wmul (U : List (Fin V.pieces)) : R.OMap (R.jflat V.base U ++ R.jflat V.base U) (R.jflat V.base U) :=
  ocast R (jflat_append V.base U U) rfl (V.wordMul0 U)

/-- The passage of a letter through `U U` on the neutral range. -/
def passC2 (b : Fin R.letters) (U : List (Fin V.pieces)) :
    R.OMap ((R.jflat V.base U ++ R.jflat V.base U) ++ [b]) ([b] ++ (R.jflat V.base U ++ R.jflat V.base U)) :=
  ocast R (by simp) (by simp) (ocomp laws (otensor laws (V.passE b U) (oid laws (R.jflat V.base U)))
    (ocast R (v' := (R.jflat V.base U ++ [b]) ++ R.jflat V.base U) rfl (by simp)
      (otensor laws (oid laws (R.jflat V.base U)) (V.passE b U))))

/-- The passage `passE` is a bimodule map. -/
theorem obimod_passE (b : Fin R.letters) (U : List (Fin V.pieces)) : R.OBimod laws (V.passE b U) :=
  obimod_ocomp (obimod_passWord laws V.pass V.obimod_pass b U) (obimod_otensor (V.obimod_projWord0 U) (obimod_oid laws _))

/-- The word product `wmul` is a bimodule map. -/
theorem obimod_wmul (U : List (Fin V.pieces)) : R.OBimod laws (V.wmul U) :=
  obimod_ocast _ _ (V.obimod_neutral (V.wordMul0_mem U))

/-- The passage `passC2` is a bimodule map. -/
theorem obimod_passC2 (b : Fin R.letters) (U : List (Fin V.pieces)) : R.OBimod laws (V.passC2 b U) :=
  obimod_ocast _ _ (obimod_ocomp (obimod_otensor (V.obimod_passE b U) (obimod_oid laws _))
    (obimod_ocast _ _ (obimod_otensor (obimod_oid laws _) (V.obimod_passE b U))))

/-- The passage `passE` absorbs the word projection on its source. -/
theorem passE_projWord (b : Fin R.letters) (U : List (Fin V.pieces)) :
    ocomp laws (V.passE b U) (otensor laws (projWord laws V.proj U) (oid laws [b])) = V.passE b U := by
  unfold passE
  rw [← ocomp_assoc, ← otensor_ocomp_oid _ _ (V.obimod_projWord0 U), V.projWord_idem']

/-- The passage `passE` absorbs the word projection on its target. -/
theorem projWord_passE (b : Fin R.letters) (U : List (Fin V.pieces)) :
    ocomp laws (otensor laws (oid laws [b]) (projWord laws V.proj U)) (V.passE b U) = V.passE b U :=
  V.passWord_range b U

/-- The word product absorbs the word projection on its target. -/
theorem projWord_wmul (U : List (Fin V.pieces)) : ocomp laws (projWord laws V.proj U) (V.wmul U) = V.wmul U := by
  apply eq_of_heq
  refine (heq_ocomp (laws := laws) ?w1 rfl rfl HEq.rfl (heq_ocast _ _ _)).trans ?w2
  case w2 =>
    rw [V.projWord_ocomp_neutral (V.wordMul0_mem U)]
    exact (heq_ocast _ _ _).symm
  simp [jflat_append]

/-- The passage `passC2` absorbs the word projections on its target. -/
theorem passC2_projWord (b : Fin R.letters) (U : List (Fin V.pieces)) :
    ocomp laws (otensor laws (oid laws [b]) (otensor laws (projWord laws V.proj U) (projWord laws V.proj U))) (V.passC2 b U) = V.passC2 b U := by
  have hE := heq_EEpass (V.passE b U) (projWord laws V.proj U) (V.obimod_passE b U) (V.obimod_projWord0 U)
    ((V.projWord_passE b U).trans (V.passE_projWord b U).symm)
  rw [V.passE_projWord b U] at hE
  apply eq_of_heq
  refine HEq.trans ?p1 ((hE.trans (heq_ocast _ _ _).symm))
  case p1 =>
    unfold passC2
    refine heq_ocomp (laws := laws) ?p2 rfl rfl HEq.rfl ((heq_ocast _ _ _).trans (heq_ocast _ _ _).symm)
    all_goals simp

/-- **The passage of a letter through the product of `U`** (`pass_natural` for `μ_U`, the append law of the
passages and the neutral identities). -/
theorem passE_wmul (b : Fin R.letters) (U : List (Fin V.pieces)) :
    HEq (ocomp laws (V.passE b U) (otensor laws (V.wmul U) (oid laws [b])))
      (ocomp laws (otensor laws (oid laws [b]) (V.wmul U)) (V.passC2 b U)) := by
  have hw := V.obimod_neutral (V.wordMul0_mem U)
  have hB := obimod_passWord laws V.pass V.obimod_pass b U
  have hEE := heq_EEpass (passWord laws V.pass b U) (projWord laws V.proj U) hB (V.obimod_projWord0 U)
    (V.pass_natural (projWord laws V.proj U) b (V.neutral_id U)).symm
  have hC : HEq (V.passC2 b U) (ocomp laws (otensor laws (V.passE b U) (oid laws (R.jflat V.base U)))
      (ocast R (v' := (R.jflat V.base U ++ [b]) ++ R.jflat V.base U) rfl (by simp)
        (otensor laws (oid laws (R.jflat V.base U)) (V.passE b U)))) := by
    unfold passC2
    exact heq_ocast _ _ _
  have e1 : ocomp laws (V.passE b U) (otensor laws (V.wmul U) (oid laws [b])) =
      ocomp laws (passWord laws V.pass b U) (otensor laws (V.wmul U) (oid laws [b])) := by
    unfold passE
    rw [← ocomp_assoc, ← otensor_ocomp_oid _ _ (V.obimod_wmul U), V.projWord_wmul]
  have e5 : ocomp laws (otensor laws (oid laws [b]) (V.wordMul0 U)) (passWord laws V.pass b (U ++ U)) =
      ocomp laws (otensor laws (oid laws [b]) (V.wordMul0 U))
        (ocomp laws (otensor laws (oid laws [b]) (projWord laws V.proj (U ++ U))) (passWord laws V.pass b (U ++ U))) := by
    rw [ocomp_assoc, ← oid_otensor_ocomp _ _ hw, V.ocomp_projWord_neutral (V.wordMul0_mem U)]
  rw [e1]
  refine (heq_ocomp (laws := laws) ?q1 rfl rfl HEq.rfl (heq_otensor (laws := laws) ?q2 rfl rfl rfl
    (heq_ocast _ _ _) HEq.rfl)).trans ?q3
  case q1 => simp [jflat_append]
  case q2 => simp [jflat_append]
  case q3 =>
  rw [V.pass_natural _ b (V.wordMul0_mem U), e5]
  refine heq_ocomp (laws := laws) ?q4 ?q5 rfl (heq_oid_otensor (laws := laws) [b] ?q6 rfl (heq_ocast _ _ _).symm)
    (HEq.trans ?q7 (hEE.trans hC.symm))
  case q7 =>
    refine heq_ocomp (laws := laws) ?q8 ?q9 ?q12 (heq_oid_otensor (laws := laws) [b] ?q10 ?q11 (V.heq_projWord_append U U))
      ((heq_of_eq (passWord_append (laws := laws) V.pass V.obimod_pass b U U)).trans ((heq_ocast _ _ _).trans
        (heq_ocast _ _ _).symm))
    all_goals simp [jflat_append]
  all_goals simp [jflat_append]

/-- The module identity of `U` on the juxtaposed word. -/
theorem bendMul_heq (U : List (Fin V.pieces)) (hU : V.BendMul0 U) :
    HEq (ocomp laws (V.bend U) (otensor laws (V.wmul U) (oid laws (U.map V.base))))
      (ocomp laws (V.bend U) (ocomp laws (otensor laws (oid laws (R.jflat V.base U)) (V.bend U))
        (ocast R (v' := R.jflat V.base U ++ (R.jflat V.base U ++ U.map V.base)) rfl (by simp)
          (otensor laws (otensor laws (projWord laws V.proj U) (projWord laws V.proj U)) (oid laws (U.map V.base)))))) := by
  refine (heq_ocomp (laws := laws) ?i1 rfl rfl HEq.rfl (heq_otensor (laws := laws) ?i2 rfl rfl rfl
    (heq_ocast _ _ _) HEq.rfl)).trans ?i3
  case i3 =>
    rw [hU]
    refine heq_ocomp (laws := laws) ?i4 rfl rfl HEq.rfl (heq_ocomp (laws := laws) ?i5 rfl rfl HEq.rfl
      ((heq_ocast _ _ _).trans ((heq_otensor (laws := laws) ?i6 ?i7 rfl rfl (V.heq_projWord_append U U) HEq.rfl).trans
        (heq_ocast _ _ _).symm)))
    all_goals simp [jflat_append]
  all_goals simp [jflat_append]

/-- The passage of a letter and its dual on the neutral range: `passTwo ((P ⊗ 1) ⊗ 1) = (1 ⊗ A^v)(A ⊗ 1)`. -/
theorem passTwo_range (Y : Fin R.letters) (U : List (Fin V.pieces)) :
    HEq (ocomp laws (passTwo laws V.pass Y U) (otensor laws (otensor laws (projWord laws V.proj U) (oid laws [Y])) (oid laws [R.dual Y])))
      (ocomp laws (otensor laws (oid laws [Y]) (V.passE (R.dual Y) U))
        (ocast R rfl (List.append_assoc _ _ _) (otensor laws (V.passE Y U) (oid laws [R.dual Y])))) := by
  have hEY : R.OBimod laws (otensor laws (projWord laws V.proj U) (oid laws [Y])) := obimod_otensor (V.obimod_projWord0 U) (obimod_oid laws _)
  have hEYv : R.OBimod laws (otensor laws (projWord laws V.proj U) (oid laws [R.dual Y])) :=
    obimod_otensor (V.obimod_projWord0 U) (obimod_oid laws _)
  have hAc : R.OBimod laws (ocast R rfl (List.append_assoc [Y] (R.jflat V.base U) [R.dual Y])
      (otensor laws (V.passE Y U) (oid laws [R.dual Y]))) :=
    obimod_ocast _ _ (obimod_otensor (V.obimod_passE Y U) (obimod_oid laws _))
  -- the right side: the neutral identity before the second passage is absorbed
  have hR : ocomp laws (otensor laws (oid laws [Y]) (V.passE (R.dual Y) U))
        (ocast R rfl (List.append_assoc _ _ _) (otensor laws (V.passE Y U) (oid laws [R.dual Y]))) =
      ocomp laws (otensor laws (oid laws [Y]) (passWord laws V.pass (R.dual Y) U))
        (ocast R rfl (List.append_assoc _ _ _) (otensor laws (V.passE Y U) (oid laws [R.dual Y]))) := by
    have e : ocomp laws (otensor laws (oid laws [Y]) (otensor laws (projWord laws V.proj U) (oid laws [R.dual Y])))
        (ocast R rfl (List.append_assoc [Y] (R.jflat V.base U) [R.dual Y]) (otensor laws (V.passE Y U) (oid laws [R.dual Y]))) =
        ocast R rfl (List.append_assoc [Y] (R.jflat V.base U) [R.dual Y]) (otensor laws (V.passE Y U) (oid laws [R.dual Y])) := by
      apply eq_of_heq
      refine (heq_ocomp (laws := laws) rfl ?e1 ?e2 (heq_otensor_assoc (oid laws [Y]) (projWord laws V.proj U) (oid laws [R.dual Y])).symm
        (heq_ocast _ _ _)).trans ?e3
      case e3 =>
        rw [← otensor_ocomp_oid _ _ (V.obimod_passE Y U), V.projWord_passE]
        exact (heq_ocast _ _ _).symm
      all_goals simp
    unfold passE
    rw [oid_otensor_ocomp _ _ (obimod_passWord laws V.pass V.obimod_pass _ U), ← ocomp_assoc]
    rw [← passE, e]
  rw [hR]
  unfold passTwo
  rw [← ocomp_assoc]
  refine heq_ocomp (laws := laws) rfl rfl rfl HEq.rfl ?t1
  case t1 =>
    unfold passE
    refine (heq_ocomp_ocast_left _ _ _ _).trans ?t2
    case t2 =>
      refine HEq.trans ?t3 (heq_ocast _ _ _).symm
      case t3 =>
        rw [otensor_ocomp_oid _ _ hEY]
        exact heq_ocomp (laws := laws) rfl rfl rfl HEq.rfl (heq_ocast _ _ _)

/-- The neutral identity of `a U a U` factors through those of the letters and of `U` (abstract form). -/
theorem heq_idSplit {H J : List (Fin R.letters)} (Ea : R.OMap H H) (E : R.OMap J J) (hEa : R.OBimod laws Ea)
    (hE : R.OBimod laws E) :
    HEq (otensor laws Ea (otensor laws E (otensor laws Ea E)))
      (ocomp laws (otensor laws (otensor laws (oid laws H) E) (otensor laws (oid laws H) E))
        (otensor laws (otensor laws Ea (oid laws J)) (otensor laws Ea (oid laws J)))) := by
  rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_otensor hEa (obimod_oid laws _)) (obimod_otensor (obimod_oid laws _) hE),
    ocomp_oid_otensor_otensor_oid Ea E hEa hE]
  exact (heq_otensor_assoc Ea E (otensor laws Ea E)).symm

/-- **The product of the neutral algebra of `a U`**: `μ_{aU} = (m_a ⊗ μ_U)(1 ⊗ passTwo ⊗ 1) E' E''`, with the
neutral identities `E' = (1 ⊗ P_U) ⊗ (1 ⊗ P_U)` and `E'' = (P_a ⊗ 1) ⊗ (P_a ⊗ 1)`. -/
theorem wordMul_cons_val (a : Fin V.pieces) (U : List (Fin V.pieces)) :
    HEq (V.wordMul0 (a :: U))
      (ocomp laws (otensor laws (letterMul laws (base := V.base) a) (V.wmul U))
        (ocomp laws (ocast R (u' := ([V.base a, R.dual (V.base a)] ++ R.jflat V.base U) ++
              ([V.base a, R.dual (V.base a)] ++ R.jflat V.base U))
            (v' := ([V.base a, R.dual (V.base a)] ++ [V.base a, R.dual (V.base a)]) ++
              (R.jflat V.base U ++ R.jflat V.base U)) (by simp) (by simp)
            (otensor laws (oid laws [V.base a, R.dual (V.base a)])
              (otensor laws (passTwo laws V.pass (V.base a) U) (oid laws (R.jflat V.base U)))))
          (ocomp laws (otensor laws (otensor laws (oid laws [V.base a, R.dual (V.base a)]) (projWord laws V.proj U))
              (otensor laws (oid laws [V.base a, R.dual (V.base a)]) (projWord laws V.proj U)))
            (otensor laws (otensor laws (V.proj a) (oid laws (R.jflat V.base U)))
              (otensor laws (V.proj a) (oid laws (R.jflat V.base U))))))) := by
  have hw := V.obimod_neutral (V.wordMul0_mem U)
  have hT := obimod_passTwo V.pass V.obimod_pass (V.base a) U
  have hP1 : R.OBimod laws (otensor laws (passTwo laws V.pass (V.base a) U) (oid laws (R.jflat V.base U))) :=
    obimod_otensor hT (obimod_oid laws _)
  -- the two factors of the product
  have e1 : otensor laws (V.mul0 a) (V.wordMul0 U) =
      ocomp laws (otensor laws (letterMul laws (base := V.base) a) (V.wordMul0 U))
        (otensor laws (projWord laws V.proj [a, a]) (projWord laws V.proj (U ++ U))) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ (V.obimod_projWord0 _) hw, ← V.mul_val, V.ocomp_projWord_neutral (V.wordMul0_mem U)]
  have hX1 : HEq (ocast R (jflat_append V.base [a, a] (U ++ U)).symm (jflat_append V.base [a] U).symm
        (otensor laws (V.mul0 a) (V.wordMul0 U)))
      (ocomp laws (otensor laws (letterMul laws (base := V.base) a) (V.wordMul0 U))
        (otensor laws (projWord laws V.proj [a, a]) (projWord laws V.proj (U ++ U)))) :=
    (heq_ocast _ _ _).trans (heq_of_eq e1)
  have hX2 : HEq (ocast R (jflat_append V.base [a] (U ++ a :: U)).symm (jflat_append V.base [a] (a :: (U ++ U))).symm
        (otensor laws (projWord laws V.proj [a]) (V.moveLeft0 a U U)))
      (otensor laws (V.proj a) (ocomp laws (otensor laws (passTwo laws V.pass (V.base a) U) (oid laws (R.jflat V.base U)))
        (ocast R (u' := ((R.jflat V.base U ++ [V.base a]) ++ [R.dual (V.base a)]) ++ R.jflat V.base U)
          (v' := ((R.jflat V.base U ++ [V.base a]) ++ [R.dual (V.base a)]) ++ R.jflat V.base U)
          (by simp [jflat]) (by simp [jflat]) (projWord laws V.proj (U ++ a :: U))))) :=
    (heq_ocast _ _ _).trans (heq_otensor (laws := laws) ?h1 ?h2 ?h3 ?h4
      (heq_of_eq (V.projWord_single a)) (V.moveLeft0_val a U U))
  -- the neutral identity of the target is absorbed
  have hXm : ocast R (jflat_append V.base [a] (U ++ a :: U)).symm (jflat_append V.base [a] (a :: (U ++ U))).symm
        (otensor laws (projWord laws V.proj [a]) (V.moveLeft0 a U U)) ∈ V.neutral ([a] ++ (U ++ a :: U)) ([a] ++ (a :: (U ++ U))) :=
    V.neutral_tensor _ _ (V.neutral_id [a]) (V.moveLeft0_mem a U U)
  have hAbs : HEq (ocomp laws (otensor laws (projWord laws V.proj [a, a]) (projWord laws V.proj (U ++ U)))
        (ocast R (jflat_append V.base [a] (U ++ a :: U)).symm (jflat_append V.base [a] (a :: (U ++ U))).symm
          (otensor laws (projWord laws V.proj [a]) (V.moveLeft0 a U U))))
      (ocast R (jflat_append V.base [a] (U ++ a :: U)).symm (jflat_append V.base [a] (a :: (U ++ U))).symm
        (otensor laws (projWord laws V.proj [a]) (V.moveLeft0 a U U))) :=
    (heq_ocomp (laws := laws) ?h5 ?h6 ?h7 ((V.heq_projWord_append [a, a] (U ++ U)).symm.trans
      (V.heq_projWord_of_eq rfl)) HEq.rfl).trans (heq_of_eq (V.projWord_ocomp_neutral hXm))
  -- the neutral identities of the source
  have hS : HEq (projWord laws V.proj (U ++ a :: U))
      (otensor laws (projWord laws V.proj U) (otensor laws (V.proj a) (projWord laws V.proj U))) :=
    (V.heq_projWord_append U (a :: U)).trans (heq_oid_otensor' (projWord laws V.proj U) ?h8 ?h9 (V.heq_projWord_cons a U))
  have hSplit := heq_idSplit (V.proj a) (projWord laws V.proj U) (V.obimod_proj a) (V.obimod_projWord0 U)
  case h1 => simp [jflat]
  case h2 => simp [jflat]
  case h3 => simp [jflat]
  case h4 => simp [jflat]
  case h5 => rfl
  case h6 => simp [jflat]
  case h7 => simp [jflat]
  case h8 => simp [jflat]
  case h9 => simp [jflat]
  show HEq (ocomp laws (ocast R (jflat_append V.base [a, a] (U ++ U)).symm (jflat_append V.base [a] U).symm
        (otensor laws (V.mul0 a) (V.wordMul0 U)))
      (ocast R (jflat_append V.base [a] (U ++ a :: U)).symm (jflat_append V.base [a] (a :: (U ++ U))).symm
        (otensor laws (projWord laws V.proj [a]) (V.moveLeft0 a U U)))) _
  refine (heq_ocomp (laws := laws) rfl rfl rfl hX1 HEq.rfl).trans ?k1
  case k1 =>
  refine (heq_of_eq (ocomp_assoc laws _ _ _).symm).trans ?k0
  case k0 =>
  refine (heq_ocomp (laws := laws) rfl rfl rfl HEq.rfl hAbs).trans ?k2
  case k2 =>
  refine heq_ocomp (laws := laws) ?k3 ?k4 rfl (heq_otensor (laws := laws) rfl rfl ?k5 rfl HEq.rfl (heq_ocast _ _ _).symm)
    (hX2.trans ?k6)
  case k6 =>
    rw [otensor_ocomp_split' _ _ _ (V.obimod_proj a) hP1]
    refine heq_ocomp (laws := laws) ?k7 ?k8 ?k9 (heq_ocast _ _ _).symm
      ((heq_oid_otensor' (V.proj a) ?k10 ?k11 ((heq_ocast _ _ _).trans hS)).trans hSplit)
    all_goals simp [jflat]
  all_goals simp [jflat]

/-- The passage of `Y Y^v` through `U` on the neutral range: `(1 ⊗ A^v)(A ⊗ 1)`. -/
def passHa (a : Fin V.pieces) (U : List (Fin V.pieces)) : R.OMap (((R.jflat V.base U) ++ [V.base a]) ++ [R.dual (V.base a)]) ([V.base a] ++ ([R.dual (V.base a)] ++ (R.jflat V.base U))) :=
  ocomp laws (otensor laws (oid laws [V.base a]) (V.passE (R.dual (V.base a)) U))
    (ocast R rfl (List.append_assoc _ _ _) (otensor laws (V.passE (V.base a) U) (oid laws [R.dual (V.base a)])))

/-- `passHa` on the juxtaposed words. -/
def passHaJ (a : Fin V.pieces) (U : List (Fin V.pieces)) : R.OMap ((R.jflat V.base U) ++ [V.base a, R.dual (V.base a)]) ([V.base a, R.dual (V.base a)] ++ (R.jflat V.base U)) :=
  ocast R (by simp) (by simp) (V.passHa a U)

/-- The passage of `Y Y^v Y` through `U`, followed by `Y` through `U` (the module passage). -/
def passHaY (a : Fin V.pieces) (U : List (Fin V.pieces)) : R.OMap (((R.jflat V.base U) ++ [V.base a, R.dual (V.base a)]) ++ [V.base a]) (([V.base a, R.dual (V.base a)] ++ [V.base a]) ++ (R.jflat V.base U)) :=
  ocast R (by simp) (by simp) (ocomp laws (otensor laws (oid laws [V.base a, R.dual (V.base a)]) (V.passE (V.base a) U))
    (ocast R (v' := [V.base a, R.dual (V.base a)] ++ ((R.jflat V.base U) ++ [V.base a])) rfl (by simp) (otensor laws (V.passHa a U) (oid laws [V.base a]))))

/-- The middle passage of the product of `a U` on the neutral range of `U`. -/
def passQ (a : Fin V.pieces) (U : List (Fin V.pieces)) : R.OMap (([V.base a, R.dual (V.base a)] ++ (R.jflat V.base U)) ++ ([V.base a, R.dual (V.base a)] ++ (R.jflat V.base U))) (([V.base a, R.dual (V.base a)] ++ [V.base a, R.dual (V.base a)]) ++ ((R.jflat V.base U) ++ (R.jflat V.base U))) :=
  ocomp laws (ocast R (u' := ([V.base a, R.dual (V.base a)] ++ (R.jflat V.base U)) ++ ([V.base a, R.dual (V.base a)] ++ (R.jflat V.base U))) (v' := ([V.base a, R.dual (V.base a)] ++ [V.base a, R.dual (V.base a)]) ++ ((R.jflat V.base U) ++ (R.jflat V.base U))) (by simp) (by simp)
      (otensor laws (oid laws [V.base a, R.dual (V.base a)]) (otensor laws (passTwo laws V.pass (V.base a) U) (oid laws (R.jflat V.base U)))))
    (otensor laws (otensor laws (oid laws [V.base a, R.dual (V.base a)]) (projWord laws V.proj U)) (otensor laws (oid laws [V.base a, R.dual (V.base a)]) (projWord laws V.proj U)))

/-- The passage `passHa` is a bimodule map. -/
theorem obimod_passHa (a : Fin V.pieces) (U : List (Fin V.pieces)) : R.OBimod laws (V.passHa a U) :=
  obimod_ocomp (obimod_otensor (obimod_oid laws _) (V.obimod_passE _ U))
    (obimod_ocast _ _ (obimod_otensor (V.obimod_passE _ U) (obimod_oid laws _)))

/-- The passage `passHaJ` is a bimodule map. -/
theorem obimod_passHaJ (a : Fin V.pieces) (U : List (Fin V.pieces)) : R.OBimod laws (V.passHaJ a U) :=
  obimod_ocast _ _ (V.obimod_passHa a U)

/-- The passage `passHaY` is a bimodule map. -/
theorem obimod_passHaY (a : Fin V.pieces) (U : List (Fin V.pieces)) : R.OBimod laws (V.passHaY a U) :=
  obimod_ocast _ _ (obimod_ocomp (obimod_otensor (obimod_oid laws _) (V.obimod_passE _ U))
    (obimod_ocast _ _ (obimod_otensor (V.obimod_passHa a U) (obimod_oid laws _))))

/-- The passage `passQ` is a bimodule map. -/
theorem obimod_passQ (a : Fin V.pieces) (U : List (Fin V.pieces)) : R.OBimod laws (V.passQ a U) :=
  obimod_ocomp (obimod_ocast _ _ (obimod_otensor (obimod_oid laws _)
    (obimod_otensor (obimod_passTwo V.pass V.obimod_pass _ U) (obimod_oid laws _))))
    (obimod_otensor (obimod_otensor (obimod_oid laws _) (V.obimod_projWord0 U)) (obimod_otensor (obimod_oid laws _) (V.obimod_projWord0 U)))

/-- Given a snake, `passE` after the word identity tensored with `1 ⊗ cap` equals `(1 ⊗ cap)`
    tensored with the word identity after `passHaY`, up to heterogeneous equality. -/
theorem passHaY_key (snake : R.Snake) (a : Fin V.pieces) (U : List (Fin V.pieces)) :
    HEq (ocomp laws (V.passE (V.base a) U) (otensor laws (oid laws (R.jflat V.base U)) (otensor laws (oid laws [V.base a]) (ocap laws (V.base a)))))
      (ocomp laws (otensor laws (otensor laws (oid laws [V.base a]) (ocap laws (V.base a))) (oid laws (R.jflat V.base U))) (V.passHaY a U)) := by
  have hKey := heq_passModule (projWord laws V.proj U) (V.passE (V.base a) U) (V.passE (R.dual (V.base a)) U) (ocap laws (V.base a)) (V.obimod_passE _ U)
    (obimod_ocap laws _) (V.projWord_passE (V.base a) U) (V.cap_natural snake a U)
  refine hKey.trans (heq_ocomp (laws := laws) ?k1 rfl rfl HEq.rfl ?k2)
  case k2 =>
    unfold passHaY
    exact (heq_ocast _ _ _).trans (heq_ocast _ _ _).symm
  simp

/-- The passages `passHa` and `passHaJ` are heterogeneously equal. -/
theorem passHa_heq (a : Fin V.pieces) (U : List (Fin V.pieces)) : HEq (V.passHa a U) (V.passHaJ a U) := by
  unfold passHaJ
  exact (heq_ocast _ _ _).symm

/-- The passage `passHaY` is `passHaJ` tensored with the identity of the letter of `a`, followed by
    the identity of the cup pair of `a` tensored with `passE`, up to transport. -/
theorem passHaY_val (a : Fin V.pieces) (U : List (Fin V.pieces)) :
    HEq (V.passHaY a U) (ocomp laws (otensor laws (oid laws [V.base a, R.dual (V.base a)]) (V.passE (V.base a) U))
      (ocast R (v' := [V.base a, R.dual (V.base a)] ++ ((R.jflat V.base U) ++ [V.base a])) rfl (by simp) (otensor laws (V.passHaJ a U) (oid laws [V.base a])))) := by
  unfold passHaY
  refine (heq_ocast _ _ _).trans (heq_ocomp (laws := laws) ?k2 rfl rfl HEq.rfl ((heq_ocast _ _ _).trans
    ((heq_otensor (laws := laws) ?k3 ?k4 rfl rfl (V.passHa_heq a U) HEq.rfl).trans (heq_ocast _ _ _).symm)))
  all_goals simp

/-- The letter module identity: `(1 ⊗ cap)` after the letter product of `a` tensored with the
    identity equals `(1 ⊗ cap)` after the identity of `[a, aᵛ]` tensored with `1 ⊗ cap`, on the
    word `[a, aᵛ, a, aᵛ, a]`. -/
theorem letter_module' (a : Fin V.pieces) :
    HEq (ocomp laws (otensor laws (oid laws [V.base a]) (ocap laws (V.base a)) : R.OMap [V.base a, R.dual (V.base a), V.base a] [V.base a])
        (otensor laws (letterMul laws (base := V.base) a) (oid laws [V.base a]) : R.OMap [V.base a, R.dual (V.base a), V.base a, R.dual (V.base a), V.base a] [V.base a, R.dual (V.base a), V.base a]))
      (ocomp laws (otensor laws (oid laws [V.base a]) (ocap laws (V.base a)) : R.OMap [V.base a, R.dual (V.base a), V.base a] [V.base a])
        (otensor laws (oid laws [V.base a, R.dual (V.base a)]) (otensor laws (oid laws [V.base a]) (ocap laws (V.base a)))
          : R.OMap [V.base a, R.dual (V.base a), V.base a, R.dual (V.base a), V.base a] [V.base a, R.dual (V.base a), V.base a])) :=
  ((heq_ocomp (laws := laws) rfl rfl rfl HEq.rfl (heq_ocast _ _ _).symm).trans (V.letter_module a)).trans
    (heq_ocomp (laws := laws) rfl rfl rfl HEq.rfl ((heq_ocast _ _ _).trans
      (heq_otensor (laws := laws) (by simp [jflat]) (by simp [jflat]) rfl rfl (heq_oid (by simp [jflat])) HEq.rfl)))

/-- The passage `passC2` is the identity of the word tensored with `passE`, followed by `passE`
    tensored with the identity of the word, up to transport. -/
theorem passC2_val (b : Fin R.letters) (U : List (Fin V.pieces)) :
    HEq (V.passC2 b U) (ocomp laws (otensor laws (V.passE b U) (oid laws (R.jflat V.base U)))
      (ocast R (v' := (R.jflat V.base U ++ [b]) ++ R.jflat V.base U) rfl (by simp)
        (otensor laws (oid laws (R.jflat V.base U)) (V.passE b U)))) := by
  unfold passC2
  exact heq_ocast _ _ _

/-- The passage `passQ` is `passHaJ` beside the word projection. -/
theorem passQ_val (a : Fin V.pieces) (U : List (Fin V.pieces)) :
    HEq (V.passQ a U) (otensor laws (oid laws [V.base a, R.dual (V.base a)]) (otensor laws (V.passHaJ a U) (projWord laws V.proj U))) := by
  have hE := V.obimod_projWord0 U
  have hT := obimod_passTwo V.pass V.obimod_pass (V.base a) U
  have hP1 : R.OBimod laws (otensor laws (passTwo laws V.pass (V.base a) U) (oid laws (R.jflat V.base U))) := obimod_otensor hT (obimod_oid laws _)
  have hE1 : R.OBimod laws (otensor laws (otensor laws (projWord laws V.proj U) (oid laws [V.base a])) (oid laws [R.dual (V.base a)])) :=
    obimod_otensor (obimod_otensor hE (obimod_oid laws _)) (obimod_oid laws _)
  have gH : HEq (otensor laws (projWord laws V.proj U) (oid laws [V.base a, R.dual (V.base a)]))
      (otensor laws (otensor laws (projWord laws V.proj U) (oid laws [V.base a])) (oid laws [R.dual (V.base a)])) :=
    (heq_oid_otensor' (projWord laws V.proj U) ?g5 ?g6 ((heq_oid ?g7).trans (heq_of_eq (otensor_oid_oid laws [V.base a] [R.dual (V.base a)])).symm)).trans
      (heq_otensor_assoc (projWord laws V.proj U) (oid laws [V.base a]) (oid laws [R.dual (V.base a)])).symm
  have gE : HEq (otensor laws (otensor laws (oid laws [V.base a, R.dual (V.base a)]) (projWord laws V.proj U)) (otensor laws (oid laws [V.base a, R.dual (V.base a)]) (projWord laws V.proj U)))
      (otensor laws (oid laws [V.base a, R.dual (V.base a)]) (otensor laws (otensor laws (otensor laws (projWord laws V.proj U) (oid laws [V.base a])) (oid laws [R.dual (V.base a)]))
        (projWord laws V.proj U))) :=
    (heq_otensor_assoc _ _ _).trans (heq_oid_otensor (laws := laws) [V.base a, R.dual (V.base a)] ?g1 ?g2
      ((heq_otensor_assoc (projWord laws V.proj U) (oid laws [V.base a, R.dual (V.base a)]) (projWord laws V.proj U)).symm.trans
        (heq_otensor (laws := laws) ?g3 ?g4 rfl rfl gH HEq.rfl)))
  unfold passQ
  refine (heq_ocomp (laws := laws) ?g9 ?g10 rfl (heq_ocast _ _ _) gE).trans ?g11
  case g11 =>
    rw [← oid_otensor_ocomp _ _ hP1, otensor_ocomp_obimod laws _ _ _ _ hE1 (obimod_oid laws _), ocomp_oid_left laws _ hE.1]
    refine heq_oid_otensor (laws := laws) [V.base a, R.dual (V.base a)] ?g12 ?g14 (heq_otensor (laws := laws) ?g13 rfl rfl rfl
      ((V.passTwo_range (V.base a) U).trans (V.passHa_heq a U)) HEq.rfl)
    all_goals simp
  all_goals simp

/-- The module identity for `a :: U` on the neutral range of `U` (the abstract core at `a :: U`). -/
theorem bendMul_core (snake : R.Snake) (a : Fin V.pieces) (U : List (Fin V.pieces)) (hU : V.BendMul0 U) :
    HEq (ocomp laws (V.bend (a :: U)) (otensor laws (ocomp laws (otensor laws (letterMul laws (base := V.base) a) (V.wmul U))
        (V.passQ a U)) (oid laws ([V.base a] ++ (U.map V.base)))))
      (ocomp laws (V.bend (a :: U)) (ocomp laws (otensor laws (oid laws ([V.base a, R.dual (V.base a)] ++ (R.jflat V.base U))) (V.bend (a :: U)))
        (ocast R (v' := ([V.base a, R.dual (V.base a)] ++ (R.jflat V.base U)) ++ (([V.base a, R.dual (V.base a)] ++ (R.jflat V.base U)) ++ ([V.base a] ++ (U.map V.base)))) rfl (by simp)
          (otensor laws (otensor laws (otensor laws (oid laws [V.base a, R.dual (V.base a)]) (projWord laws V.proj U)) (otensor laws (oid laws [V.base a, R.dual (V.base a)]) (projWord laws V.proj U)))
            (oid laws ([V.base a] ++ (U.map V.base))))))) :=
  heq_core (H := [V.base a, R.dual (V.base a)]) (y := [V.base a]) (J := (R.jflat V.base U)) (m := (U.map V.base)) (V.bend (a :: U)) (V.bend U) (projWord laws V.proj U)
    (V.passE (V.base a) U) (otensor laws (oid laws [V.base a]) (ocap laws (V.base a))) (V.wmul U) (letterMul laws (base := V.base) a)
    (V.passC2 (V.base a) U) (V.passQ a U) (V.passHaY a U) (V.passHaJ a U)
    (V.obimod_bend _) (V.obimod_bend U) (V.obimod_projWord0 U) (V.obimod_passE _ U)
    (obimod_otensor (obimod_oid laws _) (obimod_ocap laws _)) (V.obimod_wmul U) (V.obimod_letterMul a)
    (V.obimod_passC2 _ U) (V.obimod_passQ a U) (V.obimod_passHaY a U) (V.obimod_passHaJ a U)
    (V.projWord_wmul U) (V.bend_E snake a U) (V.passE_wmul (V.base a) U) (V.passC2_projWord (V.base a) U) (V.letter_module' a)
    (V.bendMul_heq U hU) (V.passHaY_key snake a U) (V.passE_projWord (V.base a) U) (V.passC2_val (V.base a) U) (V.passQ_val a U)
    (V.passHaY_val a U)

/-- **The module identity for `a :: U`** from that for `U`. -/
theorem bendMul_cons (snake : R.Snake) (a : Fin V.pieces) (U : List (Fin V.pieces)) (hU : V.BendMul0 U) :
    V.BendMul0 (a :: U) := by
  have hE := V.obimod_projWord0 U
  have hEa := V.obimod_proj a
  have hE'' : R.OBimod laws (otensor laws (otensor laws (V.proj a) (oid laws (R.jflat V.base U))) (otensor laws (V.proj a) (oid laws (R.jflat V.base U)))) :=
    obimod_otensor (obimod_otensor hEa (obimod_oid laws _)) (obimod_otensor hEa (obimod_oid laws _))
  have hWV := V.wordMul_cons_val a U
  -- the neutral identity of `a U a U`
  have hIdW : HEq (projWord laws V.proj ((a :: U) ++ (a :: U)))
      (ocomp laws (otensor laws (otensor laws (oid laws [V.base a, R.dual (V.base a)]) (projWord laws V.proj U)) (otensor laws (oid laws [V.base a, R.dual (V.base a)]) (projWord laws V.proj U)))
        (otensor laws (otensor laws (V.proj a) (oid laws (R.jflat V.base U))) (otensor laws (V.proj a) (oid laws (R.jflat V.base U))))) :=
    (V.heq_projWord_append (a :: U) (a :: U)).trans ((heq_otensor (laws := laws) ?i1 ?i2 ?i3 ?i4 (V.heq_projWord_cons a U)
      (V.heq_projWord_cons a U)).trans ((heq_otensor_assoc _ _ _).trans
        (heq_idSplit (V.proj a) (projWord laws V.proj U) hEa hE)))
  case i1 => simp [jflat]
  case i2 => simp [jflat]
  case i3 => simp [jflat]
  case i4 => simp [jflat]
  unfold BendMul0
  apply eq_of_heq
  refine (heq_ocomp (laws := laws) ?s1 rfl rfl HEq.rfl (heq_otensor (laws := laws) ?s2 ?s3 rfl rfl
    (hWV.trans ((heq_of_eq (ocomp_assoc laws _ _ _)).trans ((heq_of_eq (ocomp_assoc laws _ _ _)).trans
      (heq_ocomp (laws := laws) rfl rfl rfl (heq_of_eq (ocomp_assoc laws _ _ _).symm) HEq.rfl)))) (HEq.rfl : HEq (oid laws ((a :: U).map V.base)) (oid laws ([V.base a] ++ (U.map V.base)))))).trans ?s4
  case s1 => simp [jflat]
  case s2 => simp [jflat]
  case s3 => rfl
  case s4 =>
  refine (heq_ocomp (laws := laws) rfl rfl rfl HEq.rfl (heq_of_eq (otensor_ocomp_oid _ _ hE'' _))).trans ?s40
  case s40 =>
  refine (heq_of_eq (ocomp_assoc laws _ _ _)).trans ?s41
  case s41 =>
  refine (heq_ocomp (laws := laws) rfl rfl rfl (V.bendMul_core snake a U hU) HEq.rfl).trans ?s5
  case s5 =>
  refine (heq_of_eq (ocomp_assoc laws _ _ _).symm).trans ?s50
  case s50 =>
  refine (heq_ocomp (laws := laws) rfl rfl rfl HEq.rfl (heq_of_eq (ocomp_assoc laws _ _ _).symm)).trans ?s51
  case s51 =>
  refine heq_ocomp (laws := laws) ?s60 ?s61 rfl HEq.rfl (heq_ocomp (laws := laws) ?s6 ?s7 ?s62
    (heq_otensor (laws := laws) ?s8 ?s9 rfl rfl (heq_oid ?s10) HEq.rfl) ?s11)
  case s11 =>
    refine (heq_ocomp (laws := laws) rfl rfl ?s12 (heq_ocast _ _ _) HEq.rfl).trans ?s13
    case s13 =>
      refine (heq_of_eq (otensor_ocomp_oid _ _ hE'' _)).symm.trans ?s16
      case s16 =>
        refine (heq_otensor (laws := laws) ?s14 ?s15 rfl rfl hIdW.symm HEq.rfl).trans (heq_ocast _ _ _).symm
        all_goals simp [jflat]
    all_goals simp [jflat]
  all_goals simp [jflat]

/-- **The module identity of the bend on the uncut neutral range** for every word. -/
theorem bend_mul0 (snake : R.Snake) : ∀ U : List (Fin V.pieces), V.BendMul0 U
  | [] => V.bendMul_nil
  | a :: U => V.bendMul_cons snake a U (bend_mul0 snake U)

/-- **The module identity of the bend at the component**, from the uncut one. -/
theorem bend_mul (snake : R.Snake) (U : List (Fin V.pieces)) : V.BendMul U :=
  V.bendMul_of_bendMul0 U (V.bend_mul0 snake U)

/-- **(P1) The product of the neutral algebra of a word acts by composition** on actual states (Section 15). -/
theorem actMul (snake : R.Snake) : V.ActMul :=
  fun U p q => V.actMul_of_bendMul U (V.bend_mul snake U) p q

end VerificationData

end SymPlGH.Evaluation.Odd.Record
