module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import SymPlGH.Evaluation.Odd.Record.BendTrace
public import SymPlGH.Evaluation.Odd.Record.PhysicalAdjoint
public import SymPlGH.Evaluation.Odd.Record.PhysicalActionMulStep
public import SymPlGH.Evaluation.Odd.Record.PhysicalFaithful
public import SymPlGH.Evaluation.Odd.Record.Piece.PieceUnit
public import SymPlGH.Evaluation.Odd.Record.PhysicalTensor
public import SymPlGH.Evaluation.Odd.Record.RouteTransport

@[expose] public section

attribute [local simp] Function.swap

/-!
# The reflection of a state acts by the adjoint (P4, Lemma 15.24)

Lemma 15.24 (the endomorphism algebra of a word is a `*`-algebra acting on the word), Lemma 15.17 (the adjoint
squares a dagger action; standard bends: the contractions are ordinary traces; the positive endomorphism trace of a
word `T` is the counit of `H_T`).

* `projWord_nest_cup`: the nested cup of `T`, carried back to the juxtaposed word of letter algebras by the
  adjoint crossing and projected to the neutral range, is the uncut unit state `u₀ = ⊗_a Q_a η_a`. The dual
  letter of the first piece passes the neutral rest of the word by the supplied passage, which carries a neutral
  state as the identity (`passWord_state`), and the neutral projection passes the adjoint passage
  (`pass_natural` at `⊗Q`).
* `trace_act`: **the trace of the action of an actual state is its counit**, `tr act(x) = tr(u₀^* x)`
  (Section 15): the trace of a physical endomorphism is the trace of its bend trace (`trace_bendTrace`), the
  unbending of `act x` is `nest_U x` (`unbend_act`), and `u₀ = ⊗Q nest^* cup_T`.
* `act_reflect_eq_oadj`: for a state `p` put `a = act p`, `D = act(p♯) − a^*`. With `t` the trace at the unit,
  `t(act(y₁)^* act(y₂)) = t(y₁^* y₂)` for actual states (`trace_act_adj_act`, the crossing being an isometry
  on the neutral range), and `t(a act(p♯)) = t(act(p p♯)) = t(unit^*(p p♯)) = t(p^* p)` by the product law
  (P1) and `trace_act`; all four terms of `t(D^* D)` equal the Hilbert–Schmidt norm of `ω(p)`, so
  `t(D^* D) = 0` and `D = 0` by positivity.
* `actAdj` (P4) from the snake identities and standard bends.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum
open scoped ComplexOrder

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

include laws in
/-- **Trace positivity**: `tr(A^* A) = 0` forces `A = 0`. -/
theorem eq_zero_of_trace_adj_mul_self {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n L.K) (h : Matrix.trace (R.adj A * A) = 0) : A = 0 := by
  have hc : ((A.map L.complexEmbedding)ᴴ * A.map L.complexEmbedding).trace = 0 := by
    have := congrArg L.complexEmbedding h
    rw [map_zero] at this
    rw [← this]
    simp [Matrix.trace, Matrix.mul_apply, RecordDatum.adj, Matrix.conjTranspose_apply, laws.conj_embedding]
  have h0 := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp hc
  ext i j
  have := congrFun (congrFun h0 i) j
  simpa using this

/-- The trace of the adjoint is the conjugate of the trace. -/
theorem trace_adj {n : Type} [Fintype n] (A : Matrix n n L.K) :
    Matrix.trace (R.adj A) = R.conj (Matrix.trace A) := by
  simp [Matrix.trace, RecordDatum.adj, map_sum]

/-- The unbending `(f ⊗ 1) cup_T : [] → T T^v` of an endomorphism of a word. -/
def unbendMap (T : List (Fin R.letters)) (f : R.OMap T T) : R.OMap [] (T ++ R.revDual T) :=
  ocomp laws (otensor laws f (oid laws (R.revDual T))) (cupWord laws T)

/-- **The bend trace of `f^* g` is the inner product of the unbent maps.** -/
theorem bendTrace_oadj_ocomp (T : List (Fin R.letters)) (f g : R.OMap T T) (hf : R.OBimod laws f)
    (hg : R.OBimod laws g) :
    bendTrace laws T (ocomp laws (oadj laws f) g) =
      ocomp laws (oadj laws (unbendMap laws T f)) (unbendMap laws T g) := by
  unfold bendTrace unbendMap
  rw [otensor_ocomp_oid _ _ hg, oadj_ocomp, oadj_otensor laws f (oid laws _) hf.2.2 (leftComm_oid laws _),
    oadj_oid, ocomp_assoc, ocomp_assoc, ocomp_assoc]

/-- **The bend trace is the inner product of the nested cup with the unbent map.** -/
theorem bendTrace_eq_unbend (T : List (Fin R.letters)) (g : R.OMap T T) :
    bendTrace laws T g = ocomp laws (oadj laws (cupWord laws T)) (unbendMap laws T g) := rfl

end RecordDatum

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

/-- The action of an actual state is a bimodule map. -/
theorem obimod_act_state {U : List (Fin V.pieces)} (y : R.OMap [] (R.jflat V.base U))
    (hy : y ∈ V.actual [] U) : R.OBimod laws (RecordDatum.act laws V.pass U y) :=
  V.obimod_act U hy

/-- **The unbending of the action of a state is its nesting** (Section 15). -/
theorem unbend_act (snake : R.Snake) {U : List (Fin V.pieces)} (y : R.OMap [] (R.jflat V.base U))
    (hyo : R.OBimod laws y) :
    unbendMap laws (U.map V.base) (RecordDatum.act laws V.pass U y) = ocomp laws (nest laws V.pass U) y := by
  have hn : R.OBimod laws (ocomp laws (nest laws V.pass U) y : R.OMap [] (U.map V.base ++ R.revDual (U.map V.base))) :=
    obimod_ocomp (obimod_nest laws V.pass V.obimod_pass U) hyo
  have h2 := unbend_bend laws snake (U.map V.base) (ocomp laws (nest laws V.pass U) y) hn
  have h1 := act_heq (laws := laws) V.pass U y
  apply eq_of_heq
  refine HEq.trans ?_ h2
  unfold unbendMap
  refine heq_ocomp (laws := laws) ?u1 ?v1 ?w1
    (heq_otensor (laws := laws) ?a1 ?b1 ?c1 ?d1 h1 HEq.rfl) HEq.rfl
  all_goals simp

/-! ### The counit of the word algebra -/

/-- The supplied passages carry a neutral state of `H_U` past a letter as the identity:
`pass_U(b) (s ⊗ 1_b) = 1_b ⊗ s`. -/
theorem passWord_state {U : List (Fin V.pieces)} (s : R.OMap [] (R.jflat V.base U))
    (hs : s ∈ V.neutral [] U) (b : Fin R.letters) :
    ocomp laws (passWord laws V.pass b U) (otensor laws s (oid laws [b])) =
      otensor laws (oid laws [b]) s := by
  have h := V.pass_natural (U := []) s b hs
  exact h.trans (ocomp_oid_right laws _)

/-- The uncut unit state is neutral. -/
theorem unitState_neutral : ∀ U : List (Fin V.pieces),
    RecordDatum.unitState laws V.proj U ∈ V.neutral [] U
  | [] => V.neutral_id []
  | a :: U => V.neutral_tensor _ _ (V.neutral_unit a) (unitState_neutral U)

/-- The nested cup of the physical word of `U`, on the nested word `T T^v`. -/
def nestedCup (U : List (Fin V.pieces)) : R.OMap [] (R.nflat V.base U) :=
  ocast R rfl (nflat_map V.base U) (cupWord laws (U.map V.base))

/-- The nested cup of a word of pieces is a bimodule map. -/
theorem obimod_nestedCup (U : List (Fin V.pieces)) : R.OBimod laws (V.nestedCup U) :=
  obimod_ocast _ _ (obimod_cupWord laws _)

/-- The adjoint crossing of `a U` applied to the nested cup of `a U`: the cup of the first letter around the
adjoint passage of its dual letter past the adjoint crossing of the rest applied to the nested cup of the rest. -/
theorem nest_cup_cons (a : Fin V.pieces) (U : List (Fin V.pieces)) :
    HEq (ocomp laws (oadj laws (nest laws V.pass (a :: U)))
        (V.nestedCup (a :: U)))
      (ocomp laws (otensor laws (oid laws [V.base a])
          (ocomp laws (passWord laws V.pass (R.dual (V.base a)) U)
            (otensor laws (ocomp laws (oadj laws (nest laws V.pass U))
              (V.nestedCup U)) (oid laws [R.dual (V.base a)]))))
        (ocup laws (V.base a))) := by
  have hN := obimod_nest laws V.pass V.obimod_pass U
  have hPW := obimod_passWord laws V.pass V.obimod_pass (R.dual (V.base a)) U
  have hcT := V.obimod_nestedCup U
  set G := ocomp laws (otensor laws (nest laws V.pass U) (oid laws [R.dual (V.base a)])) (oadj laws (passWord laws V.pass (R.dual (V.base a)) U))
    with hGdef
  have hG : R.OBimod laws G := obimod_ocomp (obimod_otensor hN (obimod_oid laws _)) (obimod_oadj laws hPW)
  have hGa : oadj laws G = ocomp laws (passWord laws V.pass (R.dual (V.base a)) U) (otensor laws (oadj laws (nest laws V.pass U))
      (oid laws [R.dual (V.base a)])) := by
    rw [hGdef, oadj_ocomp, oadj_oadj laws _ hPW.1, oadj_otensor laws _ _ hN.2.2 (leftComm_oid laws _), oadj_oid]
  have hGab : R.OBimod laws (oadj laws G) := obimod_oadj laws hG
  have hS : HEq (oadj laws (nest laws V.pass (a :: U))) (otensor laws (oid laws [V.base a]) (oadj laws G)) := by
    refine (heq_oadj (by simp [jflat_cons]) (by simp [nflat_cons]) (heq_ocast _ _ _ :
      HEq (nest laws V.pass (a :: U)) (otensor laws (oid laws [V.base a]) G))).trans ?_
    rw [oadj_otensor laws _ _ (olin_oid _) hG.2.1, oadj_oid]
  have hC : HEq (V.nestedCup (a :: U))
      (ocomp laws (otensor laws (oid laws [V.base a]) (otensor laws
        (V.nestedCup U) (oid laws [R.dual (V.base a)])))
        (ocup laws (V.base a))) := by
    refine (heq_ocast _ _ _).trans ((heq_ocast _ _ _).trans (heq_ocomp rfl (by simp) rfl
      (heq_otensor rfl rfl rfl (by simp [nflat]) HEq.rfl
        (heq_otensor rfl (by simp [nflat]) rfl rfl (heq_ocast _ _ _).symm HEq.rfl)) HEq.rfl))
  refine (heq_ocomp rfl (by simp [nflat, revDual_cons]) (by simp [jflat_cons]) hS hC).trans ?_
  apply heq_of_eq
  rw [ocomp_assoc, ← oid_otensor_ocomp _ _ hGab, hGa, ← ocomp_assoc, ← otensor_ocomp_oid _ _ hcT]

/-- **The neutral counit of the nested cup** (Section 15): the nested cup of `T`, carried to the
juxtaposed word by the adjoint crossing and projected to the neutral range, is the uncut unit state,
`⊗Q nest_U^* cup_T = u₀`. -/
theorem projWord_nest_cup : ∀ U : List (Fin V.pieces),
    ocomp laws (projWord laws V.proj U) (ocomp laws (oadj laws (nest laws V.pass U))
        (V.nestedCup U)) =
      RecordDatum.unitState laws V.proj U
  | [] => by
    show ocomp laws (oid laws []) (ocomp laws (oadj laws (oid laws [])) (oid laws [])) = oid laws []
    rw [oadj_oid, ocomp_oid_right, ocomp_oid_right]
  | a :: U => by
    set Z := ocomp laws (oadj laws (nest laws V.pass U))
      (V.nestedCup U) with hZ
    have ih := projWord_nest_cup U
    have hN := obimod_nest laws V.pass V.obimod_pass U
    have hcT := V.obimod_nestedCup U
    have hZb : R.OBimod laws Z := obimod_ocomp (obimod_oadj laws hN) hcT
    have hP := V.obimod_projWord0 U
    have hQ := V.obimod_proj a
    have hu := V.obimod_neutral (V.unitState_neutral U)
    have hη := obimod_ocup laws (V.base a)
    -- the projection of the dual letter's passage
    have hX : ocomp laws (otensor laws (oid laws [R.dual (V.base a)]) (projWord laws V.proj U))
        (ocomp laws (passWord laws V.pass (R.dual (V.base a)) U) (otensor laws Z (oid laws [R.dual (V.base a)]))) =
        otensor laws (oid laws [R.dual (V.base a)]) (RecordDatum.unitState laws V.proj U) := by
      rw [ocomp_assoc, ← V.pass_natural _ (R.dual (V.base a)) (V.neutral_id U), ← ocomp_assoc, ← otensor_ocomp_oid _ _ hZb, ih,
        V.passWord_state _ (V.unitState_neutral U)]
    have hL := V.nest_cup_cons a U
    -- the unit state of `a U`
    have hU : HEq (RecordDatum.unitState laws V.proj (a :: U))
        (otensor laws (ocomp laws (V.proj a) (ocup laws (V.base a))) (RecordDatum.unitState laws V.proj U)) := by
      refine (heq_ocast _ _ _).trans (heq_otensor rfl rfl rfl rfl ?_ HEq.rfl)
      unfold compress
      rw [V.projWord_single a]
      exact heq_ocomp rfl rfl rfl HEq.rfl ((heq_of_eq (ocomp_oid_right laws (letterUnit laws a))).trans
        (heq_ocast _ _ _))
    set S := ocomp laws (oadj laws (nest laws V.pass (a :: U))) (V.nestedCup (a :: U)) with hSdef
    -- (i) the projection of `a U`, split
    have e1 : (otensor laws (V.proj a) (projWord laws V.proj U) : R.OMap ([V.base a, R.dual (V.base a)] ++ (R.jflat V.base U)) ([V.base a, R.dual (V.base a)] ++ (R.jflat V.base U))) =
        ocomp laws (otensor laws (V.proj a) (oid laws (R.jflat V.base U))) (otensor laws (oid laws [V.base a, R.dual (V.base a)]) (projWord laws V.proj U)) := by
      rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _), ocomp_oid_right,
        ocomp_oid_left laws _ hP.1]
    -- (ii)
    have e2 : HEq (otensor laws (oid laws [V.base a, R.dual (V.base a)]) (projWord laws V.proj U))
        (otensor laws (oid laws [V.base a]) (otensor laws (oid laws [R.dual (V.base a)]) (projWord laws V.proj U))) := by
      exact (heq_otensor (by simp) (by simp) rfl rfl (heq_of_eq (otensor_oid_oid laws [V.base a] [R.dual (V.base a)])).symm HEq.rfl).trans
        (heq_otensor_assoc _ _ _)
    -- (iii)
    have e3 : ocomp laws (otensor laws (oid laws [V.base a]) (otensor laws (oid laws [R.dual (V.base a)]) (projWord laws V.proj U)))
        (ocomp laws (otensor laws (oid laws [V.base a]) (ocomp laws (passWord laws V.pass (R.dual (V.base a)) U)
          (otensor laws Z (oid laws [R.dual (V.base a)])))) (ocup laws (V.base a))) =
        ocomp laws (otensor laws (oid laws [V.base a]) (otensor laws (oid laws [R.dual (V.base a)]) (RecordDatum.unitState laws V.proj U)))
          (ocup laws (V.base a)) := by
      rw [ocomp_assoc, ← oid_otensor_ocomp _ _ (obimod_otensor (obimod_oid laws _) hP), hX]
    -- (iv) `(1_b ⊗ (1_d ⊗ u)) η = η ⊗ u`
    have e4 : HEq (ocomp laws (otensor laws (oid laws [V.base a]) (otensor laws (oid laws [R.dual (V.base a)])
          (RecordDatum.unitState laws V.proj U))) (ocup laws (V.base a)))
        (otensor laws (ocup laws (V.base a)) (RecordDatum.unitState laws V.proj U)) := by
      have e5 : HEq (otensor laws (oid laws [V.base a]) (otensor laws (oid laws [R.dual (V.base a)]) (RecordDatum.unitState laws V.proj U)))
          (otensor laws (oid laws [V.base a, R.dual (V.base a)]) (RecordDatum.unitState laws V.proj U)) := by
        refine (heq_otensor_assoc _ _ _).symm.trans ?_
        rw [otensor_oid_oid]
        exact HEq.rfl
      refine (heq_ocomp rfl (by simp) (by simp) e5
        ((heq_of_eq (otensor_oid_nil laws _ hη.1)).trans (heq_ocast _ _ _)).symm).trans ?_
      refine HEq.trans (heq_of_eq (otensor_ocomp_obimod laws _ _ _ _ hη hu)) ?_
      rw [ocomp_oid_left laws _ hη.1, ocomp_oid_right]
    -- (v)
    have e6 : ocomp laws (otensor laws (V.proj a) (oid laws (R.jflat V.base U)))
        (otensor laws (ocup laws (V.base a)) (RecordDatum.unitState laws V.proj U)) =
        otensor laws (ocomp laws (V.proj a) (ocup laws (V.base a))) (RecordDatum.unitState laws V.proj U) := by
      exact (otensor_ocomp_obimod laws _ _ _ _ hη (obimod_oid laws _)).trans (congrArg (otensor laws _) (ocomp_oid_left laws _ hu.1))
    apply eq_of_heq
    refine (heq_ocomp rfl (by simp [jflat_cons]) (by simp [jflat_cons]) (V.heq_projWord_cons a U) HEq.rfl).trans ?_
    rw [e1]
    refine (heq_of_eq (ocomp_assoc laws _ _ _).symm).trans ?_
    refine (heq_ocomp rfl rfl rfl HEq.rfl
      (heq_ocomp rfl (by simp) (by simp) e2 hL)).trans ?_
    rw [e3]
    refine (heq_ocomp rfl (by simp) rfl HEq.rfl e4).trans ?_
    rw [e6]
    exact hU.symm

/-- **The trace of the action of an actual state is its counit** (Lemma 15.17: the positive endomorphism trace of
a word `T` is the counit of `H_T`): `tr act(x) = tr(u₀^* x)`, from standard bends. -/
theorem trace_act (snake : R.Snake) (hb : R.StandardBends) {U : List (Fin V.pieces)}
    (x : R.OMap [] (R.jflat V.base U)) (hx : x ∈ V.actual [] U) :
    Matrix.trace (atUnit (R.regAlgebra laws) (RecordDatum.act laws V.pass U x)) =
      Matrix.trace (atUnit (R.regAlgebra laws) (ocomp laws (oadj laws (RecordDatum.unitState laws V.proj U)) x)) := by
  have hxb := V.obimod_actual hx
  have hN := obimod_nest laws V.pass V.obimod_pass U
  have hPx : ocomp laws (projWord laws V.proj U) x = x := by
    have h1 := V.actual_proj [] U x hx
    change ocomp laws (projWord laws V.proj U) (ocomp laws x (oid laws [])) = x at h1
    rwa [ocomp_oid_right] at h1
  have e : ocomp laws (oadj laws (RecordDatum.unitState laws V.proj U)) x =
      ocomp laws (oadj laws (V.nestedCup U)) (ocomp laws (nest laws V.pass U) x) := by
    rw [← V.projWord_nest_cup U, oadj_ocomp, oadj_ocomp, projWord_adj laws V.proj V.obimod_proj V.proj_adj U,
      oadj_oadj laws _ hN.1, ← ocomp_assoc, hPx, ← ocomp_assoc]
  rw [← trace_bendTrace laws snake hb (U.map V.base), bendTrace_eq_unbend, V.unbend_act snake x hxb, e]
  rfl

/-- A map cut by `e` is read by a cut adjoint as by the uncut one. -/
theorem ocut_adj_comp {u v : List (Fin R.letters)} (g : R.OMap v u) (hg : R.OBimod laws g) (w : R.OMap [] v)
    (hw : ocut R V.comp w = w) : ocomp laws (ocut R V.comp g) w = ocomp laws g w := by
  rw [← ocut_ocomp, ← ocomp_ocut_right laws V.comp_central _ _ hg.1 hg.2.1, hw]

/-- The counit of an actual state is read by the cut unit state as by the uncut one. -/
theorem unitState_adj_comp {U : List (Fin V.pieces)} (w : R.OMap [] (R.jflat V.base U)) (hw : w ∈ V.actual [] U) :
    ocomp laws (oadj laws (V.unitState U).1) w =
      ocomp laws (oadj laws (RecordDatum.unitState laws V.proj U)) w := by
  have hu := V.obimod_neutral (V.unitState_neutral U)
  have hua := obimod_oadj laws hu
  have e : oadj laws (V.unitState U).1 = ocut R V.comp (oadj laws (RecordDatum.unitState laws V.proj U)) := by
    rw [V.unitState_val U]
    exact (oadj_ocut laws V.comp_central _ hu.2.1).trans (by rw [V.star_comp])
  rw [e]
  exact V.ocut_adj_comp _ hua w (V.actual_cut [] U w hw)

/-! ### The neutral norms in the fibre -/

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerShared R laws)
open VerificationData (sgn_conj sgn_mul_self_C)

/-- **The inner product of two states in operator coordinates** is the Hilbert–Schmidt product. -/
theorem siteAdj_opCoords_mul {U : List (Fin V.pieces)} (X Y : Matrix (WordIdx V.spin U) (WordIdx V.spin U) ℂ) :
    (Overlap.siteAdj (starRingEnd ℂ) (opCoords U X) * opCoords U Y) () () =
      ∑ r, ∑ c, starRingEnd ℂ (X r c) * Y r c := by
  rw [Matrix.mul_apply, ← (V.siteRC U).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
  change starRingEnd ℂ (opCoords U X (V.mkSite r c) ()) * opCoords U Y (V.mkSite r c) () = _
  simp only [opCoords, Matrix.of_apply, rowOf_mkSite, colOf_mkSite, map_mul, sgn_conj]
  rw [mul_mul_mul_comm, sgn_mul_self_C, one_mul]

/-- The unit state is the identity operator in operator coordinates. -/
theorem opCoords_one (U : List (Fin V.pieces)) : opCoords U (1 : Matrix (WordIdx V.spin U) (WordIdx V.spin U) ℂ) =
    V.stateDiag U := by
  ext y u
  obtain ⟨⟨r, c⟩, rfl⟩ : ∃ rc, (V.siteRC U).symm rc = y := ⟨V.siteRC U y, Equiv.symm_apply_apply _ _⟩
  change opCoords U 1 (V.mkSite r c) u = V.stateDiag U (V.mkSite r c) u
  simp only [opCoords, stateDiag, Matrix.of_apply, rowOf_mkSite, colOf_mkSite, Matrix.one_apply]
  by_cases h : r = c
  · subst h
    simp [signExp_mkSite_diag, Overlap.sgn]
  · simp [h]

end VerShared

namespace VerificationData
open VerShared (exists_opCoords opCoords opCoords_one)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

/-- **The reflection has the norm of the state** (in the fibre: `tr(X X^*) = tr(X^* X)`). -/
theorem reflect_norm {U : List (Fin V.pieces)} (p : V.NMor [] U) :
    (V.reflect p).adj.comp (V.reflect p) = p.adj.comp p := by
  obtain ⟨X, hX⟩ := exists_opCoords p.ω
  apply NMor.ω_injective
  rw [NMor.ω_comp, NMor.ω_comp, NMor.ω_adj, NMor.ω_adj, V.ω_reflect p X hX, hX]
  ext ⟨⟩ ⟨⟩
  rw [V.siteAdj_opCoords_mul, V.siteAdj_opCoords_mul, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun r _ => ?_
  simp only [conjTranspose_apply, RCLike.star_def, Complex.conj_conj]
  ring

/-- **The unit state paired with `p p♯` is the norm of `p`** (in the fibre: `tr(X X^*)`). -/
theorem unit_wordProd_reflect {U : List (Fin V.pieces)} (p : V.NMor [] U) :
    (V.unitState U).adj.comp (V.wordProd p (V.reflect p)) = p.adj.comp p := by
  by_cases hU : V.LiveWord U
  swap
  · apply NMor.ω_injective
    rw [NMor.ω_comp, NMor.ω_comp, (V.wordProd p (V.reflect p)).ω_eq_zero_of_not_liveWord_tgt hU,
      p.ω_eq_zero_of_not_liveWord_tgt hU, Matrix.mul_zero, Matrix.mul_zero]
  obtain ⟨X, hX⟩ := exists_opCoords p.ω
  apply NMor.ω_injective
  have hw : (V.wordProd p (V.reflect p)).ω = opCoords U (X * Xᴴ) := by
    rw [wordProd, NMor.ω_comp, NMor.ω_tensor, V.ω_reflect p X hX, hX, opCoords_mul U hU]
  rw [NMor.ω_comp, NMor.ω_comp, NMor.ω_adj, NMor.ω_adj, hw, V.ω_unitState U hU, ← opCoords_one, hX]
  ext ⟨⟩ ⟨⟩
  rw [V.siteAdj_opCoords_mul, V.siteAdj_opCoords_mul]
  simp only [Matrix.one_apply, apply_ite (starRingEnd ℂ), map_one, map_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.mul_apply, conjTranspose_apply, RCLike.star_def]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
  ring

/-! ### The adjoint of the action -/

/-- **The trace of `act(y₁)^* act(y₂)` is the trace of `y₁^* y₂`** (standard bends). -/
theorem trace_act_adj_act (snake : R.Snake) (hb : R.StandardBends) {U : List (Fin V.pieces)}
    (y₁ y₂ : R.OMap [] (R.jflat V.base U)) (h₁ : y₁ ∈ V.actual [] U) (h₂ : y₂ ∈ V.actual [] U) :
    Matrix.trace (atUnit (R.regAlgebra laws)
        (ocomp laws (oadj laws (RecordDatum.act laws V.pass U y₁)) (RecordDatum.act laws V.pass U y₂))) =
      Matrix.trace (atUnit (R.regAlgebra laws) (ocomp laws (oadj laws y₁) y₂)) := by
  rw [← trace_bendTrace laws snake hb (U.map V.base),
    bendTrace_oadj_ocomp laws _ _ _ (V.obimod_act_state y₁ h₁) (V.obimod_act_state y₂ h₂),
    V.unbend_act snake y₁ (V.obimod_actual h₁), V.unbend_act snake y₂ (V.obimod_actual h₂)]
  congr 2
  have hid : ocomp laws (V.idCut U) y₂ = y₂ := V.idCut_state y₂ h₂
  calc ocomp laws (oadj laws (ocomp laws (nest laws V.pass U) y₁)) (ocomp laws (nest laws V.pass U) y₂)
      = ocomp laws (oadj laws y₁) (ocomp laws (ocomp laws (oadj laws (nest laws V.pass U))
          (ocomp laws (nest laws V.pass U) (V.idCut U))) y₂) := by
        rw [oadj_ocomp, ← ocomp_assoc, ← ocomp_assoc, ← ocomp_assoc, hid]
    _ = ocomp laws (oadj laws y₁) y₂ := by rw [V.nest_isom U, hid]

/-- **The reflection of a state acts by the adjoint** (P4; snake identities and standard bends). -/
theorem act_reflect_eq_oadj (snake : R.Snake) (hb : R.StandardBends) {U : List (Fin V.pieces)}
    (p : V.NMor [] U) :
    RecordDatum.act laws V.pass U (V.reflect p).1 = oadj laws (RecordDatum.act laws V.pass U p.1) := by
  set a := RecordDatum.act laws V.pass U p.1
  set b := RecordDatum.act laws V.pass U (V.reflect p).1
  set A := atUnit (R.regAlgebra laws) a
  set B := atUnit (R.regAlgebra laws) b
  set s := Matrix.trace (atUnit (R.regAlgebra laws) (ocomp laws (oadj laws p.1) p.1))
  have hp := p.2
  have hr := (V.reflect p).2
  have hcomp : ∀ {u v w : List (Fin R.letters)} (g : R.OMap v w) (f : R.OMap u v),
      atUnit (R.regAlgebra laws) (ocomp laws g f) = atUnit (R.regAlgebra laws) g * atUnit (R.regAlgebra laws) f :=
    fun g f => atUnit_compNode _ g f
  -- the four traces
  have t1 : Matrix.trace (R.adj B * B) = s := by
    rw [← atUnit_oadj, ← hcomp, V.trace_act_adj_act snake hb _ _ hr hr]
    exact congrArg (fun f => Matrix.trace (atUnit (R.regAlgebra laws) f)) (congrArg Subtype.val (V.reflect_norm p))
  have t4 : Matrix.trace (A * R.adj A) = s := by
    rw [Matrix.trace_mul_comm, ← atUnit_oadj, ← hcomp, V.trace_act_adj_act snake hb _ _ hp hp]
    rfl
  have t3 : Matrix.trace (A * B) = s := by
    rw [← hcomp]
    have e1 : ocomp laws a b = RecordDatum.act laws V.pass U (V.wordProd p (V.reflect p)).1 :=
      (V.actMul snake U p (V.reflect p)).symm
    have hw := (V.wordProd p (V.reflect p)).2
    rw [e1, V.trace_act snake hb _ hw, ← V.unitState_adj_comp _ hw]
    exact congrArg (fun f => Matrix.trace (atUnit (R.regAlgebra laws) f))
      (congrArg Subtype.val (V.unit_wordProd_reflect p))
  have hs : R.conj s = s := by
    change R.conj (Matrix.trace (atUnit (R.regAlgebra laws) (ocomp laws (oadj laws p.1) p.1))) = _
    rw [← trace_adj, hcomp, atUnit_oadj, adj_mul, R.adj_adj laws, show s = Matrix.trace (atUnit (R.regAlgebra laws)
      (ocomp laws (oadj laws p.1) p.1)) from rfl, hcomp, atUnit_oadj]
  have t2 : Matrix.trace (R.adj B * R.adj A) = s := by
    rw [← adj_mul, trace_adj, t3, hs]
  -- positivity
  have hM : B - R.adj A = 0 := by
    apply eq_zero_of_trace_adj_mul_self laws
    rw [adj_sub, R.adj_adj laws, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub,
      Matrix.trace_sub, Matrix.trace_sub, t1, t2, t3, t4]
    ring
  have hB : R.LeftLinear b := (V.obimod_act_state _ hr).1
  rw [R.eq_leftExtend_atUnit laws hB, R.eq_leftExtend_atUnit laws (leftLinear_oadj laws a), atUnit_oadj]
  exact congrArg _ (sub_eq_zero.mp hM)

/-- **(P4) A state whose fibre operator is the conjugate transpose acts by the adjoint**, from the snake
identities and standard bends. -/
theorem actAdj (snake : R.Snake) (hb : R.StandardBends) : V.ActAdj := by
  intro U p q X hp hq
  have e : q = V.reflect p := NMor.ω_injective (by rw [hq, V.ω_reflect p X hp])
  subst e
  exact V.act_reflect_eq_oadj snake hb p

end VerificationData

end SymPlGH.Evaluation.Odd.Record
