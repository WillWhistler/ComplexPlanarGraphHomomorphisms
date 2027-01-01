module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import SymPlGH.Evaluation.Odd.Record.LetterCopairTrace

@[expose] public section

attribute [local simp] Function.swap

/-!
# The unit laws of the letter algebra as maps

Lemma 15.17 (the letter algebra is the range of the total-grade-zero projector: on a pair the two grades add to zero,
and reversal with the dual keeps the total grade zero; standard bends, the contractions being ordinary positive
traces; the unit of `H_Y = Y Y^v` is the cup).

Let `Q` be a self-adjoint idempotent bimodule map on `[b, b^v]` whose range is closed under the product as
maps, `Q μ (Q ⊗ Q) = μ (Q ⊗ Q)`, and which is symmetric for the Frobenius form, i.e. leaves the copairing
`c = μ^* η` invariant: `(Q ⊗ 1) c = (1 ⊗ Q) c` (equivalently `ε(Q(x) y) = ε(x Q(y))`, `ε = η^*`). With
`u = Q η`:

* `physMap_unitL`: `μ (u ⊗ Q) = Q`; `physMap_unitR`: `μ (Q ⊗ u) = Q`.

Proof of the left law. Put `P = L_u`. On states the projected cup is a two-sided unit of the range
(`stateMul_unit_left_bimod`), and the reflection fixes `u`, so `P^* = L_{u♯} = P` (`oadj_physLMul`) and
`P P = L_{u u} = P`. The range is closed under the product, so `Q P Q = P Q`, hence `P Q = Q P`. The trace of
a map is its closure through the copairing (`trace_copairClosure`); since `μ (L_u ⊗ 1) = L_u μ`,
`tr(P Q) = tr(η^* (u · s))` and `tr Q = tr(η^* s)` with `s = μ (Q ⊗ 1) c`. By the invariance of the
copairing `s = μ (Q ⊗ Q) c` lies in the range, so `u · s = s` and `tr(P Q) = tr Q`. For `D = P Q − Q`,
`D^* D = Q − P Q` has trace zero, so `D = 0` by positivity of the trace.

The state-level laws of the reflection used here follow from the invariance of the copairing
(`physReflect_proj_of_copair`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker ComplexOrder

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {b : Fin R.letters}

include laws in
/-- **Positivity of the trace**: `tr(A^* A) = 0` forces `A = 0`. -/
theorem eq_zero_of_trace_gram {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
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

/-- An opened map whose value at the unit is zero is zero, when left-linear. -/
theorem eq_zero_of_atUnit {u v : List (Fin R.letters)} {f : R.OMap u v} (hf : R.LeftLinear f)
    (h : atUnit (R.regAlgebra laws) f = 0) : f = 0 := by
  rw [R.eq_leftExtend_atUnit laws hf, h]
  ext p q
  simp [leftExtend]

variable (Q : R.OMap [b, R.dual b] [b, R.dual b])

/-! ### The state-level laws for bimodule states -/

/-- The projected cup is a right unit of the range on bimodule states (`stateMul_unit_right` with the
closure hypotheses on bimodule states only). -/
theorem stateMul_unit_right_bimod (snake : R.Snake) (hb : R.StandardBends) (hQb : R.OBimod laws Q)
    (hQi : ocomp laws Q Q = Q) (hQa : oadj laws Q = Q)
    (hmul : ∀ x y : R.OMap [] [b, R.dual b], R.OBimod laws x → R.OBimod laws y → ocomp laws Q x = x →
      ocomp laws Q y = y → ocomp laws Q (stateMul laws b x y) = stateMul laws b x y)
    (hrefl : ∀ y : R.OMap [] [b, R.dual b], R.OBimod laws y →
      ocomp laws Q (physReflect laws b y) = physReflect laws b (ocomp laws Q y))
    (c : R.OMap [] [b, R.dual b]) (hc : R.OBimod laws c) (hQc : ocomp laws Q c = c) :
    stateMul laws b c (ocomp laws Q (ocup laws b)) = c := by
  set u := ocomp laws Q (ocup laws b) with hu
  have hub : R.OBimod laws u := obimod_ocomp hQb (obimod_ocup laws b)
  have hQu : ocomp laws Q u = u := by rw [hu, ocomp_assoc, hQi]
  have hcs : ocomp laws Q (physReflect laws b c) = physReflect laws b c := by rw [hrefl c hc, hQc]
  have hcsb := obimod_physReflect hc
  have key : ∀ d : R.OMap [] [b, R.dual b], R.OBimod laws d → ocomp laws Q d = d →
      ocomp laws (oadj laws d) (stateMul laws b c u) = ocomp laws (oadj laws d) c := by
    intro d hd hQd
    have hpd : ocomp laws Q (stateMul laws b (physReflect laws b c) d) = stateMul laws b (physReflect laws b c) d :=
      hmul _ _ hcsb hd hcs hQd
    calc ocomp laws (oadj laws d) (stateMul laws b c u)
        = ocomp laws (oadj laws (stateMul laws b (physReflect laws b c) d)) u :=
          inner_mul_left_reflect snake hb hub hc hd
      _ = ocomp laws (oadj laws (ocomp laws Q (stateMul laws b (physReflect laws b c) d))) (ocup laws b) := by
          rw [hu, oadj_ocomp laws Q (stateMul laws b (physReflect laws b c) d), hQa, ocomp_assoc]
      _ = ocomp laws (oadj laws (stateMul laws b (physReflect laws b c) d)) (ocup laws b) := by rw [hpd]
      _ = ocomp laws (oadj laws d) (stateMul laws b c (ocup laws b)) :=
          (inner_mul_left_reflect snake hb (obimod_ocup laws b) hc hd).symm
      _ = ocomp laws (oadj laws d) c := by rw [stateMul_cup_right snake c hc]
  set w := stateMul laws b c u + (-1 : L.K) • c with hw
  have hwb : R.OBimod laws w := obimod_add (obimod_stateMul hc hub) (obimod_smul (-1) hc)
  have hQw : ocomp laws Q w = w := by
    rw [hw, ocomp_add_right, ocomp_smul_right, hQc, hmul c u hc hub hQc hQu]
  have h0 : ocomp laws (oadj laws w) w = 0 := by
    conv_lhs => rw [hw]
    rw [ocomp_add_right, ocomp_smul_right, key w hwb hQw, neg_one_smul, add_neg_cancel]
  have := eq_zero_of_inner_self hwb.1 h0
  rw [hw, add_eq_zero_iff_eq_neg, neg_one_smul, neg_neg] at this
  exact this

/-- The projected cup is a left unit of the range on bimodule states. -/
theorem stateMul_unit_left_bimod (snake : R.Snake) (hb : R.StandardBends) (hQb : R.OBimod laws Q)
    (hQi : ocomp laws Q Q = Q) (hQa : oadj laws Q = Q)
    (hmul : ∀ x y : R.OMap [] [b, R.dual b], R.OBimod laws x → R.OBimod laws y → ocomp laws Q x = x →
      ocomp laws Q y = y → ocomp laws Q (stateMul laws b x y) = stateMul laws b x y)
    (hrefl : ∀ y : R.OMap [] [b, R.dual b], R.OBimod laws y →
      ocomp laws Q (physReflect laws b y) = physReflect laws b (ocomp laws Q y))
    (c : R.OMap [] [b, R.dual b]) (hc : R.OBimod laws c) (hQc : ocomp laws Q c = c) :
    stateMul laws b (ocomp laws Q (ocup laws b)) c = c := by
  have hub : R.OBimod laws (ocomp laws Q (ocup laws b)) := obimod_ocomp hQb (obimod_ocup laws b)
  have hus : physReflect laws b (ocomp laws Q (ocup laws b)) = ocomp laws Q (ocup laws b) := by
    rw [← hrefl _ (obimod_ocup laws b), physReflect_cup snake]
  have hcs : ocomp laws Q (physReflect laws b c) = physReflect laws b c := by rw [hrefl c hc, hQc]
  have hcsb := obimod_physReflect hc
  calc stateMul laws b (ocomp laws Q (ocup laws b)) c
      = physReflect laws b (physReflect laws b (stateMul laws b (ocomp laws Q (ocup laws b)) c)) :=
        (physReflect_physReflect snake hb (obimod_stateMul hub hc)).symm
    _ = physReflect laws b (stateMul laws b (physReflect laws b c) (ocomp laws Q (ocup laws b))) := by
        rw [physReflect_stateMul snake hb hub hc, hus]
    _ = physReflect laws b (physReflect laws b c) := by
        rw [stateMul_unit_right_bimod Q snake hb hQb hQi hQa hmul hrefl _ hcsb hcs]
    _ = c := physReflect_physReflect snake hb hc

/-! ### The laws of the projection on states from its laws as maps -/

/-- The range is closed under the product of bimodule states when it is closed as maps. -/
theorem stateMul_proj_of_map (hQb : R.OBimod laws Q)
    (hmulMap : ocomp laws Q (ocomp laws (physMul laws b) (otensor laws Q Q)) =
      ocomp laws (physMul laws b) (otensor laws Q Q))
    (x y : R.OMap [] [b, R.dual b]) (hx : R.OBimod laws x) (_hy : R.OBimod laws y) (hQx : ocomp laws Q x = x)
    (hQy : ocomp laws Q y = y) : ocomp laws Q (stateMul laws b x y) = stateMul laws b x y := by
  have e : otensor laws x y = ocomp laws (otensor laws Q Q) (otensor laws x y) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ hx hQb, hQx, hQy]
  unfold stateMul
  rw [e, ocomp_assoc laws (physMul laws b), ocomp_assoc laws Q, hmulMap]

/-- **The invariance of the copairing gives the reflection law on bimodule states**:
`Q y♯ = (Q y)♯`. -/
theorem physReflect_proj_of_copair (hQb : R.OBimod laws Q) (hQa : oadj laws Q = Q)
    (hci : ocomp laws (otensor laws Q (oid laws [b, R.dual b])) (physCopair laws b) =
      ocomp laws (otensor laws (oid laws [b, R.dual b]) Q) (physCopair laws b))
    (y : R.OMap [] [b, R.dual b]) (hy : R.OBimod laws y) :
    ocomp laws Q (physReflect laws b y) = physReflect laws b (ocomp laws Q y) := by
  have hyd := obimod_oadj laws hy
  have e1 : ocomp laws Q (otensor laws (oadj laws y) (oid laws [b, R.dual b])) =
      ocomp laws (otensor laws (oadj laws y) (oid laws [b, R.dual b]))
        (otensor laws (oid laws [b, R.dual b]) Q) := by
    have a1 := oid_otensor_comp_otensor_oid (laws := laws) (oadj laws y) Q hyd hQb
    rw [oid_nil_otensor laws _ hQb.1] at a1
    rw [a1, otensor_oid_comp_oid_otensor _ _ hQb.1]
  unfold physReflect
  rw [show ocomp laws (oadj laws (physMul laws b)) (ocup laws b) = physCopair laws b from rfl, ocomp_assoc, e1, ← ocomp_assoc, ← hci, ocomp_assoc, ← otensor_ocomp_oid _ _ hQb, oadj_ocomp, hQa]

/-! ### The left unit law -/

/-- **Left multiplication by the projected cup is the identity on the range** (Lemmas 15.17 and 15.16):
for a self-adjoint idempotent bimodule projection `Q` of `[b, b^v]` closed under the product and leaving the
copairing invariant, `P = L_{Q η}` satisfies `P Q = Q`, `Q P = Q` and `P^* = P`. -/
theorem physLMul_proj (snake : R.Snake) (hb : R.StandardBends) (hQb : R.OBimod laws Q)
    (hQi : ocomp laws Q Q = Q) (hQa : oadj laws Q = Q)
    (hmulMap : ocomp laws Q (ocomp laws (physMul laws b) (otensor laws Q Q)) =
      ocomp laws (physMul laws b) (otensor laws Q Q))
    (hci : ocomp laws (otensor laws Q (oid laws [b, R.dual b])) (physCopair laws b) =
      ocomp laws (otensor laws (oid laws [b, R.dual b]) Q) (physCopair laws b)) :
    ocomp laws (physLMul laws b (ocomp laws Q (ocup laws b))) Q = Q ∧
      ocomp laws Q (physLMul laws b (ocomp laws Q (ocup laws b))) = Q ∧
      oadj laws (physLMul laws b (ocomp laws Q (ocup laws b))) = physLMul laws b (ocomp laws Q (ocup laws b)) := by
  have hμ := obimod_physMul laws b
  have hη := obimod_ocup laws b
  have hc : R.OBimod laws (physCopair laws b) := obimod_physCopair
  have hmul := stateMul_proj_of_map Q hQb hmulMap
  have hrefl := physReflect_proj_of_copair Q hQb hQa hci
  set u := ocomp laws Q (ocup laws b) with hu
  have hub : R.OBimod laws u := obimod_ocomp hQb hη
  have hQu : ocomp laws Q u = u := by rw [hu, ocomp_assoc, hQi]
  set P := physLMul laws b u with hP
  have hPb : R.OBimod laws P := obimod_physLMul hub
  -- `P` is a self-adjoint idempotent
  have huu : stateMul laws b u u = u := stateMul_unit_left_bimod Q snake hb hQb hQi hQa hmul hrefl u hub hQu
  have hus : physReflect laws b u = u := by rw [hu, ← hrefl _ hη, physReflect_cup snake]
  have hPa : oadj laws P = P := by rw [hP, oadj_physLMul snake hub, hus]
  have hPP : ocomp laws P P = P := by rw [hP, physLMul_comp hub hub, huu]
  -- `P Q = μ (u ⊗ Q) = μ (Q ⊗ Q)(η ⊗ 1)`
  have hPQ : ocomp laws P Q = ocomp laws (physMul laws b) (otensor laws u Q) := by
    rw [hP, physLMul, ← ocomp_assoc]
    congr 1
    have a1 := otensor_oid_comp_oid_otensor (laws := laws) u Q hQb.1
    rw [oid_nil_otensor laws _ hQb.1] at a1
    exact a1
  have hPQ2 : ocomp laws (physMul laws b) (otensor laws u Q) =
      ocomp laws (ocomp laws (physMul laws b) (otensor laws Q Q))
        (otensor laws (ocup laws b) (oid laws [b, R.dual b])) := by
    rw [← ocomp_assoc, otensor_ocomp_obimod laws _ _ _ _ hη hQb, ocomp_oid_right]
  have hQPQ : ocomp laws Q (ocomp laws P Q) = ocomp laws P Q := by
    rw [hPQ, hPQ2, ocomp_assoc laws Q, hmulMap]
  have hQP : ocomp laws Q P = ocomp laws P Q := by
    have h := congrArg (oadj laws) hQPQ
    rw [oadj_ocomp, oadj_ocomp, hQa, hPa, ← ocomp_assoc] at h
    rw [← h, hQPQ]
  -- the traces of `P Q` and `Q` agree
  set s := ocomp laws (physMul laws b) (ocomp laws (otensor laws Q (oid laws [b, R.dual b])) (physCopair laws b))
    with hs
  have hsb : R.OBimod laws s := obimod_ocomp hμ (obimod_ocomp (obimod_otensor hQb (obimod_oid laws _)) hc)
  have hQs : ocomp laws Q s = s := by
    have hQQ : ocomp laws (otensor laws Q (oid laws [b, R.dual b])) (otensor laws Q (oid laws [b, R.dual b])) =
        otensor laws Q (oid laws [b, R.dual b]) := by
      rw [← otensor_ocomp_oid _ _ hQb, hQi]
    have e : ocomp laws (otensor laws Q (oid laws [b, R.dual b])) (physCopair laws b) =
        ocomp laws (otensor laws Q Q) (physCopair laws b) := by
      calc ocomp laws (otensor laws Q (oid laws [b, R.dual b])) (physCopair laws b)
          = ocomp laws (ocomp laws (otensor laws Q (oid laws [b, R.dual b]))
              (otensor laws Q (oid laws [b, R.dual b]))) (physCopair laws b) := by rw [hQQ]
        _ = ocomp laws (otensor laws Q (oid laws [b, R.dual b]))
              (ocomp laws (otensor laws Q (oid laws [b, R.dual b])) (physCopair laws b)) :=
            (ocomp_assoc laws _ _ _).symm
        _ = ocomp laws (otensor laws Q (oid laws [b, R.dual b]))
              (ocomp laws (otensor laws (oid laws [b, R.dual b]) Q) (physCopair laws b)) := by rw [hci]
        _ = ocomp laws (ocomp laws (otensor laws Q (oid laws [b, R.dual b]))
              (otensor laws (oid laws [b, R.dual b]) Q)) (physCopair laws b) := ocomp_assoc laws _ _ _
        _ = ocomp laws (otensor laws Q Q) (physCopair laws b) := by
            rw [otensor_oid_comp_oid_otensor (laws := laws) Q Q hQb.1]
    rw [hs, e, ocomp_assoc laws (physMul laws b), ocomp_assoc laws Q, hmulMap]
  have hus' : stateMul laws b u s = s := stateMul_unit_left_bimod Q snake hb hQb hQi hQa hmul hrefl s hsb hQs
  have hcd : oadj laws (physCopair laws b) = ocomp laws (oadj laws (ocup laws b)) (physMul laws b) := by
    rw [physCopair, oadj_ocomp, oadj_oadj laws _ hμ.1]
  have hclos : ∀ X : R.OMap [b, R.dual b] [b, R.dual b],
      ocomp laws (oadj laws (physCopair laws b))
        (ocomp laws (otensor laws X (oid laws [b, R.dual b])) (physCopair laws b)) =
      ocomp laws (oadj laws (ocup laws b))
        (ocomp laws (physMul laws b) (ocomp laws (otensor laws X (oid laws [b, R.dual b])) (physCopair laws b))) := by
    intro X
    rw [hcd, ← ocomp_assoc]
  have hPs : ocomp laws P s = stateMul laws b u s := by
    rw [hP, physLMul, ← ocomp_assoc]
    congr 1
    have a1 := otensor_oid_comp_oid_otensor (laws := laws) u s hsb.1
    rw [oid_nil_otensor laws _ hsb.1] at a1
    exact a1
  have hclosPQ : ocomp laws (physMul laws b)
      (ocomp laws (otensor laws (ocomp laws P Q) (oid laws [b, R.dual b])) (physCopair laws b)) =
      stateMul laws b u s := by
    rw [otensor_ocomp_oid _ _ hQb, ← ocomp_assoc, ocomp_assoc laws (physMul laws b),
      physMul_physLMul_otensor hub, ← ocomp_assoc, ← hs, hPs]
  have htr : Matrix.trace (atUnit (R.regAlgebra laws) (ocomp laws P Q)) =
      Matrix.trace (atUnit (R.regAlgebra laws) Q) := by
    rw [← trace_copairClosure laws b snake hb (ocomp laws P Q), ← trace_copairClosure laws b snake hb Q,
      hclos, hclos, hclosPQ, hus']
  -- `D = P Q − Q` has `D^* D = Q − P Q`
  set D := ocomp laws P Q + (-1 : L.K) • Q with hD
  have hDb : R.OBimod laws D := obimod_add (obimod_ocomp hPb hQb) (obimod_smul (-1) hQb)
  have hDa : oadj laws D = ocomp laws P Q + (-1 : L.K) • Q := by
    rw [hD, oadj_add, oadj_smul, oadj_ocomp, hQa, hPa, hQP, map_neg, map_one]
  have hPQPQ : ocomp laws (ocomp laws P Q) (ocomp laws P Q) = ocomp laws P Q := by
    rw [← ocomp_assoc, hQPQ, ocomp_assoc, hPP]
  have hPQQ : ocomp laws (ocomp laws P Q) Q = ocomp laws P Q := by rw [← ocomp_assoc, hQi]
  have hQPQ' : ocomp laws Q (ocomp laws P Q) = ocomp laws P Q := hQPQ
  have hDD : ocomp laws (oadj laws D) D = Q + (-1 : L.K) • ocomp laws P Q := by
    rw [hDa, hD, ocomp_add_left, ocomp_add_right, ocomp_add_right, ocomp_smul_left, ocomp_smul_left,
      ocomp_smul_right, ocomp_smul_right, hPQPQ, hPQQ, hQPQ', hQi]
    module
  have h0 : Matrix.trace (R.adj (atUnit (R.regAlgebra laws) D) * atUnit (R.regAlgebra laws) D) = 0 := by
    rw [← atUnit_oadj, ← atUnit_compNode]
    change Matrix.trace (atUnit (R.regAlgebra laws) (ocomp laws (oadj laws D) D)) = 0
    rw [hDD, atUnit_add, atUnit_smul, Matrix.trace_add, Matrix.trace_smul, htr]
    simp
  have hD0 : D = 0 := eq_zero_of_atUnit hDb.1 (eq_zero_of_trace_gram (laws := laws) _ h0)
  rw [hD, add_eq_zero_iff_eq_neg, neg_one_smul, neg_neg] at hD0
  exact ⟨hD0, hQP.trans hD0, hPa⟩

variable {Q} in
/-- `L_u Q = μ (u ⊗ Q)`. -/
theorem physLMul_comp_eq (hQb : R.OBimod laws Q) (u : R.OMap [] [b, R.dual b]) :
    ocomp laws (physLMul laws b u) Q = ocomp laws (physMul laws b) (otensor laws u Q) := by
  rw [physLMul, ← ocomp_assoc]
  congr 1
  have a1 := otensor_oid_comp_oid_otensor (laws := laws) u Q hQb.1
  rw [oid_nil_otensor laws _ hQb.1] at a1
  exact a1

/-- **The left unit law of the letter algebra, as maps** (Lemmas 15.17 and 15.16): `μ (Q η ⊗ Q) = Q`. -/
theorem physMap_unitL (snake : R.Snake) (hb : R.StandardBends) (hQb : R.OBimod laws Q)
    (hQi : ocomp laws Q Q = Q) (hQa : oadj laws Q = Q)
    (hmulMap : ocomp laws Q (ocomp laws (physMul laws b) (otensor laws Q Q)) =
      ocomp laws (physMul laws b) (otensor laws Q Q))
    (hci : ocomp laws (otensor laws Q (oid laws [b, R.dual b])) (physCopair laws b) =
      ocomp laws (otensor laws (oid laws [b, R.dual b]) Q) (physCopair laws b)) :
    ocomp laws (physMul laws b) (otensor laws (ocomp laws Q (ocup laws b)) Q) = Q := by
  rw [← physLMul_comp_eq hQb]
  exact (physLMul_proj Q snake hb hQb hQi hQa hmulMap hci).1

/-! ### The right unit law -/

variable (laws b) in
/-- **The snake identity of the copairing**: `(ε ⊗ 1)(1 ⊗ c) = 1` with the counit form `ε = η^* μ`. -/
theorem copair_snake (snake : R.Snake) :
    ocomp laws (v := [b, R.dual b, b, R.dual b, b, R.dual b])
      (otensor laws (ocomp laws (oadj laws (ocup laws b)) (physMul laws b)) (oid laws [b, R.dual b]))
      (otensor laws (oid laws [b, R.dual b]) (physCopair laws b)) = oid laws [b, R.dual b] := by
  have hμ := obimod_physMul laws b
  have hη := obimod_ocup laws b
  have e1 := otensor_ocomp_oid (oadj laws (ocup laws b)) (physMul laws b) hμ [b, R.dual b]
  have e2 := oid_otensor_ocomp (oadj laws (physMul laws b)) (ocup laws b) (obimod_oadj laws hμ) [b, R.dual b]
  have e3 : oadj laws (ocomp laws (physMul laws b) (otensor laws (ocup laws b) (oid laws [b, R.dual b]))) =
      ocomp laws (otensor laws (oadj laws (ocup laws b)) (oid laws [b, R.dual b])) (oadj laws (physMul laws b)) := by
    rw [oadj_ocomp, oadj_otensor laws _ _ hη.2.2 (leftComm_oid laws _), oadj_oid]
  have e4 : ocomp laws (otensor laws (oadj laws (ocup laws b)) (oid laws [b, R.dual b]))
      (oadj laws (physMul laws b)) = oid laws [b, R.dual b] := by
    rw [← e3, phys_unitL laws b snake]
    exact oadj_oid _
  rw [physCopair, e1, e2, ← ocomp_assoc, ocomp_assoc laws (otensor laws (physMul laws b) (oid laws [b, R.dual b])),
    phys_frob laws b, ← ocomp_assoc, phys_unitR laws b snake]
  erw [ocomp_oid_right]
  exact e4

/-- **A bimodule map is recovered from its right bend**: `X = (ε ⊗ 1)(1 ⊗ (1 ⊗ X) c)`. -/
theorem eq_of_rightBend (snake : R.Snake) {X : R.OMap [b, R.dual b] [b, R.dual b]} (hX : R.OBimod laws X) :
    X = ocomp laws (v := [b, R.dual b, b, R.dual b, b, R.dual b])
      (otensor laws (ocomp laws (oadj laws (ocup laws b)) (physMul laws b)) (oid laws [b, R.dual b]))
      (otensor laws (oid laws [b, R.dual b])
        (ocomp laws (otensor laws (oid laws [b, R.dual b]) X) (physCopair laws b))) := by
  have hμ := obimod_physMul laws b
  have hε : R.OBimod laws (ocomp laws (oadj laws (ocup laws b)) (physMul laws b)) :=
    obimod_ocomp (obimod_oadj laws (obimod_ocup laws b)) hμ
  set ε := ocomp laws (oadj laws (ocup laws b)) (physMul laws b)
  have k1 : ocomp laws X (otensor laws ε (oid laws [b, R.dual b])) =
      ocomp laws (otensor laws ε (oid laws [b, R.dual b])) (otensor laws (oid laws [b, R.dual b, b, R.dual b]) X) := by
    have a1 := oid_otensor_comp_otensor_oid (laws := laws) ε X hε hX
    rw [oid_nil_otensor laws _ hX.1] at a1
    rw [a1, otensor_oid_comp_oid_otensor _ _ hX.1]
  have k2 : otensor laws (oid laws [b, R.dual b, b, R.dual b]) X =
      otensor laws (oid laws [b, R.dual b]) (otensor laws (oid laws [b, R.dual b]) X) := by
    show otensor laws (oid laws ([b, R.dual b] ++ [b, R.dual b])) X = _
    rw [← otensor_oid_oid laws [b, R.dual b] [b, R.dual b], otensor_assoc]
    rfl
  have k3 := oid_otensor_ocomp (otensor laws (oid laws [b, R.dual b]) X) (physCopair laws b)
    (obimod_otensor (obimod_oid laws _) hX) [b, R.dual b]
  conv_lhs => rw [← ocomp_oid_right laws X, ← copair_snake laws b snake]
  rw [ocomp_assoc, k1, ← ocomp_assoc, k2, ← k3]

/-- `(L_y ⊗ 1) c = μ^* y` for a bimodule state `y`. -/
theorem physLMul_copair (snake : R.Snake) {y : R.OMap [] [b, R.dual b]} (hy : R.OBimod laws y) :
    ocomp laws (otensor laws (physLMul laws b y) (oid laws [b, R.dual b])) (physCopair laws b) =
      ocomp laws (oadj laws (physMul laws b)) y := by
  have hμ := obimod_physMul laws b
  have hη := obimod_ocup laws b
  have k1 := state_otensor_comm y (oadj laws (physMul laws b)) hy (obimod_oadj laws hμ)
  have k2 : ocomp laws (otensor laws (u := []) (v := [b, R.dual b]) y (oid laws [b, R.dual b])) (ocup laws b) =
      otensor laws y (ocup laws b) := by
    have a1 := otensor_oid_comp_oid_otensor (laws := laws) y (ocup laws b) hη.1
    rw [oid_nil_otensor laws _ hη.1] at a1
    exact a1
  rw [physLMul_otensor_oid hy, physCopair, ← ocomp_assoc, ocomp_assoc laws (otensor laws y _), k1,
    ← ocomp_assoc, ocomp_assoc laws (otensor laws (physMul laws b) (oid laws [b, R.dual b])), phys_frob laws b,
    k2]
  have k3 := stateMul_cup_right snake y hy
  unfold stateMul at k3
  rw [← ocomp_assoc laws (oadj laws (physMul laws b)) (physMul laws b), k3]

/-- `(1 ⊗ R_y) c = μ^* y` for a bimodule state `y`. -/
theorem physRMul_copair (snake : R.Snake) {y : R.OMap [] [b, R.dual b]} (hy : R.OBimod laws y) :
    ocomp laws (otensor laws (oid laws [b, R.dual b]) (physRMul laws b y)) (physCopair laws b) =
      ocomp laws (oadj laws (physMul laws b)) y := by
  have hμ := obimod_physMul laws b
  have hη := obimod_ocup laws b
  have hc : R.OBimod laws (physCopair laws b) := obimod_physCopair
  have k1 := oid_otensor_ocomp (physMul laws b) (otensor laws (oid laws [b, R.dual b]) y) hμ [b, R.dual b]
  have k2 : otensor laws (oid laws [b, R.dual b]) (otensor laws (oid laws [b, R.dual b]) y) =
      otensor laws (oid laws [b, R.dual b, b, R.dual b]) y := by
    show _ = otensor laws (oid laws ([b, R.dual b] ++ [b, R.dual b])) y
    rw [← otensor_oid_oid laws [b, R.dual b] [b, R.dual b], otensor_assoc]
    rfl
  have k3 : ocomp laws (otensor laws (oid laws [b, R.dual b, b, R.dual b]) y) (physCopair laws b) =
      ocomp laws (otensor laws (physCopair laws b) (oid laws [b, R.dual b])) y := by
    have a2 := oid_otensor_comp_otensor_oid (laws := laws) (physCopair laws b) y hc hy
    have hnil : otensor laws (physCopair laws b) (oid laws []) = physCopair laws b := by
      rw [otensor_oid_nil laws _ hc.1]
      rfl
    rw [hnil] at a2
    have a1 := otensor_oid_comp_oid_otensor (laws := laws) (physCopair laws b) y hy.1
    rw [oid_nil_otensor laws _ hy.1] at a1
    exact a2.trans a1.symm
  have k4 := otensor_ocomp_oid (oadj laws (physMul laws b)) (ocup laws b) hη [b, R.dual b]
  unfold physRMul
  rw [k1, k2, ← ocomp_assoc, k3, ocomp_assoc, physCopair, k4, ocomp_assoc laws (otensor laws (oid laws _) _),
    phys_frobLeft laws b, ← ocomp_assoc laws (oadj laws (physMul laws b)) (physMul laws b),
    phys_unitL laws b snake]
  erw [ocomp_oid_right]

variable {Q} in
/-- `R_u Q = μ (Q ⊗ u)`. -/
theorem physRMul_comp_eq (hQb : R.OBimod laws Q) {u : R.OMap [] [b, R.dual b]} (hu : R.OBimod laws u) :
    ocomp laws (physRMul laws b u) Q = ocomp laws (physMul laws b) (otensor laws Q u) := by
  rw [physRMul, ← ocomp_assoc]
  congr 1
  have a2 := oid_otensor_comp_otensor_oid (laws := laws) Q u hQb hu
  have hnil : otensor laws Q (oid laws []) = Q := by
    rw [otensor_oid_nil laws _ hQb.1]
    rfl
  rw [hnil] at a2
  exact a2

/-- **The right unit law of the letter algebra, as maps** (Lemmas 15.17 and 15.16): `μ (Q ⊗ Q η) = Q`. -/
theorem physMap_unitR (snake : R.Snake) (hb : R.StandardBends) (hQb : R.OBimod laws Q)
    (hQi : ocomp laws Q Q = Q) (hQa : oadj laws Q = Q)
    (hmulMap : ocomp laws Q (ocomp laws (physMul laws b) (otensor laws Q Q)) =
      ocomp laws (physMul laws b) (otensor laws Q Q))
    (hci : ocomp laws (otensor laws Q (oid laws [b, R.dual b])) (physCopair laws b) =
      ocomp laws (otensor laws (oid laws [b, R.dual b]) Q) (physCopair laws b)) :
    ocomp laws (physMul laws b) (otensor laws Q (ocomp laws Q (ocup laws b))) = Q := by
  obtain ⟨_, hQP, _⟩ := physLMul_proj Q snake hb hQb hQi hQa hmulMap hci
  set u := ocomp laws Q (ocup laws b) with hu
  have hub : R.OBimod laws u := obimod_ocomp hQb (obimod_ocup laws b)
  set P := physLMul laws b u
  have hPb : R.OBimod laws P := obimod_physLMul hub
  set P' := physRMul laws b u
  have hP'b : R.OBimod laws P' := obimod_physRMul hub
  have hP'Qb : R.OBimod laws (ocomp laws P' Q) := obimod_ocomp hP'b hQb
  -- the right bends of `P' Q` and `Q` agree
  have hbend : ocomp laws (otensor laws (oid laws [b, R.dual b]) (ocomp laws P' Q)) (physCopair laws b) =
      ocomp laws (otensor laws (oid laws [b, R.dual b]) Q) (physCopair laws b) := by
    have e1 : ocomp laws (otensor laws (oid laws [b, R.dual b]) P') (otensor laws Q (oid laws [b, R.dual b])) =
        ocomp laws (otensor laws Q (oid laws [b, R.dual b])) (otensor laws (oid laws [b, R.dual b]) P') := by
      rw [oid_otensor_comp_otensor_oid _ _ hQb hP'b, otensor_oid_comp_oid_otensor _ _ hP'b.1]
    have e2 : otensor laws (ocomp laws Q P) (oid laws [b, R.dual b]) =
        ocomp laws (otensor laws Q (oid laws [b, R.dual b])) (otensor laws P (oid laws [b, R.dual b])) :=
      otensor_ocomp_oid _ _ hPb _
    rw [oid_otensor_ocomp _ _ hP'b, ← ocomp_assoc, ← hci, ocomp_assoc, e1, ← ocomp_assoc,
      physRMul_copair snake hub, ← physLMul_copair snake hub, ocomp_assoc, ← e2, hQP, hci]
  have h := (eq_of_rightBend snake hP'Qb).trans ((congrArg _ (congrArg _ hbend)).trans (eq_of_rightBend snake hQb).symm)
  rw [← physRMul_comp_eq hQb hub]
  exact h

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
