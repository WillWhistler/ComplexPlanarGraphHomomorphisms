module

public import SymPlGH.Evaluation.Odd.Record.LetterAdjoint
public import SymPlGH.Evaluation.Odd.Record.VerificationLinear
public import SymPlGH.Evaluation.Odd.Record.VerificationComponent

@[expose] public section

attribute [local simp] Function.swap

/-!
# The projected cup is the unit of the range of a reflection-closed projection

Lemma 15.17 (the letter algebra is the range of the grade projection, and reversal with the dual keeps the total grade
zero; the unit of `H_Y = Y Y^v` is the cup).

Let `Q` be a self-adjoint idempotent bimodule map on `[b, b^v]` whose range is closed under the product
`x · y = μ (x ⊗ y)` and under the reflection `y ↦ y♯` (`Q y♯ = (Q y)♯`). For the states `B` in the range of
`Q` and `u = Q η`:

* `stateMul_unit_right`: `c · u = c` for `c ∈ B`. For `d ∈ B`, `⟨d, c · u⟩ = ⟨c♯ · d, u⟩` (left multiplication
  has the reflection as adjoint, `inner_mul_left_reflect`) `= ⟨Q (c♯ · d), η⟩ = ⟨c♯ · d, η⟩ = ⟨d, c · η⟩ =
  ⟨d, c⟩`; so `w = c · u − c` lies in `B` and is orthogonal to `B`, and `⟨w, w⟩ = 0` gives `w = 0`
  (`eq_zero_of_inner_self`).
* `stateMul_unit_left`: `u · c = c`, from the right unit law through the reflection, which is an involution
  (`physReflect_physReflect`), reverses products (`physReflect_stateMul`, by nondegeneracy `eq_of_inner` and the
  pairing `⟨z, w♯⟩ = (η^* (w · z))^*`, `inner_physReflect`) and fixes the unit (`physReflect_cup`, hence
  `u♯ = u`): `u · c = ((u · c)♯)♯ = (c♯ · u)♯ = c♯♯ = c`.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws) (b : Fin R.letters)

/-- The product of two states of the letter algebra. -/
abbrev stateMul (x y : R.OMap [] [b, R.dual b]) : R.OMap [] [b, R.dual b] :=
  ocomp laws (physMul laws b) (otensor laws x y)

variable {laws b}

/-- **Positivity of states**: `x^* x = 0` forces `x = 0`. -/
theorem eq_zero_of_inner_self {u : List (Fin R.letters)} {x : R.OMap [] u} (hx : R.LeftLinear x)
    (h : ocomp laws (oadj laws x) x = 0) : x = 0 := by
  have h1 : R.adj (atUnit (R.regAlgebra laws) x) * atUnit (R.regAlgebra laws) x = 0 := by
    have := congrArg (atUnit (R.regAlgebra laws)) h
    rw [ocomp, atUnit_compNode, atUnit_oadj] at this
    rw [this]
    ext p q
    simp [atUnit]
  have h2 := adj_mul_self_eq_zero laws h1
  rw [R.eq_leftExtend_atUnit laws hx, h2]
  ext p q
  simp [leftExtend]

/-- The unit law on states: `c · η = c`. -/
theorem stateMul_cup_right (snake : R.Snake) (c : R.OMap [] [b, R.dual b]) (hc : R.OBimod laws c) :
    stateMul laws b c (ocup laws b) = c := by
  have k := otensor_ocomp_obimod laws (oid laws [b, R.dual b]) (ocup laws b) c (oid laws []) hc
    (obimod_ocup laws b)
  rw [ocomp_oid_left laws _ hc.1, ocomp_oid_right] at k
  unfold stateMul
  rw [← k, ocomp_assoc, phys_unitR laws b snake]
  exact (ocomp_oid_left laws _ (leftLinear_otensor laws c (oid laws []))).trans
    (by rw [otensor_oid_nil laws _ hc.1]; rfl)

/-- The product of two bimodule states of the letter algebra is a bimodule map. -/
theorem obimod_stateMul {x y : R.OMap [] [b, R.dual b]} (hx : R.OBimod laws x) (hy : R.OBimod laws y) :
    R.OBimod laws (stateMul laws b x y) :=
  obimod_ocomp (obimod_physMul laws b) (obimod_otensor hx hy)

variable (Q : R.OMap [b, R.dual b] [b, R.dual b])

/-! ### The reflection: involution, anti-multiplicativity, the unit -/

/-- The unit law on states: `η · c = c`. -/
theorem stateMul_cup_left (snake : R.Snake) (c : R.OMap [] [b, R.dual b]) (hc : R.OBimod laws c) :
    stateMul laws b (ocup laws b) c = c := by
  have k := otensor_ocomp_obimod laws (ocup laws b) (oid laws [b, R.dual b]) (oid laws []) c
    (obimod_oid laws []) (obimod_oid laws _)
  rw [ocomp_oid_right, ocomp_oid_left laws _ hc.1] at k
  unfold stateMul
  rw [← k, ocomp_assoc, phys_unitL laws b snake]
  exact (ocomp_oid_left laws _ (leftLinear_otensor laws (oid laws []) c)).trans
    (by rw [oid_nil_otensor laws _ hc.1])

/-- **The reflection is an involution.** -/
theorem physReflect_physReflect (snake : R.Snake) (hb : R.StandardBends) {x : R.OMap [] [b, R.dual b]}
    (hx : R.OBimod laws x) : physReflect laws b (physReflect laws b x) = x := by
  show ocomp laws (v := [b, R.dual b, b, R.dual b])
      (otensor laws (oadj laws (physReflect laws b x)) (oid laws [b, R.dual b]))
      (ocomp laws (oadj laws (physMul laws b)) (ocup laws b)) = x
  rw [oadj_physReflect hx, counitBend_eq snake hb hx (obimod_ocup laws b)]
  exact stateMul_cup_right snake x hx

/-- **Pairing with a reflection**: `⟨z, w♯⟩ = (η^* (w · z))^*`. -/
theorem inner_physReflect {w z : R.OMap [] [b, R.dual b]} (hw : R.OBimod laws w) (hz : R.OBimod laws z) :
    ocomp laws (oadj laws z) (physReflect laws b w) =
      oadj laws (ocomp laws (oadj laws (ocup laws b)) (stateMul laws b w z)) := by
  have hwd := obimod_oadj laws hw
  have hzd := obimod_oadj laws hz
  have s3 : otensor laws (oadj laws w) (oadj laws z) =
      ocomp laws (oadj laws z) (otensor laws (oadj laws w) (oid laws [b, R.dual b])) := by
    have k := otensor_ocomp_obimod laws (oid laws []) (oadj laws z) (oadj laws w) (oid laws [b, R.dual b])
      hwd hzd
    rw [ocomp_oid_left laws _ hwd.1, ocomp_oid_right, oid_nil_otensor laws _ hzd.1] at k
    exact k.symm
  unfold physReflect stateMul
  rw [ocomp_assoc, ← s3, oadj_ocomp, oadj_ocomp, oadj_oadj laws _ (obimod_ocup laws b).1,
    oadj_otensor laws _ _ hw.2.2 hz.2.1, ocomp_assoc]

/-- **Associativity on states.** -/
theorem stateMul_assoc {x y z : R.OMap [] [b, R.dual b]} (hx : R.OBimod laws x) (hy : R.OBimod laws y)
    (hz : R.OBimod laws z) :
    stateMul laws b (stateMul laws b x y) z = stateMul laws b x (stateMul laws b y z) := by
  have hμ := obimod_physMul laws b
  have k1 : otensor laws (ocomp laws (physMul laws b) (otensor laws x y)) z =
      ocomp laws (otensor laws (physMul laws b) (oid laws [b, R.dual b])) (otensor laws (otensor laws x y) z) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_otensor hx hy) (obimod_oid laws _), ocomp_oid_left laws _ hz.1]
  have k2 : otensor laws x (ocomp laws (physMul laws b) (otensor laws y z)) =
      ocomp laws (otensor laws (oid laws [b, R.dual b]) (physMul laws b)) (otensor laws x (otensor laws y z)) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ hx hμ, ocomp_oid_left laws _ hx.1]
  have k3 : otensor laws (otensor laws x y) z = otensor laws x (otensor laws y z) := by
    rw [otensor_assoc]
    rfl
  unfold stateMul
  rw [k1, k2, ocomp_assoc, phys_assoc laws b, k3, ← ocomp_assoc]

/-- **Nondegeneracy**: bimodule states with the same pairings are equal. -/
theorem eq_of_inner {a c : R.OMap [] [b, R.dual b]} (ha : R.OBimod laws a) (hc : R.OBimod laws c)
    (h : ∀ z : R.OMap [] [b, R.dual b], R.OBimod laws z → ocomp laws (oadj laws z) a = ocomp laws (oadj laws z) c) :
    a = c := by
  have hd : R.OBimod laws (a + (-1 : L.K) • c) := obimod_add ha (obimod_smul (-1) hc)
  have h0 : ocomp laws (oadj laws (a + (-1 : L.K) • c)) (a + (-1 : L.K) • c) = 0 := by
    rw [ocomp_add_right, ocomp_smul_right, h _ hd]
    simp only [neg_one_smul, add_neg_cancel]
  have := eq_zero_of_inner_self hd.1 h0
  rw [add_eq_zero_iff_eq_neg, neg_one_smul, neg_neg] at this
  exact this

/-- **The reflection reverses products**: `(x · y)♯ = y♯ · x♯`. -/
theorem physReflect_stateMul (snake : R.Snake) (hb : R.StandardBends) {x y : R.OMap [] [b, R.dual b]}
    (hx : R.OBimod laws x) (hy : R.OBimod laws y) :
    physReflect laws b (stateMul laws b x y) = stateMul laws b (physReflect laws b y) (physReflect laws b x) := by
  have hxs := obimod_physReflect hx
  have hys := obimod_physReflect hy
  refine eq_of_inner (obimod_physReflect (obimod_stateMul hx hy)) (obimod_stateMul hys hxs) fun z hz => ?_
  rw [inner_physReflect (obimod_stateMul hx hy) hz, stateMul_assoc hx hy hz,
    inner_mul_left_reflect snake hb hxs hys hz, physReflect_physReflect snake hb hy,
    inner_physReflect hx (obimod_stateMul hy hz)]

/-- **The unit is fixed by the reflection.** -/
theorem physReflect_cup (snake : R.Snake) :
    physReflect laws b (ocup laws b) = ocup laws b := by
  have hη := obimod_ocup laws b
  refine eq_of_inner (obimod_physReflect hη) hη fun z hz => ?_
  rw [inner_physReflect hη hz, stateMul_cup_left snake z hz, oadj_ocomp, oadj_oadj laws _ hη.1]

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
