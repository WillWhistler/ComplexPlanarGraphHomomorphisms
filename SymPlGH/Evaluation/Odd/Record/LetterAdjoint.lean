module

public import SymPlGH.Evaluation.Odd.Record.LetterFrobeniusPhys
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedAdjointTensor
public import SymPlGH.Evaluation.Odd.Record.PassageWord

@[expose] public section

attribute [local simp] Function.swap

/-!
# Left multiplication in the letter algebra `[b, b^v]` has the reflection as adjoint

Lemma 15.17 (the letter algebra and its reflection), Lemma 15.17 (standard bends).

For states `x, y, z : [] → [b, b^v]` that are bimodule maps, with the product `μ = 1 ⊗ cap ⊗ 1`, the unit
`η = cup` and the reflection `y♯ = (y^* ⊗ 1) μ^* η`:

    z^* μ (y ⊗ x) = (μ (y♯ ⊗ z))^* x                                     (`inner_mul_left_reflect`).

Proof: `(y♯)^* = η^* μ (y ⊗ 1)`, the adjoint of `μ (y♯ ⊗ z)` is `((y♯)^* ⊗ z^*) μ^*`, and the interchange law
moves `y` and `z^*` out, leaving the structural map `(η^* μ ⊗ 1)(1 ⊗ μ^*)`, which is `μ`
(`counitMul_eq_physMul`: in letter coordinates `Σ_c conj cup(x₁, c) cup(x, c) = [x = x₁]`, the cup being an
isometry by standard bends).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws) (b : Fin R.letters)

/-- Multiplication in the letter algebra `[b, bᵛ]` is a bimodule map. -/
theorem obimod_physMul : R.OBimod laws (physMul laws b) := by
  rw [← otensor_cap_eq_physMul]
  exact obimod_otensor (obimod_oid laws _) (obimod_otensor (obimod_ocap laws b) (obimod_oid laws _))

/-- The reflection of a state of the letter algebra: `y♯ = (y^* ⊗ 1) μ^* η`. -/
def physReflect (y : R.OMap [] [b, R.dual b]) : R.OMap [] [b, R.dual b] :=
  ocomp laws (v := [b, R.dual b, b, R.dual b]) (otensor laws (oadj laws y) (oid laws [b, R.dual b]))
    (ocomp laws (oadj laws (physMul laws b)) (ocup laws b))

/-- **The structural identity** `(η^* μ ⊗ 1)(1 ⊗ μ^*) = μ` (standard bends). -/
theorem counitMul_eq_physMul (snake : R.Snake) (hb : R.StandardBends) :
    ocomp laws (u := [b, R.dual b, b, R.dual b]) (v := [b, R.dual b, b, R.dual b, b, R.dual b])
        (w := [b, R.dual b])
        (otensor laws (ocomp laws (oadj laws (ocup laws b)) (physMul laws b)) (oid laws [b, R.dual b]))
        (otensor laws (oid laws [b, R.dual b]) (oadj laws (physMul laws b))) =
      physMul laws b := by
  rw [ocup, oadj_ocomplete, oadj_ocomplete, ocomp_ocomplete, oid_eq_ocomplete, otensor_ocomplete,
    otensor_ocomplete, ocomp_ocomplete]
  congr 1
  ext ⟨x, y, ⟨⟩⟩ ⟨x₁, y₁, x₂, y₂, ⟨⟩⟩
  rw [Matrix.mul_apply]
  simp only [letterMulMat, Matrix.of_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
  simp [Fintype.sum_prod_type, appendEquiv, adj, Matrix.one_apply, Matrix.mul_apply]
  simp only [sum2_ite]
  by_cases hy : y₂ = y
  · subst hy
    simp only [and_true]
    rw [Finset.sum_eq_single x₂ (fun c _ hc => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hc]) (by simp)]
    simp only [↓reduceIte]
    have hiso := R.cup_isometry snake hb b x x₁
    have e : ∀ c, R.conj (R.cup b (x₁, (c, ())) ()) * R.cap b () (y₁, (x₂, ())) * R.conj (R.cap b () (c, (x, ()))) =
        R.cap b () (y₁, (x₂, ())) * (R.cup b (x, (c, ())) () * R.conj (R.cup b (x₁, (c, ())) ())) := by
      intro c
      rw [hb b c x, R.conj_conj laws]
      ring
    rw [Finset.sum_congr rfl fun c _ => e c, ← Finset.mul_sum, hiso]
    by_cases hx : x = x₁ <;> simp [hx]
  · have hy' : ¬ y = y₂ := fun h => hy h.symm
    simp [hy, hy']

variable {laws b}

/-- The reflection of a bimodule state of the letter algebra is a bimodule map. -/
theorem obimod_physReflect {y : R.OMap [] [b, R.dual b]} (hy : R.OBimod laws y) :
    R.OBimod laws (physReflect laws b y) :=
  obimod_ocomp (obimod_otensor (obimod_oadj laws hy) (obimod_oid laws _))
    (obimod_ocomp (obimod_oadj laws (obimod_physMul laws b)) (obimod_ocup laws b))

/-- The adjoint of the reflection: `(y♯)^* = η^* μ (y ⊗ 1)`. -/
theorem oadj_physReflect {y : R.OMap [] [b, R.dual b]} (hy : R.OBimod laws y) :
    oadj laws (physReflect laws b y) =
      ocomp laws (ocomp laws (oadj laws (ocup laws b)) (physMul laws b))
        (otensor laws y (oid laws [b, R.dual b])) := by
  have hμ := obimod_physMul laws b
  unfold physReflect
  rw [oadj_ocomp, oadj_ocomp, oadj_oadj laws _ hμ.1,
    oadj_otensor laws _ _ (obimod_oadj laws hy).2.2 (obimod_oid laws _).2.1, oadj_oadj laws _ hy.1, oadj_oid]

/-- **The bend of a state through the counit**: `((η^* μ (y ⊗ 1)) ⊗ 1) μ^* w = μ (y ⊗ w)`. -/
theorem counitBend_eq (snake : R.Snake) (hb : R.StandardBends) {y w : R.OMap [] [b, R.dual b]}
    (hy : R.OBimod laws y) (hw : R.OBimod laws w) :
    ocomp laws (otensor laws (ocomp laws (ocomp laws (oadj laws (ocup laws b)) (physMul laws b))
        (otensor laws y (oid laws [b, R.dual b]))) (oid laws [b, R.dual b]))
        (ocomp laws (oadj laws (physMul laws b)) w) =
      ocomp laws (physMul laws b) (otensor laws y w) := by
  have hμ := obimod_physMul laws b
  have hμd := obimod_oadj laws hμ
  set E := ocomp laws (oadj laws (ocup laws b)) (physMul laws b) with hE
  have hw' := obimod_ocomp hμd hw
  have k1 : otensor laws (ocomp laws E (otensor laws y (oid laws [b, R.dual b]))) (oid laws [b, R.dual b]) =
      ocomp laws (otensor laws E (oid laws [b, R.dual b]))
        (otensor laws (otensor laws y (oid laws [b, R.dual b])) (oid laws [b, R.dual b])) := by
    have k := otensor_ocomp_obimod laws E (oid laws [b, R.dual b]) (otensor laws y (oid laws [b, R.dual b]))
      (oid laws [b, R.dual b]) (obimod_otensor hy (obimod_oid laws _)) (obimod_oid laws _)
    rw [ocomp_oid_right] at k
    exact k.symm
  have k2 : otensor laws (otensor laws y (oid laws [b, R.dual b])) (oid laws [b, R.dual b]) =
      otensor laws y (oid laws [b, R.dual b, b, R.dual b]) := by
    rw [otensor_assoc, otensor_oid_oid]
    rfl
  have k3 : ocomp laws (otensor laws y (oid laws [b, R.dual b, b, R.dual b]))
      (ocomp laws (oadj laws (physMul laws b)) w) =
      otensor laws y (ocomp laws (oadj laws (physMul laws b)) w) := by
    have k := otensor_ocomp_obimod laws y (oid laws [b, R.dual b, b, R.dual b]) (oid laws [])
      (ocomp laws (oadj laws (physMul laws b)) w) (obimod_oid laws _) (obimod_oid laws _)
    rw [ocomp_oid_right, ocomp_oid_left laws _ hw'.1, oid_nil_otensor laws _ hw'.1] at k
    exact k
  have k4 : otensor laws y (ocomp laws (oadj laws (physMul laws b)) w) =
      ocomp laws (otensor laws (oid laws [b, R.dual b]) (oadj laws (physMul laws b))) (otensor laws y w) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ hy hμd, ocomp_oid_left laws _ hy.1]
  rw [k1, k2, ← ocomp_assoc, k3, k4, ocomp_assoc, counitMul_eq_physMul laws b snake hb]

/-- **Left multiplication has the reflection as adjoint** (Lemma 15.17, standard bends):
`z^* μ (y ⊗ x) = (μ (y♯ ⊗ z))^* x` for bimodule states. -/
theorem inner_mul_left_reflect (snake : R.Snake) (hb : R.StandardBends) {x y z : R.OMap [] [b, R.dual b]}
    (hx : R.OBimod laws x) (hy : R.OBimod laws y) (hz : R.OBimod laws z) :
    ocomp laws (oadj laws z) (ocomp laws (physMul laws b) (otensor laws y x)) =
      ocomp laws (oadj laws (ocomp laws (physMul laws b) (otensor laws (physReflect laws b y) z))) x := by
  have hμ := obimod_physMul laws b
  have hμd := obimod_oadj laws hμ
  have hr := obimod_physReflect hy
  have hzd := obimod_oadj laws hz
  set E := ocomp laws (oadj laws (ocup laws b)) (physMul laws b) with hE
  have hEb : R.OBimod laws E := obimod_ocomp (obimod_oadj laws (obimod_ocup laws b)) hμ
  set A := ocomp laws E (otensor laws y (oid laws [b, R.dual b])) with hA
  have hAb : R.OBimod laws A := obimod_ocomp hEb (obimod_otensor hy (obimod_oid laws _))
  -- the adjoint of `μ (y♯ ⊗ z)`
  have s2 : oadj laws (ocomp laws (physMul laws b) (otensor laws (physReflect laws b y) z)) =
      ocomp laws (otensor laws A (oadj laws z)) (oadj laws (physMul laws b)) := by
    rw [oadj_ocomp, oadj_otensor laws _ _ hr.2.2 hz.2.1, oadj_physReflect hy]
  -- `A ⊗ z^* = z^* ∘ (A ⊗ 1)`
  have s3 : otensor laws A (oadj laws z) =
      ocomp laws (oadj laws z) (otensor laws A (oid laws [b, R.dual b])) := by
    have k := otensor_ocomp_obimod laws (oid laws []) (oadj laws z) A (oid laws [b, R.dual b]) hAb hzd
    rw [ocomp_oid_left laws _ hAb.1, ocomp_oid_right, oid_nil_otensor laws _ hzd.1] at k
    exact k.symm
  have s4 := counitBend_eq snake hb hy hx
  rw [s2, ← ocomp_assoc, s3, ← ocomp_assoc, s4]

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
