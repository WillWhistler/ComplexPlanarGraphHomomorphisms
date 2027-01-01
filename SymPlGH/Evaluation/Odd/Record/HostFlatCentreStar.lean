module

public import SymPlGH.Evaluation.Odd.Record.HostFlatCentreProj
public import SymPlGH.Evaluation.Odd.Structure.CentreRange
public import SymPlGH.Core.Matrix.MatrixColumnTensor

/-!
# The centre of a vacuum on a host is closed under the point adjoint, read flat (Lemma 15.17)

See Lemma 15.17.

* `RangePassage.proj_sepMorW_mul`: the module law of the centre projection on the range,
  `(e ⊗ Z) m Z = (Z ⊗ Z) m`;
* `flatZ_mul_right`: read flat, `Z (w x) = Z(w) x` for `w` of grade `0` and `x` fixed by `Z`;
* `flatZ_star`: **the fixed vectors of `Z` are closed under the point adjoint**: for `x` fixed and every `w`,
  `τ(x Z(w)) = τ(Z(w) x) = τ(Z(w x)) = τ(w x) = τ(x w)` (the counit is a trace fixed by `Z`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory Idempotents SymPlGH SymPlGH.Evaluation.Symmetric
open SymPlGH.ComplexDagger SymPlGH.CompactOpening

attribute [local instance] karoubiLinear
attribute [local instance] SymPlGH.IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

namespace RangePassage

variable {D : MonoidalDagger C} {H : C} (B : RangePassage D H)

/-- **The module law of the centre projection on the range** (Lemma 15.17): `(e ⊗ Z) m Z = (Z ⊗ Z) m`. -/
theorem proj_sepMorW_mul :
    (B.e ⊗ₘ sepMorW D B.mul B.unit B.self) ≫ B.mul ≫ sepMorW D B.mul B.unit B.self =
      (sepMorW D B.mul B.unit B.self ⊗ₘ sepMorW D B.mul B.unit B.self) ≫ B.mul := by
  have h := congrArg (DaggerKaroubi.underlying D.toComplexDagger) B.toVacuumPassage.whiskerLeft_loopProj_mul
  change (B.e ⊗ₘ DaggerKaroubi.underlying D.toComplexDagger
      (sepMorW (DaggerKaroubi.monoidalDagger D) B.rMul B.rUnit B.rPass.map)) ≫ B.mul ≫
      DaggerKaroubi.underlying D.toComplexDagger
        (sepMorW (DaggerKaroubi.monoidalDagger D) B.rMul B.rUnit B.rPass.map) =
    (DaggerKaroubi.underlying D.toComplexDagger
      (sepMorW (DaggerKaroubi.monoidalDagger D) B.rMul B.rUnit B.rPass.map) ⊗ₘ
      DaggerKaroubi.underlying D.toComplexDagger
        (sepMorW (DaggerKaroubi.monoidalDagger D) B.rMul B.rUnit B.rPass.map)) ≫ B.mul at h
  rwa [B.und_sepMorW] at h

end RangePassage

end SymPlGH.Evaluation.Odd.Structure

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Evaluation.Symmetric
  SymPlGH.Decision.Spaces.Pair
open scoped Kronecker

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {L : Type}
  {A : L → BimCat F} {Γ : Type} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]
  {Hs : GradedHost (BalObj.monoidalDagger A) Γ} {B : RangeCentre (BalObj.monoidalDagger A) Hs.H}

/-- The flat vacuum product on two vectors of grade `0`: `k P_0 m (P_0 ⊗ P_0) (u ⊗ v) = k L_u v`. -/
theorem flatVacMul_columnTensor {k : ℂ} {u v : Matrix Hs.H.bo.bim.ι Unit ℂ} (hu : hostFlatProj Hs 0 * u = u)
    (hv : hostFlatProj Hs 0 * v = v) :
    k • (hostFlatProj Hs 0 * hostFlatMul Hs * (hostFlatProj Hs 0 ⊗ₖ hostFlatProj Hs 0)) * columnTensor u v =
      k • (frobeniusLeftAction (hostFlatMul Hs) u * v) := by
  have hfus := hostFlat_fusion Hs 0 0
  rw [add_zero] at hfus
  rw [Matrix.smul_mul, hfus, Matrix.mul_assoc, kronecker_mul_columnTensor, hu, hv, ← insertLeftUnit_mul_column]
  unfold frobeniusLeftAction
  rw [Matrix.mul_assoc]

/-- **The flat centre projection is a right module map over its fixed vectors**: `Z (w x) = Z(w) x` for `w` of
grade `0` and `x` fixed. -/
theorem flatZ_mul_right (he : B.e = Hs.proj 0) {k : ℂ} (hk : k ≠ 0) (hm : B.mul = k • ((B.e ⊗ₘ B.e) ≫ Hs.mul ≫ B.e))
    {w x : Matrix Hs.H.bo.bim.ι Unit ℂ} (hw : hostFlatProj Hs 0 * w = w) (hx : flatZ Hs B * x = x) :
    flatZ Hs B * (frobeniusLeftAction (hostFlatMul Hs) w * x) =
      frobeniusLeftAction (hostFlatMul Hs) (flatZ Hs B * w) * x := by
  have hfix0 : ∀ y : Matrix Hs.H.bo.bim.ι Unit ℂ, flatZ Hs B * y = y → hostFlatProj Hs 0 * y = y := fun y hy => by
    rw [← hy, ← Matrix.mul_assoc, proj_flatZ he]
  have e : flatZ Hs B * mat (BalObj.hom B.mul) * mat (BalObj.hom
      (B.e ⊗ₘ sepMorW (BalObj.monoidalDagger A) B.mul B.unit B.self)) =
      mat (BalObj.hom B.mul) * mat (BalObj.hom
        (sepMorW (BalObj.monoidalDagger A) B.mul B.unit B.self ⊗ₘ
          sepMorW (BalObj.monoidalDagger A) B.mul B.unit B.self)) :=
    congrArg (fun f => mat (BalObj.hom f)) B.toRangePassage.proj_sepMorW_mul
  have hkZ : (Eb Hs.H.bo Hs.H.bo)ᴴ * (flatZ Hs B ⊗ₖ flatZ Hs B) = mat (BalObj.hom
      (sepMorW (BalObj.monoidalDagger A) B.mul B.unit B.self ⊗ₘ
          sepMorW (BalObj.monoidalDagger A) B.mul B.unit B.self)) *
      (Eb Hs.H.bo Hs.H.bo)ᴴ :=
    Eb_adj_kron (BalObj.hom (sepMorW (BalObj.monoidalDagger A) B.mul B.unit B.self))
      (BalObj.hom (sepMorW (BalObj.monoidalDagger A) B.mul B.unit B.self))
  have heZ : (Eb Hs.H.bo Hs.H.bo)ᴴ * (hostFlatProj Hs 0 ⊗ₖ flatZ Hs B) = mat (BalObj.hom
      (B.e ⊗ₘ sepMorW (BalObj.monoidalDagger A) B.mul B.unit B.self)) * (Eb Hs.H.bo Hs.H.bo)ᴴ := by
    have h := Eb_adj_kron (BalObj.hom B.e) (BalObj.hom (sepMorW (BalObj.monoidalDagger A) B.mul B.unit B.self))
    have he' : mat (BalObj.hom B.e) = hostFlatProj Hs 0 := by
      unfold hostFlatProj; rw [he]
    rw [he'] at h
    exact h
  have hBm : mat (BalObj.hom B.mul) = mat (BalObj.hom (k • ((Hs.proj 0 ⊗ₘ Hs.proj 0) ≫ Hs.mul ≫ Hs.proj 0))) := by
    rw [hm, he]
  have hmul : mat (BalObj.hom B.mul) * (Eb Hs.H.bo Hs.H.bo)ᴴ =
      k • (hostFlatProj Hs 0 * hostFlatMul Hs * (hostFlatProj Hs 0 ⊗ₖ hostFlatProj Hs 0)) := by
    have h1 : mat (BalObj.hom (k • ((Hs.proj 0 ⊗ₘ Hs.proj 0) ≫ Hs.mul ≫ Hs.proj 0))) =
        k • (hostFlatProj Hs 0 * mat (BalObj.hom Hs.mul) * mat (BalObj.hom (Hs.proj 0) ⊗ₘ BalObj.hom (Hs.proj 0))) :=
      rfl
    have h2 := Eb_adj_kron (BalObj.hom (Hs.proj 0)) (BalObj.hom (Hs.proj 0))
    rw [hBm, h1, Matrix.smul_mul, Matrix.mul_assoc _ _ (Eb Hs.H.bo Hs.H.bo)ᴴ, ← h2]
    unfold hostFlatMul hostFlatProj
    simp only [Matrix.mul_assoc]
  have h3 : flatZ Hs B * (mat (BalObj.hom B.mul) * (Eb Hs.H.bo Hs.H.bo)ᴴ) * (hostFlatProj Hs 0 ⊗ₖ flatZ Hs B) =
      mat (BalObj.hom B.mul) * (Eb Hs.H.bo Hs.H.bo)ᴴ * (flatZ Hs B ⊗ₖ flatZ Hs B) := by
    simp only [Matrix.mul_assoc]
    rw [heZ, hkZ, ← Matrix.mul_assoc (mat (BalObj.hom B.mul)), ← Matrix.mul_assoc (flatZ Hs B),
      ← Matrix.mul_assoc (flatZ Hs B), e, Matrix.mul_assoc]
  rw [hmul] at h3
  have h4 := congrArg (fun M => M * columnTensor w x) h3
  simp only [Matrix.mul_assoc, kronecker_mul_columnTensor] at h4
  rw [hw, hx] at h4
  have hZw : hostFlatProj Hs 0 * (flatZ Hs B * w) = flatZ Hs B * w := by
    rw [← Matrix.mul_assoc, proj_flatZ he]
  have e1 := flatVacMul_columnTensor (k := k) hw (hfix0 x hx)
  have e2 := flatVacMul_columnTensor (k := k) hZw (hfix0 x hx)
  simp only [Matrix.mul_assoc, Matrix.smul_mul] at e1 e2 h4
  rw [e1, e2] at h4
  rw [Matrix.mul_smul] at h4
  exact smul_right_injective _ hk h4

/-- Columns are equal when all their coordinates agree against basis rows. -/
theorem col_ext_of_inner {X : Type} [Fintype X] [DecidableEq X] {a b : Matrix X Unit ℂ}
    (h : ∀ w : Matrix X Unit ℂ, wᴴ * a = wᴴ * b) : a = b := by
  ext i u
  have hi := congrFun (congrFun (h (Matrix.single i () 1)) ()) ()
  simpa [Matrix.mul_apply, Matrix.single, conjTranspose_apply] using hi

variable (laws : Hs.FrobeniusLaws) (hstd : Hs.FlatStandard)

include laws hstd in
/-- **The counit vanishes off the vacuum against a vacuum vector**: `ηᴴ L_x = ηᴴ L_x P_0` for `x` of grade `0`. -/
theorem unit_leftAction_proj {x : Matrix Hs.H.bo.bim.ι Unit ℂ} (hx : hostFlatProj Hs 0 * x = x) :
    (hostFlatUnit Hs)ᴴ * frobeniusLeftAction (hostFlatMul Hs) x =
      (hostFlatUnit Hs)ᴴ * frobeniusLeftAction (hostFlatMul Hs) x * hostFlatProj Hs 0 := by
  set Fg := hostFlatGraded Hs laws hstd with hFg
  have hxg : x ∈ Fg.grade 0 := (Fg.mem_grade).mpr hx
  have hη : (hostFlatUnit Hs)ᴴ * hostFlatProj Hs 0 = (hostFlatUnit Hs)ᴴ := by
    have e := congrArg conjTranspose (hostFlat_unit_zero Hs)
    rwa [conjTranspose_mul, hostFlatProj_herm] at e
  have hsplit : (hostFlatUnit Hs)ᴴ * frobeniusLeftAction (hostFlatMul Hs) x =
      ∑ h, (hostFlatUnit Hs)ᴴ * frobeniusLeftAction (hostFlatMul Hs) x * hostFlatProj Hs h := by
    rw [← Matrix.mul_sum, hostFlatProj_sum, Matrix.mul_one]
  conv_lhs => rw [hsplit]
  rw [Finset.sum_eq_single (0 : Γ)]
  · intro h _ hh
    have e := Fg.P_leftAction_P h hxg
    rw [zero_add] at e
    change hostFlatProj Hs h * frobeniusLeftAction (hostFlatMul Hs) x * hostFlatProj Hs h =
      frobeniusLeftAction (hostFlatMul Hs) x * hostFlatProj Hs h at e
    rw [Matrix.mul_assoc, ← e, ← hη]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (hostFlatProj Hs 0) (hostFlatProj Hs h), hostFlatProj_mul,
      ite_eq_right_iff.mpr (fun e => absurd e (Ne.symm hh)),
      Matrix.zero_mul, Matrix.mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

include laws hstd in
/-- **The fixed vectors of the flat centre projection are closed under the point adjoint** (Lemma 15.17). -/
theorem flatZ_star (he : B.e = Hs.proj 0) {k : ℂ} (hk : k ≠ 0) (hm : B.mul = k • ((B.e ⊗ₘ B.e) ≫ Hs.mul ≫ B.e))
    {k' : ℂ} (hk' : k' ≠ 0) (hu : B.unit = k' • Hs.unit) {x : Matrix Hs.H.bo.bim.ι Unit ℂ} (hx : flatZ Hs B * x = x) :
    flatZ Hs B * frobeniusPointAdjoint (hostFlatMul Hs) (hostFlatUnit Hs) x =
      frobeniusPointAdjoint (hostFlatMul Hs) (hostFlatUnit Hs) x := by
  set Fg := hostFlatGraded Hs laws hstd with hFg
  have hZh := flatZ_herm Hs B
  have hZη := flatZ_unit hk' hu
  have hx0 : hostFlatProj Hs 0 * x = x := by rw [← hx, ← Matrix.mul_assoc, proj_flatZ he]
  have hlaws : SpecialDaggerFrobeniusMatrix (hostFlatMul Hs) (hostFlatUnit Hs) 1 := Fg.laws
  -- the counit is a trace
  have htr : ∀ a b : Matrix Hs.H.bo.bim.ι Unit ℂ, (hostFlatUnit Hs)ᴴ * (frobeniusLeftAction (hostFlatMul Hs) a * b) =
      (hostFlatUnit Hs)ᴴ * (frobeniusLeftAction (hostFlatMul Hs) b * a) := fun a b => by
    ext u v
    have e1 := Fg.std (frobeniusLeftAction (hostFlatMul Hs) a * b)
    have e2 := Fg.std (frobeniusLeftAction (hostFlatMul Hs) b * a)
    change ((hostFlatUnit Hs)ᴴ * (frobeniusLeftAction (hostFlatMul Hs) a * b)) () () =
      (frobeniusLeftAction (hostFlatMul Hs) (frobeniusLeftAction (hostFlatMul Hs) a * b)).trace at e1
    change ((hostFlatUnit Hs)ᴴ * (frobeniusLeftAction (hostFlatMul Hs) b * a)) () () =
      (frobeniusLeftAction (hostFlatMul Hs) (frobeniusLeftAction (hostFlatMul Hs) b * a)).trace at e2
    rw [leftAction_leftAction hlaws] at e1 e2
    rw [e1, e2, Matrix.trace_mul_comm]
  -- the counit is fixed by Z
  have hηZ : (hostFlatUnit Hs)ᴴ * flatZ Hs B = (hostFlatUnit Hs)ᴴ := by
    have e := congrArg conjTranspose hZη
    rwa [conjTranspose_mul, hZh] at e
  refine col_ext_of_inner fun w => ?_
  have hw0 : hostFlatProj Hs 0 * (hostFlatProj Hs 0 * w) = hostFlatProj Hs 0 * w := by
    have e := hostFlatProj_mul Hs 0 0
    simp only [ite_true] at e
    rw [← Matrix.mul_assoc, e]
  have hZw : flatZ Hs B * w = flatZ Hs B * (hostFlatProj Hs 0 * w) := by
    rw [← Matrix.mul_assoc, flatZ_proj he]
  -- both sides through `ηᴴ L_x`
  have hL : ∀ v : Matrix Hs.H.bo.bim.ι Unit ℂ, vᴴ * frobeniusPointAdjoint (hostFlatMul Hs) (hostFlatUnit Hs) x =
      ((hostFlatUnit Hs)ᴴ * (frobeniusLeftAction (hostFlatMul Hs) x * v))ᴴ := fun v => by
    unfold frobeniusPointAdjoint
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc, ← conjTranspose_conjTranspose (wᴴ * flatZ Hs B), conjTranspose_mul, hZh,
    conjTranspose_conjTranspose, hL, hL]
  congr 1
  have hproj := unit_leftAction_proj laws hstd hx0
  calc (hostFlatUnit Hs)ᴴ * (frobeniusLeftAction (hostFlatMul Hs) x * (flatZ Hs B * w))
      = (hostFlatUnit Hs)ᴴ * (frobeniusLeftAction (hostFlatMul Hs) x * (flatZ Hs B * (hostFlatProj Hs 0 * w))) := by
        rw [hZw]
    _ = (hostFlatUnit Hs)ᴴ * (frobeniusLeftAction (hostFlatMul Hs) (flatZ Hs B * (hostFlatProj Hs 0 * w)) * x) :=
        htr _ _
    _ = (hostFlatUnit Hs)ᴴ * (flatZ Hs B * (frobeniusLeftAction (hostFlatMul Hs) (hostFlatProj Hs 0 * w) * x)) := by
        rw [flatZ_mul_right he hk hm hw0 hx]
    _ = (hostFlatUnit Hs)ᴴ * (frobeniusLeftAction (hostFlatMul Hs) (hostFlatProj Hs 0 * w) * x) := by
        rw [← Matrix.mul_assoc, hηZ]
    _ = (hostFlatUnit Hs)ᴴ * (frobeniusLeftAction (hostFlatMul Hs) x * (hostFlatProj Hs 0 * w)) := htr _ _
    _ = (hostFlatUnit Hs)ᴴ * (frobeniusLeftAction (hostFlatMul Hs) x * w) := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hproj]

end SymPlGH.Evaluation.Odd.Fine
