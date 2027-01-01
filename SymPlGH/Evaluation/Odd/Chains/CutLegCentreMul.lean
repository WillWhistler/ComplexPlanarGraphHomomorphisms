module

public import SymPlGH.Evaluation.Odd.Chains.PairTwistLegs
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# A unit leg through the cut carries the centre product, retracts by the host product, and reads on a sub-code
(Lemma 15.17)

See Lemma 15.17 (the pair product between the cut ranges; the end cuts select the diagonal part), Lemma 15.17 (the
two position maps of the centre into the comparison code), Lemma 15.17 (the sub-code on an isometry
into the range).

For an inclusion `ι` of a centre fixed by a projection `Π` that the cut range `J` moves across a unit leg `d`
(`d J = Π d`):

* `centre_leg_mul`: if both copies of `Π d` carry `(Π ⊗ Π) μ_A Π` to a product `M` and `μ_A` restricts along `ι` to
  `μ`, then `ι d J` carries `μ` to `M` with scalar `1`;
* `centre_leg_retract`: if the leg is split by `m` (`d m = 1`), then `(ι d J) m = ι`;
* `centre_leg_retract_proj`: the same followed by `ι^* e` is `e` when `ι ι^* = 1`;
* `posLeg_first`, `posLeg_second`: the two position maps as the inclusion followed by a unit leg;
* `centre_incl_fix`, `centre_incl_mul`: the included centre is fixed by `E Λ`, and the host product restricts along it
  to the centre product.

On matrices, for the compressed reading `R` of such a map and an isometry `v` whose range holds `R` (`v vᴴ R = R`):

* `mul_of_codeRead`: `R m_Z = c m_J (R ⊗ R)` with `c ≠ 0` gives `m_J (R ⊗ R) = R (c⁻¹ m_Z)`;
* `subCode_mul_push`: the product `κ vᴴ m (v ⊗ v)` of the sub-code takes `vᴴ R` to `vᴴ R` times `κ n` when
  `m (R ⊗ R) = R n`;
* `subCode_transfer`: from a retraction `r R₁ = 1`, the matrix `vᴴ R₂ r v` takes `vᴴ R₁` to `vᴴ R₂`;
* `compress_retract_one`: compressed readings of a retraction compose to `1`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine
open CategoryTheory MonoidalCategory
universe u v
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A map through a cut leg fixed on an included centre is the leg itself on the centre: `ι d J = ι d`. -/
theorem centre_leg_fix {Z A B : C} (ι : Z ⟶ A) (d : A ⟶ B) (Pz : A ⟶ A) (Jc : B ⟶ B)
    (hu : d ≫ Jc = Pz ≫ d) (hι : ι ≫ Pz = ι) : ι ≫ d ≫ Jc = ι ≫ d := by
  rw [hu, ← Category.assoc, hι]

/-- **A unit leg through the cut carries the centre product to the product between the cut ranges**: from
`d J = Π d`, `J J = J`, `ι Π = ι`, the product square `(Π d ⊗ Π d) M = ((Π ⊗ Π) μ_A Π) Π d` and the restriction
`(ι ⊗ ι) μ_A Π = μ ι`, `μ (ι d J) = ((ι d J) ⊗ (ι d J)) M`. -/
theorem centre_leg_mul {Z A B : C} (ι : Z ⟶ A) (d : A ⟶ B) (Pz : A ⟶ A) (Jc : B ⟶ B) (mA : A ⊗ A ⟶ A)
    (M : B ⊗ B ⟶ B) (μ : Z ⊗ Z ⟶ Z) (hu : d ≫ Jc = Pz ≫ d) (hJJ : Jc ≫ Jc = Jc) (hι : ι ≫ Pz = ι)
    (hp : ((Pz ≫ d) ⊗ₘ (Pz ≫ d)) ≫ M = ((Pz ⊗ₘ Pz) ≫ mA ≫ Pz) ≫ Pz ≫ d)
    (hm : (ι ⊗ₘ ι) ≫ mA ≫ Pz = μ ≫ ι) :
    μ ≫ ι ≫ d ≫ Jc = ((ι ≫ d ≫ Jc) ⊗ₘ (ι ≫ d ≫ Jc)) ≫ M := by
  have hf := centre_leg_fix ι d Pz Jc hu hι
  have hf' : ι ≫ d ≫ Jc = ι ≫ Pz ≫ d := by rw [hf, ← Category.assoc, hι]
  have hιι : (ι ⊗ₘ ι) ≫ (Pz ⊗ₘ Pz) = ι ⊗ₘ ι := by rw [tensorHom_comp_tensorHom, hι]
  have hPP : Pz ≫ Pz ≫ d = Pz ≫ d := by rw [← hu, ← Category.assoc, ← hu, Category.assoc, hJJ]
  calc μ ≫ ι ≫ d ≫ Jc = (μ ≫ ι) ≫ d := by rw [hf, Category.assoc]
    _ = ((ι ⊗ₘ ι) ≫ mA ≫ Pz) ≫ d := by rw [hm]
    _ = (((ι ⊗ₘ ι) ≫ (Pz ⊗ₘ Pz)) ≫ mA ≫ Pz) ≫ Pz ≫ d := by
        rw [hιι]; simp only [Category.assoc, hPP]
    _ = (ι ⊗ₘ ι) ≫ ((Pz ⊗ₘ Pz) ≫ mA ≫ Pz) ≫ Pz ≫ d := by simp only [Category.assoc]
    _ = (ι ⊗ₘ ι) ≫ ((Pz ≫ d) ⊗ₘ (Pz ≫ d)) ≫ M := by rw [hp]
    _ = ((ι ≫ d ≫ Jc) ⊗ₘ (ι ≫ d ≫ Jc)) ≫ M := by
        rw [hf', ← Category.assoc (ι ⊗ₘ ι), tensorHom_comp_tensorHom]

/-- `centre_leg_mul` for a map `F = ι d J` and a product `M₀ = M`. -/
theorem centre_leg_mul_of {Z A B : C} (ι : Z ⟶ A) (d : A ⟶ B) (Pz : A ⟶ A) (Jc : B ⟶ B) (mA : A ⊗ A ⟶ A)
    (M : B ⊗ B ⟶ B) (μ : Z ⊗ Z ⟶ Z) (F : Z ⟶ B) (M₀ : B ⊗ B ⟶ B) (hF : F = ι ≫ d ≫ Jc) (hM : M₀ = M)
    (hu : d ≫ Jc = Pz ≫ d) (hJJ : Jc ≫ Jc = Jc) (hι : ι ≫ Pz = ι)
    (hp : ((Pz ≫ d) ⊗ₘ (Pz ≫ d)) ≫ M = ((Pz ⊗ₘ Pz) ≫ mA ≫ Pz) ≫ Pz ≫ d)
    (hm : (ι ⊗ₘ ι) ≫ mA ≫ Pz = μ ≫ ι) : μ ≫ F = (F ⊗ₘ F) ≫ M₀ := by
  subst hF hM
  exact centre_leg_mul ι d Pz Jc mA M₀ μ hu hJJ hι hp hm

/-- The first position map as an inclusion followed by the first unit leg:
`e ρ⁻¹ (ι ⊗ η) J = (e ι) (ρ⁻¹ (1 ⊗ η)) J`. -/
theorem posLeg_first {U A B : C} (e : U ⟶ U) (ι : U ⟶ A) (η : 𝟙_ C ⟶ B) (J : A ⊗ B ⟶ A ⊗ B) :
    e ≫ (ρ_ U).inv ≫ (ι ⊗ₘ η) ≫ J = (e ≫ ι) ≫ ((ρ_ A).inv ≫ (𝟙 A ⊗ₘ η)) ≫ J := by
  have h : (ρ_ U).inv ≫ (ι ⊗ₘ η) = ι ≫ (ρ_ A).inv ≫ (𝟙 A ⊗ₘ η) := by
    rw [← Category.assoc, rightUnitor_inv_naturality, Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom,
      Category.id_comp, Category.comp_id]
  simp only [Category.assoc, reassoc_of% h]

/-- The second position map as an inclusion followed by the second unit leg:
`e λ⁻¹ (η ⊗ ι) J = (e ι) (λ⁻¹ (η ⊗ 1)) J`. -/
theorem posLeg_second {U A B : C} (e : U ⟶ U) (ι : U ⟶ A) (η : 𝟙_ C ⟶ B) (J : B ⊗ A ⟶ B ⊗ A) :
    e ≫ (λ_ U).inv ≫ (η ⊗ₘ ι) ≫ J = (e ≫ ι) ≫ ((λ_ A).inv ≫ (η ⊗ₘ 𝟙 A)) ≫ J := by
  have h : (λ_ U).inv ≫ (η ⊗ₘ ι) = ι ≫ (λ_ A).inv ≫ (η ⊗ₘ 𝟙 A) := by
    rw [← Category.assoc, leftUnitor_inv_naturality, Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom,
      Category.id_comp, Category.comp_id]
  simp only [Category.assoc, reassoc_of% h]

/-- A unit leg split by `m` in whisker form is split in tensor form. -/
theorem leg_split_first {A B : C} (b : 𝟙_ C ⟶ B) (m : A ⊗ B ⟶ A) (h : (ρ_ A).inv ≫ (A ◁ b) ≫ m = 𝟙 A) :
    ((ρ_ A).inv ≫ (𝟙 A ⊗ₘ b)) ≫ m = 𝟙 A := by
  rw [Category.assoc, id_tensorHom]
  exact h

/-- **The host product retracts a unit leg through the cut on an included centre**: `(ι d J) m = ι` when `d m = 1`. -/
theorem centre_leg_retract {Z A B : C} (ι : Z ⟶ A) (d : A ⟶ B) (Pz : A ⟶ A) (Jc : B ⟶ B) (m : B ⟶ A)
    (hu : d ≫ Jc = Pz ≫ d) (hι : ι ≫ Pz = ι) (hd : d ≫ m = 𝟙 A) : (ι ≫ d ≫ Jc) ≫ m = ι := by
  rw [centre_leg_fix ι d Pz Jc hu hι, Category.assoc, hd, Category.comp_id]

/-- **An included centre fixed by its projection is fixed by `E Λ`**: from `e = z`, `z z = z`, `ι E = ι` and
`ι Λ = z ι`, `(e ι) (E Λ) = e ι`. -/
theorem centre_incl_fix {U A : C} (e z : U ⟶ U) (ι : U ⟶ A) (E L : A ⟶ A) (he : e = z) (hz : z ≫ z = z)
    (hE : ι ≫ E = ι) (hL : ι ≫ L = z ≫ ι) : (e ≫ ι) ≫ (E ≫ L) = e ≫ ι := by
  subst he
  rw [Category.assoc, ← Category.assoc ι, hE, hL, ← Category.assoc, hz]

/-- **The host product, restricted along the inclusion of a centre and followed by `E Λ`, is the centre product
`(z ⊗ z) ((ι ⊗ ι) μ_A a) z`**: from `a ι = E` and `ι Λ = z ι`. -/
theorem centre_incl_mul {U A : C} (e z : U ⟶ U) (μ : U ⊗ U ⟶ U) (ι : U ⟶ A) (a : A ⟶ U) (E L : A ⟶ A)
    (mA : A ⊗ A ⟶ A) (he : e = z) (hμ : μ = (z ⊗ₘ z) ≫ ((ι ⊗ₘ ι) ≫ mA ≫ a) ≫ z) (hz : z ≫ z = z)
    (hp : a ≫ ι = E) (hL : ι ≫ L = z ≫ ι) :
    ((e ≫ ι) ⊗ₘ (e ≫ ι)) ≫ mA ≫ (E ≫ L) = μ ≫ (e ≫ ι) := by
  subst he hμ hp
  have h1 : (ι ⊗ₘ ι) ≫ mA ≫ (a ≫ ι) ≫ L = (ι ⊗ₘ ι) ≫ mA ≫ a ≫ e ≫ ι := by
    rw [Category.assoc a ι L, hL]
  rw [← tensorHom_comp_tensorHom]
  simp only [Category.assoc]
  rw [Category.assoc] at h1
  rw [h1, reassoc_of% hz]

/-- **The host product followed by `ι^* e` retracts a unit leg through the cut on the included centre**:
`((e ι) d J) m ι^* e = e` when `d m = 1`, `ι ι^* = 1` and `e e = e`. -/
theorem centre_leg_retract_proj {U A B : C} (e : U ⟶ U) (ι : U ⟶ A) (a : A ⟶ U) (d : A ⟶ B) (Pz : A ⟶ A)
    (Jc : B ⟶ B) (m : B ⟶ A) (hu : d ≫ Jc = Pz ≫ d) (hι : (e ≫ ι) ≫ Pz = e ≫ ι) (hd : d ≫ m = 𝟙 A)
    (hia : ι ≫ a = 𝟙 U) (he : e ≫ e = e) : ((e ≫ ι) ≫ d ≫ Jc) ≫ m ≫ a ≫ e = e := by
  have k := centre_leg_retract (e ≫ ι) d Pz Jc m hu hι hd
  calc ((e ≫ ι) ≫ d ≫ Jc) ≫ m ≫ a ≫ e = (((e ≫ ι) ≫ d ≫ Jc) ≫ m) ≫ a ≫ e := (Category.assoc _ _ _).symm
    _ = (e ≫ ι) ≫ a ≫ e := by rw [k]
    _ = e := by rw [Category.assoc, reassoc_of% hia, he]

/-- `centre_leg_retract_proj` for a map `F = (e ι) d J`. -/
theorem centre_leg_retract_proj_of {U A B : C} (e : U ⟶ U) (ι : U ⟶ A) (a : A ⟶ U) (d : A ⟶ B) (Pz : A ⟶ A)
    (Jc : B ⟶ B) (m : B ⟶ A) (F : U ⟶ B) (hF : F = (e ≫ ι) ≫ d ≫ Jc) (hu : d ≫ Jc = Pz ≫ d)
    (hι : (e ≫ ι) ≫ Pz = e ≫ ι) (hd : d ≫ m = 𝟙 A) (hia : ι ≫ a = 𝟙 U) (he : e ≫ e = e) :
    F ≫ m ≫ a ≫ e = e := by
  subst hF
  exact centre_leg_retract_proj e ι a d Pz Jc m hu hι hd hia he

end SymPlGH.Evaluation.Odd.Fine

namespace SymPlGH.Evaluation.Odd.Record
open Matrix
open scoped Kronecker

variable {H Z : Type} [Fintype H] [DecidableEq H] [Fintype Z] [DecidableEq Z]

/-- **A product carried up to a nonzero scalar is carried exactly after rescaling the source product**:
`R m_Z = c m_J (R ⊗ R)` with `c ≠ 0` gives `m_J (R ⊗ R) = R (c⁻¹ m_Z)`. -/
theorem mul_of_codeRead (R : Matrix H Z ℂ) (mZ : Matrix Z (Z × Z) ℂ) (mJ : Matrix H (H × H) ℂ) {c : ℂ} (hc : c ≠ 0)
    (h : R * mZ = c • (mJ * (R ⊗ₖ R))) : mJ * (R ⊗ₖ R) = R * (c⁻¹ • mZ) := by
  rw [Matrix.mul_smul, h, smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- **The product of a sub-code takes the reading on the sub-code to itself**: for an isometry `v` whose range holds
`R` (`v vᴴ R = R`) and `m (R ⊗ R) = R n`, `(κ vᴴ m (v ⊗ v)) ((vᴴ R) ⊗ (vᴴ R)) = (vᴴ R) (κ n)`. -/
theorem subCode_mul_push {k : ℕ} (v : Matrix H (Fin k) ℂ) (R : Matrix H Z ℂ) (m : Matrix H (H × H) ℂ)
    (n : Matrix Z (Z × Z) ℂ) (κ : ℂ) (hv : v * (vᴴ * R) = R) (hR : m * (R ⊗ₖ R) = R * n) :
    (κ • (vᴴ * m * (v ⊗ₖ v))) * ((vᴴ * R) ⊗ₖ (vᴴ * R)) = (vᴴ * R) * (κ • n) := by
  have e : (v ⊗ₖ v) * ((vᴴ * R) ⊗ₖ (vᴴ * R)) = R ⊗ₖ R := by rw [← Matrix.mul_kronecker_mul, hv]
  calc (κ • (vᴴ * m * (v ⊗ₖ v))) * ((vᴴ * R) ⊗ₖ (vᴴ * R)) =
        κ • (vᴴ * (m * ((v ⊗ₖ v) * ((vᴴ * R) ⊗ₖ (vᴴ * R))))) := by simp only [Matrix.smul_mul, Matrix.mul_assoc]
    _ = κ • (vᴴ * (m * (R ⊗ₖ R))) := by rw [e]
    _ = (vᴴ * R) * (κ • n) := by rw [hR, Matrix.mul_smul, Matrix.mul_assoc]

/-- `subCode_mul_push` for a product `mS = κ vᴴ m (v ⊗ v)` and a map `F = vᴴ R`. -/
theorem subCode_mul_push_of {k : ℕ} (v : Matrix H (Fin k) ℂ) (R : Matrix H Z ℂ) (m : Matrix H (H × H) ℂ)
    (n : Matrix Z (Z × Z) ℂ) (κ : ℂ) (mS : Matrix (Fin k) (Fin k × Fin k) ℂ) (F : Matrix (Fin k) Z ℂ)
    (hmS : mS = κ • (vᴴ * m * (v ⊗ₖ v))) (hF : F = vᴴ * R) (hv : v * (vᴴ * R) = R) (hR : m * (R ⊗ₖ R) = R * n) :
    mS * (F ⊗ₖ F) = F * (κ • n) := by
  subst hmS hF
  exact subCode_mul_push v R m n κ hv hR

/-- **A retraction of the first reading moves it to the second on a sub-code**: from `r R₁ = 1` and
`v vᴴ R₁ = R₁`, `(vᴴ R₂ r v) (vᴴ R₁) = vᴴ R₂`. -/
theorem subCode_transfer {k : ℕ} (v : Matrix H (Fin k) ℂ) (R₁ R₂ : Matrix H Z ℂ) (r : Matrix Z H ℂ)
    (hv : v * (vᴴ * R₁) = R₁) (hr : r * R₁ = 1) : (vᴴ * R₂ * r * v) * (vᴴ * R₁) = vᴴ * R₂ := by
  simp only [Matrix.mul_assoc]
  rw [hv, hr, Matrix.mul_one]

/-- `subCode_transfer` for `T = vᴴ R₂ r v`, `F = vᴴ R₁`, `G = vᴴ R₂`. -/
theorem subCode_transfer_of {k : ℕ} (v : Matrix H (Fin k) ℂ) (R₁ R₂ : Matrix H Z ℂ) (r : Matrix Z H ℂ)
    (T : Matrix (Fin k) (Fin k) ℂ) (F G : Matrix (Fin k) Z ℂ) (hT : T = vᴴ * R₂ * r * v) (hF : F = vᴴ * R₁)
    (hG : G = vᴴ * R₂) (hv : v * (vᴴ * R₁) = R₁) (hr : r * R₁ = 1) : T * F = G := by
  subst hT hF hG
  exact subCode_transfer v R₁ R₂ r hv hr

/-- **Compressed readings of a retraction compose to the identity**: for isometries `v`, `v'` with `v vᴴ = P`,
`v' v'ᴴ F = F` and `G F = P`, `(vᴴ G v') (v'ᴴ F v) = 1`. -/
theorem compress_retract_one {A B r r' : Type} [Fintype A] [Fintype B] [Fintype r] [DecidableEq r] [Fintype r']
    (v : Matrix A r ℂ) (v' : Matrix B r' ℂ) (G : Matrix A B ℂ) (F : Matrix B A ℂ) (P : Matrix A A ℂ)
    (hv : vᴴ * v = 1) (hP : v * vᴴ = P) (hF : (v' * v'ᴴ) * F = F) (hGF : G * F = P) :
    (vᴴ * G * v') * (v'ᴴ * F * v) = 1 := by
  calc (vᴴ * G * v') * (v'ᴴ * F * v) = vᴴ * (G * ((v' * v'ᴴ) * F)) * v := by simp only [Matrix.mul_assoc]
    _ = vᴴ * (v * vᴴ) * v := by rw [hF, hGF, hP]
    _ = 1 := by rw [← Matrix.mul_assoc, hv, Matrix.one_mul, hv]

end SymPlGH.Evaluation.Odd.Record
