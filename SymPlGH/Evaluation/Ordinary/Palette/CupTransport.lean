module

public import SymPlGH.Evaluation.Ordinary.Palette.StandardCupFibre
public import SymPlGH.Evaluation.Ordinary.Palette.StandardDecomposition
public import SymPlGH.Evaluation.Symmetric.PositiveLabels
public import SymPlGH.Evaluation.Symmetric.ReadingUnitIdeal
public import SymPlGH.Evaluation.Symmetric.ReadingComp
public import SymPlGH.Literature.CompactOpeningDaggerKaroubi

/-!
# A standard cup decomposition carried along a dagger tensor functor

Lemma 17.16 (the images of the `L_a` are invertible, the standard pairings stay unitary on each matched arrow
pair, and the isometries stay orthogonal with range projections summing to one; the regular fibre).

A dagger tensor functor `Ψ` that is additive and linear carries a standard decomposition of a cup `ω₁ : 1 → V ⊗ V` in
its source: orthonormal copies `u a i` of objects `L a` indexed by a group with total range projections, isometric cups
`cup_a : 1 → L a ⊗ L a⁻¹` and coisometric matrices `C_a` with `ω₁ = ∑ C_a(i, k) cup_a (u a i ⊗ u a⁻¹ k)`. If a unitary
`e : Ψ V → A` identifies the image of `ω₁` with the read cup of a word `A` in a pointed dagger category, and every
`Ψ (L b) ⊗ l` is covered by a label through a coisometry, the read cup is standard in the regular fibre
(`cupStandard_of_transport`, `cupStandard_of_unitaryLabels`), and so is every cup of a second reading carried to it by
a unitary (`cupStandard_of_unitaryLabels_identified`). Positive labels give the coisometries: an object isomorphic to a
positive label is unitarily isomorphic to it (`PositiveLabels.exists_unitary_of_iso`), since the square of an arrow out
of a positive label is a positive multiple of the identity. Dagger tensor functors carry isometries
(`DaggerTensorFunctor.map_isometry`), and cups pass through composite functors stage by stage (`cup_map_comp`,
`cup_map_comp₄`, `cup_map_tensor`) and through composite readings (`readCup_comp`). A cup read through a dagger
tensor functor conjugated by a unitary is the image cup followed by the unitary on both legs (`cup_conj`), and a dagger
tensor functor carrying the self-braiding of a strand carries unitary curls of cups with their adjoint caps
(`mixedCurl_map`, `mixedCurl_unitary_map`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory Matrix
open SymPlGH.Decision.Spaces SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Ordinary SymPlGH.ComplexDagger
open Functor.LaxMonoidal (ε μ)
open Functor.OplaxMonoidal (η δ)
open scoped Matrix BigOperators

universe u v u₁ v₁

/-! ## Unitary covers by positive labels -/

section Cover

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q] {d : MonoidalDagger Q}
  {Lab : Type*} (PL : PositiveLabels d Lab)

/-- **An object isomorphic to a positive label is unitarily isomorphic to it**: the square of the inverse
isomorphism is a positive multiple of the identity, and its normalization is unitary. -/
theorem PositiveLabels.exists_unitary_of_iso {W : Q} {r : Lab} (e : W ≅ PL.obj r) :
    ∃ v : PL.obj r ⟶ W, v ≫ d.adjoint v = 𝟙 _ ∧ d.adjoint v ≫ v = 𝟙 W := by
  obtain ⟨c, hc0, hc⟩ := PL.positive r W e.inv
  have hcne : c ≠ 0 := by
    intro h0
    rw [h0, Complex.ofReal_zero, zero_smul] at hc
    apply PL.id_ne r
    rw [← e.inv_hom_id, PL.definite r W e.inv hc, Limits.zero_comp]
  have hs : Real.sqrt c ≠ 0 := Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne hc0 (Ne.symm hcne))
  have hss : (Real.sqrt c : ℂ) * (Real.sqrt c : ℂ) = (c : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hc0]
  have hsC : (Real.sqrt c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
  have hstar : starRingEnd ℂ (((Real.sqrt c)⁻¹ : ℝ) : ℂ) = (((Real.sqrt c)⁻¹ : ℝ) : ℂ) := Complex.conj_ofReal _
  let v : PL.obj r ⟶ W := (((Real.sqrt c)⁻¹ : ℝ) : ℂ) • e.inv
  let w : W ⟶ PL.obj r := ((Real.sqrt c : ℝ) : ℂ) • e.hom
  have hvv : v ≫ d.adjoint v = 𝟙 _ := by
    change ((((Real.sqrt c)⁻¹ : ℝ) : ℂ) • e.inv) ≫ d.adjoint ((((Real.sqrt c)⁻¹ : ℝ) : ℂ) • e.inv) = 𝟙 _
    rw [LinearMap.map_smulₛₗ, hstar, Linear.smul_comp, Linear.comp_smul, hc, smul_smul, smul_smul,
      Complex.ofReal_inv, ← hss]
    field_simp
    rw [one_smul]
  have hwv : w ≫ v = 𝟙 W := by
    change (((Real.sqrt c : ℝ) : ℂ) • e.hom) ≫ ((((Real.sqrt c)⁻¹ : ℝ) : ℂ) • e.inv) = 𝟙 W
    rw [Linear.smul_comp, Linear.comp_smul, e.hom_inv_id, smul_smul, Complex.ofReal_inv, mul_inv_cancel₀ hsC,
      one_smul]
  have hadj : d.adjoint v = w := by
    calc d.adjoint v = (w ≫ v) ≫ d.adjoint v := by rw [hwv, Category.id_comp]
      _ = w := by rw [Category.assoc, hvv, Category.comp_id]
  exact ⟨v, hvv, by rw [hadj, hwv]⟩

end Cover

/-! ## The transport of a standard decomposition -/

section Transport

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)]
  {d : MonoidalDagger Q} {Lab : Type} (P : PointedLabels d Lab) [Fintype Lab] [DecidableEq Lab]
  {L : Type} {F : Alphabet L} (R : GeneratedReading d F) {A : Word L} (ω : F.homSpan .empty (.tensor A A))
  {Q₁ : Type u₁} [Category.{v₁} Q₁] [Preadditive Q₁] [Linear ℂ Q₁] [MonoidalCategory Q₁]
  [MonoidalPreadditive Q₁] [MonoidalLinear ℂ Q₁] {d₁ : MonoidalDagger Q₁}
  (Ψ : Q₁ ⥤ Q) [Ψ.Monoidal] [Ψ.Additive] [Ψ.Linear ℂ] (hΨ : DaggerTensorFunctor d₁ d Ψ)
  {Λ : Type*} [Group Λ] [Fintype Λ] (Lb : Λ → Q₁) {V : Q₁} {n : Λ → ℕ} (u : ∀ a, Fin (n a) → (Lb a ⟶ V))
  (cup : ∀ a, 𝟙_ Q₁ ⟶ Lb a ⊗ Lb a⁻¹) (C : ∀ a, Matrix (Fin (n a)) (Fin (n a⁻¹)) ℂ) (ω₁ : 𝟙_ Q₁ ⟶ V ⊗ V)
  (e : Ψ.obj V ⟶ R.w A) (σ : Λ → Lab → Lab) (vX : ∀ b l, P.obj (σ b l) ⟶ Ψ.obj (Lb b) ⊗ P.obj l)

include P hΨ in
/-- **A standard decomposition carried along a dagger tensor functor gives a standard cup** (Lemma 17.16): if the read
cup of `A` is the image of a cup `ω₁` with a standard decomposition, through a unitary
identification `e` of the image of `V` with the object of `A`, and every image `Ψ (L b) ⊗ l` is covered by the label
`σ b l` through a coisometry, then the read cup is standard in the regular fibre. -/
theorem cupStandard_of_transport
    (iso_same : ∀ a i j, u a i ≫ d₁.adjoint (u a j) = if i = j then 𝟙 _ else 0)
    (iso_ne : ∀ a b, a ≠ b → ∀ i j, u a i ≫ d₁.adjoint (u b j) = 0)
    (total : ∑ a, ∑ i, d₁.adjoint (u a i) ≫ u a i = 𝟙 V)
    (cup_iso : ∀ a, cup a ≫ d₁.adjoint (cup a) = 𝟙 _) (hC : ∀ a, (C a)ᴴ * C a = 1)
    (expand : ω₁ = ∑ a, ∑ i, ∑ k, C a i k • (cup a ≫ (u a i ⊗ₘ u a⁻¹ k)))
    (he : e ≫ d.adjoint e = 𝟙 _) (he' : d.adjoint e ≫ e = 𝟙 _)
    (hcup : readCup R ω = (ε Ψ ≫ Ψ.map ω₁ ≫ δ Ψ V V) ≫ (e ⊗ₘ e))
    (v_coiso : ∀ b l, d.adjoint (vX b l) ≫ vX b l = 𝟙 _) :
    CupStandard (R.regularFibre P) ω := by
  have hδ : ∀ X Y : Q₁, d.adjoint (δ Ψ X Y) = μ Ψ X Y := fun X Y => by
    have h := hΨ.μ_unitary X Y
    rw [Functor.Monoidal.μIso_hom, Functor.Monoidal.μIso_inv] at h
    rw [← h, d.adjoint_adjoint]
  have hε : d.adjoint (ε Ψ) = η Ψ := by
    have h := hΨ.ε_unitary
    rwa [Functor.Monoidal.εIso_hom, Functor.Monoidal.εIso_inv] at h
  have hu : ∀ a b (i : Fin (n a)) (j : Fin (n b)), (Ψ.map (u a i) ≫ e) ≫ d.adjoint (Ψ.map (u b j) ≫ e) =
      Ψ.map (u a i ≫ d₁.adjoint (u b j)) := by
    intro a b i j
    rw [d.adjoint_comp, ← hΨ.map_adjoint, Category.assoc, reassoc_of% he, Functor.map_comp]
  refine cupStandard_of_decomposition P R ω (fun a => Ψ.obj (Lb a)) (fun a i => Ψ.map (u a i) ≫ e) σ vX
    (fun a => ε Ψ ≫ Ψ.map (cup a) ≫ δ Ψ _ _) C ?_ ?_ ?_ ?_ hC ?_ v_coiso
  · intro a i j
    rw [hu, iso_same]
    split_ifs
    · exact Ψ.map_id _
    · exact Ψ.map_zero _ _
  · intro a b hab i j
    rw [hu, iso_ne a b hab, Functor.map_zero]
  · have hterm : ∀ a (i : Fin (n a)), d.adjoint (Ψ.map (u a i) ≫ e) ≫ (Ψ.map (u a i) ≫ e) =
        d.adjoint e ≫ Ψ.map (d₁.adjoint (u a i) ≫ u a i) ≫ e := by
      intro a i
      rw [d.adjoint_comp, ← hΨ.map_adjoint, Functor.map_comp]
      simp only [Category.assoc]
    simp only [hterm]
    calc ∑ a, ∑ i, d.adjoint e ≫ Ψ.map (d₁.adjoint (u a i) ≫ u a i) ≫ e
        = d.adjoint e ≫ Ψ.map (∑ a, ∑ i, d₁.adjoint (u a i) ≫ u a i) ≫ e := by
          simp only [Functor.map_sum, Preadditive.sum_comp, Preadditive.comp_sum]
      _ = 𝟙 _ := by rw [total, Ψ.map_id, Category.id_comp, he']
  · intro a
    rw [d.adjoint_comp, d.adjoint_comp, hδ, ← hΨ.map_adjoint, hε]
    simp only [Category.assoc]
    rw [Functor.Monoidal.δ_μ_assoc, ← Ψ.map_comp_assoc, cup_iso, Ψ.map_id, Category.id_comp,
      Functor.Monoidal.ε_η]
  · rw [hcup, expand]
    simp only [Functor.map_sum, Functor.map_smul, Preadditive.sum_comp, Preadditive.comp_sum, Linear.smul_comp,
      Linear.comp_smul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
    rw [Functor.map_comp]
    simp only [Category.assoc]
    rw [← Functor.OplaxMonoidal.δ_natural_assoc, tensorHom_comp_tensorHom]

include P hΨ in
/-- **A standard decomposition over unitary labels carried along a dagger tensor functor gives a standard cup**: the
form of `cupStandard_of_transport` for the decomposition of a cup with unitary curl over unitary labels (orthonormal
copies with total range projections, unitary cup matrices and the expansion of the cup). -/
theorem cupStandard_of_unitaryLabels (Ls : UnitaryLabels d₁ Λ)
    (hdec : ∃ (n : Λ → ℕ) (u : ∀ a, Fin (n a) → (Ls.obj a ⟶ V)),
      (∀ a i j, u a i ≫ d₁.adjoint (u a j) = if i = j then 𝟙 _ else 0) ∧
      (∑ a, ∑ i, d₁.adjoint (u a i) ≫ u a i = 𝟙 V) ∧
      (∀ a, Ls.cupMat u ω₁ a * (Ls.cupMat u ω₁ a)ᴴ = 1) ∧
      (∀ a, (Ls.cupMat u ω₁ a)ᴴ * Ls.cupMat u ω₁ a = 1) ∧
      ω₁ = ∑ a, ∑ i, ∑ k, Ls.cupMat u ω₁ a i k • (Ls.cup a ≫ (u a i ⊗ₘ u a⁻¹ k)))
    (e : Ψ.obj V ⟶ R.w A) (he : e ≫ d.adjoint e = 𝟙 _) (he' : d.adjoint e ≫ e = 𝟙 _)
    (hcup : readCup R ω = (ε Ψ ≫ Ψ.map ω₁ ≫ δ Ψ V V) ≫ (e ⊗ₘ e))
    (σ : Λ → Lab → Lab) (vX : ∀ b l, P.obj (σ b l) ⟶ Ψ.obj (Ls.obj b) ⊗ P.obj l)
    (v_coiso : ∀ b l, d.adjoint (vX b l) ≫ vX b l = 𝟙 _) :
    CupStandard (R.regularFibre P) ω := by
  obtain ⟨n, u, iso, total, -, hC, expand⟩ := hdec
  exact cupStandard_of_transport P R ω Ψ hΨ Ls.obj u Ls.cup (Ls.cupMat u ω₁) ω₁ e σ vX iso
    (fun a b hab i j => Ls.off hab _) total Ls.cup_isometry hC expand he he' hcup v_coiso

include P hΨ in
/-- **The transported standard decomposition also standardizes every cup identified with the read cup**: if a unitary
`w` on the object of a word `A₂` of a second reading carries its read cup `ω₂` to the read cup of `A`, then `ω₂` is
standard in the regular fibre of the second reading. -/
theorem cupStandard_of_unitaryLabels_identified (Ls : UnitaryLabels d₁ Λ)
    (hdec : ∃ (n : Λ → ℕ) (u : ∀ a, Fin (n a) → (Ls.obj a ⟶ V)),
      (∀ a i j, u a i ≫ d₁.adjoint (u a j) = if i = j then 𝟙 _ else 0) ∧
      (∑ a, ∑ i, d₁.adjoint (u a i) ≫ u a i = 𝟙 V) ∧
      (∀ a, Ls.cupMat u ω₁ a * (Ls.cupMat u ω₁ a)ᴴ = 1) ∧
      (∀ a, (Ls.cupMat u ω₁ a)ᴴ * Ls.cupMat u ω₁ a = 1) ∧
      ω₁ = ∑ a, ∑ i, ∑ k, Ls.cupMat u ω₁ a i k • (Ls.cup a ≫ (u a i ⊗ₘ u a⁻¹ k)))
    (e : Ψ.obj V ⟶ R.w A) (he : e ≫ d.adjoint e = 𝟙 _) (he' : d.adjoint e ≫ e = 𝟙 _)
    (hcup : readCup R ω = (ε Ψ ≫ Ψ.map ω₁ ≫ δ Ψ V V) ≫ (e ⊗ₘ e))
    {L₂ : Type} {F₂ : Alphabet L₂} (R₂ : GeneratedReading d F₂) {A₂ : Word L₂} (ω₂ : F₂.homSpan .empty (.tensor A₂ A₂))
    (w : R₂.w A₂ ⟶ R.w A) (hw : w ≫ d.adjoint w = 𝟙 _) (hw' : d.adjoint w ≫ w = 𝟙 _)
    (hid : readCup R₂ ω₂ ≫ (w ⊗ₘ w) = readCup R ω)
    (σ : Λ → Lab → Lab) (vX : ∀ b l, P.obj (σ b l) ⟶ Ψ.obj (Ls.obj b) ⊗ P.obj l)
    (v_coiso : ∀ b l, d.adjoint (vX b l) ≫ vX b l = 𝟙 _) :
    CupStandard (R₂.regularFibre P) ω₂ := by
  have e₂u : (e ≫ d.adjoint w) ≫ d.adjoint (e ≫ d.adjoint w) = 𝟙 _ := by
    rw [d.adjoint_comp, d.adjoint_adjoint, Category.assoc, reassoc_of% hw', he]
  have e₂u' : d.adjoint (e ≫ d.adjoint w) ≫ (e ≫ d.adjoint w) = 𝟙 _ := by
    rw [d.adjoint_comp, d.adjoint_adjoint, Category.assoc, reassoc_of% he', hw]
  have hcup₂ : readCup R₂ ω₂ = (ε Ψ ≫ Ψ.map ω₁ ≫ δ Ψ V V) ≫ ((e ≫ d.adjoint w) ⊗ₘ (e ≫ d.adjoint w)) := by
    calc readCup R₂ ω₂ = (readCup R₂ ω₂ ≫ (w ⊗ₘ w)) ≫ (d.adjoint w ⊗ₘ d.adjoint w) := by
          rw [Category.assoc, tensorHom_comp_tensorHom, hw, tensorHom_id, id_whiskerRight, Category.comp_id]
      _ = (ε Ψ ≫ Ψ.map ω₁ ≫ δ Ψ V V) ≫ ((e ≫ d.adjoint w) ⊗ₘ (e ≫ d.adjoint w)) := by
          rw [hid, hcup, Category.assoc, tensorHom_comp_tensorHom]
  exact cupStandard_of_unitaryLabels P R₂ ω₂ Ψ hΨ ω₁ Ls hdec (e ≫ d.adjoint w) e₂u e₂u' hcup₂ σ vX v_coiso

end Transport

/-! ## Unitaries through dagger tensor functors -/

section Isometry

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  {Q' : Type u₁} [Category.{v₁} Q'] [Preadditive Q'] [Linear ℂ Q'] [MonoidalCategory Q']
  {d : MonoidalDagger Q} {d' : MonoidalDagger Q'} {Φ : Q ⥤ Q'} [Φ.Monoidal]

/-- **A dagger tensor functor carries isometries to isometries.** -/
theorem _root_.SymPlGH.Evaluation.Symmetric.DaggerTensorFunctor.map_isometry (h : DaggerTensorFunctor d d' Φ)
    {X Y : Q} {f : X ⟶ Y} (hf : f ≫ d.adjoint f = 𝟙 X) : Φ.map f ≫ d'.adjoint (Φ.map f) = 𝟙 _ := by
  rw [← h.map_adjoint, ← Φ.map_comp, hf, CategoryTheory.Functor.map_id]

/-- **A dagger tensor functor carries coisometries to coisometries.** -/
theorem _root_.SymPlGH.Evaluation.Symmetric.DaggerTensorFunctor.map_coisometry (h : DaggerTensorFunctor d d' Φ)
    {X Y : Q} {f : X ⟶ Y} (hf : d.adjoint f ≫ f = 𝟙 Y) : d'.adjoint (Φ.map f) ≫ Φ.map f = 𝟙 _ := by
  rw [← h.map_adjoint, ← Φ.map_comp, hf, CategoryTheory.Functor.map_id]

omit [MonoidalCategory Q] in
/-- **Isometries compose.** -/
theorem isometry_comp (dc : ComplexDagger Q) {X Y Z : Q} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : f ≫ dc.adjoint f = 𝟙 X)
    (hg : g ≫ dc.adjoint g = 𝟙 Y) : (f ≫ g) ≫ dc.adjoint (f ≫ g) = 𝟙 X := by
  rw [dc.adjoint_comp, Category.assoc, reassoc_of% hg, hf]

omit [MonoidalCategory Q] in
/-- **Coisometries compose.** -/
theorem coisometry_comp (dc : ComplexDagger Q) {X Y Z : Q} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : dc.adjoint f ≫ f = 𝟙 Y)
    (hg : dc.adjoint g ≫ g = 𝟙 Z) : dc.adjoint (f ≫ g) ≫ (f ≫ g) = 𝟙 Z := by
  rw [dc.adjoint_comp, Category.assoc, reassoc_of% hf, hg]

/-- **A cup conjugated into a dagger tensor functor**: if the unit and the product read as images under `Φ` conjugated
by a unitary `In`, `Out`, the read cup `unit ≫ product*` is the image of the cup followed by `Out` on both legs. -/
theorem cup_conj (hΦ : DaggerTensorFunctor d d' Φ) {S : Q} {B : Q'} (In : B ⟶ Φ.obj S) (Out : Φ.obj S ⟶ B)
    (hOI : Out ≫ In = 𝟙 _) (hadj : d'.adjoint In = Out) (u : 𝟙_ Q ⟶ S) (m : S ⊗ S ⟶ S) (unitR : 𝟙_ Q' ⟶ B)
    (mulR : B ⊗ B ⟶ B) (hu : unitR = (ε Φ ≫ Φ.map u) ≫ Out)
    (hm : mulR = (In ⊗ₘ In) ≫ (μ Φ S S ≫ Φ.map m) ≫ Out) :
    unitR ≫ d'.adjoint mulR = (ε Φ ≫ Φ.map (u ≫ d.adjoint m) ≫ δ Φ S S) ≫ (Out ⊗ₘ Out) := by
  have hadjOut : d'.adjoint Out = In := by rw [← hadj, d'.adjoint_adjoint]
  have hμ : d'.adjoint (μ Φ S S) = δ Φ S S := by
    have e := hΦ.μ_unitary S S
    rwa [Functor.Monoidal.μIso_hom, Functor.Monoidal.μIso_inv] at e
  rw [hu, hm, d'.adjoint_comp, d'.adjoint_comp, d'.adjoint_comp, hadjOut, ← hΦ.map_adjoint, hμ,
    DaggerKaroubi.adjoint_tensor d', hadj]
  simp only [Category.assoc, Functor.map_comp]
  rw [reassoc_of% hOI]

end Isometry

/-! ## Identity tails -/

section IdentityTails

/-- A composite followed by a tensor product of identities. -/
theorem comp_id_tensorHom_id {Q : Type*} {_ : Category Q} {_ : MonoidalCategory Q} {X Y Z : Q}
    (f : X ⟶ Y ⊗ Z) : f ≫ (𝟙 Y ⊗ₘ 𝟙 Z) = f := by
  rw [id_tensorHom_id, Category.comp_id]

/-- An identity tail inside a mapped composite. -/
theorem comp_map_comp_id {Q Q' : Type*} {_ : Category Q} {_ : Category Q'} (F : Q ⥤ Q') {U V : Q} {W Y : Q'}
    (e : W ⟶ F.obj U) (f : U ⟶ V) (g : F.obj V ⟶ Y) : e ≫ F.map (f ≫ 𝟙 V) ≫ g = e ≫ F.map f ≫ g := by
  rw [Category.comp_id]

/-- A mapped composite of three arrows between two arrows. -/
theorem map_comp₃_assoc {Q Q' : Type*} {_ : Category Q} {_ : Category Q'} (F : Q ⥤ Q') {U V W X : Q} {Y Z : Q'}
    (e : Y ⟶ F.obj U) (a : U ⟶ V) (b : V ⟶ W) (c : W ⟶ X) (g : F.obj X ⟶ Z) :
    (e ≫ F.map a) ≫ F.map b ≫ F.map c ≫ g = e ≫ F.map (a ≫ b ≫ c) ≫ g := by
  simp only [Functor.map_comp, Category.assoc]

end IdentityTails

/-! ## Curls through dagger tensor functors -/

section CurlMap

variable {Q₁ : Type u} [Category.{v} Q₁] [Preadditive Q₁] [Linear ℂ Q₁] [MonoidalCategory Q₁] [BraidedCategory Q₁]
  {Q₂ : Type u₁} [Category.{v₁} Q₂] [Preadditive Q₂] [Linear ℂ Q₂] [MonoidalCategory Q₂] [BraidedCategory Q₂]
  (H : Q₁ ⥤ Q₂) [H.Monoidal]

/-- **A monoidal functor carries mixed curls** when it carries the self-braiding of the strand. -/
theorem mixedCurl_map {X : Q₁} (c : 𝟙_ Q₁ ⟶ X ⊗ X) (k : X ⊗ X ⟶ 𝟙_ Q₁)
    (hβ : μ H X X ≫ H.map (β_ X X).hom ≫ δ H X X = (β_ (H.obj X) (H.obj X)).hom) :
    H.map (mixedCurl c k) = mixedCurl (ε H ≫ H.map c ≫ δ H X X) (μ H X X ≫ H.map k ≫ η H) := by
  change H.map (rightTensorCurl c k (β_ X X).hom) =
    rightTensorCurl (ε H ≫ H.map c ≫ δ H X X) (μ H X X ≫ H.map k ≫ η H) (β_ (H.obj X) (H.obj X)).hom
  rw [map_rightTensorCurl, hβ]

/-- **A dagger tensor functor carries a cup whose curl with its adjoint cap is unitary to such a cup**, when it carries
the self-braiding of the strand. -/
theorem mixedCurl_unitary_map {d₁ : MonoidalDagger Q₁} {d₂ : MonoidalDagger Q₂} (hH : DaggerTensorFunctor d₁ d₂ H)
    {X : Q₁} (c : 𝟙_ Q₁ ⟶ X ⊗ X)
    (hβ : μ H X X ≫ H.map (β_ X X).hom ≫ δ H X X = (β_ (H.obj X) (H.obj X)).hom)
    (hθ : mixedCurl c (d₁.adjoint c) ≫ d₁.adjoint (mixedCurl c (d₁.adjoint c)) = 𝟙 X) :
    mixedCurl (ε H ≫ H.map c ≫ δ H X X) (d₂.adjoint (ε H ≫ H.map c ≫ δ H X X)) ≫
      d₂.adjoint (mixedCurl (ε H ≫ H.map c ≫ δ H X X) (d₂.adjoint (ε H ≫ H.map c ≫ δ H X X))) = 𝟙 (H.obj X) := by
  have hμ : d₂.adjoint (δ H X X) = μ H X X := by
    have e := hH.μ_unitary X X
    rw [Functor.Monoidal.μIso_hom, Functor.Monoidal.μIso_inv] at e
    rw [← e, d₂.adjoint_adjoint]
  have hε : d₂.adjoint (ε H) = η H := by
    have e := hH.ε_unitary
    rwa [Functor.Monoidal.εIso_hom, Functor.Monoidal.εIso_inv] at e
  have hk : d₂.adjoint (ε H ≫ H.map c ≫ δ H X X) = μ H X X ≫ H.map (d₁.adjoint c) ≫ η H := by
    rw [d₂.adjoint_comp, d₂.adjoint_comp, hμ, ← hH.map_adjoint, hε, Category.assoc]
  rw [hk, ← mixedCurl_map H c _ hβ, ← hH.map_adjoint, ← H.map_comp, hθ, CategoryTheory.Functor.map_id]

end CurlMap

/-! ## Cups through composite functors and composite readings -/

section Composite

universe u₂ v₂ u₃ v₃ u₄ v₄ u₅ v₅

variable {C₁ : Type u₁} [Category.{v₁} C₁] [MonoidalCategory C₁] {C₂ : Type u₂} [Category.{v₂} C₂]
  [MonoidalCategory C₂] {C₃ : Type u₃} [Category.{v₃} C₃] [MonoidalCategory C₃]

/-- **A cup through a composite of monoidal functors** is the cup through the first functor carried by the second. -/
theorem cup_map_comp (F : C₁ ⥤ C₂) (G : C₂ ⥤ C₃) [F.Monoidal] [G.Monoidal] {X Y : C₁} (x : 𝟙_ C₁ ⟶ X ⊗ Y) :
    ε (F ⋙ G) ≫ (F ⋙ G).map x ≫ δ (F ⋙ G) X Y =
      ε G ≫ G.map (ε F ≫ F.map x ≫ δ F X Y) ≫ δ G (F.obj X) (F.obj Y) := by
  simp only [Functor.LaxMonoidal.comp_ε, Functor.OplaxMonoidal.comp_δ, Functor.comp_map, Functor.map_comp,
    Category.assoc]

variable {C₄ : Type u₄} [Category.{v₄} C₄] [MonoidalCategory C₄] {C₅ : Type u₅} [Category.{v₅} C₅]
  [MonoidalCategory C₅]

/-- **A cup through a composite of four monoidal functors**, carried stage by stage. -/
theorem cup_map_comp₄ (F₁ : C₁ ⥤ C₂) (F₂ : C₂ ⥤ C₃) (F₃ : C₃ ⥤ C₄) (G : C₄ ⥤ C₅) [F₁.Monoidal] [F₂.Monoidal]
    [F₃.Monoidal] [G.Monoidal] {X Y : C₁} (x : 𝟙_ C₁ ⟶ X ⊗ Y) :
    ε (F₁ ⋙ F₂ ⋙ F₃ ⋙ G) ≫ (F₁ ⋙ F₂ ⋙ F₃ ⋙ G).map x ≫ δ (F₁ ⋙ F₂ ⋙ F₃ ⋙ G) X Y =
      ε G ≫ G.map (ε F₃ ≫ F₃.map (ε F₂ ≫ F₂.map (ε F₁ ≫ F₁.map x ≫ δ F₁ X Y) ≫ δ F₂ _ _) ≫ δ F₃ _ _) ≫
        δ G _ _ := by
  rw [cup_map_comp, cup_map_comp, cup_map_comp]

/-- **A cup followed by a map on both legs, through a monoidal functor**, is the image cup followed by the images. -/
theorem cup_map_tensor (G : C₁ ⥤ C₂) [G.Monoidal] {X Y : C₁} (z : 𝟙_ C₁ ⟶ X ⊗ X) (f : X ⟶ Y) :
    ε G ≫ G.map (z ≫ (f ⊗ₘ f)) ≫ δ G Y Y = (ε G ≫ G.map z ≫ δ G X X) ≫ (G.map f ⊗ₘ G.map f) := by
  rw [Functor.map_comp]
  simp only [Category.assoc]
  rw [← Functor.OplaxMonoidal.δ_natural]

/-- **A cup followed by a map on both legs, through three monoidal functors**, carried stage by stage. -/
theorem cup_nested_tensor (F₁ : C₁ ⥤ C₂) (F₂ : C₂ ⥤ C₃) (F₃ : C₃ ⥤ C₄) [F₁.Monoidal] [F₂.Monoidal] [F₃.Monoidal]
    {X Y : C₁} (z : 𝟙_ C₁ ⟶ X ⊗ X) (f : X ⟶ Y) :
    ε F₃ ≫ F₃.map (ε F₂ ≫ F₂.map (ε F₁ ≫ F₁.map (z ≫ (f ⊗ₘ f)) ≫ δ F₁ Y Y) ≫ δ F₂ _ _) ≫ δ F₃ _ _ =
      (ε F₃ ≫ F₃.map (ε F₂ ≫ F₂.map (ε F₁ ≫ F₁.map z ≫ δ F₁ X X) ≫ δ F₂ _ _) ≫ δ F₃ _ _) ≫
        (F₃.map (F₂.map (F₁.map f)) ⊗ₘ F₃.map (F₂.map (F₁.map f))) := by
  rw [cup_map_tensor F₁, cup_map_tensor F₂, cup_map_tensor F₃]

end Composite

section ReadingComp

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {Q' : Type u₁} [Category.{v₁} Q'] [Preadditive Q'] [Linear ℂ Q']
  [MonoidalCategory Q'] [MonoidalPreadditive Q'] [MonoidalLinear ℂ Q'] {d : MonoidalDagger Q}
  {d' : MonoidalDagger Q'} {L : Type} {F : Alphabet L} (R : GeneratedReading d F) (Φ : Q ⥤ Q') [Φ.Monoidal]
  [Φ.Additive] [Φ.Linear ℂ]

/-- **The read cup of a composite reading** is the image of the read cup, through the comparisons. -/
theorem readCup_comp
    (map_adjoint : ∀ {X Y : Q} (f : X ⟶ Y), Φ.map (d.adjoint f) = d'.adjoint (Φ.map f))
    (μ_unitary : ∀ X Y : Q, d'.adjoint (Functor.Monoidal.μIso Φ X Y).hom = (Functor.Monoidal.μIso Φ X Y).inv)
    (ε_unitary : d'.adjoint (Functor.Monoidal.εIso Φ).hom = (Functor.Monoidal.εIso Φ).inv)
    (faithful : ∀ {X Y : Word L} (f : F.homSpan X Y), Φ.map (R.G f) = 0 → R.G f = 0)
    {A : Word L} (ω : F.homSpan .empty (.tensor A A)) :
    readCup (R.comp Φ map_adjoint μ_unitary ε_unitary faithful) ω =
      ε Φ ≫ Φ.map (readCup R ω) ≫ δ Φ (R.w A) (R.w A) := by
  change (ε Φ ≫ Φ.map R.e₀.inv) ≫ Φ.map (R.G ω) ≫ (Φ.map (R.e A A).hom ≫ δ Φ (R.w A) (R.w A)) = _
  simp only [readCup, Functor.map_comp, Category.assoc]

end ReadingComp

end SymPlGH.Evaluation.Ordinary.Palette
