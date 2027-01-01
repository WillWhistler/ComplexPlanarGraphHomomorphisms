module

public import SymPlGH.Decision.Spaces.Graded.GCom
public import SymPlGH.Decision.Spaces.Graded.GInputs

/-!
# Answers of the graded word test

Section 44: words of different grades get the answer zero. For words of the same grade take the
space of those `f` for which `L_Y f L_X^*` is admissible, where the complete reductions may be chosen freely.
Inserting `L^* L = 1` at both ends, the comparison lemma on identities shows that the choice does not matter;
it also yields identities. Closure of the allowed maps, with the isometries in between cancelling, gives
composition, adjoints and linear combinations.

Here at the level of normal shapes: a map `F : A w → B w'` between presented objects followed by strings is an
answer (`NAns`) when it vanishes at unequal grade and its conjugate by any two complete reductions to the common
irreducible string is admissible. Independence of the reductions (`nAns_of_exists`), linear combinations,
adjoints, composition, and composition with maps of `T` (`NAns.add`, `NAns.adjoint`, `NAns.comp`, `NAns.pre`,
`NAns.post`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Decision.Spaces.Graded

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

open PObj SPath

variable {κ Λ : Type} {R : κ → C} {D : Λ → C}
  {G : ∀ X Y : Word (Λ ⊕ κ), Set (real (gl R D) X ⟶ real (gl R D) Y)}
  {Φ : Factors} {ltr : GLetter Φ.n → GLetS (d := d) G} (Rs : GRules ltr)

/-- The conjugate of a map by two reductions into a common string. -/
def conjLM {A B : PObj (genWordCat d G)} {x y w' : List (GLetter Φ.n)} (L : SPath Φ y) (M : SPath Φ x)
    (hL : L.last = w') (hM : M.last = w') (F : A.X ⊗ (strS ltr x).V ⟶ B.X ⊗ (strS ltr y).V) :
    (A.X ⊗ (M.obj Rs).X) ⊗ (strS ltr w').V ⟶ (B.X ⊗ (L.obj Rs).X) ⊗ (strS ltr w').V :=
  (α_ _ _ _).hom ≫ A.X ◁ d.adjoint (M.mapTo Rs hM) ≫ F ≫ B.X ◁ L.mapTo Rs hL ≫ (α_ _ _ _).inv

/-- **An answer** (Section 44): zero at unequal grade, and at equal grade the conjugate by any complete
reductions to the common irreducible string is admissible. -/
def NAns (A B : PObj (genWordCat d G)) (x y : List (GLetter Φ.n))
    (F : A.X ⊗ (strS ltr x).V ⟶ B.X ⊗ (strS ltr y).V) : Prop :=
  (Φ.grade x ≠ Φ.grade y → F = 0) ∧
    ∀ (L : SPath Φ y) (M : SPath Φ x) (w' : List (GLetter Φ.n)) (hL : L.last = w') (hM : M.last = w'),
      Φ.Irreducible w' →
        (strS ltr w').Adm (A := A.tensor (M.obj Rs)) (B := B.tensor (L.obj Rs)) (conjLM Rs L M hL hM F)

section Shapes

variable {A B Ma Mb La Lb Vx Vy Vw : C}

/-- Changing the reductions of a conjugate (the comparison lemma at both ends). -/
theorem conj_change (F : A ⊗ Vx ⟶ B ⊗ Vy) (m : Vx ⟶ Ma ⊗ Vw) (m₀ : Vx ⟶ Mb ⊗ Vw) (l : Vy ⟶ La ⊗ Vw)
    (l₀ : Vy ⟶ Lb ⊗ Vw) (sm sl : ℂ)
    (hm : m₀ ≫ d.adjoint m₀ = sm • 𝟙 _) (hl : l₀ ≫ d.adjoint l₀ = sl • 𝟙 _) (hsm : sm ≠ 0) (hsl : sl ≠ 0) :
    (α_ _ _ _).hom ≫ A ◁ d.adjoint m ≫ F ≫ B ◁ l ≫ (α_ _ _ _).inv =
      (sm * sl)⁻¹ • (((α_ _ _ _).hom ≫ A ◁ (d.adjoint m ≫ m₀) ≫ (α_ _ _ _).inv) ≫
        ((α_ _ _ _).hom ≫ A ◁ d.adjoint m₀ ≫ F ≫ B ◁ l₀ ≫ (α_ _ _ _).inv) ≫
          ((α_ _ _ _).hom ≫ B ◁ (d.adjoint l₀ ≫ l) ≫ (α_ _ _ _).inv)) := by
  rw [eq_comm, inv_smul_eq_iff₀ (mul_ne_zero hsm hsl)]
  have e1 : A ◁ d.adjoint m ≫ A ◁ (m₀ ≫ d.adjoint m₀) = sm • A ◁ d.adjoint m := by
    rw [hm, MonoidalLinear.whiskerLeft_smul, whiskerLeft_id, Linear.comp_smul, Category.comp_id]
  have e2 : B ◁ (l₀ ≫ d.adjoint l₀) ≫ B ◁ l = sl • B ◁ l := by
    rw [hl, MonoidalLinear.whiskerLeft_smul, whiskerLeft_id, Linear.smul_comp, Category.id_comp]
  calc _ = (α_ _ _ _).hom ≫ (A ◁ d.adjoint m ≫ A ◁ (m₀ ≫ d.adjoint m₀)) ≫ F ≫
        (B ◁ (l₀ ≫ d.adjoint l₀) ≫ B ◁ l) ≫ (α_ _ _ _).inv := by
          simp only [whiskerLeft_comp, Category.assoc, Iso.inv_hom_id_assoc]
    _ = _ := by
      rw [e1, e2]
      simp only [Linear.smul_comp, Linear.comp_smul, smul_smul, mul_comm sl sm]

end Shapes

variable {Rs}

/-- Admissibility of the conjugated map does not depend on the chosen reduction paths. -/
theorem conjLM_change (hC : ∀ w, CompAt Rs w) {A B : PObj (genWordCat d G)} {x y w' : List (GLetter Φ.n)}
    (hx : Φ.Valid x) (hy : Φ.Valid y) (hw : Φ.Irreducible w')
    (F : A.X ⊗ (strS ltr x).V ⟶ B.X ⊗ (strS ltr y).V) (L L₀ : SPath Φ y) (M M₀ : SPath Φ x)
    (hL : L.last = w') (hM : M.last = w') (hL₀ : L₀.last = w') (hM₀ : M₀.last = w')
    (h₀ : (strS ltr w').Adm (A := A.tensor (M₀.obj Rs)) (B := B.tensor (L₀.obj Rs))
      (conjLM Rs L₀ M₀ hL₀ hM₀ F)) :
    (strS ltr w').Adm (A := A.tensor (M.obj Rs)) (B := B.tensor (L.obj Rs)) (conjLM Rs L M hL hM F) := by
  have hsm : ((M₀.scal Rs : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (M₀.scal_pos Rs).ne'
  have hsl : ((L₀.scal Rs : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (L₀.scal_pos Rs).ne'
  have e := conj_change (d := d) F (M.mapTo Rs hM) (M₀.mapTo Rs hM₀) (L.mapTo Rs hL) (L₀.mapTo Rs hL₀) _ _
    (M₀.mapTo_iso Rs hM₀) (L₀.mapTo_iso Rs hL₀) hsm hsl
  unfold conjLM
  rw [e]
  have h1 := GStrand.Adm.whisker_obj (strS ltr w') A (hC x hx M₀ M w' hM₀ hM hw)
  have h3 := GStrand.Adm.whisker_obj (strS ltr w') B (hC y hy L L₀ w' hL hL₀ hw)
  exact (h1.comp (h₀.comp h3)).smul _

/-- **Independence of the reductions** (Lemma 44.1: the comparison of reductions makes this independent
of the choices). -/
theorem nAns_of_exists (hC : ∀ w, CompAt Rs w) {A B : PObj (genWordCat d G)} {x y : List (GLetter Φ.n)}
    (hx : Φ.Valid x) (hy : Φ.Valid y) (F : A.X ⊗ (strS ltr x).V ⟶ B.X ⊗ (strS ltr y).V)
    (hg : Φ.grade x ≠ Φ.grade y → F = 0)
    (h : Φ.grade x = Φ.grade y → ∃ (L₀ : SPath Φ y) (M₀ : SPath Φ x) (w₀ : List (GLetter Φ.n))
      (hL₀ : L₀.last = w₀) (hM₀ : M₀.last = w₀), Φ.Irreducible w₀ ∧
        (strS ltr w₀).Adm (A := A.tensor (M₀.obj Rs)) (B := B.tensor (L₀.obj Rs))
          (conjLM Rs L₀ M₀ hL₀ hM₀ F)) :
    NAns Rs A B x y F := by
  refine ⟨hg, fun L M w' hL hM hw => ?_⟩
  by_cases hgr : Φ.grade x = Φ.grade y
  · obtain ⟨L₀, M₀, w₀, hL₀, hM₀, hi, ha⟩ := h hgr
    have hww : w₀ = w' := Φ.reduce_unique hx hx rfl (rtg M₀) (rtg M) (hM₀ ▸ hi) (hM ▸ hw) |>.symm.symm
      |> fun e => by
        have e1 : M₀.last = M.last := Φ.reduce_unique hx hx rfl (rtg M₀) (rtg M) (hM₀ ▸ hi) (hM ▸ hw)
        rw [← hM₀, ← hM, e1]
    subst hww
    exact conjLM_change hC hx hy hw F L L₀ M M₀ hL hM hL₀ hM₀ ha
  · rw [hg hgr]
    unfold conjLM
    simp only [Limits.zero_comp, Limits.comp_zero, MonoidalPreadditive.whiskerLeft_zero]
    exact GStrand.Adm.zero

/-- Conjugation by reduction paths is additive. -/
theorem conjLM_add {A B : PObj (genWordCat d G)} {x y w' : List (GLetter Φ.n)} (L : SPath Φ y) (M : SPath Φ x)
    (hL : L.last = w') (hM : M.last = w') (F F' : A.X ⊗ (strS ltr x).V ⟶ B.X ⊗ (strS ltr y).V) :
    conjLM Rs L M hL hM (F + F') = conjLM Rs L M hL hM F + conjLM Rs L M hL hM F' := by
  unfold conjLM
  simp only [Preadditive.add_comp, Preadditive.comp_add]

/-- Conjugation by reduction paths commutes with scalars. -/
theorem conjLM_smul {A B : PObj (genWordCat d G)} {x y w' : List (GLetter Φ.n)} (L : SPath Φ y) (M : SPath Φ x)
    (hL : L.last = w') (hM : M.last = w') (c : ℂ) (F : A.X ⊗ (strS ltr x).V ⟶ B.X ⊗ (strS ltr y).V) :
    conjLM Rs L M hL hM (c • F) = c • conjLM Rs L M hL hM F := by
  unfold conjLM
  simp only [Linear.smul_comp, Linear.comp_smul]

/-- Conjugation by reduction paths commutes with adjoints. -/
theorem conjLM_adjoint {A B : PObj (genWordCat d G)} {x y w' : List (GLetter Φ.n)} (L : SPath Φ y)
    (M : SPath Φ x) (hL : L.last = w') (hM : M.last = w') (F : A.X ⊗ (strS ltr x).V ⟶ B.X ⊗ (strS ltr y).V) :
    conjLM Rs M L hM hL (d.adjoint F) = d.adjoint (conjLM Rs L M hL hM F) := by
  unfold conjLM
  simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_associator, adjoint_assoc_inv, d.adjoint_adjoint,
    Category.assoc]

namespace NAns

variable {A B E : PObj (genWordCat d G)} {x y z : List (GLetter Φ.n)}

/-- The zero map is a normal answer. -/
theorem zero : NAns Rs A B x y 0 := by
  refine ⟨fun _ => rfl, fun L M w' hL hM _ => ?_⟩
  unfold conjLM
  simp only [Limits.zero_comp, Limits.comp_zero, MonoidalPreadditive.whiskerLeft_zero]
  exact GStrand.Adm.zero

/-- Normal answers are closed under addition. -/
theorem add {F F' : A.X ⊗ (strS ltr x).V ⟶ B.X ⊗ (strS ltr y).V} (hF : NAns Rs A B x y F)
    (hF' : NAns Rs A B x y F') : NAns Rs A B x y (F + F') := by
  refine ⟨fun h => by rw [hF.1 h, hF'.1 h, add_zero], fun L M w' hL hM hw => ?_⟩
  rw [conjLM_add]
  exact (hF.2 L M w' hL hM hw).add (hF'.2 L M w' hL hM hw)

/-- Normal answers are closed under scalar multiplication. -/
theorem smul (c : ℂ) {F : A.X ⊗ (strS ltr x).V ⟶ B.X ⊗ (strS ltr y).V} (hF : NAns Rs A B x y F) :
    NAns Rs A B x y (c • F) := by
  refine ⟨fun h => by rw [hF.1 h, smul_zero], fun L M w' hL hM hw => ?_⟩
  rw [conjLM_smul]
  exact (hF.2 L M w' hL hM hw).smul c

/-- Normal answers are closed under adjoints. -/
theorem adjoint {F : A.X ⊗ (strS ltr x).V ⟶ B.X ⊗ (strS ltr y).V} (hF : NAns Rs A B x y F) :
    NAns Rs B A y x (d.adjoint F) := by
  refine ⟨fun h => by rw [hF.1 (Ne.symm h), map_zero], fun L M w' hL hM hw => ?_⟩
  rw [conjLM_adjoint]
  exact (hF.2 M L w' hM hL hw).adjoint

/-- Normal answers are closed under precomposition with maps of presented objects. -/
theorem pre {A' : PObj (genWordCat d G)} {τ : A'.X ⟶ A.X} (hτ : Mem A' A τ)
    {F : A.X ⊗ (strS ltr x).V ⟶ B.X ⊗ (strS ltr y).V} (hF : NAns Rs A B x y F) :
    NAns Rs A' B x y (τ ▷ _ ≫ F) := by
  refine ⟨fun h => by rw [hF.1 h, Limits.comp_zero], fun L M w' hL hM hw => ?_⟩
  have e : conjLM Rs L M hL hM (τ ▷ _ ≫ F) = (τ ▷ (M.obj Rs).X) ▷ _ ≫ conjLM Rs L M hL hM F := by
    unfold conjLM
    simp only [Category.assoc]
    rw [whisker_exchange_assoc, ← associator_naturality_left_assoc]
  rw [e]
  exact GStrand.Adm.pre (Grading.Mem.whiskerRight' hτ) (hF.2 L M w' hL hM hw)

/-- Normal answers are closed under postcomposition with maps of presented objects. -/
theorem post {B' : PObj (genWordCat d G)} {τ : B.X ⟶ B'.X} (hτ : Mem B B' τ)
    {F : A.X ⊗ (strS ltr x).V ⟶ B.X ⊗ (strS ltr y).V} (hF : NAns Rs A B x y F) :
    NAns Rs A B' x y (F ≫ τ ▷ _) := by
  refine ⟨fun h => by rw [hF.1 h, Limits.zero_comp], fun L M w' hL hM hw => ?_⟩
  have e : conjLM Rs L M hL hM (F ≫ τ ▷ _) = conjLM Rs L M hL hM F ≫ (τ ▷ (L.obj Rs).X) ▷ _ := by
    unfold conjLM
    simp only [Category.assoc]
    rw [← whisker_exchange_assoc, associator_inv_naturality_left]
  rw [e]
  exact GStrand.Adm.post (Grading.Mem.whiskerRight' hτ) (hF.2 L M w' hL hM hw)

end NAns

/-- Conjugating a composite equals `s⁻¹` times the composite of the conjugates through a middle map
    with `n n* = s`. -/
theorem conj_comp_gen {A B E Ma Nb Le Vx Vy Vz Vw : C} (F : A ⊗ Vx ⟶ B ⊗ Vy) (H : B ⊗ Vy ⟶ E ⊗ Vz)
    (m : Vx ⟶ Ma ⊗ Vw) (n : Vy ⟶ Nb ⊗ Vw) (l : Vz ⟶ Le ⊗ Vw) (s : ℂ) (hn : n ≫ d.adjoint n = s • 𝟙 _)
    (hs : s ≠ 0) :
    (α_ _ _ _).hom ≫ A ◁ d.adjoint m ≫ (F ≫ H) ≫ E ◁ l ≫ (α_ _ _ _).inv =
      s⁻¹ • (((α_ _ _ _).hom ≫ A ◁ d.adjoint m ≫ F ≫ B ◁ n ≫ (α_ _ _ _).inv) ≫
        ((α_ _ _ _).hom ≫ B ◁ d.adjoint n ≫ H ≫ E ◁ l ≫ (α_ _ _ _).inv)) := by
  rw [eq_comm, inv_smul_eq_iff₀ hs]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← whiskerLeft_comp_assoc B n, hn, MonoidalLinear.whiskerLeft_smul, whiskerLeft_id, Linear.smul_comp,
    Category.id_comp, Linear.comp_smul, Linear.comp_smul, Linear.comp_smul]

/-- Normal answers between valid strings compose. -/
theorem NAns.comp {A B E : PObj (genWordCat d G)} {x y z : List (GLetter Φ.n)}
    (hx : Φ.Valid x) (hy : Φ.Valid y) {F : A.X ⊗ (strS ltr x).V ⟶ B.X ⊗ (strS ltr y).V}
    {H : B.X ⊗ (strS ltr y).V ⟶ E.X ⊗ (strS ltr z).V} (hF : NAns Rs A B x y F) (hH : NAns Rs B E y z H) :
    NAns Rs A E x z (F ≫ H) := by
  have hzero : Φ.grade x ≠ Φ.grade y ∨ Φ.grade y ≠ Φ.grade z → F ≫ H = 0 := by
    rintro (h | h)
    · rw [hF.1 h, Limits.zero_comp]
    · rw [hH.1 h, Limits.comp_zero]
  refine ⟨fun h => hzero (by by_contra hc; push Not at hc; exact h (hc.1.trans hc.2)), ?_⟩
  intro L M w' hL hM hw
  by_cases hxy : Φ.grade x = Φ.grade y
  · by_cases hyz : Φ.grade y = Φ.grade z
    · obtain ⟨N, hN⟩ := SPath.exists_complete y
      have hNw : N.last = w' := Φ.reduce_unique hy hx hxy.symm (rtg N) (rtg M) hN (hM ▸ hw) |>.trans hM
      have hs : ((N.scal Rs : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (N.scal_pos Rs).ne'
      have e := conj_comp_gen (d := d) F H (M.mapTo Rs hM) (N.mapTo Rs hNw) (L.mapTo Rs hL) _
        (N.mapTo_iso Rs hNw) hs
      unfold conjLM
      rw [e]
      exact ((hF.2 N M w' hNw hM hw).comp (hH.2 L N w' hL hNw hw)).smul _
    · rw [hzero (Or.inr hyz)]
      unfold conjLM
      simp only [Limits.zero_comp, Limits.comp_zero, MonoidalPreadditive.whiskerLeft_zero]
      exact GStrand.Adm.zero
  · rw [hzero (Or.inl hxy)]
    unfold conjLM
    simp only [Limits.zero_comp, Limits.comp_zero, MonoidalPreadditive.whiskerLeft_zero]
    exact GStrand.Adm.zero

/-- **An admissible map between equal strings is an answer.** -/
theorem nAns_of_adm (hC : ∀ w, CompAt Rs w) {A B : PObj (genWordCat d G)} {x : List (GLetter Φ.n)}
    (hx : Φ.Valid x) (hN : Rs.NChecks) {F : A.X ⊗ (strS ltr x).V ⟶ B.X ⊗ (strS ltr x).V}
    (hF : (strS ltr x).Adm F) : NAns Rs A B x x F := by
  refine nAns_of_exists hC hx hx F (fun h => absurd rfl h) (fun _ => ?_)
  obtain ⟨Q, hQ⟩ := SPath.exists_complete x
  exact ⟨Q, Q, Q.last, rfl, rfl, hQ, SPath.adm_conjTo Rs hN Q rfl hF⟩

section ShapesRC

variable {A B A' Vx Vy Vz Vq Mo Lo Fx Fy Fz : C}

/-- The shape of a right context conjugated by reductions followed by the suffix. -/
theorem rc_core_gen (f : A ⊗ Vx ⟶ B ⊗ Vy) (m : Vx ⟶ Mo ⊗ Vz) (l : Vy ⟶ Lo ⊗ Vz)
    (Wx : Vx ⊗ (A' ⊗ Vq) ⟶ Fx ⊗ (Vx ⊗ Vq)) (Wy : Vy ⊗ (A' ⊗ Vq) ⟶ Fy ⊗ (Vy ⊗ Vq))
    (Wz : Vz ⊗ (A' ⊗ Vq) ⟶ Fz ⊗ (Vz ⊗ Vq)) (Nm : Mo ⊗ Fz ⟶ Fx ⊗ Mo) (Nl : Lo ⊗ Fz ⟶ Fy ⊗ Lo)
    (km kl : ℝ) (hkm : (km : ℂ) ≠ 0) (hkl : (kl : ℂ) ≠ 0)
    (hm : m ▷ (A' ⊗ Vq) ≫ (α_ _ _ _).hom ≫ Mo ◁ Wz ≫ (α_ _ _ _).inv ≫ Nm ▷ (Vz ⊗ Vq) =
      (km : ℂ) • (Wx ≫ Fx ◁ (m ▷ Vq ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv))
    (hl : l ▷ (A' ⊗ Vq) ≫ (α_ _ _ _).hom ≫ Lo ◁ Wz ≫ (α_ _ _ _).inv ≫ Nl ▷ (Vz ⊗ Vq) =
      (kl : ℂ) • (Wy ≫ Fy ◁ (l ▷ Vq ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv)) :
    (α_ _ _ _).hom ≫ (A ⊗ Fx) ◁ d.adjoint (m ▷ Vq ≫ (α_ _ _ _).hom) ≫
        (d.adjoint ((α_ _ _ _).hom ≫ A ◁ Wx ≫ (α_ _ _ _).inv) ≫ f ▷ (A' ⊗ Vq) ≫
          ((α_ _ _ _).hom ≫ B ◁ Wy ≫ (α_ _ _ _).inv)) ≫
        (B ⊗ Fy) ◁ (l ▷ Vq ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv =
      ((km : ℂ) * kl)⁻¹ • (((α_ _ _ _).hom ≫ A ◁ d.adjoint Nm ≫ (α_ _ _ _).inv) ▷ (Vz ⊗ Vq) ≫
        (d.adjoint ((α_ _ _ _).hom ≫ (A ⊗ Mo) ◁ Wz ≫ (α_ _ _ _).inv) ≫
          ((α_ _ _ _).hom ≫ A ◁ d.adjoint m ≫ f ≫ B ◁ l ≫ (α_ _ _ _).inv) ▷ (A' ⊗ Vq) ≫
            ((α_ _ _ _).hom ≫ (B ⊗ Lo) ◁ Wz ≫ (α_ _ _ _).inv)) ≫
        ((α_ _ _ _).hom ≫ B ◁ Nl ≫ (α_ _ _ _).inv) ▷ (Vz ⊗ Vq)) := by
  have hl' : Wy ≫ Fy ◁ (l ▷ Vq ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv = ((kl : ℂ))⁻¹ •
      (l ▷ (A' ⊗ Vq) ≫ (α_ _ _ _).hom ≫ Lo ◁ Wz ≫ (α_ _ _ _).inv ≫ Nl ▷ (Vz ⊗ Vq)) := by
    rw [hl, smul_smul, inv_mul_cancel₀ hkl, one_smul]
  have hm' : d.adjoint (Wx ≫ Fx ◁ (m ▷ Vq ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv) = ((km : ℂ))⁻¹ •
      d.adjoint (m ▷ (A' ⊗ Vq) ≫ (α_ _ _ _).hom ≫ Mo ◁ Wz ≫ (α_ _ _ _).inv ≫ Nm ▷ (Vz ⊗ Vq)) := by
    rw [hm, map_smulₛₗ, Complex.conj_ofReal, smul_smul, inv_mul_cancel₀ hkm, one_smul]
  have e1 : (α_ _ _ _).hom ≫ (A ⊗ Fx) ◁ d.adjoint (m ▷ Vq ≫ (α_ _ _ _).hom) ≫
        (d.adjoint ((α_ _ _ _).hom ≫ A ◁ Wx ≫ (α_ _ _ _).inv) ≫ f ▷ (A' ⊗ Vq) ≫
          ((α_ _ _ _).hom ≫ B ◁ Wy ≫ (α_ _ _ _).inv)) ≫
        (B ⊗ Fy) ◁ (l ▷ Vq ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv =
      (α_ A Fx Mo).hom ▷ (Vz ⊗ Vq) ≫ (α_ A (Fx ⊗ Mo) (Vz ⊗ Vq)).hom ≫
        A ◁ d.adjoint (Wx ≫ Fx ◁ (m ▷ Vq ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv) ≫ (α_ A Vx (A' ⊗ Vq)).inv ≫
          f ▷ (A' ⊗ Vq) ≫ (α_ B Vy (A' ⊗ Vq)).hom ≫
          B ◁ (Wy ≫ Fy ◁ (l ▷ Vq ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv) ≫ (α_ B (Fy ⊗ Lo) (Vz ⊗ Vq)).inv ≫
            (α_ B Fy Lo).inv ▷ (Vz ⊗ Vq) := by
    simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_associator,
      adjoint_assoc_inv]
    monoidal
  rw [e1, hl', hm']
  simp only [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, smul_smul]
  rw [mul_comm ((kl : ℂ))⁻¹, ← mul_inv]
  congr 1
  simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_associator,
    adjoint_assoc_inv]
  monoidal

end ShapesRC

/-- Appending a string keeps equality of grades. -/
theorem grade_append_congr {x y : List (GLetter Φ.n)} (q : List (GLetter Φ.n)) (h : Φ.grade x = Φ.grade y) :
    Φ.grade (x ++ q) = Φ.grade (y ++ q) := by
  funext i
  have hi : Φ.expo x i ≡ Φ.expo y i [ZMOD (Φ.ord i : ℤ)] := congrFun h i
  show Φ.expo (x ++ q) i % _ = Φ.expo (y ++ q) i % _
  rw [Φ.expo_append, Φ.expo_append]
  exact hi.add_right _

/-- Equal grades after appending a string give equal grades. -/
theorem grade_append_cancel {x y : List (GLetter Φ.n)} (q : List (GLetter Φ.n))
    (h : Φ.grade (x ++ q) = Φ.grade (y ++ q)) : Φ.grade x = Φ.grade y := by
  funext i
  have hi : Φ.expo (x ++ q) i ≡ Φ.expo (y ++ q) i [ZMOD (Φ.ord i : ℤ)] := congrFun h i
  rw [Φ.expo_append, Φ.expo_append] at hi
  exact hi.add_right_cancel' _

/-- Prepending a string keeps equality of grades. -/
theorem grade_prepend_congr {x y : List (GLetter Φ.n)} (p : List (GLetter Φ.n)) (h : Φ.grade x = Φ.grade y) :
    Φ.grade (p ++ x) = Φ.grade (p ++ y) := by
  funext i
  have hi : Φ.expo x i ≡ Φ.expo y i [ZMOD (Φ.ord i : ℤ)] := congrFun h i
  show Φ.expo (p ++ x) i % _ = Φ.expo (p ++ y) i % _
  rw [Φ.expo_append, Φ.expo_append]
  exact hi.add_left _

/-- Equal grades after prepending a string give equal grades. -/
theorem grade_prepend_cancel {x y : List (GLetter Φ.n)} (p : List (GLetter Φ.n))
    (h : Φ.grade (p ++ x) = Φ.grade (p ++ y)) : Φ.grade x = Φ.grade y := by
  funext i
  have hi : Φ.expo (p ++ x) i ≡ Φ.expo (p ++ y) i [ZMOD (Φ.ord i : ℤ)] := congrFun h i
  rw [Φ.expo_append, Φ.expo_append] at hi
  exact hi.add_left_cancel' _

variable (Rs) in
/-- The commutation with wraps, into a given final string. -/
theorem SPath.slide_comm_to (hN : Rs.NChecks) {w z : List (GLetter Φ.n)} (P : SPath Φ w) (h : P.last = z) :
    ∃ Nc : ∀ Z : C, ((strS ltr w).V ⊗ (Z ⊗ (strS ltr w).Vb)) ⊗ (P.obj Rs).X ⟶
        (P.obj Rs).X ⊗ ((strS ltr z).V ⊗ (Z ⊗ (strS ltr z).Vb)),
      (∀ A : PObj (genWordCat d G), Mem (((strS ltr w).F A).tensor (P.obj Rs))
        ((P.obj Rs).tensor ((strS ltr z).F A)) (Nc A.X)) ∧
      ∀ {Y₀ Y₁ Z : C} (g : Y₀ ⟶ Z ⊗ Y₁),
        P.mapTo Rs h ▷ Y₀ ≫ (α_ _ _ _).hom ≫ (P.obj Rs).X ◁ (strS ltr z).wrapO Z g ≫ (α_ _ _ _).inv ≫
            d.adjoint (Nc Z) ▷ ((strS ltr z).V ⊗ Y₁) =
          ((P.kap Rs : ℝ) : ℂ) • ((strS ltr w).wrapO Z g ≫ _ ◁ (P.mapTo Rs h ▷ Y₁ ≫ (α_ _ _ _).hom) ≫
            (α_ _ _ _).inv) := by
  subst h
  obtain ⟨Nc, hM, hE⟩ := P.slideComm Rs hN
  refine ⟨Nc, hM, fun g => ?_⟩
  have e : P.mapTo Rs (rfl : P.last = P.last) = P.map Rs := by
    simp only [mapTo, eqToHom_refl, whiskerLeft_id, Category.comp_id]
  rw [e]
  exact hE g

/-- Conjugating further by a common reduction keeps admissibility. -/
theorem adm_conjLM_append (hN : Rs.NChecks) {A B : PObj (genWordCat d G)} {x y s w₀ : List (GLetter Φ.n)}
    (F : A.X ⊗ (strS ltr x).V ⟶ B.X ⊗ (strS ltr y).V) (L : SPath Φ y) (M : SPath Φ x) (hL : L.last = s)
    (hM : M.last = s) (Q : SPath Φ s) (hQ : Q.last = w₀)
    (hL' : (L.appendTo hL Q).last = w₀) (hM' : (M.appendTo hM Q).last = w₀)
    (h : (strS ltr s).Adm (A := A.tensor (M.obj Rs)) (B := B.tensor (L.obj Rs)) (conjLM Rs L M hL hM F)) :
    (strS ltr w₀).Adm (A := A.tensor ((M.appendTo hM Q).obj Rs)) (B := B.tensor ((L.appendTo hL Q).obj Rs))
      (conjLM Rs (L.appendTo hL Q) (M.appendTo hM Q) hL' hM' F) := by
  have h1 := SPath.adm_conjTo Rs hN Q hQ h
  have h2 := GStrand.Adm.post (Mem.assoc _ _ _) (GStrand.Adm.pre (Grading.Mem.assoc_inv _ _ _) h1)
  have h3 := GStrand.Adm.post (Grading.Mem.whiskerLeft' (mem_assocTo Rs L hL Q))
    (GStrand.Adm.pre (Grading.Mem.whiskerLeft' (mem_assocTo Rs M hM Q)).adjoint h2)
  refine GStrand.Adm.congr ?_ h3
  unfold conjLM
  rw [appendTo_mapTo Rs L hL Q hQ hL', appendTo_mapTo Rs M hM Q hQ hM']
  simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, adjoint_assoc_inv,
    d.adjoint_associator]
  monoidal

variable (Rs) in
/-- The scalar of every reduction path is positive. -/
theorem SPath.kap_pos : ∀ {w : List (GLetter Φ.n)} (P : SPath Φ w), 0 < P.kap Rs
  | _, SPath.done _ => one_pos
  | _, SPath.step _ rest => mul_pos (Rs.κ_pos _ _) (SPath.kap_pos rest)

variable (ltr) in
/-- **The normal shape of a product** `(A x)(A' x') → (A F_x(A')) (x x')`: `A'` slid to the left of
`x` by the slide isometry,
then the strings joined. -/
def sigmaN (A A' : PObj (genWordCat d G)) (x x' : List (GLetter Φ.n)) :
    (A.X ⊗ (strS ltr x).V) ⊗ (A'.X ⊗ (strS ltr x').V) ⟶
      (A.tensor ((strS ltr x).F A')).X ⊗ (strS ltr (x ++ x')).V :=
  (α_ _ _ _).hom ≫ A.X ◁ (strS ltr x).wrapO A'.X (𝟙 _) ≫ (α_ _ _ _).inv ≫ _ ◁ (splitS ltr x x').e.inv

/-- **The same-string right context is admissible** (Section 44, tensor closure). -/
theorem adm_rc_same {A B : PObj (genWordCat d G)} {z : List (GLetter Φ.n)} (A' : PObj (genWordCat d G))
    (x' : List (GLetter Φ.n)) {F : A.X ⊗ (strS ltr z).V ⟶ B.X ⊗ (strS ltr z).V} (hF : (strS ltr z).Adm F) :
    ((strS ltr z).prod (strS ltr x')).Adm (A := A.tensor ((strS ltr z).F A'))
      (B := B.tensor ((strS ltr z).F A'))
      (d.adjoint ((α_ _ _ _).hom ≫ A.X ◁ (strS ltr z).wrapO A'.X (𝟙 _) ≫ (α_ _ _ _).inv) ≫
        F ▷ (A'.X ⊗ (strS ltr x').V) ≫ ((α_ _ _ _).hom ≫ B.X ◁ (strS ltr z).wrapO A'.X (𝟙 _) ≫
          (α_ _ _ _).inv)) := by
  have h := GStrand.Adm.tensSl (strS ltr z) (strS ltr x') hF (GStrand.Adm.id (S := strS ltr x') A')
  refine GStrand.Adm.congr ?_ h
  unfold GStrand.tensSl GStrand.wrapO
  simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_associator,
    adjoint_assoc_inv, d.adjoint_id, tensorHom_def]
  monoidal

section ShapesRC2

variable {A B A' A2 B2 Vx Vy Vq Vz Vxq Vyq Vzq Mo Lo Mo' Lo' : C}

/-- The splittings and regroupings of reductions followed by a suffix, around a right context. -/
theorem rc_full_gen (f' : (A ⊗ Vx) ⊗ A' ⟶ (B ⊗ Vy) ⊗ A')
    (cA : (A ⊗ Vx) ⊗ A' ⟶ A2 ⊗ (Vx ⊗ Vq)) (cB : (B ⊗ Vy) ⊗ A' ⟶ B2 ⊗ (Vy ⊗ Vq))
    (spx : Vxq ⟶ Vx ⊗ Vq) (spxI : Vx ⊗ Vq ⟶ Vxq) (hx : spxI ≫ spx = 𝟙 _) (hxa : d.adjoint spx = spxI)
    (hxa' : d.adjoint spxI = spx)
    (spy : Vyq ⟶ Vy ⊗ Vq) (spyI : Vy ⊗ Vq ⟶ Vyq) (hy : spyI ≫ spy = 𝟙 _)
    (spz : Vzq ⟶ Vz ⊗ Vq) (spzI : Vz ⊗ Vq ⟶ Vzq) (hza : d.adjoint spzI = spz)
    (m : Vx ⟶ Mo ⊗ Vz) (l : Vy ⟶ Lo ⊗ Vz) (θM : Mo ⟶ Mo') (θL : Lo ⟶ Lo') :
    (α_ _ _ _).hom ≫ A2 ◁ d.adjoint (spx ≫ m ▷ Vq ≫ (α_ _ _ _).hom ≫ Mo ◁ spzI ≫ θM ▷ Vzq) ≫
        (d.adjoint (cA ≫ A2 ◁ spxI) ≫ f' ≫ (cB ≫ B2 ◁ spyI)) ≫
        B2 ◁ (spy ≫ l ▷ Vq ≫ (α_ _ _ _).hom ≫ Lo ◁ spzI ≫ θL ▷ Vzq) ≫ (α_ _ _ _).inv =
      (A2 ◁ d.adjoint θM) ▷ Vzq ≫ (A2 ⊗ Mo) ◁ spz ≫
        ((α_ _ _ _).hom ≫ A2 ◁ d.adjoint (m ▷ Vq ≫ (α_ _ _ _).hom) ≫ (d.adjoint cA ≫ f' ≫ cB) ≫
          B2 ◁ (l ▷ Vq ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv) ≫
        (B2 ⊗ Lo) ◁ spzI ≫ (B2 ◁ θL) ▷ Vzq := by
  have e : (α_ _ _ _).hom ≫ A2 ◁ d.adjoint (spx ≫ m ▷ Vq ≫ (α_ _ _ _).hom ≫ Mo ◁ spzI ≫ θM ▷ Vzq) ≫
        (d.adjoint (cA ≫ A2 ◁ spxI) ≫ f' ≫ (cB ≫ B2 ◁ spyI)) ≫
        B2 ◁ (spy ≫ l ▷ Vq ≫ (α_ _ _ _).hom ≫ Lo ◁ spzI ≫ θL ▷ Vzq) ≫ (α_ _ _ _).inv =
      (A2 ◁ d.adjoint θM) ▷ Vzq ≫ (A2 ⊗ Mo) ◁ spz ≫ (α_ _ _ _).hom ≫
        A2 ◁ (d.adjoint (m ▷ Vq ≫ (α_ _ _ _).hom) ≫ (spxI ≫ spx)) ≫ (d.adjoint cA ≫ f' ≫ cB) ≫
          B2 ◁ ((spyI ≫ spy) ≫ l ▷ Vq ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv ≫ (B2 ⊗ Lo) ◁ spzI ≫
            (B2 ◁ θL) ▷ Vzq := by
    simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_associator,
      adjoint_assoc_inv, hxa, hxa', hza]
    monoidal
  rw [e, hx, hy, Category.comp_id, Category.id_comp]
  monoidal

end ShapesRC2

/-- **Right context** (Section 44: to add a context the subword is first reduced. Its comparison remains admissible
in that context by the closure of the allowed maps): an answer followed by a presented object and a string is an
answer. -/
theorem NAns.rc (hC : ∀ w, CompAt Rs w) (hN : Rs.NChecks) {A B : PObj (genWordCat d G)}
    (A' : PObj (genWordCat d G)) {x y : List (GLetter Φ.n)} (x' : List (GLetter Φ.n)) (hx : Φ.Valid x)
    (hy : Φ.Valid y) (hx' : Φ.Valid x') {f : A.X ⊗ (strS ltr x).V ⟶ B.X ⊗ (strS ltr y).V}
    (hf : NAns Rs A B x y f) :
    NAns Rs (A.tensor ((strS ltr x).F A')) (B.tensor ((strS ltr y).F A')) (x ++ x') (y ++ x')
      (d.adjoint (sigmaN ltr A A' x x') ≫ f ▷ (A'.X ⊗ (strS ltr x').V) ≫ sigmaN ltr B A' y x') := by
  refine nAns_of_exists hC (Φ.valid_append.2 ⟨hx, hx'⟩) (Φ.valid_append.2 ⟨hy, hx'⟩) _ (fun h => ?_)
    (fun h => ?_)
  · rw [hf.1 (fun e => h (grade_append_congr x' e))]
    simp only [MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp, Limits.comp_zero]
  have hg := grade_append_cancel x' h
  obtain ⟨L, hLi⟩ := SPath.exists_complete y
  obtain ⟨M, hMi⟩ := SPath.exists_complete x
  have hML : M.last = L.last := Φ.reduce_unique hx hy hg (rtg M) (rtg L) hMi hLi
  have hLs : (L.sufTo x' (y ++ x') rfl).last = L.last ++ x' := sufTo_last x' L _ rfl
  have hMs : (M.sufTo x' (x ++ x') rfl).last = L.last ++ x' := (sufTo_last x' M _ rfl).trans (by rw [hML])
  obtain ⟨Q, hQ⟩ := SPath.exists_complete (L.last ++ x')
  refine ⟨(L.sufTo x' (y ++ x') rfl).appendTo hLs Q, (M.sufTo x' (x ++ x') rfl).appendTo hMs Q, Q.last,
    appendTo_last _ _ _, appendTo_last _ _ _, hQ, ?_⟩
  refine adm_conjLM_append hN _ _ _ hLs hMs Q rfl _ _ ?_
  -- the core: conjugate by the reductions followed by the suffix
  obtain ⟨NcL, hNL, hEL⟩ := L.slide_comm_to Rs hN rfl
  obtain ⟨NcM, hNM, hEM⟩ := M.slide_comm_to Rs hN hML
  have hkL : ((L.kap Rs : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (L.kap_pos Rs).ne'
  have hkM : ((M.kap Rs : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (M.kap_pos Rs).ne'
  have core := rc_core_gen (d := d) f (M.mapTo Rs hML) (L.mapTo Rs rfl)
    ((strS ltr x).wrapO A'.X (𝟙 (A'.X ⊗ (strS ltr x').V))) ((strS ltr y).wrapO A'.X (𝟙 (A'.X ⊗ (strS ltr x').V)))
    ((strS ltr L.last).wrapO A'.X (𝟙 (A'.X ⊗ (strS ltr x').V)))
    (d.adjoint (NcM A'.X)) (d.adjoint (NcL A'.X)) _ _ hkM hkL (hEM (𝟙 (A'.X ⊗ (strS ltr x').V)))
    (hEL (𝟙 (A'.X ⊗ (strS ltr x').V)))
  have full := rc_full_gen (d := d) (f ▷ (A'.X ⊗ (strS ltr x').V))
    ((α_ _ _ _).hom ≫ A.X ◁ (strS ltr x).wrapO A'.X (𝟙 _) ≫ (α_ _ _ _).inv)
    ((α_ _ _ _).hom ≫ B.X ◁ (strS ltr y).wrapO A'.X (𝟙 _) ≫ (α_ _ _ _).inv)
    (splitE ltr x x') (splitS ltr x x').e.inv (Iso.inv_hom_id _) (splitS ltr x x').e_adj
    (by rw [← (splitS ltr x x').e_adj, d.adjoint_adjoint])
    (splitE ltr y x') (splitS ltr y x').e.inv (Iso.inv_hom_id _)
    (splitE ltr L.last x') (splitS ltr L.last x').e.inv
    (by rw [← (splitS ltr L.last x').e_adj, d.adjoint_adjoint])
    (M.mapTo Rs hML) (L.mapTo Rs rfl) (M.sufθi Rs x' (x ++ x') rfl) (L.sufθi Rs x' (y ++ x') rfl)
  have hX := GStrand.Adm.pre ((Mem.assoc _ _ _).comp ((Grading.Mem.whiskerLeft' (hNM A').adjoint.adjoint).comp
      (Grading.Mem.assoc_inv _ _ _)))
    (GStrand.Adm.post ((Mem.assoc _ _ _).comp ((Grading.Mem.whiskerLeft' (hNL A').adjoint).comp
      (Grading.Mem.assoc_inv _ _ _)))
      (adm_rc_same A' x' (hf.2 L M L.last rfl hML hLi)))
  have hT := ((splitS ltr L.last x').symm.adm (hX.smul (((M.kap Rs : ℂ) * (L.kap Rs : ℂ))⁻¹)))
  have hT2 := GStrand.Adm.post (Grading.Mem.whiskerLeft' (mem_sufθi Rs x' L (y ++ x') rfl))
    (GStrand.Adm.pre (Grading.Mem.whiskerLeft' (mem_sufθi Rs x' M (x ++ x') rfl)).adjoint hT)
  refine GStrand.Adm.congr ?_ hT2
  unfold conjLM sigmaN
  rw [sufTo_mapTo' Rs x' M hML hMs, sufTo_mapTo' Rs x' L rfl hLs]
  have full' := full
  simp only [Category.assoc] at full' ⊢
  rw [full', reassoc_of% core]
  simp only [SIso.symm, Iso.symm_hom, Iso.symm_inv, d.adjoint_whiskerLeft, adjoint_sufθi, Linear.smul_comp,
    Linear.comp_smul, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Category.assoc,
    comp_whiskerRight, whisker_assoc]


/-! ### Reductions behind a prefix -/

/-- A reduction moved behind a prefix. -/
def SPath.consL : (p : List (GLetter Φ.n)) → {x : List (GLetter Φ.n)} → SPath Φ x → SPath Φ (p ++ x)
  | [], _, P => P
  | a :: p, _, P => SPath.cons a (SPath.consL p P)

/-- Prepending a string to a path prepends it to the end. -/
theorem SPath.consL_last : ∀ (p : List (GLetter Φ.n)) {x : List (GLetter Φ.n)} (P : SPath Φ x),
    (P.consL p).last = p ++ P.last
  | [], _, _ => rfl
  | a :: p, _, P => (cons_last a (P.consL p)).trans (congrArg (a :: ·) (SPath.consL_last p P))

/-- Prepending a string keeps a step path a step path. -/
theorem SPath.consL_isStep : ∀ (p : List (GLetter Φ.n)) {x : List (GLetter Φ.n)} (P : SPath Φ x),
    P.IsStep → (P.consL p).IsStep
  | [], _, _, h => h
  | a :: p, _, P, h => by
    have ih := SPath.consL_isStep p P h
    show (SPath.cons a (P.consL p)).IsStep
    revert ih
    cases P.consL p with
    | done => intro ih; exact ih.elim
    | step _ _ => intro _; trivial

/-- Prepending a string to the trivial path gives the trivial path. -/
theorem SPath.consL_done : ∀ (p : List (GLetter Φ.n)) (x : List (GLetter Φ.n)),
    (SPath.done x : SPath Φ x).consL p = SPath.done (p ++ x)
  | [], _ => rfl
  | a :: p, x => by
    show SPath.cons a ((SPath.done x : SPath Φ x).consL p) = _
    rw [SPath.consL_done p x]
    rfl

variable (Rs) in
/-- The regrouping of the wrap of the object of a reduction into the object of the reduction behind a
prefix. -/
def SPath.νL : (p : List (GLetter Φ.n)) → {x : List (GLetter Φ.n)} → (P : SPath Φ x) →
    ((strS ltr p).F (P.obj Rs)).X ⟶ ((P.consL p).obj Rs).X
  | [], _, P => GStrand.uU (P.obj Rs).X
  | a :: p, _, P => (GStrand.letter (ltr a)).eP (strS ltr p) (P.obj Rs).X ≫
      (GStrand.letter (ltr a)).V ◁ (SPath.νL p P ▷ (GStrand.letter (ltr a)).Vb) ≫ (P.consL p).νc Rs a

/-- The comparison map of a prepended step path is a member. -/
theorem SPath.mem_νL : ∀ (p : List (GLetter Φ.n)) {x : List (GLetter Φ.n)} (P : SPath Φ x), P.IsStep →
    Mem ((strS ltr p).F (P.obj Rs)) ((P.consL p).obj Rs) (P.νL Rs p)
  | [], _, P, _ => Pres.mem_ofUnitary (P.obj Rs) (GStrand.uU _) (GStrand.uU_u _) (GStrand.uU_u' _)
  | a :: p, _, P, h => (Pres.mem_ofUnitary _ _ (GStrand.eProgram_u _ _ _) (GStrand.eProgram_u' _ _ _)).comp
      (((GStrand.letter (ltr a)).mem_wrap (SPath.mem_νL p P h)).comp
        (mem_νc Rs a (P.consL p) (SPath.consL_isStep p P h)))

/-- **The map of a reduction behind a prefix is its wrap by the prefix.** -/
theorem SPath.consL_mapTo : ∀ (p : List (GLetter Φ.n)) {x y : List (GLetter Φ.n)} (P : SPath Φ x),
    P.IsStep → ∀ (h : P.last = y) (h' : (P.consL p).last = p ++ y),
    (P.consL p).mapTo Rs h' = splitE ltr p x ≫ (strS ltr p).wrapO (P.obj Rs).X (P.mapTo Rs h) ≫
      P.νL Rs p ▷ ((strS ltr p).V ⊗ (strS ltr y).V) ≫ ((P.consL p).obj Rs).X ◁ (splitS ltr p y).e.inv
  | [], x, y, P, _, h, h' => by
    show P.mapTo Rs h = (λ_ _).inv ≫ (GStrand.unit (genWordCat d G)).wrapO (P.obj Rs).X (P.mapTo Rs h) ≫
      GStrand.uU (P.obj Rs).X ▷ (𝟙_ C ⊗ (strS ltr y).V) ≫ (P.obj Rs).X ◁ (λ_ _).hom
    rw [GStrand.wrapO_unit, GStrand.adjoint_uU]
    unfold GStrand.uU
    monoidal
  | a :: p, x, y, P, hP, h, h' => by
    have hcl : (P.consL p).last = p ++ y := (SPath.consL_last p P).trans (by rw [h])
    have ih := SPath.consL_mapTo p P hP h hcl
    have e := cons_mapTo Rs a (P.consL p) (SPath.consL_isStep p P hP) (p ++ y) hcl h'
    have e' : (P.consL (a :: p)).mapTo Rs h' = (GStrand.letter (ltr a)).wrapO ((P.consL p).obj Rs).X
        ((P.consL p).mapTo Rs hcl) ≫ (P.consL p).νc Rs a ▷ ((GStrand.letter (ltr a)).V ⊗ (strS ltr (p ++ y)).V) :=
      e
    refine e'.trans ?_
    rw [ih, GStrand.wrapO_pre, ← Category.assoc ((strS ltr p).wrapO _ _), GStrand.wrapO_post,
      GStrand.wrapO_obj]
    simp only [Category.assoc]
    rw [whisker_exchange]
    erw [GStrand.wrapO_prod]
    rw [splitE_cons, splitE_inv_cons]
    have eν : P.νL Rs (a :: p) = (GStrand.letter (ltr a)).eP (strS ltr p) (P.obj Rs).X ≫
        (GStrand.letter (ltr a)).V ◁ (P.νL Rs p ▷ (GStrand.letter (ltr a)).Vb) ≫ (P.consL p).νc Rs a := rfl
    rw [eν]
    unfold GStrand.eP
    simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_associator, adjoint_assoc_inv]
    dsimp only [strS, GStrand.prod]
    monoidal

/-- **The same-string left context is admissible** (Section 44, prefix closure). -/
theorem adm_lc_same (B : PObj (genWordCat d G)) (y : List (GLetter Φ.n)) {A A' : PObj (genWordCat d G)}
    {z : List (GLetter Φ.n)} {F : A.X ⊗ (strS ltr z).V ⟶ A'.X ⊗ (strS ltr z).V} (hF : (strS ltr z).Adm F) :
    ((strS ltr y).prod (strS ltr z)).Adm (A := B.tensor ((strS ltr y).F A)) (B := B.tensor ((strS ltr y).F A'))
      (d.adjoint ((α_ _ _ _).hom ≫ B.X ◁ (strS ltr y).wrapO A.X (𝟙 _) ≫ (α_ _ _ _).inv) ≫
        (B.X ⊗ (strS ltr y).V) ◁ F ≫ ((α_ _ _ _).hom ≫ B.X ◁ (strS ltr y).wrapO A'.X (𝟙 _) ≫
          (α_ _ _ _).inv)) := by
  have h := GStrand.Adm.tensSl (strS ltr y) (strS ltr z) (GStrand.Adm.id (S := strS ltr y) B) hF
  refine GStrand.Adm.congr ?_ h
  unfold GStrand.tensSl GStrand.wrapO
  simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_associator,
    adjoint_assoc_inv, d.adjoint_id, tensorHom_def]
  monoidal

section ShapesLC

variable {B A Po N Vx Vz Vxx Vzz : C}

/-- The shape of Σ followed by a wrapped reduction. -/
theorem sc_gen (S : GStrand (genWordCat d G)) (m : Vx ⟶ Po ⊗ Vz) (sx : Vxx ⟶ S.V ⊗ Vx)
    (sxI : S.V ⊗ Vx ⟶ Vxx) (hx : sxI ≫ sx = 𝟙 _) (szI : S.V ⊗ Vz ⟶ Vzz) (ν : S.V ⊗ (Po ⊗ S.Vb) ⟶ N) :
    ((α_ _ _ _).hom ≫ B ◁ S.wrapO A (𝟙 (A ⊗ Vx)) ≫ (α_ _ _ _).inv ≫ _ ◁ sxI) ≫
        (B ⊗ (S.V ⊗ (A ⊗ S.Vb))) ◁ (sx ≫ S.wrapO Po m ≫ ν ▷ (S.V ⊗ Vz) ≫ N ◁ szI) ≫ (α_ _ _ _).inv =
      (B ⊗ S.V) ◁ (A ◁ m ≫ (α_ _ _ _).inv) ≫ ((α_ _ _ _).hom ≫ B ◁ S.wrapO (A ⊗ Po) (𝟙 _) ≫
        (α_ _ _ _).inv) ≫ (B ◁ (d.adjoint (muE S.ev A Po) ≫ (S.V ⊗ (A ⊗ S.Vb)) ◁ ν) ≫ (α_ _ _ _).inv) ▷
          (S.V ⊗ Vz) ≫ _ ◁ szI := by
  have e1 := S.wrapO_comp (𝟙 (A ⊗ Vx)) m
  have e2 := S.wrapO_pre (A ⊗ Po) (A ◁ m ≫ (α_ _ _ _).inv) (𝟙 _)
  rw [Category.id_comp] at e1
  rw [Category.comp_id] at e2
  have eL : ((α_ _ _ _).hom ≫ B ◁ S.wrapO A (𝟙 (A ⊗ Vx)) ≫ (α_ _ _ _).inv ≫ _ ◁ sxI) ≫
        (B ⊗ (S.V ⊗ (A ⊗ S.Vb))) ◁ (sx ≫ S.wrapO Po m ≫ ν ▷ (S.V ⊗ Vz) ≫ N ◁ szI) ≫ (α_ _ _ _).inv =
      (α_ _ _ _).hom ≫ B ◁ (S.wrapO A (𝟙 (A ⊗ Vx)) ≫ (S.V ⊗ (A ⊗ S.Vb)) ◁ S.wrapO Po m ≫ (α_ _ _ _).inv) ≫
        (α_ _ _ _).inv ≫ ((B ◁ ((S.V ⊗ (A ⊗ S.Vb)) ◁ ν)) ▷ (S.V ⊗ Vz) ≫ (α_ _ _ _).inv ▷ (S.V ⊗ Vz)) ≫
          _ ◁ szI := by
    have : (B ⊗ (S.V ⊗ (A ⊗ S.Vb))) ◁ (sxI ≫ sx) = 𝟙 _ := by rw [hx, whiskerLeft_id]
    calc _ = (α_ _ _ _).hom ≫ B ◁ S.wrapO A (𝟙 (A ⊗ Vx)) ≫ (α_ _ _ _).inv ≫
          (B ⊗ (S.V ⊗ (A ⊗ S.Vb))) ◁ (sxI ≫ sx) ≫
          (B ⊗ (S.V ⊗ (A ⊗ S.Vb))) ◁ (S.wrapO Po m ≫ ν ▷ (S.V ⊗ Vz) ≫ N ◁ szI) ≫ (α_ _ _ _).inv := by
            simp only [whiskerLeft_comp, Category.assoc]
      _ = _ := by
        rw [this, Category.id_comp]
        monoidal
  rw [eL, ← e1, e2]
  monoidal

/-- The shape of Σ followed by the empty reduction. -/
theorem sd_gen (S : GStrand (genWordCat d G)) (sxI : S.V ⊗ Vx ⟶ Vxx) :
    ((α_ _ _ _).hom ≫ B ◁ S.wrapO A (𝟙 (A ⊗ Vx)) ≫ (α_ _ _ _).inv ≫ _ ◁ sxI) ≫
        (B ⊗ (S.V ⊗ (A ⊗ S.Vb))) ◁ (λ_ Vxx).inv ≫ (α_ _ _ _).inv =
      (B ⊗ S.V) ◁ (A ◁ (λ_ Vx).inv ≫ (α_ _ _ _).inv) ≫ ((α_ _ _ _).hom ≫ B ◁ S.wrapO (A ⊗ 𝟙_ C) (𝟙 _) ≫
        (α_ _ _ _).inv) ≫ (B ◁ (S.V ◁ ((ρ_ A).hom ▷ S.Vb)) ≫ (ρ_ _).inv) ▷ (S.V ⊗ Vx) ≫ _ ◁ sxI := by
  have e := S.wrapO_obj (𝟙 (A ⊗ Vx)) (ρ_ A).inv
  have e2 := S.wrapO_pre (A ⊗ 𝟙_ C) (A ◁ (λ_ Vx).inv ≫ (α_ _ _ _).inv) (𝟙 _)
  have e3 : (A ◁ (λ_ Vx).inv ≫ (α_ _ _ _).inv) ≫ 𝟙 _ = 𝟙 (A ⊗ Vx) ≫ (ρ_ A).inv ▷ Vx := by monoidal
  rw [e3, e] at e2
  calc _ = (α_ _ _ _).hom ≫ B ◁ (S.wrapO A (𝟙 (A ⊗ Vx)) ≫ (S.V ◁ ((ρ_ A).inv ▷ S.Vb)) ▷ (S.V ⊗ Vx)) ≫
        (α_ _ _ _).inv ≫ (B ◁ (S.V ◁ ((ρ_ A).hom ▷ S.Vb)) ≫ (ρ_ _).inv) ▷ (S.V ⊗ Vx) ≫ _ ◁ sxI := by
          simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
          monoidal
    _ = _ := by
      rw [e2]
      monoidal

end ShapesLC

variable (Rs) in
/-- **Σ followed by a reduction behind the prefix** is the reduction in front of Σ, up to a map of `T`. -/
theorem sigma_consL (B A : PObj (genWordCat d G)) (y : List (GLetter Φ.n)) {x z : List (GLetter Φ.n)}
    (P : SPath Φ x) (hP : P.IsStep) (h : P.last = z) (h' : (P.consL y).last = y ++ z) :
    sigmaN ltr B A y x ≫ (B.tensor ((strS ltr y).F A)).X ◁ (P.consL y).mapTo Rs h' ≫ (α_ _ _ _).inv =
      (B.X ⊗ (strS ltr y).V) ◁ (A.X ◁ P.mapTo Rs h ≫ (α_ _ _ _).inv) ≫
        ((α_ _ _ _).hom ≫ B.X ◁ (strS ltr y).wrapO _ (𝟙 _) ≫ (α_ _ _ _).inv) ≫
          (B.X ◁ (d.adjoint (muE (strS ltr y).ev A.X (P.obj Rs).X) ≫
            ((strS ltr y).F A).X ◁ P.νL Rs y) ≫ (α_ _ _ _).inv) ▷ ((strS ltr y).V ⊗ (strS ltr z).V) ≫
          _ ◁ (splitS ltr y z).e.inv := by
  rw [SPath.consL_mapTo y P hP h h']
  unfold sigmaN
  exact sc_gen (B := B.X) (strS ltr y) (P.mapTo Rs h) (splitE ltr y x) (splitS ltr y x).e.inv
    (Iso.inv_hom_id _) (splitS ltr y z).e.inv (P.νL Rs y)

variable (Rs) in
/-- The comparison of prepending to a step path is a member. -/
theorem mem_sigma_consL (B A : PObj (genWordCat d G)) (y : List (GLetter Φ.n)) {x : List (GLetter Φ.n)}
    (P : SPath Φ x) (hP : P.IsStep) :
    Mem (B.tensor ((strS ltr y).F (A.tensor (P.obj Rs)))) ((B.tensor ((strS ltr y).F A)).tensor ((P.consL y).obj Rs))
      (B.X ◁ (d.adjoint (muE (strS ltr y).ev A.X (P.obj Rs).X) ≫
        ((strS ltr y).F A).X ◁ P.νL Rs y) ≫ (α_ _ _ _).inv) :=
  (Grading.Mem.whiskerLeft' (((strS ltr y).mem_mu A (P.obj Rs)).adjoint.comp
    (Grading.Mem.whiskerLeft' (SPath.mem_νL (Rs := Rs) y P hP)))).comp (Grading.Mem.assoc_inv _ _ _)

variable (Rs) in
/-- **Σ followed by a reduction behind the prefix**, for any reduction. -/
theorem sigma_consL' (B A : PObj (genWordCat d G)) (y : List (GLetter Φ.n)) {x z : List (GLetter Φ.n)}
    (P : SPath Φ x) (h : P.last = z) (h' : (P.consL y).last = y ++ z) :
    ∃ τ : B.X ⊗ ((strS ltr y).F (A.tensor (P.obj Rs))).X ⟶
        (B.tensor ((strS ltr y).F A)).X ⊗ ((P.consL y).obj Rs).X,
      Mem (B.tensor ((strS ltr y).F (A.tensor (P.obj Rs))))
        ((B.tensor ((strS ltr y).F A)).tensor ((P.consL y).obj Rs)) τ ∧
      sigmaN ltr B A y x ≫ (B.tensor ((strS ltr y).F A)).X ◁ (P.consL y).mapTo Rs h' ≫ (α_ _ _ _).inv =
        (B.X ⊗ (strS ltr y).V) ◁ (A.X ◁ P.mapTo Rs h ≫ (α_ _ _ _).inv) ≫
          ((α_ _ _ _).hom ≫ B.X ◁ (strS ltr y).wrapO _ (𝟙 _) ≫ (α_ _ _ _).inv) ≫
            τ ▷ ((strS ltr y).V ⊗ (strS ltr z).V) ≫ _ ◁ (splitS ltr y z).e.inv := by
  cases P with
  | step s rest =>
    exact ⟨_, mem_sigma_consL Rs B A y (SPath.step s rest) trivial,
      sigma_consL Rs B A y (SPath.step s rest) trivial h h'⟩
  | done x =>
    revert h'
    rw [SPath.consL_done]
    intro h'
    subst h
    have e1 : (SPath.done x : SPath Φ x).mapTo Rs rfl = (λ_ _).inv := by
      simp only [mapTo, map]
      erw [eqToHom_refl, whiskerLeft_id, Category.comp_id]
    have e2 : (SPath.done (y ++ x) : SPath Φ (y ++ x)).mapTo Rs h' = (λ_ _).inv := by
      simp only [mapTo, map]
      erw [eqToHom_refl, whiskerLeft_id, Category.comp_id]
    refine ⟨B.X ◁ ((strS ltr y).V ◁ ((ρ_ A.X).hom ▷ (strS ltr y).Vb)) ≫ (ρ_ _).inv,
      (Grading.Mem.whiskerLeft' ((strS ltr y).mem_wrap (Mem.rightUnitor A))).comp (GStrand.mem_rho_inv _), ?_⟩
    erw [e1, e2]
    unfold sigmaN
    exact sd_gen (B := B.X) (strS ltr y) (splitS ltr y x).e.inv

section ShapesLC2

variable {B A A' Y Y' Vb Vx Vx' Vz Vxx Vxx' Vzz Mo Lo Po Qo WA WA' U : C}

/-- The conjugate of a left context by reductions behind the prefix. -/
theorem lc_gen (F : A ⊗ Vx ⟶ A' ⊗ Vx') (xA : (B ⊗ Vb) ⊗ (A ⊗ Vx) ⟶ Y ⊗ Vxx)
    (xA' : (B ⊗ Vb) ⊗ (A' ⊗ Vx') ⟶ Y' ⊗ Vxx') (m' : Vxx ⟶ Mo ⊗ Vzz) (l' : Vxx' ⟶ Lo ⊗ Vzz)
    (m : Vx ⟶ Po ⊗ Vz) (l : Vx' ⟶ Qo ⊗ Vz) (WA0 : (B ⊗ Vb) ⊗ ((A ⊗ Po) ⊗ Vz) ⟶ WA ⊗ U)
    (WA1 : (B ⊗ Vb) ⊗ ((A' ⊗ Qo) ⊗ Vz) ⟶ WA' ⊗ U) (τA : WA ⟶ Y ⊗ Mo) (τA' : WA' ⟶ Y' ⊗ Lo)
    (s : Vzz ⟶ U) (sI : U ⟶ Vzz) (hs : d.adjoint sI = s)
    (hA : xA ≫ Y ◁ m' ≫ (α_ _ _ _).inv =
      (B ⊗ Vb) ◁ (A ◁ m ≫ (α_ _ _ _).inv) ≫ WA0 ≫ τA ▷ U ≫ _ ◁ sI)
    (hA' : xA' ≫ Y' ◁ l' ≫ (α_ _ _ _).inv =
      (B ⊗ Vb) ◁ (A' ◁ l ≫ (α_ _ _ _).inv) ≫ WA1 ≫ τA' ▷ U ≫ _ ◁ sI) :
    (α_ _ _ _).hom ≫ Y ◁ d.adjoint m' ≫ (d.adjoint xA ≫ (B ⊗ Vb) ◁ F ≫ xA') ≫ Y' ◁ l' ≫ (α_ _ _ _).inv =
      _ ◁ s ≫ d.adjoint τA ▷ U ≫ (d.adjoint WA0 ≫
        (B ⊗ Vb) ◁ ((α_ _ _ _).hom ≫ A ◁ d.adjoint m ≫ F ≫ A' ◁ l ≫ (α_ _ _ _).inv) ≫ WA1) ≫
          τA' ▷ U ≫ _ ◁ sI := by
  have e : (α_ _ _ _).hom ≫ Y ◁ d.adjoint m' ≫ (d.adjoint xA ≫ (B ⊗ Vb) ◁ F ≫ xA') ≫ Y' ◁ l' ≫
      (α_ _ _ _).inv = d.adjoint (xA ≫ Y ◁ m' ≫ (α_ _ _ _).inv) ≫ (B ⊗ Vb) ◁ F ≫
        (xA' ≫ Y' ◁ l' ≫ (α_ _ _ _).inv) := by
    simp only [d.adjoint_comp, d.adjoint_whiskerLeft, adjoint_assoc_inv, Category.assoc]
  rw [e, hA, hA']
  simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, adjoint_assoc_inv,
    d.adjoint_associator, hs]
  monoidal

end ShapesLC2

/-- **Left context** (Section 44: to add a context the subword is first reduced): a presented object and a string
followed by an answer is an answer. -/
theorem NAns.lc (hC : ∀ w, CompAt Rs w) (hN : Rs.NChecks) (B : PObj (genWordCat d G))
    (y : List (GLetter Φ.n)) {A A' : PObj (genWordCat d G)} {x x' : List (GLetter Φ.n)} (hy : Φ.Valid y)
    (hx : Φ.Valid x) (hx' : Φ.Valid x') {f : A.X ⊗ (strS ltr x).V ⟶ A'.X ⊗ (strS ltr x').V}
    (hf : NAns Rs A A' x x' f) :
    NAns Rs (B.tensor ((strS ltr y).F A)) (B.tensor ((strS ltr y).F A')) (y ++ x) (y ++ x')
      (d.adjoint (sigmaN ltr B A y x) ≫ (B.X ⊗ (strS ltr y).V) ◁ f ≫ sigmaN ltr B A' y x') := by
  refine nAns_of_exists hC (Φ.valid_append.2 ⟨hy, hx⟩) (Φ.valid_append.2 ⟨hy, hx'⟩) _ (fun h => ?_)
    (fun h => ?_)
  · rw [hf.1 (fun e => h (grade_prepend_congr y e))]
    simp only [MonoidalPreadditive.whiskerLeft_zero, Limits.zero_comp, Limits.comp_zero]
  have hg := grade_prepend_cancel y h
  obtain ⟨L, hLi⟩ := SPath.exists_complete x'
  obtain ⟨M, hMi⟩ := SPath.exists_complete x
  have hML : M.last = L.last := Φ.reduce_unique hx hx' hg (rtg M) (rtg L) hMi hLi
  have hLs : (L.consL y).last = y ++ L.last := SPath.consL_last y L
  have hMs : (M.consL y).last = y ++ L.last := (SPath.consL_last y M).trans (by rw [hML])
  obtain ⟨Q, hQ⟩ := SPath.exists_complete (y ++ L.last)
  refine ⟨(L.consL y).appendTo hLs Q, (M.consL y).appendTo hMs Q, Q.last,
    appendTo_last _ _ _, appendTo_last _ _ _, hQ, ?_⟩
  refine adm_conjLM_append hN _ _ _ hLs hMs Q rfl _ _ ?_
  obtain ⟨τA, hτA, eA⟩ := sigma_consL' Rs B A y M hML hMs
  obtain ⟨τA', hτA', eA'⟩ := sigma_consL' Rs B A' y L rfl hLs
  have hX := GStrand.Adm.post hτA' (GStrand.Adm.pre hτA.adjoint
    (adm_lc_same B y (hf.2 L M L.last rfl hML hLi)))
  have hT := (splitS ltr y L.last).symm.adm hX
  refine GStrand.Adm.congr ?_ hT
  unfold conjLM
  rw [lc_gen (d := d) f _ _ _ _ (M.mapTo Rs hML) (L.mapTo Rs rfl) _ _ τA τA' (splitE ltr y L.last)
    (splitS ltr y L.last).e.inv
    (by rw [← (splitS ltr y L.last).e_adj, d.adjoint_adjoint]) eA eA']
  simp only [SIso.symm, Iso.symm_hom, Iso.symm_inv, conjLM, Category.assoc]

/-- A wrap of the identity is an isometry up to `λ`. -/
theorem GStrand.wrapO_id_iso (S : GStrand (genWordCat d G)) (Z Y : C) :
    S.wrapO Z (𝟙 (Z ⊗ Y)) ≫ d.adjoint (S.wrapO Z (𝟙 (Z ⊗ Y))) = (S.lam : ℂ) • 𝟙 _ := by
  have e : S.wrapO Z (𝟙 (Z ⊗ Y)) ≫ d.adjoint (S.wrapO Z (𝟙 (Z ⊗ Y))) =
      (α_ _ _ _).inv ≫ (S.slide Z ≫ d.adjoint (S.slide Z)) ▷ Y ≫ (α_ _ _ _).hom := by
    unfold GStrand.wrapO
    simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_associator,
      adjoint_assoc_inv, d.adjoint_id]
    monoidal
  rw [e, S.slide_iso]
  simp only [MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, Iso.inv_hom_id]

section ShapesT

variable {A Z Y U : C}

/-- The wrapped map composed with an inverse pair times its adjoint is the strand scalar times the
    identity. -/
theorem sig_iso_gen (S : GStrand (genWordCat d G)) (sI : S.V ⊗ Y ⟶ U) (s : U ⟶ S.V ⊗ Y)
    (hs : sI ≫ s = 𝟙 _) (hsa : d.adjoint sI = s) :
    ((α_ _ _ _).hom ≫ A ◁ S.wrapO Z (𝟙 (Z ⊗ Y)) ≫ (α_ _ _ _).inv ≫ _ ◁ sI) ≫
        d.adjoint ((α_ _ _ _).hom ≫ A ◁ S.wrapO Z (𝟙 (Z ⊗ Y)) ≫ (α_ _ _ _).inv ≫ _ ◁ sI) =
      (S.lam : ℂ) • 𝟙 _ := by
  have e : ((α_ _ _ _).hom ≫ A ◁ S.wrapO Z (𝟙 (Z ⊗ Y)) ≫ (α_ _ _ _).inv ≫ _ ◁ sI) ≫
        d.adjoint ((α_ _ _ _).hom ≫ A ◁ S.wrapO Z (𝟙 (Z ⊗ Y)) ≫ (α_ _ _ _).inv ≫ _ ◁ sI) =
      (α_ _ _ _).hom ≫ A ◁ S.wrapO Z (𝟙 (Z ⊗ Y)) ≫ (α_ _ _ _).inv ≫ _ ◁ (sI ≫ s) ≫ (α_ _ _ _).hom ≫
        A ◁ d.adjoint (S.wrapO Z (𝟙 (Z ⊗ Y))) ≫ (α_ _ _ _).inv := by
    simp only [d.adjoint_comp, d.adjoint_whiskerLeft, adjoint_assoc_inv, d.adjoint_associator, hsa,
      whiskerLeft_comp, Category.assoc]
  rw [e, hs, whiskerLeft_id, Category.id_comp, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc,
    S.wrapO_id_iso, MonoidalLinear.whiskerLeft_smul, whiskerLeft_id, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, Iso.hom_inv_id]

end ShapesT

/-- The map `sigmaN` followed by its adjoint is the scale of the strand times the identity. -/
theorem sigmaN_iso (A A' : PObj (genWordCat d G)) (x x' : List (GLetter Φ.n)) :
    sigmaN ltr A A' x x' ≫ d.adjoint (sigmaN ltr A A' x x') = ((strS ltr x).lam : ℂ) • 𝟙 _ :=
  sig_iso_gen (A := A.X) (strS ltr x) (splitS ltr x x').e.inv (splitE ltr x x') (Iso.inv_hom_id _)
    (by rw [← (splitS ltr x x').e_adj, d.adjoint_adjoint])

/-- **Tensor products of answers** (Section 44): the product of two answers in normal shape is an answer. -/
theorem NAns.tensor (hC : ∀ w, CompAt Rs w) (hN : Rs.NChecks) {A B A' B' : PObj (genWordCat d G)}
    {x y x' y' : List (GLetter Φ.n)} (hx : Φ.Valid x) (hy : Φ.Valid y) (hx' : Φ.Valid x') (hy' : Φ.Valid y')
    {F : A.X ⊗ (strS ltr x).V ⟶ B.X ⊗ (strS ltr y).V} {H : A'.X ⊗ (strS ltr x').V ⟶ B'.X ⊗ (strS ltr y').V}
    (hF : NAns Rs A B x y F) (hH : NAns Rs A' B' x' y' H) :
    NAns Rs (A.tensor ((strS ltr x).F A')) (B.tensor ((strS ltr y).F B')) (x ++ x') (y ++ y')
      (d.adjoint (sigmaN ltr A A' x x') ≫ (F ⊗ₘ H) ≫ sigmaN ltr B B' y y') := by
  have h1 := NAns.rc hC hN A' x' hx hy hx' hF
  have h2 := NAns.lc hC hN B y hy hx' hy' hH
  have h3 := (h1.comp (Φ.valid_append.2 ⟨hx, hx'⟩) (Φ.valid_append.2 ⟨hy, hx'⟩) h2).smul
    (((strS ltr y).lam : ℂ))⁻¹
  have hl : (((strS ltr y).lam : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (GStrand.lam_pos _).ne'
  convert h3 using 1
  have e := sigmaN_iso (ltr := ltr) B A' y x'
  rw [tensorHom_def]
  simp only [Category.assoc]
  rw [← Category.assoc (sigmaN ltr B A' y x'), e]
  simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, inv_mul_cancel₀ hl, one_smul]

end SymPlGH.Decision.Spaces.Graded
