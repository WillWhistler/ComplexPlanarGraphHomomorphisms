module

public import SymPlGH.Evaluation.Odd.Chains.CentralCorner

/-!
# The corner of a passage (Lemma 15.16)

See Lemma 15.16 and its proof (the `p`-corner of `F(c^S)` is a passage of `P_p := p calA`
through `E_p`, natural for its composition, unit and adjoint: the S-host; it gives the host `c_z` through `zEz`).

A unitary passage `c : Z ⊗ D' → D' ⊗ Z` of a Frobenius algebra `Z` through `D'` that commutes with
the projection of a Frobenius retract `E` of `Z` and with the range projection of an isometry
`k : D → D'` restricts to a unitary passage of `E` through `D` (`PassageCorner.passage`):
`c_E = (s ⊗ k) c (k^* ⊗ s^*)`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- **A corner of a passage**: a retract `E` of the passing algebra `Z` and an isometry `k : D → D'`
whose projections commute with the passage. -/
structure PassageCorner {Z : FrobeniusAlgebra d} (R : FrobeniusRetract Z) {D' : C}
    (c : Passage d Z.obj D') where
  D : C
  k : D ⟶ D'
  kiso : k ≫ d.adjoint k = 𝟙 D
  commZ : ((R.r ≫ R.s) ▷ D') ≫ c.map = c.map ≫ (D' ◁ (R.r ≫ R.s))
  commD : (Z.obj ◁ (d.adjoint k ≫ k)) ≫ c.map = c.map ≫ ((d.adjoint k ≫ k) ▷ Z.obj)

namespace FrobeniusRetract

variable {Z : FrobeniusAlgebra d} (R : FrobeniusRetract Z)

/-- The retraction absorbs the idempotent `r ≫ s`. -/
theorem pi_r : (R.r ≫ R.s) ≫ R.r = R.r := by rw [Category.assoc, R.sr', Category.comp_id]

/-- The adjoint of the retraction is the section. -/
theorem adjoint_r : d.adjoint R.r = R.s := by unfold r; rw [d.adjoint_adjoint]

/-- **`s` is multiplicative**: `(s ⊗ s) m = m_E s` (the adjoint of the comultiplicativity of `r`). -/
theorem s_mul : (R.s ▷ R.E) ≫ (Z.obj ◁ R.s) ≫ Z.mul = R.mul ≫ R.s := by
  have h := congrArg d.adjoint R.hcomul
  simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_adjoint,
    Category.assoc] at h
  rw [MonoidalCategory.whisker_exchange_assoc] at h
  exact h

/-- The section is fixed by `r ≫ s`. -/
theorem s_pi : R.s ≫ (R.r ≫ R.s) = R.s := by rw [← Category.assoc, R.sr', Category.id_comp]

end FrobeniusRetract

/-- **A unitary passage natural for the product is natural for the coproduct.** -/
theorem comulNatural_of_mulNatural (A : FrobeniusAlgebra d) {X : C} (P : Passage d A.obj X)
    (h : P.MulNatural A) : ComulNatural A P := by
  unfold Passage.MulNatural at h
  unfold ComulNatural
  set T := (α_ A.obj A.obj X).hom ≫ (A.obj ◁ P.map) ≫ (α_ A.obj X A.obj).inv ≫
    (P.map ▷ A.obj) ≫ (α_ X A.obj A.obj).hom with hT
  have hTT : d.adjoint T ≫ T = 𝟙 _ := by
    rw [hT]
    simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight,
      d.adjoint_associator, adjoint_associator_inv, Category.assoc, Iso.inv_hom_id_assoc]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, P.unitary_right,
      MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.hom_inv_id_assoc,
      ← MonoidalCategory.comp_whiskerRight_assoc, P.unitary_right,
      MonoidalCategory.id_whiskerRight, Category.id_comp, Iso.inv_hom_id]
  have h2 : (A.mul ▷ X) ≫ P.map = T ≫ (X ◁ A.mul) := by rw [h, hT]; simp only [Category.assoc]
  have ha := congrArg d.adjoint h2
  rw [d.adjoint_comp, d.adjoint_comp, d.adjoint_whiskerRight, d.adjoint_whiskerLeft] at ha
  calc P.map ≫ (X ◁ d.adjoint A.mul)
      = P.map ≫ ((X ◁ d.adjoint A.mul) ≫ d.adjoint T) ≫ T := by
        rw [Category.assoc, hTT, Category.comp_id]
    _ = (P.map ≫ d.adjoint P.map) ≫ (d.adjoint A.mul ▷ X) ≫ T := by
        rw [← ha]; simp only [Category.assoc]
    _ = (d.adjoint A.mul ▷ X) ≫ T := by rw [P.unitary_left, Category.id_comp]

namespace PassageCorner

variable {Z : FrobeniusAlgebra d} {R : FrobeniusRetract Z} {D' : C} {c : Passage d Z.obj D'}
  (P : PassageCorner R c)

/-- The isometry `k` is fixed by its range projection. -/
theorem k_pi : P.k ≫ (d.adjoint P.k ≫ P.k) = P.k := by rw [← Category.assoc, P.kiso, Category.id_comp]

/-- `c` cut on the corner of `D'` and read into `E` on the output. -/
def c0 : Z.obj ⊗ P.D ⟶ D' ⊗ R.E := (Z.obj ◁ P.k) ≫ c.map ≫ (D' ◁ R.r)

/-- **The corner of the passage**: `(s ⊗ k) c (k^* ⊗ r)`. -/
def map : R.E ⊗ P.D ⟶ P.D ⊗ R.E := (R.s ▷ P.D) ≫ P.c0 ≫ (d.adjoint P.k ▷ R.E)

/-- The corner passage `c0` is fixed by the range projection of `k` on its target. -/
theorem c0_pi : P.c0 ≫ ((d.adjoint P.k ≫ P.k) ▷ R.E) = P.c0 := by
  unfold c0
  simp only [Category.assoc]
  rw [MonoidalCategory.whisker_exchange, ← reassoc_of% P.commD,
    ← MonoidalCategory.whiskerLeft_comp_assoc, P.k_pi]

/-- The corner passage absorbs `r ≫ s` on its source. -/
theorem pi_c0 : ((R.r ≫ R.s) ▷ P.D) ≫ P.c0 = P.c0 := by
  unfold c0
  rw [← MonoidalCategory.whisker_exchange_assoc, reassoc_of% P.commZ,
    ← MonoidalCategory.whiskerLeft_comp, R.pi_r]

/-- `(r ⊗ 1) c_E = c0 (k^* ⊗ 1)`. -/
theorem r_map : (R.r ▷ P.D) ≫ P.map = P.c0 ≫ (d.adjoint P.k ▷ R.E) := by
  unfold map
  rw [← MonoidalCategory.comp_whiskerRight_assoc, reassoc_of% P.pi_c0]

/-- `c_E (k ⊗ 1) = (s ⊗ 1) c0`. -/
theorem map_k : P.map ≫ (P.k ▷ R.E) = (R.s ▷ P.D) ≫ P.c0 := by
  unfold map
  simp only [Category.assoc]
  rw [← MonoidalCategory.comp_whiskerRight, P.c0_pi]

/-- The adjoint of the corner passage `c0`, written through the section, the passage and `k`. -/
theorem adjoint_c0 : d.adjoint P.c0 = (D' ◁ R.s) ≫ d.adjoint c.map ≫ (Z.obj ◁ d.adjoint P.k) := by
  unfold c0
  simp only [d.adjoint_comp, d.adjoint_whiskerLeft, R.adjoint_r, Category.assoc]

/-- The corner passage followed by its adjoint is `r ≫ s` whiskered. -/
theorem c0_c0adj : P.c0 ≫ d.adjoint P.c0 = (R.r ≫ R.s) ▷ P.D := by
  rw [P.adjoint_c0]
  unfold c0
  have u := c.unitary_left
  calc ((Z.obj ◁ P.k) ≫ c.map ≫ (D' ◁ R.r)) ≫ (D' ◁ R.s) ≫ d.adjoint c.map ≫
        (Z.obj ◁ d.adjoint P.k)
      = (Z.obj ◁ P.k) ≫ (c.map ≫ (D' ◁ (R.r ≫ R.s))) ≫ d.adjoint c.map ≫
          (Z.obj ◁ d.adjoint P.k) := by simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = (Z.obj ◁ P.k) ≫ ((R.r ≫ R.s) ▷ D') ≫ (c.map ≫ d.adjoint c.map) ≫
          (Z.obj ◁ d.adjoint P.k) := by rw [← P.commZ]; simp only [Category.assoc]
    _ = _ := by
        rw [u, Category.id_comp, MonoidalCategory.whisker_exchange_assoc,
          ← MonoidalCategory.whiskerLeft_comp, P.kiso, MonoidalCategory.whiskerLeft_id,
          Category.comp_id]

/-- The adjoint corner passage followed by the passage is the range of `k` whiskered. -/
theorem c0adj_c0 : d.adjoint P.c0 ≫ P.c0 = (d.adjoint P.k ≫ P.k) ▷ R.E := by
  rw [P.adjoint_c0]
  unfold c0
  have u := c.unitary_right
  calc ((D' ◁ R.s) ≫ d.adjoint c.map ≫ (Z.obj ◁ d.adjoint P.k)) ≫ (Z.obj ◁ P.k) ≫ c.map ≫
        (D' ◁ R.r)
      = (D' ◁ R.s) ≫ d.adjoint c.map ≫ ((Z.obj ◁ (d.adjoint P.k ≫ P.k)) ≫ c.map) ≫
          (D' ◁ R.r) := by simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = (D' ◁ R.s) ≫ (d.adjoint c.map ≫ c.map) ≫ ((d.adjoint P.k ≫ P.k) ▷ Z.obj) ≫
          (D' ◁ R.r) := by rw [P.commD]; simp only [Category.assoc]
    _ = _ := by
        rw [u, Category.id_comp, MonoidalCategory.whisker_exchange_assoc,
          ← MonoidalCategory.whiskerLeft_comp, R.sr', MonoidalCategory.whiskerLeft_id,
          Category.comp_id]

/-- The adjoint of the corner passage, written through `k`, `c0` and the retraction. -/
theorem adjoint_map : d.adjoint P.map = (P.k ▷ R.E) ≫ d.adjoint P.c0 ≫ (R.r ▷ P.D) := by
  unfold map
  simp only [d.adjoint_comp, d.adjoint_whiskerRight, d.adjoint_adjoint, Category.assoc]
  rfl

/-- **The corner of the passage is a unitary passage** of `E` through `D`. -/
def passage : Passage d R.E P.D where
  map := P.map
  unitary_left := by
    calc P.map ≫ d.adjoint P.map = (P.map ≫ (P.k ▷ R.E)) ≫ d.adjoint P.c0 ≫ (R.r ▷ P.D) := by
          rw [P.adjoint_map]; simp only [Category.assoc]
      _ = (R.s ▷ P.D) ≫ (P.c0 ≫ d.adjoint P.c0) ≫ (R.r ▷ P.D) := by
          rw [P.map_k]; simp only [Category.assoc]
      _ = 𝟙 _ := by
          rw [P.c0_c0adj, ← MonoidalCategory.comp_whiskerRight_assoc,
            ← MonoidalCategory.comp_whiskerRight, R.sr'_assoc, R.sr',
            MonoidalCategory.id_whiskerRight]
  unitary_right := by
    calc d.adjoint P.map ≫ P.map = (P.k ▷ R.E) ≫ d.adjoint P.c0 ≫ ((R.r ▷ P.D) ≫ P.map) := by
          rw [P.adjoint_map]; simp only [Category.assoc]
      _ = (P.k ▷ R.E) ≫ (d.adjoint P.c0 ≫ P.c0) ≫ (d.adjoint P.k ▷ R.E) := by
          rw [P.r_map]; simp only [Category.assoc]
      _ = 𝟙 _ := by
          rw [P.c0adj_c0, ← MonoidalCategory.comp_whiskerRight_assoc,
            ← MonoidalCategory.comp_whiskerRight, ← Category.assoc P.k, P.kiso, Category.id_comp,
            P.kiso, MonoidalCategory.id_whiskerRight]

/-- The input isometry `u = s ⊗ k`. -/
def u : R.E ⊗ P.D ⟶ Z.obj ⊗ D' := (R.s ▷ P.D) ≫ (Z.obj ◁ P.k)

/-- The output isometry `v = k ⊗ s`. -/
def v : P.D ⊗ R.E ⟶ D' ⊗ Z.obj := (P.k ▷ R.E) ≫ (D' ◁ R.s)

/-- The comparison `v` is an isometry. -/
theorem v_iso : P.v ≫ d.adjoint P.v = 𝟙 _ := by
  unfold v
  simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, Category.assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, R.sr, MonoidalCategory.whiskerLeft_id,
    Category.id_comp, ← MonoidalCategory.comp_whiskerRight, P.kiso,
    MonoidalCategory.id_whiskerRight]

/-- Maps agreeing after the isometry `v` are equal. -/
theorem cancel_v {X : C} {f g : X ⟶ P.D ⊗ R.E} (h : f ≫ P.v = g ≫ P.v) : f = g := by
  rw [← Category.comp_id f, ← Category.comp_id g, ← P.v_iso, ← Category.assoc, h,
    Category.assoc]

/-- **The corner passage intertwines**: `u c = c_E v`. -/
theorem u_c : P.u ≫ c.map = P.map ≫ P.v := by
  unfold u v map
  simp only [Category.assoc]
  rw [← MonoidalCategory.comp_whiskerRight_assoc, reassoc_of% P.c0_pi]
  unfold c0
  simp only [Category.assoc]
  rw [← MonoidalCategory.whiskerLeft_comp, ← P.commZ, MonoidalCategory.whisker_exchange_assoc,
    ← MonoidalCategory.comp_whiskerRight_assoc, R.s_pi]

/-- The doubled passage `α (1 ⊗ c_E) α⁻¹ (c_E ⊗ 1) α` read through `v`. -/
theorem key3 : (α_ R.E R.E P.D).hom ≫ (R.E ◁ P.map) ≫ (α_ R.E P.D R.E).inv ≫ (P.map ▷ R.E) ≫
    (α_ P.D R.E R.E).hom ≫ (P.k ▷ (R.E ⊗ R.E)) ≫ (D' ◁ ((R.s ▷ R.E) ≫ (Z.obj ◁ R.s))) =
    (((R.s ▷ R.E) ≫ (Z.obj ◁ R.s)) ▷ P.D) ≫ ((Z.obj ⊗ Z.obj) ◁ P.k) ≫
      (α_ Z.obj Z.obj D').hom ≫ (Z.obj ◁ c.map) ≫ (α_ Z.obj D' Z.obj).inv ≫ (c.map ▷ Z.obj) ≫
      (α_ D' Z.obj Z.obj).hom := by
  have uc := P.u_c
  unfold u v at uc
  have e1 : ((((R.s ▷ P.D) ≫ (Z.obj ◁ P.k)) ≫ c.map) ▷ R.E) ≫ ((D' ⊗ Z.obj) ◁ R.s) =
      ((R.E ⊗ P.D) ◁ R.s) ≫ ((((R.s ▷ P.D) ≫ (Z.obj ◁ P.k)) ≫ c.map) ▷ Z.obj) :=
    (MonoidalCategory.whisker_exchange _ _).symm
  have e2 : (R.E ◁ (P.map ≫ (P.D ◁ R.s))) ≫ (R.s ▷ (P.D ⊗ Z.obj)) =
      (R.s ▷ (R.E ⊗ P.D)) ≫ (Z.obj ◁ (P.map ≫ (P.D ◁ R.s))) :=
    MonoidalCategory.whisker_exchange _ _
  have e3 : (P.D ◁ R.s) ≫ (P.k ▷ Z.obj) = (P.k ▷ R.E) ≫ (D' ◁ R.s) :=
    MonoidalCategory.whisker_exchange _ _
  calc (α_ R.E R.E P.D).hom ≫ (R.E ◁ P.map) ≫ (α_ R.E P.D R.E).inv ≫ (P.map ▷ R.E) ≫
        (α_ P.D R.E R.E).hom ≫ (P.k ▷ (R.E ⊗ R.E)) ≫ (D' ◁ ((R.s ▷ R.E) ≫ (Z.obj ◁ R.s)))
      = (α_ R.E R.E P.D).hom ≫ (R.E ◁ P.map) ≫ (α_ R.E P.D R.E).inv ≫
          ((P.map ≫ (P.k ▷ R.E) ≫ (D' ◁ R.s)) ▷ R.E) ≫ (α_ D' Z.obj R.E).hom ≫
          (D' ◁ (Z.obj ◁ R.s)) := by monoidal
    _ = (α_ R.E R.E P.D).hom ≫ (R.E ◁ P.map) ≫ (α_ R.E P.D R.E).inv ≫
          (((((R.s ▷ P.D) ≫ (Z.obj ◁ P.k)) ≫ c.map) ▷ R.E) ≫ ((D' ⊗ Z.obj) ◁ R.s)) ≫
          (α_ D' Z.obj Z.obj).hom := by rw [← uc]; monoidal
    _ = (α_ R.E R.E P.D).hom ≫ (R.E ◁ (P.map ≫ (P.D ◁ R.s))) ≫ (α_ R.E P.D Z.obj).inv ≫
          ((R.s ▷ P.D) ▷ Z.obj) ≫ ((((Z.obj ◁ P.k)) ≫ c.map) ▷ Z.obj) ≫
          (α_ D' Z.obj Z.obj).hom := by rw [e1]; monoidal
    _ = (α_ R.E R.E P.D).hom ≫ ((R.E ◁ (P.map ≫ (P.D ◁ R.s))) ≫ (R.s ▷ (P.D ⊗ Z.obj))) ≫
          (α_ Z.obj P.D Z.obj).inv ≫ ((((Z.obj ◁ P.k)) ≫ c.map) ▷ Z.obj) ≫
          (α_ D' Z.obj Z.obj).hom := by monoidal
    _ = (α_ R.E R.E P.D).hom ≫ (R.s ▷ (R.E ⊗ P.D)) ≫
          (Z.obj ◁ (P.map ≫ ((P.D ◁ R.s) ≫ (P.k ▷ Z.obj)))) ≫ (α_ Z.obj D' Z.obj).inv ≫
          (c.map ▷ Z.obj) ≫ (α_ D' Z.obj Z.obj).hom := by rw [e2]; monoidal
    _ = (α_ R.E R.E P.D).hom ≫ (R.s ▷ (R.E ⊗ P.D)) ≫
          (Z.obj ◁ (((R.s ▷ P.D) ≫ (Z.obj ◁ P.k)) ≫ c.map)) ≫ (α_ Z.obj D' Z.obj).inv ≫
          (c.map ▷ Z.obj) ≫ (α_ D' Z.obj Z.obj).hom := by rw [e3, uc]
    _ = _ := by monoidal

/-- **The corner passage is natural for the product of the retract.** -/
theorem mulNatural (h : c.MulNatural Z) : P.passage.MulNatural R.alg := by
  unfold Passage.MulNatural at *
  change (R.mul ▷ P.D) ≫ P.map = (α_ R.E R.E P.D).hom ≫ (R.E ◁ P.map) ≫ (α_ R.E P.D R.E).inv ≫
    (P.map ▷ R.E) ≫ (α_ P.D R.E R.E).hom ≫ (P.D ◁ R.mul)
  apply P.cancel_v
  calc ((R.mul ▷ P.D) ≫ P.map) ≫ P.v
      = (((R.s ▷ R.E) ≫ (Z.obj ◁ R.s)) ▷ P.D) ≫ ((Z.obj ⊗ Z.obj) ◁ P.k) ≫ (Z.mul ▷ D') ≫
          c.map := by
        rw [Category.assoc, ← P.u_c]
        unfold u
        simp only [Category.assoc]
        rw [← MonoidalCategory.comp_whiskerRight_assoc, ← R.s_mul]
        simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
        rw [← MonoidalCategory.whisker_exchange_assoc Z.mul P.k]
    _ = (((R.s ▷ R.E) ≫ (Z.obj ◁ R.s)) ▷ P.D) ≫ ((Z.obj ⊗ Z.obj) ◁ P.k) ≫
          (α_ Z.obj Z.obj D').hom ≫ (Z.obj ◁ c.map) ≫ (α_ Z.obj D' Z.obj).inv ≫ (c.map ▷ Z.obj) ≫
          (α_ D' Z.obj Z.obj).hom ≫ (D' ◁ Z.mul) := by rw [h]
    _ = ((α_ R.E R.E P.D).hom ≫ (R.E ◁ P.map) ≫ (α_ R.E P.D R.E).inv ≫ (P.map ▷ R.E) ≫
          (α_ P.D R.E R.E).hom ≫ (P.k ▷ (R.E ⊗ R.E)) ≫
          (D' ◁ ((R.s ▷ R.E) ≫ (Z.obj ◁ R.s)))) ≫ (D' ◁ Z.mul) := by
        rw [P.key3]; simp only [Category.assoc]
    _ = _ := by
        unfold v
        simp only [Category.assoc]
        rw [← MonoidalCategory.whiskerLeft_comp, Category.assoc, R.s_mul,
          MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whisker_exchange_assoc P.k R.mul]

/-- **The corner passage flips the unit of the retract.** -/
theorem unitFlip (h : c.UnitFlip Z) : P.passage.UnitFlip R.alg := by
  unfold Passage.UnitFlip at *
  change (λ_ P.D).inv ≫ (R.unit ▷ P.D) ≫ P.map = (ρ_ P.D).inv ≫ (P.D ◁ R.unit)
  apply P.cancel_v
  have hu : R.unit ≫ R.s = Z.unit ≫ (R.r ≫ R.s) := by rw [← R.hunit']; simp only [Category.assoc]
  calc ((λ_ P.D).inv ≫ (R.unit ▷ P.D) ≫ P.map) ≫ P.v
      = (λ_ P.D).inv ≫ (Z.unit ▷ P.D) ≫ (Z.obj ◁ P.k) ≫ ((R.r ≫ R.s) ▷ D') ≫ c.map := by
        rw [Category.assoc, Category.assoc, ← P.u_c]
        unfold u
        simp only [Category.assoc]
        rw [← MonoidalCategory.comp_whiskerRight_assoc, hu, MonoidalCategory.comp_whiskerRight,
          Category.assoc, MonoidalCategory.whisker_exchange_assoc (R.r ≫ R.s) P.k]
    _ = P.k ≫ ((λ_ D').inv ≫ (Z.unit ▷ D') ≫ c.map) ≫ (D' ◁ (R.r ≫ R.s)) := by
        rw [P.commZ, ← MonoidalCategory.whisker_exchange_assoc,
          ← MonoidalCategory.leftUnitor_inv_naturality_assoc]
        simp only [Category.assoc]
    _ = P.k ≫ (ρ_ D').inv ≫ (D' ◁ (Z.unit ≫ (R.r ≫ R.s))) := by
        rw [h]; simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
    _ = ((ρ_ P.D).inv ≫ (P.D ◁ R.unit)) ≫ P.v := by
        unfold v
        rw [← hu]
        simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
        rw [MonoidalCategory.whisker_exchange_assoc P.k R.unit,
          MonoidalCategory.rightUnitor_inv_naturality_assoc]

/-- **The corner passage is natural for the coproduct of the retract.** -/
theorem comul_natural (h : c.MulNatural Z) : ComulNatural R.alg P.passage :=
  comulNatural_of_mulNatural R.alg P.passage (P.mulNatural h)

end PassageCorner

end SymPlGH.Evaluation.Odd.Chains
