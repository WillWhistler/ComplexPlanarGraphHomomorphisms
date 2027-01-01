module

public import SymPlGH.Evaluation.Odd.Chains.ShoreAssembly
public import SymPlGH.Evaluation.Odd.Chains.SHostSquares
public import SymPlGH.Evaluation.Odd.Chains.HostInverse
public import SymPlGH.Evaluation.Odd.Chains.PositionCorner

/-!
# The S-host maps `D ⊗ A` onto `A ⊗ D` by the corner of `R_L` (in the proof of Lemma 15.16)

See the proof of Lemma 15.16 (on `j_L(D_L) = G_L(D_L ⊗ 1_S)/a^(1/2)` transported, both are `R_L`, by
the fine self-passages and the unit flip of `S` on the class `J_0`; the host passage maps `D ⊗ A` onto `A ⊗ D` by
the opened `R_L`).

Let the host passage of a shore host be the reverse of the transport, by a comparison `φ : cA ⊗ A' ≅ Z`,
of the cabled passage `(I ⊗ S)(R ⊗ I)`, where `S` flips the unit `u` of `A'`. Then on `cA ⊗ u` the
host passage is `R^*` (`ShoreHost.host_unitSlice`). If the curry `jA : E → M ⊗ Mᵛ` of the corner action
satisfies `jA ≫ s = k ≫ (cA ⊗ u) ≫ φ`, the corner passage `c_p` of the descended probe satisfies
`(jA ⊗ I) c_p = R_E (I ⊗ jA)` with `R_E` the corner of `R^*` along `k` (`ShoreHost.host_RL`), and
`R_E` is unitary (`ShoreHost.cornerR_unitary`).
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

/-- **The cabled passage on the unit slice of its second strand is its first passage.** -/
theorem hostPass_unitSlice {D A' : C} (R : D ⊗ D ⟶ D ⊗ D) (S : D ⊗ A' ⟶ A' ⊗ D) (uA : 𝟙_ C ⟶ A')
    (hS : (ρ_ D).inv ≫ (D ◁ uA) ≫ S = (λ_ D).inv ≫ (uA ▷ D)) :
    (D ◁ ((ρ_ D).inv ≫ (D ◁ uA))) ≫ hostPass R S = R ≫ (((ρ_ D).inv ≫ (D ◁ uA)) ▷ D) := by
  have ex : ((D ⊗ D) ◁ uA) ≫ (R ▷ A') = (R ▷ 𝟙_ C) ≫ ((D ⊗ D) ◁ uA) :=
    MonoidalCategory.whisker_exchange R uA
  calc (D ◁ ((ρ_ D).inv ≫ (D ◁ uA))) ≫ hostPass R S
      = (ρ_ (D ⊗ D)).inv ≫ (((D ⊗ D) ◁ uA) ≫ (R ▷ A')) ≫ (α_ D D A').hom ≫ (D ◁ S) ≫
          (α_ D A' D).inv := by unfold hostPass; monoidal
    _ = R ≫ (ρ_ (D ⊗ D)).inv ≫ ((D ⊗ D) ◁ uA) ≫ (α_ D D A').hom ≫ (D ◁ S) ≫ (α_ D A' D).inv := by
          rw [ex]; monoidal
    _ = R ≫ (D ◁ ((ρ_ D).inv ≫ (D ◁ uA) ≫ S)) ≫ (α_ D A' D).inv := by monoidal
    _ = R ≫ (((ρ_ D).inv ≫ (D ◁ uA)) ▷ D) := by rw [hS]; monoidal

/-- From `(I ⊗ X) Γ = R (X ⊗ I)` with `Γ`, `R` unitary: `(X ⊗ I) Γ^* = R^* (I ⊗ X)`. -/
theorem slice_reverse {D Z : C} (Γ : Passage d D Z) (R : Passage d D D) (X : D ⟶ Z)
    (h : (D ◁ X) ≫ Γ.map = R.map ≫ (X ▷ D)) :
    (X ▷ D) ≫ d.adjoint Γ.map = d.adjoint R.map ≫ (D ◁ X) := by
  calc (X ▷ D) ≫ d.adjoint Γ.map = d.adjoint R.map ≫ (R.map ≫ (X ▷ D)) ≫ d.adjoint Γ.map := by
        simp only [Category.assoc]
        rw [reassoc_of% R.unitary_right]
    _ = d.adjoint R.map ≫ (D ◁ X) := by
        rw [← h, Category.assoc, Γ.unitary_left, Category.comp_id]

namespace ShoreHost

variable {A : EndAlgebra d} (H : ShoreHost A)

/-- **The corner of a passage of `cA` through itself along `k`**: `(k^* ⊗ k^*) g (k ⊗ k)`. -/
def cornerR (g : H.cA.obj ⊗ H.cA.obj ⟶ H.cA.obj ⊗ H.cA.obj) : H.E ⊗ H.E ⟶ H.E ⊗ H.E :=
  (H.k ▷ H.E) ≫ (H.cA.obj ◁ H.k) ≫ g ≫ (d.adjoint H.k ▷ H.cA.obj) ≫ (H.E ◁ d.adjoint H.k)

/-- The projection `k^* k` on the second leg is absorbed by `k ⊗ k`. -/
theorem kk_proj : (H.k ▷ H.E) ≫ (H.cA.obj ◁ H.k) ≫ (H.cA.obj ◁ (d.adjoint H.k ≫ H.k)) =
    (H.k ▷ H.E) ≫ (H.cA.obj ◁ H.k) := by
  rw [← MonoidalCategory.whiskerLeft_comp, ← Category.assoc H.k, H.kiso, Category.id_comp]

/-- Every map of `cA ⊗ cA` commutes with the projection `k^* k` on the second leg. -/
theorem proj_comm (g : H.cA.obj ⊗ H.cA.obj ⟶ H.cA.obj ⊗ H.cA.obj) :
    (H.cA.obj ◁ (d.adjoint H.k ≫ H.k)) ≫ g = g ≫ (H.cA.obj ◁ (d.adjoint H.k ≫ H.k)) := by
  have e : H.cA.obj ◁ (d.adjoint H.k ≫ H.k) = unitLeft H.p (H.cA.obj ⊗ H.cA.obj) := by
    rw [H.krange, whiskerLeft_unitLeft, ← unitLeft_eq_unitRight H.hpA, unitLeft_whiskerRight]
  rw [e, unitLeft_natural]

/-- The two projections `k^* k` read through `(k^* ⊗ k^*)` then `(k ⊗ k)`. -/
theorem kadj_k :
    ((d.adjoint H.k ▷ H.cA.obj) ≫ (H.E ◁ d.adjoint H.k)) ≫ ((H.k ▷ H.E) ≫ (H.cA.obj ◁ H.k)) =
      ((d.adjoint H.k ≫ H.k) ▷ H.cA.obj) ≫ (H.cA.obj ◁ (d.adjoint H.k ≫ H.k)) := by
  have ex : (H.E ◁ d.adjoint H.k) ≫ (H.k ▷ H.E) = (H.k ▷ H.cA.obj) ≫ (H.cA.obj ◁ d.adjoint H.k) :=
    MonoidalCategory.whisker_exchange _ _
  simp only [Category.assoc]
  rw [reassoc_of% ex, ← MonoidalCategory.comp_whiskerRight_assoc, ← MonoidalCategory.whiskerLeft_comp]

/-- Every map of `cA ⊗ cA` commutes with the projection `k^* k` on the first leg. -/
theorem proj_comm_left (g : H.cA.obj ⊗ H.cA.obj ⟶ H.cA.obj ⊗ H.cA.obj) :
    ((d.adjoint H.k ≫ H.k) ▷ H.cA.obj) ≫ g = g ≫ ((d.adjoint H.k ≫ H.k) ▷ H.cA.obj) := by
  rw [H.krange, unitLeft_whiskerRight, unitLeft_natural]

/-- `k ⊗ k` absorbs the projection on the first leg. -/
theorem kk_proj_left : (H.k ▷ H.E) ≫ (H.cA.obj ◁ H.k) ≫ ((d.adjoint H.k ≫ H.k) ▷ H.cA.obj) =
    (H.k ▷ H.E) ≫ (H.cA.obj ◁ H.k) := by
  rw [MonoidalCategory.whisker_exchange, ← MonoidalCategory.comp_whiskerRight_assoc,
    ← Category.assoc H.k, H.kiso, Category.id_comp]

/-- **Corners compose.** -/
theorem cornerR_comp (g h : H.cA.obj ⊗ H.cA.obj ⟶ H.cA.obj ⊗ H.cA.obj) :
    H.cornerR g ≫ H.cornerR h = H.cornerR (g ≫ h) := by
  unfold cornerR
  have e : (d.adjoint H.k ▷ H.cA.obj) ≫ (H.E ◁ d.adjoint H.k) ≫ (H.k ▷ H.E) ≫ (H.cA.obj ◁ H.k) ≫ h =
      ((d.adjoint H.k ≫ H.k) ▷ H.cA.obj) ≫ (H.cA.obj ◁ (d.adjoint H.k ≫ H.k)) ≫ h := by
    have := H.kadj_k
    simp only [Category.assoc] at this
    rw [reassoc_of% this]
  simp only [Category.assoc]
  rw [reassoc_of% e, ← reassoc_of% (H.proj_comm_left g), ← reassoc_of% (H.proj_comm g),
    reassoc_of% H.kk_proj_left, reassoc_of% H.kk_proj]

/-- The corner of the identity is the identity. -/
theorem cornerR_id : H.cornerR (𝟙 _) = 𝟙 _ := by
  unfold cornerR
  rw [Category.id_comp, MonoidalCategory.whisker_exchange_assoc,
    ← MonoidalCategory.comp_whiskerRight_assoc, H.kiso, MonoidalCategory.id_whiskerRight, Category.id_comp,
    ← MonoidalCategory.whiskerLeft_comp, H.kiso, MonoidalCategory.whiskerLeft_id]

/-- The adjoint of a corner is the corner of the adjoint. -/
theorem adjoint_cornerR (g : H.cA.obj ⊗ H.cA.obj ⟶ H.cA.obj ⊗ H.cA.obj) :
    d.adjoint (H.cornerR g) = H.cornerR (d.adjoint g) := by
  unfold cornerR
  simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_adjoint,
    Category.assoc]
  rw [← MonoidalCategory.whisker_exchange_assoc]
  congr 3
  rw [MonoidalCategory.whisker_exchange]

/-- **The corner of a unitary is unitary.** -/
theorem cornerR_unitary (g : H.cA.obj ⊗ H.cA.obj ⟶ H.cA.obj ⊗ H.cA.obj) (hg : g ≫ d.adjoint g = 𝟙 _)
    (hg' : d.adjoint g ≫ g = 𝟙 _) :
    H.cornerR g ≫ d.adjoint (H.cornerR g) = 𝟙 _ ∧ d.adjoint (H.cornerR g) ≫ H.cornerR g = 𝟙 _ := by
  rw [adjoint_cornerR, cornerR_comp, cornerR_comp, hg, hg', cornerR_id]
  exact ⟨rfl, rfl⟩

variable {A' : C} (R : Passage d H.cA.obj H.cA.obj) (S : Passage d H.cA.obj A')
  (φ : H.cA.obj ⊗ A' ≅ H.Z.obj) (hφ : d.adjoint φ.hom = φ.inv)
  (hc : H.c = Passage.reverse (conjPassage φ hφ (hostPassage R S))) (uA : 𝟙_ C ⟶ A')
  (hS : (ρ_ H.cA.obj).inv ≫ (H.cA.obj ◁ uA) ≫ S.map = (λ_ H.cA.obj).inv ≫ (uA ▷ H.cA.obj))

include hc hS in
/-- **On the unit slice `cA ⊗ u`, the host passage is `R^*`.** -/
theorem host_unitSlice :
    (((ρ_ H.cA.obj).inv ≫ (H.cA.obj ◁ uA) ≫ φ.hom) ▷ H.cA.obj) ≫ H.c.map =
      d.adjoint R.map ≫ (H.cA.obj ◁ ((ρ_ H.cA.obj).inv ≫ (H.cA.obj ◁ uA) ≫ φ.hom)) := by
  rw [hc]
  apply slice_reverse (conjPassage φ hφ (hostPassage R S)) R
  show (H.cA.obj ◁ ((ρ_ H.cA.obj).inv ≫ (H.cA.obj ◁ uA) ≫ φ.hom)) ≫
      ((H.cA.obj ◁ φ.inv) ≫ hostPass R.map S.map ≫ (φ.hom ▷ H.cA.obj)) = _
  have e : (H.cA.obj ◁ ((ρ_ H.cA.obj).inv ≫ (H.cA.obj ◁ uA) ≫ φ.hom)) ≫ (H.cA.obj ◁ φ.inv) =
      H.cA.obj ◁ ((ρ_ H.cA.obj).inv ≫ (H.cA.obj ◁ uA)) := by
    rw [← MonoidalCategory.whiskerLeft_comp]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [← Category.assoc, e, ← Category.assoc, hostPass_unitSlice R.map S.map uA hS, Category.assoc,
    ← MonoidalCategory.comp_whiskerRight]
  simp only [Category.assoc]

include hc hS in
/-- **The host square** (in the proof of Lemma 15.16): for the curry `jA` of the corner action with
`jA ≫ s = k ≫ (cA ⊗ u) ≫ φ`, the corner passage of the S-host satisfies `(jA ⊗ I) c_p = R_E (I ⊗ jA)`,
`R_E` the corner of `R^*` along `k`. -/
theorem host_RL (jA : H.E ⟶ A.M ⊗ A.Md)
    (hj : jA ≫ H.s = H.k ≫ (ρ_ H.cA.obj).inv ≫ (H.cA.obj ◁ uA) ≫ φ.hom) :
    (jA ▷ H.E) ≫ H.corner.host.map = H.cornerR (d.adjoint R.map) ≫ (H.E ◁ jA) := by
  have slice := H.host_unitSlice R S φ hφ hc uA hS
  set X := (ρ_ H.cA.obj).inv ≫ (H.cA.obj ◁ uA) ≫ φ.hom with hX
  have ex1 : (X ▷ H.E) ≫ (H.Z.obj ◁ H.k) = (H.cA.obj ◁ H.k) ≫ (X ▷ H.cA.obj) :=
    (MonoidalCategory.whisker_exchange _ _).symm
  have proj : (d.adjoint H.k ≫ H.k) ≫ X ≫ d.adjoint H.s = d.adjoint H.k ≫ jA := by
    rw [Category.assoc, ← Category.assoc H.k, ← hj, Category.assoc, H.sr, Category.comp_id]
  have ex2 : (H.cA.obj ◁ (d.adjoint H.k ≫ jA)) ≫ (d.adjoint H.k ▷ (A.M ⊗ A.Md)) =
      (d.adjoint H.k ▷ H.cA.obj) ≫ (H.E ◁ (d.adjoint H.k ≫ jA)) :=
    MonoidalCategory.whisker_exchange _ _
  have proj' : (H.cA.obj ◁ (d.adjoint H.k ≫ H.k)) ≫ (H.cA.obj ◁ X) ≫ (H.cA.obj ◁ d.adjoint H.s) ≫
      (d.adjoint H.k ▷ (A.M ⊗ A.Md)) = (d.adjoint H.k ▷ H.cA.obj) ≫ (H.E ◁ (d.adjoint H.k ≫ jA)) := by
    rw [← ex2, ← proj]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  have key : (jA ▷ H.E) ≫ (H.s ▷ H.E) ≫ (H.Z.obj ◁ H.k) ≫ H.c.map ≫ (H.cA.obj ◁ d.adjoint H.s) ≫
      (d.adjoint H.k ▷ (A.M ⊗ A.Md)) = H.cornerR (d.adjoint R.map) ≫ (H.E ◁ jA) := by
    rw [← MonoidalCategory.comp_whiskerRight_assoc, hj, MonoidalCategory.comp_whiskerRight_assoc,
      reassoc_of% ex1, reassoc_of% slice, ← reassoc_of% H.kk_proj, reassoc_of% (H.proj_comm _), proj']
    unfold cornerR
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  have e : H.corner.host.map = (H.s ▷ H.E) ≫ ((H.Z.obj ◁ H.k) ≫ H.c.map ≫ (H.cA.obj ◁ d.adjoint H.s)) ≫
      (d.adjoint H.k ▷ (A.M ⊗ A.Md)) := by
    unfold ShoreHost.corner HostCorner.host HostCorner.corner PassageCorner.passage PassageCorner.map
      PassageCorner.c0 FrobeniusRetract.r
    rfl
  rw [e]
  simp only [Category.assoc]
  exact key

end ShoreHost

end SymPlGH.Evaluation.Odd.Chains
