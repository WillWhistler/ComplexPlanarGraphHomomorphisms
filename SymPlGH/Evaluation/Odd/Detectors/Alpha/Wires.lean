module

public import SymPlGH.Evaluation.Odd.Detectors.Alpha.WireMates
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.LiftData
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.AmbientDuals
public import SymPlGH.Evaluation.Odd.Chains.FullSupport
public import SymPlGH.Tensor.Symmetry.ProjectionSplitting

/-!
# The wires, the seed, the positions and the passages of the chains in the natural category (Section 44)

Section 44 (the natural category has as objects the products of `W` and `Wᵛ`, `K`
included, and as arrows the cups and caps of `W` and `Wᵛ`, the seed and
its adjoint, the position projections, and the chains `P` with their passages through `W`), with its
proof: the cups of `W` and the seed are intertwined by the genuine mates and the literal passage of the seed
(Section 15). The position cuts are intertwined by Section 15.

In the natural category of the lift detectors (`liftXs`), whose realized alphabet contains the wires:

* `liftWireObj u`: the letter `W` (`u = true`) or `Wᵛ` (`u = false`) as an object of the natural category;
* `liftWirePairing`: `W ⊣ Wᵛ`, with coevaluation `cap^*` and evaluation `cup^*`. The cap carries the product of
  the wire states (the seed and the dual seed) to the unit (`capWW_natural`, Lemma 15.16 with the anchor of
  Lemma 15.16); the cup is passed literally by every lift (`cupWW_natural`, the genuine mates);
* `liftWireSeed`: the seed, an isometry, the state of the letter `W`;
* `liftWirePos`: the position projections `z_c = z^L_l z^R_r`, which commute with the lift ranges (Section 15):
  orthogonal self-adjoint projections with sum one (self-adjoint by the faithful positive state of the unit);
* `liftWirePass`: the inverse passages of the chains through the wires, isometries, as they carry the product of
  the unit of the probe and the wire state to its reverse (Section 15);
* `liftWire_full_right`, `liftWire_full_left`: the full support of the wires between positions (Theorem 44.3) in the
  natural category, from `ChainData.FullSupport` (Section 15): a natural projection of the unit is
  the image of a self-adjoint idempotent of `End(K)` (`liftUnit_block`), and the actions of the image of a
  scalar on a one-summand object are the images of its actions (`amb_lact`, `amb_ract`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.LiftDagger
  SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Pair.DetectorPassage SymPlGH.MatrixEnvelope
  SymPlGH.Decision.Spaces.Words

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {act : ActualClass d}

/-! ### Snakes of a pair of one-summand objects -/

section Generic

variable {L : Type} {f : L → C}

local notation "E" => Mat_.embedding (AWords f)

/-- The snake on the right object of a pair of one-summand objects, from the snake of their words. -/
theorem ambPair_zig {w w' : AWords f} (η : 𝟙_ (AWords f) ⟶ w ⊗ w') (ε : w' ⊗ w ⟶ 𝟙_ (AWords f))
    (hz : w' ◁ η ≫ (α_ w' w w').inv ≫ ε ▷ w' = (ρ_ w').hom ≫ (λ_ w').inv) :
    (E).obj w' ◁ ambState η ≫ (α_ _ _ _).inv ≫ ambCostate ε ▷ (E).obj w' = (ρ_ _).hom ≫ (λ_ _).inv := by
  have hr : (ρ_ ((E).obj w')).hom = route (X := (E).obj w' ⊗ 𝟙_ (AAmbient f)) (Y := (E).obj w')
      (Equiv.prodUnique ((E).obj w').ι Unit) (fun _ => (ρ_ w').hom) := rfl
  have hl : (λ_ ((E).obj w')).inv = route (X := (E).obj w') (Y := 𝟙_ (AAmbient f) ⊗ (E).obj w')
      (Equiv.uniqueProd ((E).obj w').ι Unit).symm
      (fun j => eqToHom (congrArg ((E).obj w').X
        ((Equiv.uniqueProd ((E).obj w').ι Unit).apply_symm_apply j).symm) ≫ (λ_ w').inv) := rfl
  unfold ambState ambCostate
  rw [hr, hl, aWhiskerLeft_route, aWhiskerRight_route, aAssoc_inv_route]
  simp only [route_trans]
  refine aRoute_congr _ _ _ _ ?_ ?_
  · apply Equiv.ext
    rintro ⟨⟨⟩, ⟨⟩⟩
    rfl
  · rintro ⟨⟨⟩, ⟨⟩⟩
    apply heq_of_eq
    change (𝟙 w' ⊗ₘ η) ≫ (α_ w' w w').inv ≫ (ε ⊗ₘ 𝟙 w') = (ρ_ w').hom ≫ (eqToHom rfl ≫ (λ_ w').inv)
    rw [eqToHom_refl, Category.id_comp, MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom]
    exact hz

/-- The snake on the left object of a pair of one-summand objects, from the snake of their words. -/
theorem ambPair_zag {w w' : AWords f} (η : 𝟙_ (AWords f) ⟶ w ⊗ w') (ε : w' ⊗ w ⟶ 𝟙_ (AWords f))
    (hz : η ▷ w ≫ (α_ w w' w).hom ≫ w ◁ ε = (λ_ w).hom ≫ (ρ_ w).inv) :
    ambState η ▷ (E).obj w ≫ (α_ _ _ _).hom ≫ (E).obj w ◁ ambCostate ε = (λ_ _).hom ≫ (ρ_ _).inv := by
  have hl : (λ_ ((E).obj w)).hom = route (X := 𝟙_ (AAmbient f) ⊗ (E).obj w) (Y := (E).obj w)
      (Equiv.uniqueProd ((E).obj w).ι Unit) (fun _ => (λ_ w).hom) := rfl
  have hr : (ρ_ ((E).obj w)).inv = route (X := (E).obj w) (Y := (E).obj w ⊗ 𝟙_ (AAmbient f))
      (Equiv.prodUnique ((E).obj w).ι Unit).symm
      (fun j => eqToHom (congrArg ((E).obj w).X
        ((Equiv.prodUnique ((E).obj w).ι Unit).apply_symm_apply j).symm) ≫ (ρ_ w).inv) := rfl
  unfold ambState ambCostate
  rw [hr, hl, aWhiskerLeft_route, aWhiskerRight_route, aAssoc_hom_route]
  simp only [route_trans]
  refine aRoute_congr _ _ _ _ ?_ ?_
  · apply Equiv.ext
    rintro ⟨⟨⟩, ⟨⟩⟩
    rfl
  · rintro ⟨⟨⟩, ⟨⟩⟩
    apply heq_of_eq
    change (η ⊗ₘ 𝟙 w) ≫ (α_ w w' w).hom ≫ (𝟙 w ⊗ₘ ε) = (λ_ w).hom ≫ (eqToHom rfl ≫ (ρ_ w).inv)
    rw [eqToHom_refl, Category.id_comp, MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom]
    exact hz

/-- The left action of the image of a scalar of the words on a one-summand object is the image of its left
action. -/
theorem amb_lact (s : 𝟙_ (AWords f) ⟶ 𝟙_ (AWords f)) (A : AWords f) :
    lact ((E).map s) ((E).obj A) = (E).map (lact s A) := by
  have hs : ((E).map s : 𝟙_ (AAmbient f) ⟶ 𝟙_ (AAmbient f)) =
      route (X := 𝟙_ (AAmbient f)) (Y := 𝟙_ (AAmbient f)) (Equiv.refl _) (fun _ => s) := by
    apply Mat_.hom_ext
    rintro ⟨⟩ ⟨⟩
    exact (route_apply (X := 𝟙_ (AAmbient f)) (Y := 𝟙_ (AAmbient f)) (Equiv.refl _) (fun _ => s) ()).symm
  have hA : (E).map (lact s A) =
      route (X := (E).obj A) (Y := (E).obj A) (Equiv.refl _) (fun _ => lact s A) := by
    apply Mat_.hom_ext
    rintro ⟨⟩ ⟨⟩
    exact (route_apply (X := (E).obj A) (Y := (E).obj A) (Equiv.refl _) (fun _ => lact s A) ()).symm
  have hlh : (λ_ ((E).obj A)).hom = route (X := 𝟙_ (AAmbient f) ⊗ (E).obj A) (Y := (E).obj A)
      (Equiv.uniqueProd ((E).obj A).ι Unit) (fun _ => (λ_ A).hom) := rfl
  have hli : (λ_ ((E).obj A)).inv = route (X := (E).obj A) (Y := 𝟙_ (AAmbient f) ⊗ (E).obj A)
      (Equiv.uniqueProd ((E).obj A).ι Unit).symm
      (fun j => eqToHom (congrArg ((E).obj A).X
        ((Equiv.uniqueProd ((E).obj A).ι Unit).apply_symm_apply j).symm) ≫ (λ_ A).inv) := rfl
  rw [hA]
  unfold lact
  rw [hlh, hli, hs, aWhiskerRight_route]
  simp only [route_trans]
  refine aRoute_congr _ _ _ _ ?_ ?_
  · apply Equiv.ext
    rintro ⟨⟩
    rfl
  · rintro ⟨⟩
    apply heq_of_eq
    change (eqToHom rfl ≫ (λ_ A).inv) ≫ (s ⊗ₘ 𝟙 A) ≫ (λ_ A).hom = (λ_ A).inv ≫ s ▷ A ≫ (λ_ A).hom
    rw [eqToHom_refl, Category.id_comp, MonoidalCategory.tensorHom_id]

/-- The right action of the image of a scalar of the words on a one-summand object is the image of its right
action. -/
theorem amb_ract (s : 𝟙_ (AWords f) ⟶ 𝟙_ (AWords f)) (A : AWords f) :
    ract ((E).map s) ((E).obj A) = (E).map (ract s A) := by
  have hs : ((E).map s : 𝟙_ (AAmbient f) ⟶ 𝟙_ (AAmbient f)) =
      route (X := 𝟙_ (AAmbient f)) (Y := 𝟙_ (AAmbient f)) (Equiv.refl _) (fun _ => s) := by
    apply Mat_.hom_ext
    rintro ⟨⟩ ⟨⟩
    exact (route_apply (X := 𝟙_ (AAmbient f)) (Y := 𝟙_ (AAmbient f)) (Equiv.refl _) (fun _ => s) ()).symm
  have hA : (E).map (ract s A) =
      route (X := (E).obj A) (Y := (E).obj A) (Equiv.refl _) (fun _ => ract s A) := by
    apply Mat_.hom_ext
    rintro ⟨⟩ ⟨⟩
    exact (route_apply (X := (E).obj A) (Y := (E).obj A) (Equiv.refl _) (fun _ => ract s A) ()).symm
  have hrh : (ρ_ ((E).obj A)).hom = route (X := (E).obj A ⊗ 𝟙_ (AAmbient f)) (Y := (E).obj A)
      (Equiv.prodUnique ((E).obj A).ι Unit) (fun _ => (ρ_ A).hom) := rfl
  have hri : (ρ_ ((E).obj A)).inv = route (X := (E).obj A) (Y := (E).obj A ⊗ 𝟙_ (AAmbient f))
      (Equiv.prodUnique ((E).obj A).ι Unit).symm
      (fun j => eqToHom (congrArg ((E).obj A).X
        ((Equiv.prodUnique ((E).obj A).ι Unit).apply_symm_apply j).symm) ≫ (ρ_ A).inv) := rfl
  rw [hA]
  unfold ract
  rw [hrh, hri, hs, aWhiskerLeft_route]
  simp only [route_trans]
  refine aRoute_congr _ _ _ _ ?_ ?_
  · apply Equiv.ext
    rintro ⟨⟩
    rfl
  · rintro ⟨⟩
    apply heq_of_eq
    change (eqToHom rfl ≫ (ρ_ A).inv) ≫ (𝟙 A ⊗ₘ s) ≫ (ρ_ A).hom = (ρ_ A).inv ≫ A ◁ s ≫ (ρ_ A).hom
    rw [eqToHom_refl, Category.id_comp, MonoidalCategory.id_tensorHom]

end Generic

/-- A passage passing a state literally carries the product of a state of its carrier with that state to
the reverse product; its adjoint carries the reverse product back. -/
theorem passage_adjoint_state_swap {P Z : C} (q : Passage d P Z) (u : 𝟙_ C ⟶ P) (w : 𝟙_ C ⟶ Z)
    (h : q.Transparent w) :
    ((λ_ (𝟙_ C)).inv ≫ (w ⊗ₘ u)) ≫ d.adjoint q.map = (λ_ (𝟙_ C)).inv ≫ (u ⊗ₘ w) := by
  have e : (λ_ (𝟙_ C)).inv ≫ (u ⊗ₘ w) ≫ q.map = (λ_ (𝟙_ C)).inv ≫ (w ⊗ₘ u) := by
    unfold Passage.Transparent at h
    calc (λ_ (𝟙_ C)).inv ≫ (u ⊗ₘ w) ≫ q.map = u ≫ ((ρ_ P).inv ≫ P ◁ w ≫ q.map) := by
          rw [MonoidalCategory.tensorHom_def, unitors_inv_equal]
          simp only [Category.assoc]
          rw [← rightUnitor_inv_naturality_assoc]
      _ = u ≫ ((λ_ P).inv ≫ w ▷ P) := by rw [h]
      _ = (λ_ (𝟙_ C)).inv ≫ (w ⊗ₘ u) := by
          rw [MonoidalCategory.tensorHom_def', leftUnitor_inv_naturality_assoc]
  rw [← e]
  simp only [Category.assoc, q.unitary_left, Category.comp_id]

/-! ### The snakes of the wires and the positions in `C` -/

section Wires

variable (D : ChainData d act)

/-- The snake of `Wᵛ` for the coevaluation `cap^*` and the evaluation `cup^*`: the adjoint of the snake of
`Wᵛ` for the cup and the cap. -/
theorem wire_zig : D.Wd ◁ d.adjoint D.cap ≫ (α_ D.Wd D.W D.Wd).inv ≫ d.adjoint D.cup ▷ D.Wd =
    (ρ_ D.Wd).hom ≫ (λ_ D.Wd).inv := by
  have h := congrArg d.adjoint D.snake_Wd
  simp only [adjoint_comp', adjoint_whiskerLeft', adjoint_whiskerRight', LiftDagger.adjoint_associator_hom,
    adjoint_leftUnitor_inv, adjoint_rightUnitor_hom, adjoint_id', Category.assoc] at h
  calc D.Wd ◁ d.adjoint D.cap ≫ (α_ D.Wd D.W D.Wd).inv ≫ d.adjoint D.cup ▷ D.Wd
      = (ρ_ D.Wd).hom ≫ ((ρ_ D.Wd).inv ≫ D.Wd ◁ d.adjoint D.cap ≫ (α_ D.Wd D.W D.Wd).inv ≫
          d.adjoint D.cup ▷ D.Wd ≫ (λ_ D.Wd).hom) ≫ (λ_ D.Wd).inv := by simp
    _ = (ρ_ D.Wd).hom ≫ (λ_ D.Wd).inv := by rw [h, Category.id_comp]

/-- The snake of `W` for the coevaluation `cap^*` and the evaluation `cup^*`: the adjoint of the snake of
`W` for the cup and the cap. -/
theorem wire_zag : d.adjoint D.cap ▷ D.W ≫ (α_ D.W D.Wd D.W).hom ≫ D.W ◁ d.adjoint D.cup =
    (λ_ D.W).hom ≫ (ρ_ D.W).inv := by
  have h := congrArg d.adjoint D.snake_W
  simp only [adjoint_comp', adjoint_whiskerLeft', adjoint_whiskerRight', LiftDagger.adjoint_associator_inv,
    adjoint_leftUnitor_hom, adjoint_rightUnitor_inv, adjoint_id', Category.assoc] at h
  calc d.adjoint D.cap ▷ D.W ≫ (α_ D.W D.Wd D.W).hom ≫ D.W ◁ d.adjoint D.cup
      = (λ_ D.W).hom ≫ ((λ_ D.W).inv ≫ d.adjoint D.cap ▷ D.W ≫ (α_ D.W D.Wd D.W).hom ≫
          D.W ◁ d.adjoint D.cup ≫ (ρ_ D.W).hom) ≫ (ρ_ D.W).inv := by simp
    _ = (λ_ D.W).hom ≫ (ρ_ D.W).inv := by rw [h, Category.id_comp]

variable {D}

/-- **The left positions are self-adjoint** at a faithful positive state of the unit: central idempotents
are projections. -/
theorem zL_adjoint (τ : d.toComplexDagger.RowState (𝟙_ C)) (i : Fin D.hL) : d.adjoint (D.zL i) = D.zL i :=
  SymPlGH.Tensor.Symmetry.adjoint_eq_of_central_idempotent τ (D.zL i)
    (by rw [D.zL_idem]; simp) (fun g => SymPlGH.MonoidalUnit.scalar_comp_comm _ _)

/-- **The right positions are self-adjoint** at a faithful positive state of the unit. -/
theorem zR_adjoint (τ : d.toComplexDagger.RowState (𝟙_ C)) (j : Fin D.hR) : d.adjoint (D.zR j) = D.zR j :=
  SymPlGH.Tensor.Symmetry.adjoint_eq_of_central_idempotent τ (D.zR j)
    (by rw [D.zR_idem]; simp) (fun g => SymPlGH.MonoidalUnit.scalar_comp_comm _ _)

/-- The product of a left and a right position. -/
abbrev cpos (D : ChainData d act) (c : Fin D.hL × Fin D.hR) : 𝟙_ C ⟶ 𝟙_ C := D.zL c.1 ≫ D.zR c.2

/-- The combined position scalars are orthogonal idempotents. -/
theorem cpos_mul (c c' : Fin D.hL × Fin D.hR) : cpos D c ≫ cpos D c' = if c = c' then cpos D c else 0 := by
  have e : cpos D c ≫ cpos D c' = (D.zL c.1 ≫ D.zL c'.1) ≫ (D.zR c.2 ≫ D.zR c'.2) := by
    simp only [cpos, Category.assoc]
    rw [← Category.assoc (D.zR c.2), SymPlGH.MonoidalUnit.scalar_comp_comm (D.zR c.2) (D.zL c'.1),
      Category.assoc]
  rw [e, D.zL_idem, D.zR_idem]
  by_cases h : c = c'
  · subst h; simp
  · rw [ite_eq_right h]
    by_cases h1 : c.1 = c'.1
    · have h2 : c.2 ≠ c'.2 := fun h2 => h (Prod.ext h1 h2)
      rw [ite_eq_right h2, Limits.comp_zero]
    · rw [ite_eq_right h1, Limits.zero_comp]

/-- The combined positions sum to the identity. -/
theorem cpos_sum : ∑ c, cpos D c = 𝟙 (𝟙_ C) := by
  rw [Fintype.sum_prod_type]
  simp only [cpos, ← Preadditive.comp_sum, D.zR_sum, Category.comp_id, D.zL_sum]

/-- The combined position scalars are self-adjoint. -/
theorem cpos_adjoint (τ : d.toComplexDagger.RowState (𝟙_ C)) (c : Fin D.hL × Fin D.hR) :
    d.adjoint (cpos D c) = cpos D c := by
  rw [cpos, adjoint_comp', zL_adjoint τ, zR_adjoint τ, SymPlGH.MonoidalUnit.scalar_comp_comm]

end Wires

/-! ### The wires in the ambient of the lift detectors -/

section Lift

variable {D : ChainData d act} {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S]
  (real : ∀ b, ProbeRealization D (S b))
  (ru : ∀ b, (S b).probe.obj ⟶ 𝟙_ C) {Ξ : Type} {side : Ξ → Pk}
  (X : ∀ x, TotalZeroLift (S (side x)))
  (hru : ∀ b, (S b).probe.unit ≫ ru b = 𝟙 _)
  (fix : ∀ x, (S (side x)).unitPow (X x).n ≫ (X x).proj = (S (side x)).unitPow (X x).n)
  (hut : ∀ a b, (D.probeWordPassage (S a) (real b).word).Transparent
    ((S b).probe.unit ≫ (real b).incl))
  (law : ∀ x, AnchorLaw (X x).wordPassage)

local notation "E" => Mat_.embedding (AWords (lobj X))

/-- The wire `W` (`false`) or `Wᵛ` (`true`) as a letter of the ambient. -/
abbrev wrW (b : Bool) : AWords (lobj X) := FreeMonoidalCategory.of (Sum.inl b)

/-- The cap `W Wᵛ → 1` of the wires, as a map of words. -/
def capWW : wrW X false ⊗ wrW X true ⟶ 𝟙_ (AWords (lobj X)) := InducedCategory.homMk D.cap

/-- The cup `1 → Wᵛ W` of the wires, as a map of words. -/
def cupWW : 𝟙_ (AWords (lobj X)) ⟶ wrW X true ⊗ wrW X false := InducedCategory.homMk D.cup

/-- The seed `v : 1 → W`, as a map of words. -/
def seedWW : 𝟙_ (AWords (lobj X)) ⟶ wrW X false := InducedCategory.homMk D.seed

/-- The position `z_c = z^L_l z^R_r`, as a map of words. -/
def posWW (c : Fin D.hL × Fin D.hR) : 𝟙_ (AWords (lobj X)) ⟶ 𝟙_ (AWords (lobj X)) :=
  InducedCategory.homMk (cpos D c)

/-- The inverse passage `Y P → P Y` of the probe of side `b` through the wire `c`, as a map of words. -/
def passWW (c : Bool) (b : Pk) : wrW X c ⊗ plW X b ⟶ plW X b ⊗ wrW X c :=
  InducedCategory.homMk (d.adjoint ((S b).letterPassage c).map)

include hru fix hut law in
/-- **The cap of the wires satisfies the naturality equation** (Section 44): it carries the product of the wire
states, the seed and the dual seed, to the unit (`dualSeed_retr`). -/
theorem capWW_natural (y : Ξ) : (wdet real ru X hru fix hut law y).Natural (capWW X) := by
  refine (liftFamily real ru X hru fix hut law).wordNatural_of_state
    (U := .tensor (.of (Sum.inl false)) (.of (Sum.inl true))) (V := .unit) D.cap ?_
    (DetectorFamily.realize_actual D.cap_actual) y
  change ((λ_ (𝟙_ C)).inv ≫ (D.seed ⊗ₘ dualSeed D)) ≫ D.cap = 𝟙 (𝟙_ C)
  rw [MonoidalCategory.tensorHom_def']
  simp only [Category.assoc]
  rw [← leftUnitor_inv_naturality_assoc]
  exact dualSeed_retr D

include hru fix hut law in
/-- **The cup of the wires satisfies the naturality equation** (for Lemma 15.17): every lift passes it literally (the
genuine mates, `lift_cup_transparent`). -/
theorem cupWW_natural (y : Ξ) : (wdet real ru X hru fix hut law y).Natural (cupWW X) := by
  unfold DetectorPassage.Natural
  ext
  refine (liftAlphabet real ru X hru fix).relates_of_realize
    ((liftFamily real ru X hru fix hut law).rule y) (U := .unit)
    (V := .tensor (.of (Sum.inl true)) (.of (Sum.inl false))) D.cup
    (wordNatural_of_transparent _ _ ?_)
  have e : d.adjoint (𝟙 (𝟙_ C)) ≫ D.cup ≫ (((ρ_ D.Wd).inv ⊗ₘ (ρ_ D.W).inv) ≫
      ((α_ D.Wd (𝟙_ C) (D.W ⊗ 𝟙_ C)).hom ≫ D.Wd ◁ (λ_ (D.W ⊗ 𝟙_ C)).hom)) = wireCupWord D := by
    rw [adjoint_id', Category.id_comp]
    unfold wireCupWord
    congr 1
    monoidal
  have h := lift_cup_transparent (X y)
  rw [← e] at h
  exact h

include hru fix hut law in
/-- **The seed satisfies the naturality equation** (Section 44): it is the state of the letter `W`. -/
theorem seedWW_natural (y : Ξ) : (wdet real ru X hru fix hut law y).Natural (seedWW X) :=
  (liftFamily real ru X hru fix hut law).wordNatural_of_state (U := .unit) (V := .of (Sum.inl false))
    D.seed (Category.id_comp _) (DetectorFamily.realize_actual D.seed_actual) y

include hru fix hut law in
/-- **The inverse passages of the probes through the wires are natural for every detector** (Sections 44 and 15):
they carry the product of the wire state and the unit of the probe to its reverse
(`wireState_transparent`). -/
theorem passWW_natural (c : Bool) (b : Pk) (y : Ξ) : (wdet real ru X hru fix hut law y).Natural (passWW X c b) :=
  (liftFamily real ru X hru fix hut law).wordNatural_of_state
    (U := .tensor (.of (Sum.inl c)) (.of (Sum.inr (Sum.inl b))))
    (V := .tensor (.of (Sum.inr (Sum.inl b))) (.of (Sum.inl c)))
    (d.adjoint ((S b).letterPassage c).map)
    (passage_adjoint_state_swap _ (S b).probe.unit (wireState D c) (wireState_transparent b c))
    (DetectorFamily.realize_actual (act.adjoint_mem (letterPassage_actual (s := S b) c))) y

include hut in
/-- **The positions are natural for every detector** (Sections 44 and 15): they commute with the lift ranges. -/
theorem posWW_natural [Fintype Ξ] [LinearOrder Ξ] (c : Fin D.hL × Fin D.hR) (y : Ξ) :
    (wdet real ru X hru fix hut law y).Natural (posWW X c) :=
  (natural_unit_iff (ru := ru) (X := X) (hru := hru) (fix := fix) (law := law) (real := real) (hut' := hut)
    y (cpos D c)).2 (lift_position_unitCommutes (X y) c.1 c.2)

/-- The wire passages are isometries. -/
theorem passWW_iso (c : Bool) (b : Pk) :
    passWW X c b ≫ (AWords.dagger d (lobj X)).adjoint (passWW X c b) = 𝟙 _ := by
  ext
  change d.adjoint ((S b).letterPassage c).map ≫ d.adjoint (d.adjoint ((S b).letterPassage c).map) =
    𝟙 _
  rw [adjoint_adjoint']
  exact ((S b).letterPassage c).unitary_right

/-- The inverse passage of the probe of side `b` through the wire `c`, in the ambient. -/
def passAmb (c : Bool) (b : Pk) :
    (E).obj (wrW X c) ⊗ (E).obj (plW X b) ⟶ (E).obj (plW X b) ⊗ (E).obj (wrW X c) :=
  (embeddingTensorIso (wrW X c) (plW X b)).hom ≫ (E).map (passWW X c b) ≫
    (embeddingTensorIso (plW X b) (wrW X c)).inv

/-- The ambient wire passages are isometries. -/
theorem passAmb_iso (c : Bool) (b : Pk) :
    passAmb X c b ≫ (aAmbientDagger d (lobj X)).adjoint (passAmb X c b) = 𝟙 _ := by
  unfold passAmb
  simp only [(aAmbientDagger d (lobj X)).adjoint_comp, embeddingTensorIso_adjoint,
    embeddingTensorIso_adjoint_inv, amb_map_adjoint, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc ((E).map _), ← (E).map_comp, passWW_iso X c b, (E).map_id, Category.id_comp,
    Iso.hom_inv_id]

include hru fix hut law in
/-- The lift detectors are natural for the ambient wire passages. -/
theorem passAmb_natural (c : Bool) (b : Pk) (y : Ξ) :
    (liftXs real ru X hru fix hut law y).Natural (passAmb X c b) :=
  natural_comp (aNatural_route _ _ _ (fun _ => natural_id _)) (natural_comp
    (aAmbient_natural _ _ (passWW_natural real ru X hru fix hut law c b y))
    ((tensorSplitNat real ru X hru fix hut law (plW X b) (wrW X c)).2 y))

/-! ### The natural category -/

/-- **The wires as objects of the natural category** (Section 44): `W` at `true`, `Wᵛ` at `false`. -/
abbrev liftWireObj (u : Bool) : NaturalCat (liftXs real ru X hru fix hut law) := ⟨(E).obj (wrW X (!u))⟩

/-- **`W ⊣ Wᵛ` in the natural category** (Section 44): the coevaluation `cap^*` and the evaluation
`cup^*`. -/
@[instance_reducible]
def liftWirePairing : ExactPairing (liftWireObj real ru X hru fix hut law true) (liftWireObj real ru X hru fix hut law false) where
  coevaluation' := ⟨ambState ((AWords.dagger d (lobj X)).adjoint (capWW X)), fun y =>
    aNatural_route _ _ _ (fun _ => natural_adjoint (capWW_natural real ru X hru fix hut law y))⟩
  evaluation' := ⟨ambCostate ((AWords.dagger d (lobj X)).adjoint (cupWW X)), fun y =>
    aNatural_route _ _ _ (fun _ => natural_adjoint (cupWW_natural real ru X hru fix hut law y))⟩
  coevaluation_evaluation' := WideSubcategory.hom_ext _ (ambPair_zig _ _ (by
    ext
    exact wire_zig D))
  evaluation_coevaluation' := WideSubcategory.hom_ext _ (ambPair_zag _ _ (by
    ext
    exact wire_zag D))

/-- **The seed in the natural category** (Sections 15 and 44). -/
def liftWireSeed : 𝟙_ (NaturalCat (liftXs real ru X hru fix hut law)) ⟶ liftWireObj real ru X hru fix hut law true :=
  ⟨(E).map (seedWW X), fun y => aAmbient_natural _ _ (seedWW_natural real ru X hru fix hut law y)⟩

/-- The seed is an isometry, `v^* v = 1` (Section 15). -/
theorem liftWireSeed_iso :
    IsIsometry (naturalDagger (liftXs real ru X hru fix hut law)) (liftWireSeed real ru X hru fix hut law) :=
  WideSubcategory.hom_ext _ (embedding_iso X (seedWW X) (by ext; exact D.seed_iso))

variable [Fintype Ξ] [LinearOrder Ξ]

/-- **The position projections in the natural category** (Sections 15 and 44). -/
def liftWirePos (c : Fin D.hL × Fin D.hR) :
    𝟙_ (NaturalCat (liftXs real ru X hru fix hut law)) ⟶ 𝟙_ (NaturalCat (liftXs real ru X hru fix hut law)) :=
  ⟨(E).map (posWW X c), fun y => aAmbient_natural _ _ (posWW_natural real ru X hru fix hut law c y)⟩

/-- The lifted wire positions are orthogonal idempotents. -/
theorem liftWirePos_mul (c c' : Fin D.hL × Fin D.hR) :
    liftWirePos real ru X hru fix hut law c ≫ liftWirePos real ru X hru fix hut law c' =
      if c = c' then liftWirePos real ru X hru fix hut law c else 0 := by
  apply WideSubcategory.hom_ext
  change (E).map (posWW X c) ≫ (E).map (posWW X c') = _
  rw [← (E).map_comp]
  have e : posWW X c ≫ posWW X c' = if c = c' then posWW X c else 0 := by
    ext
    change cpos D c ≫ cpos D c' = (if c = c' then posWW X c else 0).hom
    rw [cpos_mul]
    split_ifs <;> rfl
  rw [e]
  split_ifs
  · rfl
  · exact (E).map_zero _ _

/-- The positions are self-adjoint projections at a faithful positive state of the unit. -/
theorem liftWirePos_proj (τ : d.toComplexDagger.RowState (𝟙_ C)) (c : Fin D.hL × Fin D.hR) :
    UnitProj (naturalDagger (liftXs real ru X hru fix hut law)) (liftWirePos real ru X hru fix hut law c) where
  idem := by rw [liftWirePos_mul]; simp
  sa := by
    apply WideSubcategory.hom_ext
    change (aAmbientDagger d (lobj X)).adjoint ((E).map (posWW X c)) = (E).map (posWW X c)
    rw [amb_map_adjoint]
    congr 1
    ext
    exact cpos_adjoint τ c

/-- The lifted wire positions are orthogonal. -/
theorem liftWirePos_orth (c c' : Fin D.hL × Fin D.hR) (h : c ≠ c') :
    liftWirePos real ru X hru fix hut law c ≫ liftWirePos real ru X hru fix hut law c' = 0 := by
  rw [liftWirePos_mul, ite_eq_right h]

/-- The underlying map of a map of words, as an additive map. -/
def awordHom (A B : AWords (lobj X)) : (A ⟶ B) →+ (aread (lobj X) A ⟶ aread (lobj X) B) where
  toFun g := g.hom
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The lifted wire positions sum to the identity. -/
theorem liftWirePos_sum : ∑ c, liftWirePos real ru X hru fix hut law c = 𝟙 _ := by
  apply WideSubcategory.hom_ext
  have hs := map_sum (NaturalCat.valAddHom (𝟙_ (NaturalCat (liftXs real ru X hru fix hut law))) (𝟙_ _))
    (liftWirePos real ru X hru fix hut law) Finset.univ
  change NaturalCat.valAddHom _ _ (∑ c, liftWirePos real ru X hru fix hut law c) = 𝟙 _
  rw [hs]
  change ∑ c, (E).map (posWW X c) = 𝟙 _
  have e : ∑ c, posWW X c = 𝟙 _ := by
    ext
    have hw := map_sum (awordHom X (𝟙_ (AWords (lobj X))) (𝟙_ _)) (posWW X) Finset.univ
    change awordHom X _ _ (∑ c, posWW X c) = 𝟙 _
    rw [hw]
    exact cpos_sum
  rw [← (E).map_sum, e, (E).map_id]

/-- **The inverse passages of the chains through the wires in the natural category** (Sections 44 and 15). -/
def liftWirePass (u : Bool) (p : Ξ) :
    liftWireObj real ru X hru fix hut law u ⊗ (⟨(E).obj (plW X (side p))⟩ : NaturalCat (liftXs real ru X hru fix hut law)) ⟶
      (⟨(E).obj (plW X (side p))⟩ : NaturalCat (liftXs real ru X hru fix hut law)) ⊗ liftWireObj real ru X hru fix hut law u :=
  ⟨passAmb X (!u) (side p), fun y => passAmb_natural real ru X hru fix hut law (!u) (side p) y⟩

/-- The lifted wire passage is an isometry in the natural category. -/
theorem liftWirePass_iso (u : Bool) (p : Ξ) :
    IsIsometry (naturalDagger (liftXs real ru X hru fix hut law)) (liftWirePass real ru X hru fix hut law u p) :=
  WideSubcategory.hom_ext _ (passAmb_iso X (!u) (side p))

/-! ### Full support in the natural category -/

/-- **A nonzero natural projection of the unit is the image of a nonzero self-adjoint idempotent of `End(K)`**
(Section 44: `End_C(K)` is a subalgebra of the centre of `K`). -/
theorem liftUnit_block (b : 𝟙_ (NaturalCat (liftXs real ru X hru fix hut law)) ⟶ 𝟙_ _)
    (hb : UnitProj (naturalDagger (liftXs real ru X hru fix hut law)) b) (hne : b ≠ 0) :
    ∃ b₀ : 𝟙_ C ⟶ 𝟙_ C,
      b.hom = (E).map (InducedCategory.homMk b₀ : 𝟙_ (AWords (lobj X)) ⟶ 𝟙_ (AWords (lobj X))) ∧
      b₀ ≫ b₀ = b₀ ∧ d.adjoint b₀ = b₀ ∧ b₀ ≠ 0 := by
  let s : 𝟙_ (AWords (lobj X)) ⟶ 𝟙_ (AWords (lobj X)) :=
    InducedCategory.homMk (((b.hom : Mat_.Hom _ _) () ()).hom)
  have hE : b.hom = (E).map s := by
    apply Mat_.hom_ext
    rintro ⟨⟩ ⟨⟩
    rfl
  refine ⟨((b.hom : Mat_.Hom _ _) () ()).hom, hE, ?_, ?_, ?_⟩
  · have h := congrArg (fun g => g.hom) hb.idem
    change b.hom ≫ b.hom = b.hom at h
    rw [hE] at h
    change ((E).map s ≫ (E).map s : (E).obj (𝟙_ (AWords (lobj X))) ⟶ (E).obj (𝟙_ (AWords (lobj X)))) =
      (E).map s at h
    rw [← (E).map_comp] at h
    exact congrArg InducedCategory.Hom.hom ((E).map_injective h)
  · have h := congrArg (fun g => g.hom) hb.sa
    change (aAmbientDagger d (lobj X)).adjoint b.hom = b.hom at h
    rw [hE] at h
    change (aAmbientDagger d (lobj X)).adjoint
      ((E).map s : (E).obj (𝟙_ (AWords (lobj X))) ⟶ (E).obj (𝟙_ (AWords (lobj X)))) = (E).map s at h
    rw [amb_map_adjoint] at h
    exact congrArg InducedCategory.Hom.hom ((E).map_injective h)
  · intro h0
    apply hne
    apply WideSubcategory.hom_ext
    have hs0 : s = 0 := InducedCategory.hom_ext h0
    change b.hom = (0 : (E).obj (𝟙_ (AWords (lobj X))) ⟶ (E).obj (𝟙_ (AWords (lobj X))))
    rw [hE, hs0]
    exact (E).map_zero _ _

/-- **The right support of the wires in the natural category** (Theorem 44.3 and Section 15):
`z_c Y b ≠ 0` for every nonzero natural projection `b` of the unit. -/
theorem liftWire_full_right (hfs : D.FullSupport) (u : Bool) (c : Fin D.hL × Fin D.hR)
    (b : 𝟙_ (NaturalCat (liftXs real ru X hru fix hut law)) ⟶ 𝟙_ _)
    (hb : UnitProj (naturalDagger (liftXs real ru X hru fix hut law)) b) (hne : b ≠ 0) :
    lact (liftWirePos real ru X hru fix hut law c) (liftWireObj real ru X hru fix hut law u) ≫
      ract b (liftWireObj real ru X hru fix hut law u) ≠ 0 := by
  obtain ⟨b₀, hE, hi, hs, hn0⟩ := liftUnit_block real ru X hru fix hut law b hb hne
  intro h0
  have h1 := congrArg (fun g => g.hom) h0
  change lact ((E).map (posWW X c)) ((E).obj (wrW X (!u))) ≫ ract b.hom ((E).obj (wrW X (!u))) = 0 at h1
  rw [hE, amb_lact, amb_ract, ← (E).map_comp] at h1
  have h2 := congrArg InducedCategory.Hom.hom ((E).map_injective (h1.trans ((E).map_zero _ _).symm))
  change lact (cpos D c) (D.letter (!u)) ≫ ract b₀ (D.letter (!u)) = 0 at h2
  cases u
  · exact hfs.Wd c b₀ hi hs hn0 h2
  · exact hfs.W c b₀ hi hs hn0 h2

/-- **The left support of the wires in the natural category** (Theorem 44.3, by the duality of `W` and
`Wᵛ`): `b Y z_c ≠ 0` for every nonzero natural projection `b` of the unit. -/
theorem liftWire_full_left (hfs : D.FullSupport) (u : Bool) (c : Fin D.hL × Fin D.hR)
    (b : 𝟙_ (NaturalCat (liftXs real ru X hru fix hut law)) ⟶ 𝟙_ _)
    (hb : UnitProj (naturalDagger (liftXs real ru X hru fix hut law)) b) (hne : b ≠ 0) :
    lact b (liftWireObj real ru X hru fix hut law u) ≫
      ract (liftWirePos real ru X hru fix hut law c) (liftWireObj real ru X hru fix hut law u) ≠ 0 := by
  obtain ⟨b₀, hE, hi, hs, hn0⟩ := liftUnit_block real ru X hru fix hut law b hb hne
  intro h0
  have h1 := congrArg (fun g => g.hom) h0
  change lact b.hom ((E).obj (wrW X (!u))) ≫ ract ((E).map (posWW X c)) ((E).obj (wrW X (!u))) = 0 at h1
  rw [hE, amb_lact, amb_ract, ← (E).map_comp] at h1
  have h2 := congrArg InducedCategory.Hom.hom ((E).map_injective (h1.trans ((E).map_zero _ _).symm))
  change lact b₀ (D.letter (!u)) ≫ ract (cpos D c) (D.letter (!u)) = 0 at h2
  cases u
  · exact hfs.left_Wd c b₀ hi hs hn0 h2
  · exact hfs.left_W c b₀ hi hs hn0 h2

end Lift

end SymPlGH.Evaluation.Odd.Detectors.Alpha
