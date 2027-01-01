module

public import SymPlGH.Evaluation.Symmetric.SuperPointsCoproduct
public import SymPlGH.Evaluation.Symmetric.FermionHalfBraiding
public import SymPlGH.Evaluation.Symmetric.FermionPoints
public import SymPlGH.Evaluation.Symmetric.ReadingTensorPoints

/-!
# The crossing and the curl on even and odd points

See Lemmas 17.16 and 17.19. Let an object `V` of a
monoidal linear dagger category carry orthonormal even points `U_a : 𝟙 → V` and odd points `W_a : f → V`, where the
fermion `f` has a unitary square `ε` and no points. A crossing `c` of `V ⊗ V` flips the tensor points with the sign of
the parities (`SuperCrossFlips`): even points exchange literally, an even and an odd point exchange through the
unitors, and two odd points exchange with the sign `-1`. This holds when the even points pass `c` literally and the
odd points pass it with a half-braiding of the fermion whose value at the fermion is `-1`
(`superCrossFlips_of_passes`; at a reading, `superCrossFlips_of_reading`).

The curl `θ = (cup^† ⊗ 1)(1 ⊗ c)(cup ⊗ 1)` of `c` with a cup that is a combination of the even tensor points and of
the odd tensor points `ε^*(W_a ⊗ W_b)` with unitary coordinates (`superCurl`) is `+1` on the even points
(`point_superCurl`) and `-1` on the odd points (`oddPoint_superCurl`): on an odd point the two legs of the odd part of
the cup pass with the sign of `c_(f,f)`. So the curl followed by the crossing fixes the odd tensor points
`ε^*(W_j ⊗ W_k) ↦ ε^*(W_k ⊗ W_j)` (`curlCross_odd`), the product of `θ_f = -1` and `c_(f,f) = -1`, and the even
tensor points (`curlCross_even`), while it changes the sign of one order of the mixed tensor points
(`curlCross_eo`, `curlCross_oe`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {V f : Q} {m m' : ℕ}
  (U : Fin m → (𝟙_ Q ⟶ V)) (W : Fin m' → (f ⟶ V))

/-! ## Scalars and signs in tensor products -/

/-- A scalar on the first factor of a tensor of arrows can be moved outside. -/
theorem smul_tensorHom_fst {X Y X' Y' : Q} (s : ℂ) (g : X ⟶ Y) (h : X' ⟶ Y') : (s • g) ⊗ₘ h = s • (g ⊗ₘ h) := by
  rw [MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight,
    Linear.smul_comp]

/-- A minus sign on the first factor of a tensor of arrows can be moved outside. -/
theorem neg_tensorHom_fst {X Y X' Y' : Q} (g : X ⟶ Y) (h : X' ⟶ Y') : (-g) ⊗ₘ h = -(g ⊗ₘ h) := by
  rw [← neg_one_smul ℂ g, smul_tensorHom_fst, neg_one_smul]

/-! ## The crossing on the points -/

/-- **A crossing flips the tensor points with the sign of the parities.** -/
structure SuperCrossFlips (c : V ⊗ V ⟶ V ⊗ V) : Prop where
  /-- Two even points exchange. -/
  ee : ∀ a b, (U a ⊗ₘ U b) ≫ c = U b ⊗ₘ U a
  /-- An even and an odd point exchange through the unitors. -/
  eo : ∀ a b, (U a ⊗ₘ W b) ≫ c = (λ_ f).hom ≫ (ρ_ f).inv ≫ (W b ⊗ₘ U a)
  /-- An odd and an even point exchange through the unitors. -/
  oe : ∀ a b, (W a ⊗ₘ U b) ≫ c = (ρ_ f).hom ≫ (λ_ f).inv ≫ (U b ⊗ₘ W a)
  /-- Two odd points exchange with the sign `-1`. -/
  oo : ∀ a b, (W a ⊗ₘ W b) ≫ c = -(W b ⊗ₘ W a)

/-- **Points passing a crossing flip with the sign of the parities**: the even points pass it literally and the odd
points with a half-braiding of the fermion whose value at the fermion is `-1`. -/
theorem superCrossFlips_of_passes {c : V ⊗ V ⟶ V ⊗ V} (β : HalfBraiding f) (hself : (β.β f).hom = -𝟙 (f ⊗ f))
    (hU : ∀ a, (U a ▷ V) ≫ c = (λ_ V).hom ≫ (ρ_ V).inv ≫ (V ◁ U a))
    (hW : ∀ a, (W a ▷ V) ≫ c = (β.β V).hom ≫ (V ◁ W a)) : SuperCrossFlips U W c where
  ee a b := by
    rw [MonoidalCategory.tensorHom_def', Category.assoc, hU a, leftUnitor_naturality_assoc,
      rightUnitor_inv_naturality_assoc, ← MonoidalCategory.tensorHom_def, unitors_equal, Iso.hom_inv_id_assoc]
  eo a b := by
    rw [MonoidalCategory.tensorHom_def', Category.assoc, hU a, leftUnitor_naturality_assoc,
      rightUnitor_inv_naturality_assoc, ← MonoidalCategory.tensorHom_def]
  oe a b := by
    rw [MonoidalCategory.tensorHom_def', Category.assoc, hW a, β.naturality_assoc,
      SymPlGH.CompactOpening.halfBraiding_unit, Category.assoc, ← MonoidalCategory.tensorHom_def]
  oo a b := by
    rw [MonoidalCategory.tensorHom_def', Category.assoc, hW a, β.naturality_assoc, hself,
      ← MonoidalCategory.tensorHom_def, Preadditive.neg_comp,
      Category.id_comp]

/-- **The points of a reading passing a read crossing flip with the sign of the parities** (Lemma 17.16): the even
points pass it literally and the odd points with the half-braiding of the fermion. -/
theorem superCrossFlips_of_reading {d : MonoidalDagger Q} {L : Type} {Fa : Alphabet L} (R : GeneratedReading d Fa)
    {N : Word L} {U : Fin m → (𝟙_ Q ⟶ R.w N)} {W : Fin m' → (f ⟶ R.w N)} {ε : f ⊗ f ≅ 𝟙_ Q}
    (B : FermionBraiding d f ε) (cr : R.w (.tensor N N) ⟶ R.w (.tensor N N)) (hU : ∀ a, R.PointPasses (U a) cr)
    (hW : ∀ a, R.OddPointPasses B.toHalfBraiding (W a) cr) :
    SuperCrossFlips U W ((R.e N N).inv ≫ cr ≫ (R.e N N).hom) :=
  superCrossFlips_of_passes U W B.toHalfBraiding B.self hU hW

/-! ## The curl -/

variable (d : MonoidalDagger Q)

/-- **The curl of a crossing with a cup**: `(cup^† ⊗ 1)(1 ⊗ c)(cup ⊗ 1)` with the unit and associativity
constraints. -/
def superCurl (c : V ⊗ V ⟶ V ⊗ V) (cup : 𝟙_ Q ⟶ V ⊗ V) : V ⟶ V :=
  (λ_ V).inv ≫ (cup ▷ V) ≫ (α_ V V V).hom ≫ (V ◁ c) ≫ (α_ V V V).inv ≫ (d.adjoint cup ▷ V) ≫ (λ_ V).hom


/-- **One term of the curl**: a tensor point `e ≫ (x ⊗ y)` of the cup beside a point `z`, crossed on `y ⊗ z` and capped
on `x ⊗ z`, is a structural map followed by `y`. -/
theorem superCurl_term {A B C : Q} (c : V ⊗ V ⟶ V ⊗ V) (k : V ⊗ V ⟶ 𝟙_ Q) (e : 𝟙_ Q ⟶ A ⊗ B) (x : A ⟶ V) (y : B ⟶ V)
    (z : C ⟶ V) (g : B ⊗ C ⟶ C ⊗ B) (h : A ⊗ C ⟶ 𝟙_ Q) (hg : (y ⊗ₘ z) ≫ c = g ≫ (z ⊗ₘ y))
    (hh : (x ⊗ₘ z) ≫ k = h) :
    (λ_ C).inv ≫ ((e ≫ (x ⊗ₘ y)) ⊗ₘ z) ≫ (α_ V V V).hom ≫ (V ◁ c) ≫ (α_ V V V).inv ≫ (k ▷ V) ≫ (λ_ V).hom =
      ((λ_ C).inv ≫ (e ▷ C) ≫ (α_ A B C).hom ≫ (A ◁ g) ≫ (α_ A C B).inv ≫ (h ▷ B) ≫ (λ_ B).hom) ≫ y := by
  have s1 : (e ≫ (x ⊗ₘ y)) ⊗ₘ z = (e ▷ C) ≫ ((x ⊗ₘ y) ⊗ₘ z) := by
    rw [← tensorHom_id e C, tensorHom_comp_tensorHom, Category.id_comp]
  have s3 : (x ⊗ₘ (y ⊗ₘ z)) ≫ (V ◁ c) = (A ◁ g) ≫ (x ⊗ₘ (z ⊗ₘ y)) := by
    rw [← id_tensorHom V c, ← id_tensorHom A g, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hg,
      Category.comp_id, Category.id_comp]
  have s5 : ((x ⊗ₘ z) ⊗ₘ y) ≫ (k ▷ V) ≫ (λ_ V).hom = (h ▷ B) ≫ (λ_ B).hom ≫ y := by
    rw [← tensorHom_id k V, ← Category.assoc, tensorHom_comp_tensorHom, Category.comp_id, hh,
      MonoidalCategory.tensorHom_def, Category.assoc, leftUnitor_naturality]
  rw [s1]
  simp only [Category.assoc]
  rw [associator_naturality_assoc, reassoc_of% s3, associator_inv_naturality_assoc, s5]

variable {U W} {ε : f ⊗ f ≅ 𝟙_ Q} {cup : 𝟙_ Q ⟶ V ⊗ V} {Ce : Fin m → Fin m → ℂ} {Co : Fin m' → Fin m' → ℂ}

include d in
/-- A map from `𝟙 ⊗ f` or `f ⊗ 𝟙` to the unit vanishes when the fermion has no points. -/
theorem eq_zero_of_copoint_iso (hf0 : ∀ g : 𝟙_ Q ⟶ f, g = 0) {Y : Q} (e : Y ≅ f) (g : Y ⟶ 𝟙_ Q) : g = 0 := by
  rw [← Iso.hom_inv_id_assoc e g, eq_zero_of_copoint (d := d) hf0 (Iso.refl _) (e.inv ≫ g), Limits.comp_zero]

/-- The cup paired with two maps into `V` through the adjoint. -/
theorem tensor_comp_adjoint_cup {X Y : Q} (x : X ⟶ V) (y : Y ⟶ V) :
    (x ⊗ₘ y) ≫ d.adjoint cup = d.adjoint (cup ≫ (d.adjoint x ⊗ₘ d.adjoint y)) := by
  rw [d.adjoint_comp, SymPlGH.Decision.Spaces.Graded.adjoint_tensorHom, d.adjoint_adjoint, d.adjoint_adjoint]

variable (hcup : cup = ∑ a, ∑ b, Ce a b • ((λ_ (𝟙_ Q)).inv ≫ (U a ⊗ₘ U b)) +
  ∑ a, ∑ b, Co a b • (ε.inv ≫ (W a ⊗ₘ W b)))
include hcup

/-- **The cup paired with two even points** is the conjugate even coordinate. -/
theorem tensor_comp_adjoint_cup_ee (ho : SuperPointsOrth d U W) (hf0 : ∀ g : 𝟙_ Q ⟶ f, g = 0) (a n : Fin m) :
    (U a ⊗ₘ U n) ≫ d.adjoint cup = star (Ce a n) • (λ_ (𝟙_ Q)).hom := by
  have h : cup ≫ (d.adjoint (U a) ⊗ₘ d.adjoint (U n)) = Ce a n • (λ_ (𝟙_ Q)).inv := by
    rw [hcup, Preadditive.add_comp, Preadditive.sum_comp, Preadditive.sum_comp]
    have h0 : ∀ a' b', (Co a' b' • (ε.inv ≫ (W a' ⊗ₘ W b'))) ≫ (d.adjoint (U a) ⊗ₘ d.adjoint (U n)) = 0 :=
      fun a' b' => by
        rw [Linear.smul_comp, Category.assoc, tensorHom_comp_tensorHom,
          eq_zero_of_copoint (d := d) hf0 (Iso.refl _) (W a' ≫ d.adjoint (U a)), MonoidalPreadditive.zero_tensor,
          Limits.comp_zero, smul_zero]
    simp only [Preadditive.sum_comp, h0, Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_single a, Finset.sum_eq_single n]
    · rw [Linear.smul_comp, Category.assoc, tensorHom_comp_tensorHom, ho.even a a, ho.even n n, ite_eq_left rfl,
        ite_eq_left rfl, tensorHom_id, id_whiskerRight, Category.comp_id]
    · intro b _ hb
      rw [Linear.smul_comp, Category.assoc, tensorHom_comp_tensorHom, ho.even n b, ite_eq_right (Ne.symm hb),
        MonoidalPreadditive.tensor_zero, Limits.comp_zero, smul_zero]
    · intro hn
      exact absurd (Finset.mem_univ n) hn
    · intro a' _ ha'
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [Linear.smul_comp, Category.assoc, tensorHom_comp_tensorHom, ho.even a a', ite_eq_right (Ne.symm ha'),
        MonoidalPreadditive.zero_tensor, Limits.comp_zero, smul_zero]
    · intro ha
      exact absurd (Finset.mem_univ a) ha
  rw [tensor_comp_adjoint_cup d, h, map_smulₛₗ, adjoint_inv_of_unitary d _ (d.adjoint_leftUnitor _),
    starRingEnd_apply]

/-- **The cup paired with two odd points** is the conjugate odd coordinate times the square. -/
theorem tensor_comp_adjoint_cup_oo (ho : SuperPointsOrth d U W) (hf0 : ∀ g : 𝟙_ Q ⟶ f, g = 0)
    (hε : d.adjoint ε.hom = ε.inv) (a n : Fin m') :
    (W a ⊗ₘ W n) ≫ d.adjoint cup = star (Co a n) • ε.hom := by
  have h : cup ≫ (d.adjoint (W a) ⊗ₘ d.adjoint (W n)) = Co a n • ε.inv := by
    rw [hcup, Preadditive.add_comp, Preadditive.sum_comp, Preadditive.sum_comp]
    have h0 : ∀ a' b', (Ce a' b' • ((λ_ (𝟙_ Q)).inv ≫ (U a' ⊗ₘ U b'))) ≫ (d.adjoint (W a) ⊗ₘ d.adjoint (W n)) = 0 :=
      fun a' b' => by
        rw [Linear.smul_comp, Category.assoc, tensorHom_comp_tensorHom, hf0 (U a' ≫ d.adjoint (W a)),
          MonoidalPreadditive.zero_tensor, Limits.comp_zero, smul_zero]
    simp only [Preadditive.sum_comp, h0, Finset.sum_const_zero, zero_add]
    rw [Finset.sum_eq_single a, Finset.sum_eq_single n]
    · rw [Linear.smul_comp, Category.assoc, tensorHom_comp_tensorHom, ho.odd a a, ho.odd n n, ite_eq_left rfl,
        ite_eq_left rfl, tensorHom_id, id_whiskerRight, Category.comp_id]
    · intro b _ hb
      rw [Linear.smul_comp, Category.assoc, tensorHom_comp_tensorHom, ho.odd n b, ite_eq_right (Ne.symm hb),
        MonoidalPreadditive.tensor_zero, Limits.comp_zero, smul_zero]
    · intro hn
      exact absurd (Finset.mem_univ n) hn
    · intro a' _ ha'
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [Linear.smul_comp, Category.assoc, tensorHom_comp_tensorHom, ho.odd a a', ite_eq_right (Ne.symm ha'),
        MonoidalPreadditive.zero_tensor, Limits.comp_zero, smul_zero]
    · intro ha
      exact absurd (Finset.mem_univ a) ha
  rw [tensor_comp_adjoint_cup d, h, map_smulₛₗ, adjoint_inv_of_unitary d _ hε, starRingEnd_apply]

/-- The cup tensored with a point is the combination of the tensor points of the cup with that point. -/
theorem cup_tensor_point {C : Q} (z : C ⟶ V) : cup ⊗ₘ z = ∑ a, ∑ b, Ce a b • (((λ_ (𝟙_ Q)).inv ≫ (U a ⊗ₘ U b)) ⊗ₘ z) +
    ∑ a, ∑ b, Co a b • ((ε.inv ≫ (W a ⊗ₘ W b)) ⊗ₘ z) := by
  rw [hcup, MonoidalPreadditive.add_tensor]
  simp only [sum_tensor, smul_tensorHom_fst]


variable {c : V ⊗ V ⟶ V ⊗ V}

/-- **The curl on an odd point is `-1`** (Lemma 17.16) when the odd coordinates of the cup are unitary: the
two odd legs of the cup pass with the sign of `c_(f,f)`, and the even part of the cup is capped against `𝟙 ⊗ f`. -/
theorem oddPoint_superCurl (ho : SuperPointsOrth d U W) (hf0 : ∀ g : 𝟙_ Q ⟶ f, g = 0)
    (hε : d.adjoint ε.hom = ε.inv) (hX : SuperCrossFlips U W c)
    (hCo : ∀ n b, ∑ a, Co a b * star (Co a n) = if n = b then 1 else 0) (j : Fin m') :
    W j ≫ superCurl d c cup = -W j := by
  have h0 : W j ≫ superCurl d c cup = (λ_ f).inv ≫ (cup ⊗ₘ W j) ≫ (α_ V V V).hom ≫ (V ◁ c) ≫ (α_ V V V).inv ≫
      (d.adjoint cup ▷ V) ≫ (λ_ V).hom := by
    rw [superCurl, leftUnitor_inv_naturality_assoc, ← Category.assoc (𝟙_ Q ◁ W j),
      ← MonoidalCategory.tensorHom_def']
  have hte : ∀ a b, (λ_ f).inv ≫ (((λ_ (𝟙_ Q)).inv ≫ (U a ⊗ₘ U b)) ⊗ₘ W j) ≫ (α_ V V V).hom ≫ (V ◁ c) ≫
      (α_ V V V).inv ≫ (d.adjoint cup ▷ V) ≫ (λ_ V).hom = 0 := fun a b => by
    rw [superCurl_term c (d.adjoint cup) _ (U a) (U b) (W j) ((λ_ f).hom ≫ (ρ_ f).inv) 0
      (by rw [hX.eo, Category.assoc]) (eq_zero_of_copoint_iso d hf0 (λ_ f) _)]
    simp only [MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp, Limits.comp_zero]
  have hto : ∀ a b, (λ_ f).inv ≫ ((ε.inv ≫ (W a ⊗ₘ W b)) ⊗ₘ W j) ≫ (α_ V V V).hom ≫ (V ◁ c) ≫
      (α_ V V V).inv ≫ (d.adjoint cup ▷ V) ≫ (λ_ V).hom = (-star (Co a j)) • W b := fun a b => by
    rw [superCurl_term c (d.adjoint cup) ε.inv (W a) (W b) (W j) (-𝟙 _) (star (Co a j) • ε.hom)
      (by rw [hX.oo, Preadditive.neg_comp, Category.id_comp]) (tensor_comp_adjoint_cup_oo d hcup ho hf0 hε a j)]
    rw [show f ◁ (-𝟙 (f ⊗ f)) = -𝟙 _ by
      rw [← neg_one_smul ℂ (𝟙 (f ⊗ f)), MonoidalLinear.whiskerLeft_smul, whiskerLeft_id, neg_one_smul]]
    simp only [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul, Preadditive.neg_comp,
      Preadditive.comp_neg, Category.id_comp, Iso.hom_inv_id_assoc, inv_hom_whiskerRight_assoc, Iso.inv_hom_id,
      neg_smul, smul_neg]
  rw [h0, cup_tensor_point hcup]
  simp only [Preadditive.add_comp, Preadditive.sum_comp, Linear.smul_comp, Preadditive.comp_add, Preadditive.comp_sum,
    Linear.comp_smul, hte, hto, smul_zero, Finset.sum_const_zero, zero_add, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, mul_neg, Finset.sum_neg_distrib, neg_smul, hCo j]
  rw [Finset.sum_eq_single j]
  · rw [ite_eq_left rfl, one_smul]
  · intro b _ hb
    rw [ite_eq_right (Ne.symm hb), zero_smul]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- **The curl on an even point is `1`** (Lemma 17.19) when the even coordinates of the cup are unitary: the odd part
of the cup is capped against `f ⊗ 𝟙`. -/
theorem point_superCurl (ho : SuperPointsOrth d U W) (hf0 : ∀ g : 𝟙_ Q ⟶ f, g = 0) (hX : SuperCrossFlips U W c)
    (hCe : ∀ n b, ∑ a, Ce a b * star (Ce a n) = if n = b then 1 else 0) (j : Fin m) :
    U j ≫ superCurl d c cup = U j := by
  have h0 : U j ≫ superCurl d c cup = (λ_ (𝟙_ Q)).inv ≫ (cup ⊗ₘ U j) ≫ (α_ V V V).hom ≫ (V ◁ c) ≫
      (α_ V V V).inv ≫ (d.adjoint cup ▷ V) ≫ (λ_ V).hom := by
    rw [superCurl, leftUnitor_inv_naturality_assoc, ← Category.assoc (𝟙_ Q ◁ U j),
      ← MonoidalCategory.tensorHom_def']
  have hte : ∀ a b, (λ_ (𝟙_ Q)).inv ≫ (((λ_ (𝟙_ Q)).inv ≫ (U a ⊗ₘ U b)) ⊗ₘ U j) ≫ (α_ V V V).hom ≫ (V ◁ c) ≫
      (α_ V V V).inv ≫ (d.adjoint cup ▷ V) ≫ (λ_ V).hom = star (Ce a j) • U b := fun a b => by
    rw [superCurl_term c (d.adjoint cup) _ (U a) (U b) (U j) (𝟙 _) (star (Ce a j) • (λ_ (𝟙_ Q)).hom)
      (by rw [hX.ee, Category.id_comp]) (tensor_comp_adjoint_cup_ee d hcup ho hf0 a j)]
    simp only [whiskerLeft_id, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul,
      Category.id_comp, Iso.hom_inv_id_assoc, inv_hom_whiskerRight_assoc, Iso.inv_hom_id]
  have hto : ∀ a b, (λ_ (𝟙_ Q)).inv ≫ ((ε.inv ≫ (W a ⊗ₘ W b)) ⊗ₘ U j) ≫ (α_ V V V).hom ≫ (V ◁ c) ≫
      (α_ V V V).inv ≫ (d.adjoint cup ▷ V) ≫ (λ_ V).hom = 0 := fun a b => by
    rw [superCurl_term c (d.adjoint cup) ε.inv (W a) (W b) (U j) ((ρ_ f).hom ≫ (λ_ f).inv) 0
      (by rw [hX.oe, Category.assoc]) (eq_zero_of_copoint_iso d hf0 (ρ_ f) _)]
    simp only [MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp, Limits.comp_zero]
  rw [h0, cup_tensor_point hcup]
  simp only [Preadditive.add_comp, Preadditive.sum_comp, Linear.smul_comp, Preadditive.comp_add, Preadditive.comp_sum,
    Linear.comp_smul, hte, hto, smul_zero, Finset.sum_const_zero, add_zero, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, hCe j]
  rw [Finset.sum_eq_single j]
  · rw [ite_eq_left rfl, one_smul]
  · intro b _ hb
    rw [ite_eq_right (Ne.symm hb), zero_smul]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

omit hcup

/-! ## The curl followed by the crossing -/

variable {θ : V ⟶ V}

omit [MonoidalLinear ℂ Q] in
/-- A tensor of points followed by a map on the first factor. -/
theorem points_tensor_whiskerRight {X Y : Q} (x : X ⟶ V) (y : Y ⟶ V) : (x ⊗ₘ y) ≫ (θ ▷ V) = (x ≫ θ) ⊗ₘ y := by
  rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]

/-- **The curl followed by the crossing fixes the odd tensor points** (Lemma 17.16): `θ_f = -1` and
`c_(f,f) = -1`, so `(θ ⊗ 1) c` carries `W_j ⊗ W_k` to `W_k ⊗ W_j`, and `ε^*(W_j ⊗ W_k)` to `ε^*(W_k ⊗ W_j)`. -/
theorem curlCross_odd (hθ : ∀ j, W j ≫ θ = -W j) (hX : SuperCrossFlips U W c) (j k : Fin m') :
    ε.inv ≫ (W j ⊗ₘ W k) ≫ (θ ▷ V) ≫ c = ε.inv ≫ (W k ⊗ₘ W j) := by
  rw [← Category.assoc (W j ⊗ₘ W k), points_tensor_whiskerRight, hθ, neg_tensorHom_fst, Preadditive.neg_comp, hX.oo,
    neg_neg]

/-- **The curl followed by the crossing fixes the even tensor points.** -/
theorem curlCross_even (hθ : ∀ a, U a ≫ θ = U a) (hX : SuperCrossFlips U W c) (a b : Fin m) :
    (λ_ (𝟙_ Q)).inv ≫ (U a ⊗ₘ U b) ≫ (θ ▷ V) ≫ c = (λ_ (𝟙_ Q)).inv ≫ (U b ⊗ₘ U a) := by
  rw [← Category.assoc (U a ⊗ₘ U b), points_tensor_whiskerRight, hθ, hX.ee]

/-- **The curl followed by the crossing on an even point beside an odd point** exchanges them through the
unitors. -/
theorem curlCross_eo (hθ : ∀ a, U a ≫ θ = U a) (hX : SuperCrossFlips U W c) (a : Fin m) (b : Fin m') :
    (λ_ f).inv ≫ (U a ⊗ₘ W b) ≫ (θ ▷ V) ≫ c = (ρ_ f).inv ≫ (W b ⊗ₘ U a) := by
  rw [← Category.assoc (U a ⊗ₘ W b), points_tensor_whiskerRight, hθ, hX.eo, Iso.inv_hom_id_assoc]

/-- **The curl followed by the crossing on an odd point beside an even point** exchanges them through the unitors
with the sign `-1`. -/
theorem curlCross_oe (hθ : ∀ j, W j ≫ θ = -W j) (hX : SuperCrossFlips U W c) (a : Fin m') (b : Fin m) :
    (ρ_ f).inv ≫ (W a ⊗ₘ U b) ≫ (θ ▷ V) ≫ c = -((λ_ f).inv ≫ (U b ⊗ₘ W a)) := by
  rw [← Category.assoc (W a ⊗ₘ U b), points_tensor_whiskerRight, hθ, neg_tensorHom_fst, Preadditive.neg_comp, hX.oe,
    Preadditive.comp_neg, Iso.inv_hom_id_assoc]

end SymPlGH.Evaluation.Symmetric
