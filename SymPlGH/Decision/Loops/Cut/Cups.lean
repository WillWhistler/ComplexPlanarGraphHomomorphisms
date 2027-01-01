module

public import SymPlGH.Decision.Loops.Cut.Derived
public import SymPlGH.Decision.Spaces.Pair.RangeDuals

/-!
# The cups of cut paths at a simple unit (Section 44 and Theorem 44.3)

Section 44 (such a path is nonzero; its dual is taken as `s̄`, using reversed paths for inverse letters, and
any genuine cups in `C` are used, whose two Grams are positive scalars on `o`) and Theorem 44.3 (two nonzero
objects `X` and `Y` with a simple unit `o`, `X o = X` and `o Y = Y`, have a nonzero product, since `o` is a
summand of `Y Yᵛ` through the cup of `Y`).

From the dualities of the letters (`W ⊣ Wᵛ`, Section 44) and the self-dualities of the chains (Section 44)
(`LetterDuals`), every cut letter and cut chain is dual to its reversed occurrence: the cup and cap cut by the two
units are mates (`cup_mate`, `cap_mate`), so the snakes restrict (`rangePairing`, by `range_zig`, `range_zag`);
nesting gives the duality of a cut path with its reversed word of duals (`CutSetting.pathPairing`). At a simple unit
`o_a` (minimal and nonzero), with a faithful positive state on the unit, a nonzero map out of the unit supported on
`o_a` has Gram a positive multiple of `o_a` (`gram_pos`). A fitting path of nonzero occurrences is nonzero
(`CutSetting.path_ne_zero`, Step 1), so both its cups are nonzero with positive scalar Grams
(`CutSetting.pathCups`), which is the field `cups` of `LoopLetterFacts` (`LoopLetterFacts.ofDuals`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Loops.Cut

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.IdempotentCompletion
open SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words SymPlGH.Tensor.Symmetry

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-! ### Cutting a duality by two unit projections -/

section Cut

variable {X Y : C}

/-- The cut of a cup by `a` and `b` on `X` is the cut by `b` and `a` on `Y`. -/
theorem cup_mate (η : 𝟙_ C ⟶ X ⊗ Y) (a b : 𝟙_ C ⟶ 𝟙_ C) :
    η ≫ cutP a b X ▷ Y = η ≫ X ◁ cutP b a Y := by
  have h1 : η ≫ lact a (X ⊗ Y) = a ≫ η := by rw [← lact_natural, lact_unit]
  have h2 : (η ≫ X ◁ lact b Y) ≫ ract a (X ⊗ Y) = a ≫ η ≫ X ◁ lact b Y := by
    rw [← ract_natural, ract_unit]
  calc η ≫ cutP a b X ▷ Y = (η ≫ lact a (X ⊗ Y)) ≫ X ◁ lact b Y := by
        unfold cutP; rw [comp_whiskerRight, lact_tensor, whiskerLeft_lact, Category.assoc]
    _ = a ≫ η ≫ X ◁ lact b Y := by rw [h1]; simp only [Category.assoc]
    _ = (η ≫ X ◁ lact b Y) ≫ ract a (X ⊗ Y) := h2.symm
    _ = η ≫ X ◁ cutP b a Y := by
        unfold cutP; rw [MonoidalCategory.whiskerLeft_comp, ract_tensor, Category.assoc]

/-- The cut of a cap by `b` and `a` on `Y` is the cut by `a` and `b` on `X`. -/
theorem cap_mate (ε : Y ⊗ X ⟶ 𝟙_ C) (a b : 𝟙_ C ⟶ 𝟙_ C) :
    cutP b a Y ▷ X ≫ ε = Y ◁ cutP a b X ≫ ε := by
  have h1 : lact b (Y ⊗ X) ≫ (Y ◁ lact a X ≫ ε) = (Y ◁ lact a X ≫ ε) ≫ b := by
    rw [lact_natural, lact_unit]
  have h2 : ract b (Y ⊗ X) ≫ ε = ε ≫ b := by rw [ract_natural, ract_unit]
  calc cutP b a Y ▷ X ≫ ε = lact b (Y ⊗ X) ≫ (Y ◁ lact a X ≫ ε) := by
        unfold cutP; rw [comp_whiskerRight, lact_tensor, whiskerLeft_lact, Category.assoc]
    _ = Y ◁ lact a X ≫ ε ≫ b := by rw [h1]; simp only [Category.assoc]
    _ = Y ◁ lact a X ≫ ract b (Y ⊗ X) ≫ ε := by rw [h2]
    _ = Y ◁ cutP a b X ≫ ε := by
        unfold cutP; rw [MonoidalCategory.whiskerLeft_comp, ract_tensor, Category.assoc]

variable {a b : 𝟙_ C ⟶ 𝟙_ C} (ha : UnitProj d a) (hb : UnitProj d b)

variable (d) in
/-- **The duality of two cut objects** cut by mate unit projections: the cup and the cap of a duality of `X` with
`Y`, cut by `a`, `b` on `X` and by `b`, `a` on `Y`. -/
@[instance_reducible]
def rangePairing (η : 𝟙_ C ⟶ X ⊗ Y) (ε : Y ⊗ X ⟶ 𝟙_ C)
    (zig : Y ◁ η ≫ (α_ _ _ _).inv ≫ ε ▷ Y = (ρ_ _).hom ≫ (λ_ _).inv)
    (zag : η ▷ X ≫ (α_ _ _ _).hom ≫ X ◁ ε = (λ_ _).hom ≫ (ρ_ _).inv) :
    ExactPairing (rng d X (cutP a b X) (cutP_idem ha hb X) (cutP_sa ha hb X))
      (rng d Y (cutP b a Y) (cutP_idem hb ha Y) (cutP_sa hb ha Y)) where
  coevaluation' := ObjectProperty.homMk ⟨η ≫ (cutP a b X ⊗ₘ cutP b a Y), by
    change 𝟙 _ ≫ (η ≫ (cutP a b X ⊗ₘ cutP b a Y)) ≫ (cutP a b X ⊗ₘ cutP b a Y) = _
    rw [Category.id_comp, Category.assoc, tensorHom_comp_tensorHom, cutP_idem ha hb, cutP_idem hb ha]⟩
  evaluation' := ObjectProperty.homMk ⟨(cutP b a Y ⊗ₘ cutP a b X) ≫ ε, by
    change (cutP b a Y ⊗ₘ cutP a b X) ≫ ((cutP b a Y ⊗ₘ cutP a b X) ≫ ε) ≫ 𝟙 _ = _
    rw [Category.comp_id, ← Category.assoc, tensorHom_comp_tensorHom, cutP_idem ha hb, cutP_idem hb ha]⟩
  coevaluation_evaluation' := by
    apply und_injective
    exact range_zig η ε (cutP_idem ha hb X) (cutP_idem hb ha Y) (cup_mate η a b) (cap_mate ε a b) zig
  evaluation_coevaluation' := by
    apply und_injective
    exact range_zag η ε (cutP_idem ha hb X) (cutP_idem hb ha Y) (cup_mate η a b) (cap_mate ε a b) zag

end Cut

/-! ### The dualities of the letters and of the chains -/

variable {g : LoopGraph}

/-- **The dualities of the letters and of the chains** (Section 44: `C` is rigid and the cups and caps of
`W` and `Wᵛ` are arrows of `C`; each chain is self-dual by its Frobenius pairing). -/
structure LetterDuals (S : CutSetting g d) where
  /-- `W ⊣ Wᵛ`. -/
  pairW : ExactPairing (S.U true) (S.U false)
  /-- The self-duality of each chain. -/
  pairP : ∀ s, ExactPairing (S.chain s) (S.chain s)

namespace CutSetting

variable {S : CutSetting g d}

/-- **The duality of an occurrence with its reversed occurrence.** -/
@[instance_reducible]
def tokPairing (D : LetterDuals S) : ∀ t : Tok S.m S.Γ, ExactPairing (S.obj t) (S.obj t.dual)
  | .ltr i true j =>
    letI : ExactPairing (S.U true) (S.U false) := D.pairW
    rangePairing d (X := S.U true) (Y := S.U false) (S.o_proj i) (S.o_proj j) (η_ (S.U true) (S.U false))
      (ε_ (S.U true) (S.U false)) (ExactPairing.coevaluation_evaluation _ _)
      (ExactPairing.evaluation_coevaluation _ _)
  | .ltr i false j =>
    letI : ExactPairing (S.U true) (S.U false) := D.pairW
    letI : ExactPairing (S.U false) (S.U true) :=
      (ConjugatePair.ofExactPairing (d := d) (X := S.U true) (S.U false)).dualPair.exactPairing
    rangePairing d (X := S.U false) (Y := S.U true) (S.o_proj i) (S.o_proj j) (η_ (S.U false) (S.U true))
      (ε_ (S.U false) (S.U true)) (ExactPairing.coevaluation_evaluation _ _)
      (ExactPairing.evaluation_coevaluation _ _)
  | .chn i s j =>
    letI : ExactPairing (S.chain s) (S.chain s) := D.pairP s
    rangePairing d (X := S.chain s) (Y := S.chain s) (S.o_proj i) (S.o_proj j) (η_ (S.chain s) (S.chain s))
      (ε_ (S.chain s) (S.chain s)) (ExactPairing.coevaluation_evaluation _ _)
      (ExactPairing.evaluation_coevaluation _ _)

/-- The product of a word of objects split at its last letter. -/
def dualSnoc (Y : List (Tok S.m S.Γ)) (t : Tok S.m S.Γ) :
    S.path (dualW Tok.dual (t :: Y)) ≅ S.path (dualW Tok.dual Y) ⊗ S.obj t.dual :=
  eqToIso (congrArg S.path (show dualW Tok.dual (t :: Y) = dualW Tok.dual Y ++ [t.dual] by simp [dualW])) ≪≫
    { hom := listObjAppend S.obj (dualW Tok.dual Y) [t.dual]
      inv := (DaggerKaroubi.monoidalDagger d).adjoint (listObjAppend S.obj (dualW Tok.dual Y) [t.dual])
      hom_inv_id := (listObjAppend_unitary (d := DaggerKaroubi.monoidalDagger d) S.obj _ _).1
      inv_hom_id := (listObjAppend_unitary (d := DaggerKaroubi.monoidalDagger d) S.obj _ _).2 } ≪≫
    whiskerLeftIso _ (ρ_ _)

/-- **The duality of a cut path with its reversed word of duals** (Section 44: its dual is `s̄`, by reversed
paths): the nested dualities of the occurrences. -/
@[instance_reducible]
def pathPairing (D : LetterDuals S) : ∀ X : List (Tok S.m S.Γ), ExactPairing (S.path X) (S.path (dualW Tok.dual X))
  | [] => exactPairingUnit
  | t :: X =>
    letI : ExactPairing (S.obj t) (S.obj t.dual) := tokPairing D t
    letI : ExactPairing (S.path X) (S.path (dualW Tok.dual X)) := pathPairing D X
    letI : ExactPairing (S.obj t ⊗ S.path X) (S.path (dualW Tok.dual X) ⊗ S.obj t.dual) := ExactPairing.tensor
    (exactPairingCongrRight (S.dualSnoc X t) : ExactPairing (S.obj t ⊗ S.path X) (S.path (dualW Tok.dual (t :: X))))

/-! ### Grams at a simple unit and nonvanishing -/

/-- **The Gram of a nonzero map out of the unit supported on a simple unit is a positive multiple of it**
(Section 44: the Gram at a simple unit of a nonzero cup is a positive scalar). -/
theorem gram_pos (o_min : ∀ i (f : 𝟙_ C ⟶ 𝟙_ C), ∃ c : ℂ, S.o i ≫ f ≫ S.o i = c • S.o i)
    (o_ne : ∀ i, S.o i ≠ 0) (τ : d.toComplexDagger.RowState (𝟙_ C)) {a : Fin S.m} {T : TargetRanges d}
    {f : 𝟙_ (TargetRanges d) ⟶ T} (hf : unitK d (S.o a) ≫ f = f) (hne : f ≠ 0) :
    ∃ κ : ℝ, 0 < κ ∧ f ≫ (DaggerKaroubi.monoidalDagger d).adjoint f = (κ : ℂ) • unitK d (S.o a) := by
  have hF : S.o a ≫ und f = und f := congrArg und hf
  have hFa : d.adjoint (und f) ≫ S.o a = d.adjoint (und f) := by
    conv_lhs => rw [← (S.o_proj a).sa, ← d.adjoint_comp, hF]
  have hG : S.o a ≫ (und f ≫ d.adjoint (und f)) ≫ S.o a = und f ≫ d.adjoint (und f) := by
    rw [Category.assoc, hFa, ← Category.assoc, hF]
  obtain ⟨c, hc⟩ := o_min a (und f ≫ d.adjoint (und f))
  rw [hG] at hc
  -- the two values of the state are real and positive
  have hreal : ∀ x : 𝟙_ C ⟶ 𝟙_ C, d.adjoint x = x → (τ.functional x).im = 0 := by
    intro x hx
    have h := congrArg Complex.im (τ.hermitian x)
    rw [hx] at h
    simp only [Complex.star_def, Complex.conj_im] at h
    linarith
  have hoo : S.o a ≫ d.adjoint (S.o a) = S.o a := by rw [(S.o_proj a).sa, (S.o_proj a).idem]
  have hFne : und f ≠ 0 := fun h0 => hne (und_injective h0)
  set tG := τ.functional (und f ≫ d.adjoint (und f)) with htG
  set tO := τ.functional (S.o a) with htO
  have hGim : tG.im = 0 := hreal _ (by rw [d.adjoint_comp, d.adjoint_adjoint])
  have hOim : tO.im = 0 := hreal _ (S.o_proj a).sa
  have hGre : 0 ≤ tG.re := τ.positive _ (und f)
  have hOre : 0 ≤ tO.re := by rw [htO, ← hoo]; exact τ.positive _ (S.o a)
  have hG0 : tG ≠ 0 := fun h0 => hFne (τ.faithful _ _ h0)
  have hO0 : tO ≠ 0 := fun h0 => o_ne a (τ.faithful _ _ (by rw [hoo]; exact h0))
  have hGre' : 0 < tG.re := lt_of_le_of_ne hGre fun h => hG0 (Complex.ext h.symm hGim)
  have hOre' : 0 < tO.re := lt_of_le_of_ne hOre fun h => hO0 (Complex.ext h.symm hOim)
  have eG : tG = (tG.re : ℂ) := Complex.ext (by simp) (by simp [hGim])
  have eO : tO = (tO.re : ℂ) := Complex.ext (by simp) (by simp [hOim])
  have hmul : tG = c * tO := by rw [htG, hc, map_smul, smul_eq_mul]
  have hcval : c = ((tG.re / tO.re : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, ← eG, ← eO, hmul, mul_div_assoc, div_self hO0, mul_one]
  refine ⟨tG.re / tO.re, div_pos hGre' hOre', und_injective ?_⟩
  change und f ≫ d.adjoint (und f) = ((tG.re / tO.re : ℝ) : ℂ) • S.o a
  rw [hc, hcval]

/-- A map out of the unit into an object fixed by the left action of `o_a` is supported on `o_a`. -/
theorem support_left {a : Fin S.m} {A B : TargetRanges d} (hA : lact (unitK d (S.o a)) A = 𝟙 A)
    (f : 𝟙_ (TargetRanges d) ⟶ A ⊗ B) : unitK d (S.o a) ≫ f = f := by
  rw [← lact_unit (unitK d (S.o a)), lact_natural, lact_tensor, hA, id_whiskerRight, Category.comp_id]

/-- A map out of the unit into an object fixed by the right action of `o_a` is supported on `o_a`. -/
theorem support_right {a : Fin S.m} {A B : TargetRanges d} (hB : ract (unitK d (S.o a)) B = 𝟙 B)
    (f : 𝟙_ (TargetRanges d) ⟶ A ⊗ B) : unitK d (S.o a) ≫ f = f := by
  rw [← ract_unit (unitK d (S.o a)), ract_natural, ract_tensor, hB, MonoidalCategory.whiskerLeft_id,
    Category.comp_id]

/-- The cup and the cap of a duality of a nonzero object are nonzero. -/
theorem pairing_ne_zero {A B : TargetRanges d} [ExactPairing A B] (h : 𝟙 A ≠ 0) :
    η_ A B ≠ 0 ∧ ε_ A B ≠ 0 := by
  have hz : (λ_ A).hom ≫ (ρ_ A).inv ≠ 0 := by
    intro h0
    apply h
    calc 𝟙 A = (λ_ A).inv ≫ ((λ_ A).hom ≫ (ρ_ A).inv) ≫ (ρ_ A).hom := by
          simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id]
      _ = 0 := by rw [h0, Limits.zero_comp, Limits.comp_zero]
  have zag := ExactPairing.evaluation_coevaluation A B
  refine ⟨fun h0 => hz ?_, fun h0 => hz ?_⟩
  · rw [← zag, h0]; simp
  · rw [← zag, h0]; simp

/-- **A fitting path of nonzero occurrences is nonzero** (Theorem 44.3: two nonzero objects `X` and `Y` with a
simple unit `o`, `X o = X` and `o Y = Y`, have a nonzero product, since `o` is a summand of `Y Yᵛ` through the
cup of `Y`). -/
theorem path_ne_zero (D : LetterDuals S) (o_min : ∀ i (f : 𝟙_ C ⟶ 𝟙_ C), ∃ c : ℂ, S.o i ≫ f ≫ S.o i = c • S.o i)
    (o_ne : ∀ i, S.o i ≠ 0) (τ : d.toComplexDagger.RowState (𝟙_ C)) :
    ∀ {a b : Fin S.m} (X : List (Tok S.m S.Γ)), S.FitsFrom a b X → (∀ t ∈ X, S.NZ t) → 𝟙 (S.path X) ≠ 0
  | a, b, [], _, _ => by
    intro h0
    apply o_ne a
    have h1 : 𝟙 (𝟙_ C) = 0 := congrArg und h0
    rw [← Category.comp_id (S.o a), h1, Limits.comp_zero]
  | a, b, [t], _, hnz => by
    intro h0
    apply hnz t (List.mem_singleton_self t)
    calc 𝟙 (S.obj t) = (ρ_ (S.obj t)).inv ≫ 𝟙 (S.obj t ⊗ 𝟙_ _) ≫ (ρ_ (S.obj t)).hom := by
          simp only [Category.id_comp, Iso.inv_hom_id]
      _ = 0 := by
        change (ρ_ (S.obj t)).inv ≫ 𝟙 (S.path [t]) ≫ (ρ_ (S.obj t)).hom = 0
        rw [h0, Limits.zero_comp, Limits.comp_zero]
  | a, b, t :: t' :: X, ⟨_, _, hX⟩, hnz => by
    have ih := path_ne_zero D o_min o_ne τ (t' :: X) hX fun x hx => hnz x (List.mem_cons_of_mem _ hx)
    let _ := pathPairing D (t' :: X)
    have hc0 := (pairing_ne_zero (A := S.path (t' :: X)) (B := S.path (dualW Tok.dual (t' :: X))) ih).1
    have hl : t'.lu = t.ru := hX.1
    have hsupp : unitK d (S.o t.ru) ≫ η_ (S.path (t' :: X)) (S.path (dualW Tok.dual (t' :: X))) =
        η_ (S.path (t' :: X)) (S.path (dualW Tok.dual (t' :: X))) := by
      apply support_left
      rw [← hl]; exact S.path_cons_lact t' X
    obtain ⟨κ, hκ, hgram⟩ := gram_pos o_min o_ne τ hsupp hc0
    set c := η_ (S.path (t' :: X)) (S.path (dualW Tok.dual (t' :: X)))
    let φ : S.obj t ⟶ S.obj t ⊗ (S.path (t' :: X) ⊗ S.path (dualW Tok.dual (t' :: X))) :=
      (ρ_ (S.obj t)).inv ≫ S.obj t ◁ c
    have hφ : φ ≫ (DaggerKaroubi.monoidalDagger d).adjoint φ = (κ : ℂ) • 𝟙 (S.obj t) := by
      have e1 : φ ≫ (DaggerKaroubi.monoidalDagger d).adjoint φ =
          (ρ_ (S.obj t)).inv ≫ S.obj t ◁ (c ≫ (DaggerKaroubi.monoidalDagger d).adjoint c) ≫ (ρ_ (S.obj t)).hom := by
        simp only [φ, (DaggerKaroubi.monoidalDagger d).adjoint_comp,
          (DaggerKaroubi.monoidalDagger d).adjoint_whiskerLeft, MonoidalDagger.adjoint_rightUnitor_inv,
          Category.assoc, MonoidalCategory.whiskerLeft_comp]
      rw [e1, hgram, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul]
      congr 1
      have := S.obj_ract t
      unfold ract at this
      rw [← Category.assoc] at this ⊢
      exact this
    intro h0
    apply hnz t List.mem_cons_self
    -- the target of `φ` is zero, so `κ 𝟙 = 0`
    have hT : 𝟙 (S.obj t ⊗ (S.path (t' :: X) ⊗ S.path (dualW Tok.dual (t' :: X)))) = 0 := by
      have h1 : 𝟙 ((S.obj t ⊗ S.path (t' :: X)) ⊗ S.path (dualW Tok.dual (t' :: X))) = 0 :=
        tensor_id_zero_left h0
      calc 𝟙 (S.obj t ⊗ (S.path (t' :: X) ⊗ S.path (dualW Tok.dual (t' :: X))))
          = (α_ _ _ _).inv ≫ 𝟙 ((S.obj t ⊗ S.path (t' :: X)) ⊗ S.path (dualW Tok.dual (t' :: X))) ≫
              (α_ _ _ _).hom := by simp only [Category.id_comp, Iso.inv_hom_id]
        _ = 0 := by rw [h1, Limits.zero_comp, Limits.comp_zero]
    have hφ0 : φ = 0 := by rw [← Category.comp_id φ, hT, Limits.comp_zero]
    rw [hφ0, Limits.zero_comp] at hφ
    have hκ0 : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ.ne'
    have := hφ.symm
    rw [smul_eq_zero] at this
    rcases this with h | h
    · exact absurd h hκ0
    · exact h

/-- **The two cups of a nonempty fitting path of nonzero occurrences at a simple unit** (Section 44), from the
dualities of the letters and of the chains. -/
theorem pathCups (D : LetterDuals S) (o_min : ∀ i (f : 𝟙_ C ⟶ 𝟙_ C), ∃ c : ℂ, S.o i ≫ f ≫ S.o i = c • S.o i)
    (o_ne : ∀ i, S.o i ≠ 0) (τ : d.toComplexDagger.RowState (𝟙_ C)) (a : Fin S.m) (X : List (Tok S.m S.Γ))
    (hX : S.FitsFrom a a X) (hX0 : X ≠ []) (hnz : ∀ t ∈ X, S.NZ t) : Nonempty (S.PathCups a X) := by
  let _ := pathPairing D X
  have hne := path_ne_zero D o_min o_ne τ X hX hnz
  obtain ⟨hc0, he0⟩ := pairing_ne_zero (A := S.path X) (B := S.path (dualW Tok.dual X)) hne
  have hL : lact (unitK d (S.o a)) (S.path X) = 𝟙 _ := by
    cases X with
    | nil => exact absurd rfl hX0
    | cons t X' =>
      have ht : t.lu = a := hX.1
      rw [← ht]; exact S.path_cons_lact t X'
  have hR : ract (unitK d (S.o a)) (S.path X) = 𝟙 _ := S.path_ract X hX hX0
  have hr0 : (DaggerKaroubi.monoidalDagger d).adjoint (ε_ (S.path X) (S.path (dualW Tok.dual X))) ≠ 0 := by
    intro h0
    apply he0
    rw [← (DaggerKaroubi.monoidalDagger d).adjoint_adjoint (ε_ _ _), h0, map_zero]
  obtain ⟨μ, hμ, hgc⟩ := gram_pos o_min o_ne τ (support_left hL _) hc0
  obtain ⟨lam, hlam, hgr⟩ := gram_pos o_min o_ne τ (support_right hR _) hr0
  exact ⟨{ c := η_ (S.path X) (S.path (dualW Tok.dual X))
           r := (DaggerKaroubi.monoidalDagger d).adjoint (ε_ (S.path X) (S.path (dualW Tok.dual X)))
           zig := by
             rw [(DaggerKaroubi.monoidalDagger d).adjoint_adjoint]
             exact ExactPairing.coevaluation_evaluation _ _
           zag := by
             rw [(DaggerKaroubi.monoidalDagger d).adjoint_adjoint]
             exact ExactPairing.evaluation_coevaluation _ _
           μ := μ
           μ_pos := hμ
           gram_c := hgc
           lam := lam
           lam_pos := hlam
           gram_r := hgr }⟩

end CutSetting

/-- **The loop-letter facts from the facts of Theorem 44.3 and Section 44, the dualities of the letters and chains, and
simple units with a faithful positive state** (Section 44). -/
theorem LoopLetterFacts.ofDuals {S : CutSetting g d} {k ℓ : ℕ} (F : CutFacts S k ℓ) (D : LetterDuals S)
    (o_min : ∀ i (f : 𝟙_ C ⟶ 𝟙_ C), ∃ c : ℂ, S.o i ≫ f ≫ S.o i = c • S.o i) (o_ne : ∀ i, S.o i ≠ 0)
    (τ : d.toComplexDagger.RowState (𝟙_ C)) : LoopLetterFacts S k :=
  LoopLetterFacts.ofCutFacts F o_ne fun a X hX hX0 hnz => S.pathCups D o_min o_ne τ a X hX hX0 hnz

end SymPlGH.Decision.Loops.Cut
