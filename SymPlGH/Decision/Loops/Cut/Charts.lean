module

public import SymPlGH.Decision.Loops.Cut.ActualChecks

/-!
# The independence identities from the maps (Theorem 44.3)

Theorem 44.3: for two choices of `j` a common simple summand of the source at the given source vertex is
chosen; it embeds into both targets, and splitting the two targets at simple unit cuts, on each side some path
has that summand. The paths have length two and admit a nonzero map between them, so the first line follows by
a relator of length four. As `i` varies, the sources of the relation decompose the single object
`z_(lr) N z_(ls)`, for either choice of `Y`, so at a given source vertex a simple summand selected on one side
occurs in at least one summand on the other; embedding into the two targets and cutting at simple units again
gives a relator of length four.

* `cutP_comp`, `tensor_cutP`: products of two-sided actions, and the cut of a product of two letters at its middle.
* `CutSetting.corner_split`: a map between two products of two letters whose corner at simple units `o_e`, `o_b` is
  nonzero has a nonzero block between cut paths `o_e U o_y Uᵛ o_b` and `o_e U' o_y' U'ᵛ o_b` (the middle units are
  inserted by `∑_y o_y = 1`).
* `LetterData.line_same`, `LetterData.line_cross`: along a line of the corner embeddings, at every simple unit of the
  source position, such nonzero blocks between two middle positions of one summand, and between the two signs.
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

/-! ### Two-sided actions -/

/-- Composing two cut projections cuts by the products of the unit endomorphisms. -/
theorem cutP_comp (a b a' b' : 𝟙_ C ⟶ 𝟙_ C) (X : C) : cutP a b X ≫ cutP a' b' X = cutP (a ≫ a') (b ≫ b') X := by
  unfold cutP
  rw [Category.assoc, ← Category.assoc (ract b X), ← lact_natural, Category.assoc, ← Category.assoc, lact_comp,
    ract_comp]

/-- The cut projection by zero on the left is zero. -/
theorem cutP_zero_left (b : 𝟙_ C ⟶ 𝟙_ C) (X : C) : cutP 0 b X = 0 := by
  unfold cutP; rw [lact_zero', Limits.zero_comp]

/-- The cut projection by zero on the right is zero. -/
theorem cutP_zero_right (a : 𝟙_ C ⟶ 𝟙_ C) (X : C) : cutP a 0 X = 0 := by
  unfold cutP; rw [ract_zero', Limits.comp_zero]

/-- **The cut of a product of two objects at its middle**: `(a X y) (y Y b) = (X y) Y` cut by `a`, `b`. -/
theorem tensor_cutP (a y b : 𝟙_ C ⟶ 𝟙_ C) (hy : y ≫ y = y) (X Y : C) :
    cutP a y X ⊗ₘ cutP y b Y = (ract y X ▷ Y) ≫ cutP a b (X ⊗ Y) := by
  have h1 : cutP a y X ▷ Y = lact a (X ⊗ Y) ≫ (ract y X ▷ Y) := by
    unfold cutP; rw [MonoidalCategory.comp_whiskerRight, lact_tensor]
  have h2 : X ◁ cutP y b Y = (ract y X ▷ Y) ≫ ract b (X ⊗ Y) := by
    unfold cutP; rw [MonoidalCategory.whiskerLeft_comp, whiskerLeft_lact, ract_tensor]
  have hM : (ract y X ▷ Y) ≫ (ract y X ▷ Y) = ract y X ▷ Y := by
    rw [← MonoidalCategory.comp_whiskerRight, ract_comp, hy]
  rw [MonoidalCategory.tensorHom_def, h1, h2]
  unfold cutP
  rw [Category.assoc, ← Category.assoc (ract y X ▷ Y) (ract y X ▷ Y), hM, ← Category.assoc,
    lact_natural a (ract y X ▷ Y), Category.assoc]

/-! ### Corners in the self-adjoint ranges -/

/-- The underlying map of the left action of a unit on a range is the action followed by the
    projection. -/
theorem und_lact (X : TargetRanges d) (a : 𝟙_ C ⟶ 𝟙_ C) :
    und (lact (unitK d a) X) = lact a X.obj.X ≫ X.obj.p := by
  rw [und_lact_unitK, ← Category.assoc, ← lact_natural, Category.assoc, X.obj.idem]

/-- The underlying map of the right action of a unit on a range is the action followed by the
    projection. -/
theorem und_ract (X : TargetRanges d) (b : 𝟙_ C ⟶ 𝟙_ C) :
    und (ract (unitK d b) X) = ract b X.obj.X ≫ X.obj.p := by
  rw [und_ract_unitK, ← Category.assoc, ← ract_natural, Category.assoc, X.obj.idem]

/-- **The corner of a map of ranges is its corner in the base.** -/
theorem und_corner {X Y : TargetRanges d} (a b : 𝟙_ C ⟶ 𝟙_ C) (f : X ⟶ Y) :
    und (lact (unitK d a) X ≫ ract (unitK d b) X ≫ f) = lact a X.obj.X ≫ ract b X.obj.X ≫ und f := by
  rw [und_comp, und_comp, und_lact, und_ract]
  have hf : X.obj.p ≫ und f = und f := Karoubi.p_comp f.hom
  rw [Category.assoc, Category.assoc, hf, ← Category.assoc X.obj.p, ← ract_natural b X.obj.p, Category.assoc, hf]

/-- The unit projection map sends the identity of the unit to the identity of the unit range. -/
theorem unitK_one : unitK d (𝟙 (𝟙_ C)) = 𝟙 (𝟙_ (TargetRanges d)) := und_injective rfl

/-- The unit projection map commutes with finite sums. -/
theorem unitK_sum {n : ℕ} (o : Fin n → (𝟙_ C ⟶ 𝟙_ C)) : ∑ i, unitK d (o i) = unitK d (∑ i, o i) := by
  apply und_injective
  change DaggerKaroubi.underlying _ (∑ i, unitK d (o i)) = ∑ i, o i
  rw [underlying_sum]
  rfl

namespace CutSetting

variable {g : LoopGraph} (S : CutSetting g d)

/-- The middle cuts at the simple units sum to one. -/
theorem sum_mid (X Y : C) : ∑ y, ract (S.o y) X ▷ Y = 𝟙 (X ⊗ Y) := by
  rw [← sum_whiskerRight, ← ract_finsum, S.o_sum, ract_id', id_whiskerRight]

/-- **A nonzero corner splits at a simple unit of the middle** (Theorem 44.3: splitting the two targets at simple
unit cuts, on each side some path has that summand): a map of products of two letters with a nonzero corner at
`o_e`, `o_b` has a nonzero block between the cut paths `o_e U o_y Uᵛ o_b` and `o_e U' o_y' U'ᵛ o_b`. -/
theorem corner_split (u u' : Bool) (e b : Fin S.m) (Ψ : S.U u ⊗ S.U (!u) ⟶ S.U u' ⊗ S.U (!u'))
    (hΨ : lact (S.o e) _ ≫ ract (S.o b) _ ≫ Ψ ≠ 0) :
    ∃ (y y' : Fin S.m) (φ : S.obj (.ltr e u y) ⊗ S.obj (.ltr y (!u) b) ⟶ S.obj (.ltr e u' y') ⊗ S.obj (.ltr y' (!u') b)),
      und φ = (cutP (S.o e) (S.o y) (S.U u) ⊗ₘ cutP (S.o y) (S.o b) (S.U (!u))) ≫ Ψ ≫
        (cutP (S.o e) (S.o y') (S.U u') ⊗ₘ cutP (S.o y') (S.o b) (S.U (!u'))) ∧ φ ≠ 0 := by
  set c := cutP (S.o e) (S.o b) (S.U u ⊗ S.U (!u)) with hcdef
  set c' := cutP (S.o e) (S.o b) (S.U u' ⊗ S.U (!u')) with hc'def
  have hnat : c ≫ Ψ = Ψ ≫ c' := by
    rw [hcdef, hc'def]
    unfold cutP
    rw [Category.assoc, ract_natural, ← Category.assoc, lact_natural, Category.assoc]
  have hc : c ≫ Ψ = c ≫ Ψ ≫ c' := by
    rw [← hnat, ← Category.assoc, cutP_idem (S.o_proj e) (S.o_proj b)]
  have hP : ∀ y, cutP (S.o e) (S.o y) (S.U u) ⊗ₘ cutP (S.o y) (S.o b) (S.U (!u)) = (ract (S.o y) _ ▷ _) ≫ c :=
    fun y => tensor_cutP _ _ _ (S.o_proj y).idem _ _
  have hP' : ∀ y', cutP (S.o e) (S.o y') (S.U u') ⊗ₘ cutP (S.o y') (S.o b) (S.U (!u')) =
      c' ≫ (ract (S.o y') _ ▷ _) := fun y' => by
    rw [tensor_cutP _ _ _ (S.o_proj y').idem, hc'def]
    unfold cutP
    rw [← Category.assoc, ← lact_natural, Category.assoc, Category.assoc, ← ract_natural]
  have hsum : c ≫ Ψ = ∑ y, ∑ y', ((cutP (S.o e) (S.o y) (S.U u) ⊗ₘ cutP (S.o y) (S.o b) (S.U (!u))) ≫ Ψ ≫
      (cutP (S.o e) (S.o y') (S.U u') ⊗ₘ cutP (S.o y') (S.o b) (S.U (!u')))) := by
    have e1 : ∑ y, ∑ y', ((cutP (S.o e) (S.o y) (S.U u) ⊗ₘ cutP (S.o y) (S.o b) (S.U (!u))) ≫ Ψ ≫
        (cutP (S.o e) (S.o y') (S.U u') ⊗ₘ cutP (S.o y') (S.o b) (S.U (!u')))) =
        (∑ y, ract (S.o y) (S.U u) ▷ S.U (!u)) ≫ c ≫ Ψ ≫ c' ≫ (∑ y', ract (S.o y') (S.U u') ▷ S.U (!u')) := by
      simp only [hP, hP', Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
      exact Finset.sum_comm
    rw [e1, S.sum_mid, S.sum_mid, Category.id_comp, Category.comp_id, hc]
  have hcΨ : c ≫ Ψ ≠ 0 := by
    rw [hcdef]; unfold cutP; rw [Category.assoc]; exact hΨ
  rw [hsum] at hcΨ
  obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcΨ
  obtain ⟨y', -, hy'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
  set P := cutP (S.o e) (S.o y) (S.U u) ⊗ₘ cutP (S.o y) (S.o b) (S.U (!u)) with hPdef
  set P' := cutP (S.o e) (S.o y') (S.U u') ⊗ₘ cutP (S.o y') (S.o b) (S.U (!u')) with hP'def
  have hPi : P ≫ P = P := by
    rw [hPdef, tensorHom_comp_tensorHom, cutP_idem (S.o_proj e) (S.o_proj y),
      cutP_idem (S.o_proj y) (S.o_proj b)]
  have hP'i : P' ≫ P' = P' := by
    rw [hP'def, tensorHom_comp_tensorHom, cutP_idem (S.o_proj e) (S.o_proj y'),
      cutP_idem (S.o_proj y') (S.o_proj b)]
  have hh : (S.obj (.ltr e u y) ⊗ S.obj (.ltr y (!u) b)).obj.p ≫ (P ≫ Ψ ≫ P') =
      (P ≫ Ψ ≫ P') ≫ (S.obj (.ltr e u' y') ⊗ S.obj (.ltr y' (!u') b)).obj.p := by
    change P ≫ (P ≫ Ψ ≫ P') = (P ≫ Ψ ≫ P') ≫ P'
    rw [← Category.assoc, hPi, Category.assoc, Category.assoc, hP'i]
  refine ⟨y, y', ofUnder _ _ _ hh, ?_, ?_⟩
  · rw [und_ofUnder]
    change P ≫ (P ≫ Ψ ≫ P') = P ≫ Ψ ≫ P'
    rw [← Category.assoc, hPi]
  · intro h0
    apply hy'
    have e1 := congrArg und h0
    rw [und_ofUnder, und_zero] at e1
    change P ≫ (P ≫ Ψ ≫ P') = 0 at e1
    rwa [← Category.assoc, hPi] at e1

end CutSetting

/-- The unit actions pass a map. -/
theorem corner_comp {X Y : TargetRanges d} (a b : 𝟙_ C ⟶ 𝟙_ C) (E : X ⟶ Y) :
    lact (unitK d a) X ≫ ract (unitK d b) X ≫ E = E ≫ lact (unitK d a) Y ≫ ract (unitK d b) Y := by
  rw [ract_natural, ← Category.assoc, lact_natural, Category.assoc]

/-- The unit actions on a range commute past every map. -/
theorem corner_comp_assoc {X Y Z : TargetRanges d} (a b : 𝟙_ C ⟶ 𝟙_ C) (E : X ⟶ Y) (h : Y ⟶ Z) :
    E ≫ lact (unitK d a) Y ≫ ract (unitK d b) Y ≫ h = lact (unitK d a) X ≫ ract (unitK d b) X ≫ E ≫ h := by
  have := congrArg (· ≫ h) (corner_comp a b E)
  simp only [Category.assoc] at this
  exact this.symm

/-- A cut block through a projection killing its left or middle cut vanishes. -/
theorem cut_block_zero {X Y Z : C} {a a' b c c' c'' : 𝟙_ C ⟶ 𝟙_ C} (Ψ : X ⊗ Y ⟶ Z)
    (hT : (cutP c c' X ⊗ₘ cutP c' c'' Y) ≫ Ψ = Ψ) (h : a ≫ c = 0 ∨ a' ≫ c' = 0) :
    (cutP a a' X ⊗ₘ cutP a' b Y) ≫ Ψ = 0 := by
  rw [← hT, ← Category.assoc, tensorHom_comp_tensorHom, cutP_comp, cutP_comp]
  rcases h with h | h
  · rw [h, cutP_zero_left, MonoidalPreadditive.zero_tensor, Limits.zero_comp]
  · rw [h, cutP_zero_right, MonoidalPreadditive.zero_tensor, Limits.zero_comp]

/-- A cut block after a projection killing its middle cut vanishes. -/
theorem cut_block_zero' {X Y Z : C} {a a' b c c' c'' : 𝟙_ C ⟶ 𝟙_ C} (Ψ : Z ⟶ X ⊗ Y)
    (hT : Ψ ≫ (cutP c c' X ⊗ₘ cutP c' c'' Y) = Ψ) (h : c' ≫ a' = 0) :
    Ψ ≫ (cutP a a' X ⊗ₘ cutP a' b Y) = 0 := by
  rw [← hT, Category.assoc, tensorHom_comp_tensorHom, cutP_comp, cutP_comp, h, cutP_zero_right,
    MonoidalPreadditive.zero_tensor, Limits.comp_zero]

/-- **A nonzero right corner at a simple unit has a nonzero corner at a simple unit on the left.** -/
theorem UnitSplit.exists_left_corner (Us : UnitSplit d) (X : TargetRanges d) (b0 : Fin Us.m)
    (h : ract (unitK d (Us.o b0)) X ≠ 0) :
    ∃ e, lact (unitK d (Us.o e)) X ≫ ract (unitK d (Us.o b0)) X ≠ 0 := by
  have hs : ∑ e, lact (unitK d (Us.o e)) X ≫ ract (unitK d (Us.o b0)) X = ract (unitK d (Us.o b0)) X := by
    rw [← Preadditive.sum_comp, ← lact_finsum, unitK_sum, Us.sum, unitK_one, lact_id', Category.id_comp]
  rw [← hs] at h
  obtain ⟨e, -, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨e, he⟩

namespace LetterData

variable {hL hR : ℕ} (L : LetterData d hL hR) (Us : UnitSplit d)

/-- **Blocks of a map of cut products with a nonzero corner** (Theorem 44.3): the middle simple units lie under
the middle positions, the left unit under the target position, and the block between the cut paths is nonzero. -/
theorem blocks_of_corner (u u' : Bool) (t m m' s : Fin hL × Fin hR) (e b0 : Fin Us.m)
    (Ψ : cutRng (L.z_proj t) (L.z_proj m) (L.U u) ⊗ cutRng (L.z_proj m) (L.z_proj s) (L.U (!u)) ⟶
      cutRng (L.z_proj t) (L.z_proj m') (L.U u') ⊗ cutRng (L.z_proj m') (L.z_proj s) (L.U (!u')))
    (hΨ : lact (unitK d (Us.o e)) _ ≫ ract (unitK d (Us.o b0)) _ ≫ Ψ ≠ 0) :
    ∃ y y', L.pos Us e = t ∧ L.pos Us y = m ∧ L.pos Us y' = m' ∧
      ∃ φ : (L.settingR Us []).obj (.ltr e u y) ⊗ (L.settingR Us []).obj (.ltr y (!u) b0) ⟶
          (L.settingR Us []).obj (.ltr e u' y') ⊗ (L.settingR Us []).obj (.ltr y' (!u') b0), φ ≠ 0 := by
  set S := L.settingR Us []
  have h0 : lact (S.o e) (S.U u ⊗ S.U (!u)) ≫ ract (S.o b0) (S.U u ⊗ S.U (!u)) ≫ und Ψ ≠ 0 := by
    intro h
    apply hΨ
    apply und_injective
    rw [und_corner]
    exact h
  obtain ⟨y, y', φ, hφ, hne⟩ := S.corner_split u u' e b0 (und Ψ) h0
  have hT : (cutP (L.z t) (L.z m) (L.U u) ⊗ₘ cutP (L.z m) (L.z s) (L.U (!u))) ≫ und Ψ = und Ψ :=
    Karoubi.p_comp Ψ.hom
  have hT' : und Ψ ≫ (cutP (L.z t) (L.z m') (L.U u') ⊗ₘ cutP (L.z m') (L.z s) (L.U (!u'))) = und Ψ :=
    Karoubi.comp_p Ψ.hom
  have hφ0 : (cutP (S.o e) (S.o y) (S.U u) ⊗ₘ cutP (S.o y) (S.o b0) (S.U (!u))) ≫ und Ψ ≫
      (cutP (S.o e) (S.o y') (S.U u') ⊗ₘ cutP (S.o y') (S.o b0) (S.U (!u'))) ≠ 0 := by
    intro h
    apply hne
    apply und_injective
    rw [hφ]
    exact h
  refine ⟨y, y', ?_, ?_, ?_, φ, hne⟩
  · refine L.pos_eq_of_ne Us fun h => hφ0 ?_
    have hz : (cutP (S.o e) (S.o y) (S.U u) ⊗ₘ cutP (S.o y) (S.o b0) (S.U (!u))) ≫ und Ψ = 0 :=
      cut_block_zero (und Ψ) hT (Or.inl h)
    rw [← Category.assoc, hz, Limits.zero_comp]
  · refine L.pos_eq_of_ne Us fun h => hφ0 ?_
    have hz : (cutP (S.o e) (S.o y) (S.U u) ⊗ₘ cutP (S.o y) (S.o b0) (S.U (!u))) ≫ und Ψ = 0 :=
      cut_block_zero (und Ψ) hT (Or.inr h)
    rw [← Category.assoc, hz, Limits.zero_comp]
  · refine L.pos_eq_of_ne Us fun h => hφ0 ?_
    have h' : L.z m' ≫ Us.o y' = 0 := by rw [unit_comm]; exact h
    have hz : und Ψ ≫ (cutP (S.o e) (S.o y') (S.U u') ⊗ₘ cutP (S.o y') (S.o b0) (S.U (!u'))) = 0 :=
      cut_block_zero' (und Ψ) hT' h'
    rw [hz, Limits.comp_zero]

variable {B A F : Type} [Fintype A] {src tgt : B → Fin hL × Fin hR} {mid : B → A → F → Fin hL × Fin hR}

/-- **Two middle positions of one summand** (Theorem 44.3: for two choices of `j` a common simple summand of
the source at the given source vertex is chosen, and it embeds into both targets): at a simple unit `o_b`
under the source position, a nonzero block between cut paths through the two middle positions. -/
theorem line_same (K : ChartLine d L.U L.z L.z_proj B A F src tgt mid) (u : Bool) (b : B) (a : A) (f f' : F)
    (b0 : Fin Us.m) (hb0 : L.pos Us b0 = src b) :
    ∃ e y y', L.pos Us e = tgt b ∧ L.pos Us y = mid b a f ∧ L.pos Us y' = mid b a f' ∧
      ∃ φ : (L.settingR Us []).obj (.ltr e u y) ⊗ (L.settingR Us []).obj (.ltr y (!u) b0) ⟶
          (L.settingR Us []).obj (.ltr e u y') ⊗ (L.settingR Us []).obj (.ltr y' (!u) b0), φ ≠ 0 := by
  have hs := K.supp u b a (Us.o b0) (Us.simple b0).proj (Us.simple b0).ne_zero (by rw [← hb0]; exact L.pos_spec Us b0)
  obtain ⟨e, he⟩ := Us.exists_left_corner _ b0 hs
  set E := K.e u b a f
  set E' := K.e u b a f'
  have hE : E ≫ (DaggerKaroubi.monoidalDagger d).adjoint E = 𝟙 _ := K.e_iso u b a f
  have hE' : E' ≫ (DaggerKaroubi.monoidalDagger d).adjoint E' = 𝟙 _ := K.e_iso u b a f'
  have hΨ : lact (unitK d (Us.o e)) _ ≫ ract (unitK d (Us.o b0)) _ ≫
      ((DaggerKaroubi.monoidalDagger d).adjoint E ≫ E') ≠ 0 := by
    intro h
    apply he
    have e1 : lact (unitK d (Us.o e)) (K.S u b a) ≫ ract (unitK d (Us.o b0)) (K.S u b a) =
        E ≫ (lact (unitK d (Us.o e)) _ ≫ ract (unitK d (Us.o b0)) _ ≫
          ((DaggerKaroubi.monoidalDagger d).adjoint E ≫ E')) ≫ (DaggerKaroubi.monoidalDagger d).adjoint E' := by
      simp only [Category.assoc]
      rw [corner_comp_assoc, ← Category.assoc E, hE, Category.id_comp, hE', Category.comp_id]
    rw [e1, h, Limits.zero_comp, Limits.comp_zero]
  obtain ⟨y, y', h1, h2, h3, φ, hφ⟩ := L.blocks_of_corner Us u u (tgt b) (mid b a f) (mid b a f') (src b) e b0 _ hΨ
  exact ⟨e, y, y', h1, h2, h3, φ, hφ⟩

/-- **The two signs** (Theorem 44.3: as `i` varies, the sources of the relation decompose the single object
`z_(lr) N z_(ls)`, for either choice of `Y`, so at a given source vertex a simple summand selected on one side
occurs in at least one summand on the other): at a simple unit `o_b` under the source position, a summand `a'`
of the other sign and a nonzero block between cut paths of the two signs. -/
theorem line_cross (K : ChartLine d L.U L.z L.z_proj B A F src tgt mid) (u : Bool) (b : B) (a : A) (f f' : F)
    (b0 : Fin Us.m) (hb0 : L.pos Us b0 = src b) :
    ∃ (a' : A) (e y y' : Fin Us.m), L.pos Us e = tgt b ∧ L.pos Us y = mid b a f ∧ L.pos Us y' = mid b a' f' ∧
      ∃ φ : (L.settingR Us []).obj (.ltr e u y) ⊗ (L.settingR Us []).obj (.ltr y (!u) b0) ⟶
          (L.settingR Us []).obj (.ltr e (!u) y') ⊗ (L.settingR Us []).obj (.ltr y' (!(!u)) b0), φ ≠ 0 := by
  let D := DaggerKaroubi.monoidalDagger d
  have hs := K.supp u b a (Us.o b0) (Us.simple b0).proj (Us.simple b0).ne_zero (by rw [← hb0]; exact L.pos_spec Us b0)
  obtain ⟨e, he⟩ := Us.exists_left_corner _ b0 hs
  set c := lact (unitK d (Us.o e)) (K.S u b a) ≫ ract (unitK d (Us.o b0)) (K.S u b a) with hcdef
  -- the corner survives the inclusion into `M`
  have hι : c ≫ K.ι u b a ≠ 0 := by
    intro h
    apply he
    rw [← Category.comp_id c, ← K.ι_iso u b a, ← Category.assoc, h, Limits.zero_comp]
  -- and meets some summand of the other sign
  have hsum : c ≫ K.ι u b a = ∑ a', c ≫ K.ι u b a ≫ D.adjoint (K.ι (!u) b a') ≫ K.ι (!u) b a' := by
    rw [← Preadditive.comp_sum, ← Preadditive.comp_sum, K.ι_sum, Category.comp_id]
  rw [hsum] at hι
  obtain ⟨a', -, ha'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hι
  set E := K.e u b a f
  set E'' := K.e (!u) b a' f'
  have hE : E ≫ D.adjoint E = 𝟙 _ := K.e_iso u b a f
  have hE'' : E'' ≫ D.adjoint E'' = 𝟙 _ := K.e_iso (!u) b a' f'
  have hΨ : lact (unitK d (Us.o e)) _ ≫ ract (unitK d (Us.o b0)) _ ≫
      (D.adjoint E ≫ K.ι u b a ≫ D.adjoint (K.ι (!u) b a') ≫ E'') ≠ 0 := by
    intro h
    apply ha'
    have e1 : c ≫ K.ι u b a ≫ D.adjoint (K.ι (!u) b a') ≫ K.ι (!u) b a' =
        E ≫ (lact (unitK d (Us.o e)) _ ≫ ract (unitK d (Us.o b0)) _ ≫
          (D.adjoint E ≫ K.ι u b a ≫ D.adjoint (K.ι (!u) b a') ≫ E'')) ≫ D.adjoint E'' ≫ K.ι (!u) b a' := by
      simp only [Category.assoc]
      rw [corner_comp_assoc, ← Category.assoc E, hE, Category.id_comp, ← Category.assoc E'', hE'',
        Category.id_comp, hcdef, Category.assoc]
    rw [e1, h, Limits.zero_comp, Limits.comp_zero]
  obtain ⟨y, y', h1, h2, h3, φ, hφ⟩ := L.blocks_of_corner Us u (!u) (tgt b) (mid b a f) (mid b a' f') (src b) e b0 _ hΨ
  exact ⟨a', e, y, y', h1, h2, h3, φ, hφ⟩

end LetterData

end SymPlGH.Decision.Loops.Cut
