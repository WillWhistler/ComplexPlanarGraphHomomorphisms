module

public import SymPlGH.Literature.CompactOpeningNeutralComparison
public import SymPlGH.Core.IdempotentCompletionSymmetric
public import SymPlGH.Core.IdempotentCompletionRigid

/-! # The left self-exchange curl on Karoubi corners -/

@[expose] public section

noncomputable section

namespace SymPlGH.CompactOpening

open CategoryTheory Idempotents MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

def leftExchange (D X : C) : (D ⊗ X) ⊗ X ⟶ (D ⊗ X) ⊗ X :=
  (α_ D X X).hom ≫ D ◁ (β_ X X).hom ≫ (α_ D X X).inv

@[reassoc]
theorem whiskeredExchange_natural {D X : C} (r : D ⟶ D) (s t : X ⟶ X) :
    (r ⊗ₘ (s ⊗ₘ t)) ≫ D ◁ (β_ X X).hom =
      D ◁ (β_ X X).hom ≫ (r ⊗ₘ (t ⊗ₘ s)) := by
  simp only [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp,
    BraidedCategory.braiding_naturality]

@[reassoc]
theorem leftExchange_natural {D X : C} (r : D ⟶ D) (s t : X ⟶ X) :
    ((r ⊗ₘ s) ⊗ₘ t) ≫ leftExchange D X = leftExchange D X ≫ ((r ⊗ₘ t) ⊗ₘ s) := by
  simp only [leftExchange, Category.assoc, associator_naturality_assoc, whiskeredExchange_natural_assoc,
    associator_inv_naturality]

private theorem compressed_curl_expression {D X : C} (p : X ⟶ X) (q : D ⟶ D)
    (hp : p ≫ p = p) (hq : q ≫ q = q)
    (cup : 𝟙_ C ⟶ D ⊗ X) (cap : D ⊗ X ⟶ 𝟙_ C)
    (cupSlide : cup ≫ (q ⊗ₘ 𝟙 X) = cup ≫ (𝟙 D ⊗ₘ p))
    (capSlide : (q ⊗ₘ 𝟙 X) ≫ cap = (𝟙 D ⊗ₘ p) ≫ cap) :
    (λ_ X).inv ≫ ((cup ≫ (q ⊗ₘ p)) ⊗ₘ p) ≫ leftExchange D X ≫
      (((q ⊗ₘ p) ≫ cap) ⊗ₘ p) ≫ (λ_ X).hom = p ≫ selfExchangeCurl cup cap := by
  let E := leftExchange D X
  let cut := (q ⊗ₘ p) ⊗ₘ p
  let cp := cup ≫ (q ⊗ₘ p)
  have oneSlide : cp = cup ≫ (q ⊗ₘ 𝟙 X) := by
    calc
      _ = (cup ≫ (q ⊗ₘ 𝟙 X)) ≫ (𝟙 D ⊗ₘ p) := by
        simp only [cp, Category.assoc, tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp]
      _ = _ := by
        rw [cupSlide, Category.assoc, tensorHom_comp_tensorHom, Category.id_comp, hp, ← cupSlide]
  have extFix : (cup ⊗ₘ p) ≫ E ≫ ((𝟙 D ⊗ₘ p) ⊗ₘ 𝟙 X) = (cup ⊗ₘ p) ≫ E := by
    rw [← leftExchange_natural (𝟙 D) (𝟙 X) p, ← Category.assoc, tensorHom_comp_tensorHom,
      id_tensorHom_id, Category.comp_id, hp]
  have putCup : (cup ⊗ₘ p) ≫ E ≫ (cap ⊗ₘ 𝟙 X) = (cp ⊗ₘ p) ≫ E ≫ (cap ⊗ₘ 𝟙 X) := by
    calc
      _ = ((cup ⊗ₘ p) ≫ E ≫ ((𝟙 D ⊗ₘ p) ⊗ₘ 𝟙 X)) ≫ (cap ⊗ₘ 𝟙 X) := by
        rw [extFix, Category.assoc]
      _ = (cup ⊗ₘ p) ≫ E ≫ (((q ⊗ₘ 𝟙 X) ≫ cap) ⊗ₘ 𝟙 X) := by
        simp only [Category.assoc, tensorHom_comp_tensorHom, Category.id_comp, ← capSlide]
      _ = ((cup ≫ (q ⊗ₘ 𝟙 X)) ⊗ₘ p) ≫ E ≫ (cap ⊗ₘ 𝟙 X) := by
        rw [show ((q ⊗ₘ 𝟙 X) ≫ cap) ⊗ₘ (𝟙 X) =
            ((q ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 X) ≫ (cap ⊗ₘ 𝟙 X) by
              rw [tensorHom_comp_tensorHom, Category.id_comp],
          ← leftExchange_natural_assoc q (𝟙 X) (𝟙 X), ← Category.assoc (cup ⊗ₘ p),
          tensorHom_comp_tensorHom, Category.comp_id]
      _ = _ := by rw [oneSlide]
  have putCap : (cp ⊗ₘ p) ≫ E ≫ (cap ⊗ₘ 𝟙 X) =
      (cp ⊗ₘ p) ≫ E ≫ (((q ⊗ₘ p) ≫ cap) ⊗ₘ p) := by
    have fixCup : (cp ⊗ₘ p) ≫ cut = cp ⊗ₘ p := by
      simp only [cp, cut, tensorHom_comp_tensorHom, hp, hq, Category.assoc]
    calc
      _ = ((cp ⊗ₘ p) ≫ cut) ≫ E ≫ (cap ⊗ₘ 𝟙 X) := by rw [fixCup]
      _ = _ := by
        rw [Category.assoc (cp ⊗ₘ p) cut]
        dsimp only [cut, E]
        rw [leftExchange_natural_assoc, tensorHom_comp_tensorHom, Category.comp_id]
  have enter : p ≫ (λ_ X).inv ≫ (cup ⊗ₘ 𝟙 X) = (λ_ X).inv ≫ (cup ⊗ₘ p) := by
    rw [leftUnitor_inv_naturality_assoc, ← id_tensorHom, tensorHom_comp_tensorHom,
      Category.id_comp, Category.comp_id]
  have eq : (cup ⊗ₘ p) ≫ E ≫ (cap ⊗ₘ 𝟙 X) =
      (cp ⊗ₘ p) ≫ E ≫ (((q ⊗ₘ p) ≫ cap) ⊗ₘ p) := putCup.trans putCap
  have read := congrArg (fun f => (λ_ X).inv ≫ f ≫ (λ_ X).hom) eq.symm
  simpa only [cp, E, selfExchangeCurl, leftExchange, Category.assoc, ← tensorHom_id,
    reassoc_of% enter] using read

section Corners

open IdempotentCompletion

/-- The monoidal structure on `Karoubi C`. -/
local instance karoubiCurlMonoidal : MonoidalCategory (Karoubi C) := IdempotentCompletion.monoidal
/-- The braiding on `Karoubi C`. -/
local instance karoubiCurlBraided : BraidedCategory (Karoubi C) := IdempotentCompletion.braided

/-- The cup of a self-exchange curl restricted to the two indicated corners. -/
def selfExchangeCupCorner (X D : Karoubi C) (cup : 𝟙_ C ⟶ D.X ⊗ X.X) : 𝟙_ (Karoubi C) ⟶ D ⊗ X :=
  ⟨cup ≫ (D.p ⊗ₘ X.p), by
    change 𝟙 _ ≫ (cup ≫ (D.p ⊗ₘ X.p)) ≫ (D.p ⊗ₘ X.p) = _
    simp only [Category.id_comp, Category.assoc, tensorHom_comp_tensorHom, D.idem, X.idem]⟩

/-- The cap of a self-exchange curl restricted to the two indicated corners. -/
def selfExchangeCapCorner (X D : Karoubi C) (cap : D.X ⊗ X.X ⟶ 𝟙_ C) : D ⊗ X ⟶ 𝟙_ (Karoubi C) :=
  ⟨(D.p ⊗ₘ X.p) ≫ cap, by
    change (D.p ⊗ₘ X.p) ≫ ((D.p ⊗ₘ X.p) ≫ cap) ≫ 𝟙 _ = _
    rw [Category.comp_id, ← Category.assoc, tensorHom_comp_tensorHom, D.idem, X.idem]⟩

private theorem whiskered_corner_exchange (D X : Karoubi C) :
    D ◁ (β_ X X).hom = cornerHom (D.X ◁ (β_ X.X X.X).hom) (whiskeredExchange_natural D.p X.p X.p) := by
  apply Karoubi.hom_ext
  change D.p ⊗ₘ ((X.p ⊗ₘ X.p) ≫ (β_ X.X X.X).hom) =
    (D.p ⊗ₘ (X.p ⊗ₘ X.p)) ≫ (D.X ◁ (β_ X.X X.X).hom)
  rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]

omit [BraidedCategory C] in
private theorem cornerWhiskerRight_f {A B : Karoubi C} (f : A ⟶ B) (X : Karoubi C) :
    (f ▷ X).f = f.f ⊗ₘ X.p := rfl

private theorem selfExchangeCurl_corner_read (X D : Karoubi C)
    (cup : 𝟙_ (Karoubi C) ⟶ D ⊗ X) (cap : D ⊗ X ⟶ 𝟙_ (Karoubi C)) :
    (selfExchangeCurl cup cap).f =
      (λ_ X.X).inv ≫ (cup.f ⊗ₘ X.p) ≫ leftExchange D.X X.X ≫ (cap.f ⊗ₘ X.p) ≫ (λ_ X.X).hom := by
  conv_lhs =>
    rw [selfExchangeCurl, whiskered_corner_exchange, show (λ_ X) = IdempotentCompletion.leftUnitor X from rfl,
      show (α_ D X X) = IdempotentCompletion.associator D X X from rfl]
    simp only [← Category.assoc]
  simp only [IdempotentCompletion.leftUnitor, IdempotentCompletion.associator, cornerIso]
  rw [comp_cornerHom_f, Karoubi.comp_f, comp_cornerHom_f, comp_cornerHom_f, comp_cornerHom_f, cornerHom_comp_f]
  simp only [cornerWhiskerRight_f, leftExchange, Category.assoc]

/-- Compressing the mixed cup and cap along mate idempotents compresses
the self-exchange curl by the actual object idempotent. -/
theorem selfExchangeCurl_corner_f (X D : Karoubi C)
    (cup : 𝟙_ C ⟶ D.X ⊗ X.X) (cap : D.X ⊗ X.X ⟶ 𝟙_ C)
    (cupSlide : cup ≫ (D.p ⊗ₘ 𝟙 X.X) = cup ≫ (𝟙 D.X ⊗ₘ X.p))
    (capSlide : (D.p ⊗ₘ 𝟙 X.X) ≫ cap = (𝟙 D.X ⊗ₘ X.p) ≫ cap) :
    (selfExchangeCurl (selfExchangeCupCorner X D cup) (selfExchangeCapCorner X D cap)).f =
      X.p ≫ selfExchangeCurl cup cap := by
  rw [selfExchangeCurl_corner_read]
  exact compressed_curl_expression X.p D.p X.idem D.idem cup cap cupSlide capSlide

section LeftDual

variable [LeftRigidCategory C]

/-- `Karoubi C` is left rigid: every object has a left dual. -/
local instance karoubiCurlLeftRigid : LeftRigidCategory (Karoubi C) := IdempotentCompletion.leftRigid

end LeftDual

end Corners

end SymPlGH.CompactOpening
