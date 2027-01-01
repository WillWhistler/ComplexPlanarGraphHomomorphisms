module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QReadCalc
public import SymPlGH.Evaluation.Ordinary.Record.Q.QBitLawsF
public import SymPlGH.Evaluation.Ordinary.Record.Q.QCutConj

/-!
# The exchange of the strand past a letter at a generated reading

Lemma 17.19, the module law of the line multiplication.

The exchange of the strand past the head letter of a word reads as the exchange of the reading beside the rest of the
word, through the associators (`G_passHead`). A coupon from two letters to one whose reading carries the left action
on its last input, beside its first input, to the exchange past the first input followed by the left action on its
output Lemma 17.8 satisfies the left law of the roles passing a line (`passHead21`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Symmetric
open OrderedCoordinateMatrix Matrix
open scoped Matrix Kronecker

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  {L : Type} {F : Alphabet L} (Rd : GeneratedReading d F)

/-- **The exchange of the strand past the head letter of a word reads as the exchange beside the rest of the word.** -/
theorem G_passHead {N X : Word L} (pass : F.homSpan (.tensor X N) (.tensor N X)) (W : Word L) :
    Rd.G (RegularFibre.passHead pass W) = (Rd.e X (.tensor N W)).hom ≫ (Rd.w X ◁ (Rd.e N W).hom) ≫
      (α_ _ _ _).inv ≫ (((Rd.e X N).inv ≫ Rd.G pass ≫ (Rd.e N X).hom) ▷ Rd.w W) ≫ (α_ _ _ _).hom ≫
        (Rd.w N ◁ (Rd.e X W).inv) ≫ (Rd.e N (.tensor X W)).inv := by
  have h1 := Rd.G_comp (RegularFibre.assocInv (F := F) X N W) ⟨_, F.tensor_mem pass.2 (F.one_mem W)⟩
  have h2 := Rd.G_comp (⟨_, F.comp_mem (RegularFibre.assocInv (F := F) X N W).2
    (F.tensor_mem pass.2 (F.one_mem W))⟩ : F.homSpan (.tensor X (.tensor N W)) (.tensor (.tensor N X) W))
    (⟨_, F.read_mem (.assoc N X W)⟩ : F.homSpan (.tensor (.tensor N X) W) (.tensor N (.tensor X W)))
  refine h2.trans ?_
  erw [h1, G_assocInv, G_kronOne, Rd.G_assoc]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, comp_whiskerRight]

/-- **The right action through the first letter of a word with the strand inserted reads as the action beside the rest
of the word.** -/
theorem G_balRCons {N : Word L} {n : ℕ} (σ : Fin n → L)
    (actR : ∀ x : Fin n, F.homSpan (.tensor (.letter (σ x)) N) (.letter (σ x))) (x : Fin n) (W : List (Fin n)) :
    Rd.G (RegularFibre.balR σ actR (x :: W)) = (Rd.e (.letter (σ x)) (.tensor N (ofList σ W))).hom ≫
      (Rd.w (.letter (σ x)) ◁ (Rd.e N (ofList σ W)).hom) ≫ (α_ _ _ _).inv ≫
        (((Rd.e (.letter (σ x)) N).inv ≫ Rd.G (actR x)) ▷ Rd.w (ofList σ W)) ≫
          (Rd.e (.letter (σ x)) (ofList σ W)).inv := by
  have h := Rd.G_comp (RegularFibre.assocInv (F := F) (.letter (σ x)) N (ofList σ W))
    ⟨_, F.tensor_mem (actR x).2 (F.one_mem (ofList σ W))⟩
  refine h.trans ?_
  rw [G_assocInv, G_kronOne]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, comp_whiskerRight]

/-- **The exchange of the strand from the right of a word of one letter to its left reads as the exchange of the
reading through the unitors.** -/
theorem G_passT {N X : Word L} (pass : F.homSpan (.tensor X N) (.tensor N X)) :
    Rd.G (RegularFibre.passT pass) = (Rd.e (.tensor X .empty) N).hom ≫ ((Rd.e X .empty).hom ▷ Rd.w N) ≫
      (α_ _ _ _).hom ≫ (Rd.w X ◁ ((Rd.e₀.hom ▷ Rd.w N) ≫ (λ_ (Rd.w N)).hom)) ≫
        (Rd.e X N).inv ≫ Rd.G pass ≫ (Rd.e N X).hom ≫ (Rd.w N ◁ ((ρ_ (Rd.w X)).inv ≫ (Rd.w X ◁ Rd.e₀.inv) ≫
          (Rd.e X .empty).inv)) ≫ (Rd.e N (.tensor X .empty)).inv := by
  have h1 := Rd.G_comp (⟨_, F.read_mem (.assoc X .empty N)⟩ :
    F.homSpan (.tensor (.tensor X .empty) N) (.tensor X (.tensor .empty N)))
    ⟨_, F.tensor_mem (F.one_mem X) (RegularFibre.unitLM (F := F) N).2⟩
  have h2 := Rd.G_comp (⟨_, F.comp_mem (F.read_mem (.assoc X .empty N))
    (F.tensor_mem (F.one_mem X) (RegularFibre.unitLM (F := F) N).2)⟩ :
      F.homSpan (.tensor (.tensor X .empty) N) (.tensor X N)) pass
  have h3 := Rd.G_comp (⟨_, F.comp_mem (F.comp_mem (F.read_mem (.assoc X .empty N))
    (F.tensor_mem (F.one_mem X) (RegularFibre.unitLM (F := F) N).2)) pass.2⟩ :
      F.homSpan (.tensor (.tensor X .empty) N) (.tensor N X))
    ⟨_, F.tensor_mem (F.one_mem N) (RegularFibre.unitRInv (F := F) X).2⟩
  refine h3.trans ?_
  erw [h2, h1, Rd.G_assoc, G_oneKron, G_oneKron, G_unitRInv]
  erw [Rd.G_unitL]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, MonoidalCategory.whiskerLeft_comp,
    MonoidalCategory.whiskerLeft_inv_hom_assoc]

section Coherence

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- **The module law of the line multiplication moved through the reading of the word of the last input.** -/
theorem passHead21_conj {n az ay ax Uy V : C} (Ey : Uy ≅ ay ⊗ V) (z : V ≅ 𝟙_ C) (ly : n ⊗ ay ⟶ ay)
    (lx : n ⊗ ax ⟶ ax) (s : az ⊗ n ⟶ n ⊗ az) (k : az ⊗ ay ⟶ ax)
    (hm : (az ◁ ly) ≫ k = (α_ _ _ _).inv ≫ (s ▷ ay) ≫ (α_ _ _ _).hom ≫ (n ◁ k) ≫ lx) :
    (az ◁ n ◁ (Ey.hom ≫ (ay ◁ z.hom) ≫ (ρ_ ay).hom)) ≫ (az ◁ ly) ≫ k =
      (α_ _ _ _).inv ≫ (s ▷ Uy) ≫ (α_ _ _ _).hom ≫ (n ◁ az ◁ (Ey.hom ≫ (ay ◁ z.hom) ≫ (ρ_ ay).hom)) ≫
        (n ◁ k) ≫ lx := by
  rw [hm, associator_inv_naturality_right_assoc, whisker_exchange_assoc, associator_naturality_right_assoc]

/-- **The module law of the line multiplication through the readings of the words of the last input and of the
output.** -/
theorem passHead21_word {n az ay ax Uy V T : C} (Ey : Uy ≅ ay ⊗ V) (z : V ≅ 𝟙_ C) (ly : n ⊗ ay ⟶ ay)
    (lx : n ⊗ ax ⟶ ax) (s : az ⊗ n ⟶ n ⊗ az) (k : az ⊗ ay ⟶ ax)
    (hm : (az ◁ ly) ≫ k = (α_ _ _ _).inv ≫ (s ▷ ay) ≫ (α_ _ _ _).hom ≫ (n ◁ k) ≫ lx) (t : ax ⊗ V ⟶ T) :
    (az ◁ n ◁ Ey.hom) ≫ (az ◁ (α_ n ay V).inv) ≫ (az ◁ ly ▷ V) ≫ (az ◁ ay ◁ z.hom) ≫ (az ◁ (ρ_ ay).hom) ≫ k ≫
        (ρ_ ax).inv ≫ (ax ◁ z.inv) ≫ t =
      (α_ az n Uy).inv ≫ (s ▷ Uy) ≫ (α_ n az Uy).hom ≫ (n ◁ az ◁ Ey.hom) ≫ (n ◁ az ◁ ay ◁ z.hom) ≫
        (n ◁ az ◁ (ρ_ ay).hom) ≫ (n ◁ k) ≫ (n ◁ (ρ_ ax).inv) ≫ (n ◁ ax ◁ z.inv) ≫ (α_ n ax V).inv ≫ (lx ▷ V) ≫ t := by
  have e1 : (n ◁ Ey.hom) ≫ (α_ n ay V).inv ≫ (ly ▷ V) ≫ (ay ◁ z.hom) ≫ (ρ_ ay).hom =
      (n ◁ (Ey.hom ≫ (ay ◁ z.hom) ≫ (ρ_ ay).hom)) ≫ ly := by
    rw [← whisker_exchange_assoc, rightUnitor_naturality]
    monoidal
  calc _ = (az ◁ ((n ◁ Ey.hom) ≫ (α_ n ay V).inv ≫ (ly ▷ V) ≫ (ay ◁ z.hom) ≫ (ρ_ ay).hom)) ≫ k ≫
        (ρ_ ax).inv ≫ (ax ◁ z.inv) ≫ t := by simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = (az ◁ n ◁ (Ey.hom ≫ (ay ◁ z.hom) ≫ (ρ_ ay).hom)) ≫ (az ◁ ly) ≫ k ≫ (ρ_ ax).inv ≫ (ax ◁ z.inv) ≫ t := by
        rw [e1, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = (α_ az n Uy).inv ≫ (s ▷ Uy) ≫ (α_ n az Uy).hom ≫ (n ◁ az ◁ (Ey.hom ≫ (ay ◁ z.hom) ≫ (ρ_ ay).hom)) ≫
        (n ◁ k) ≫ lx ≫ (ρ_ ax).inv ≫ (ax ◁ z.inv) ≫ t := by
        rw [reassoc_of% (passHead21_conj Ey z ly lx s k hm)]
    _ = _ := by
        rw [reassoc_of% (act_one_conj_inv z lx)]
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- **The module law of the line exchange through the readings of the words of the last input and of the last
output.** -/
theorem passHead22_word {n az ay ax aw Uy Uw V T : C} (Ey : Uy ≅ ay ⊗ V) (Ew : Uw ≅ aw ⊗ V) (z : V ≅ 𝟙_ C)
    (ly : n ⊗ ay ⟶ ay) (lx : n ⊗ ax ⟶ ax) (s : az ⊗ n ⟶ n ⊗ az) (k : az ⊗ ay ⟶ ax ⊗ aw)
    (hm : (az ◁ ly) ≫ k = (α_ _ _ _).inv ≫ (s ▷ ay) ≫ (α_ _ _ _).hom ≫ (n ◁ k) ≫ (α_ _ _ _).inv ≫ (lx ▷ aw))
    (t : ax ⊗ Uw ⟶ T) :
    (az ◁ n ◁ Ey.hom) ≫ (az ◁ (α_ n ay V).inv) ≫ (az ◁ ly ▷ V) ≫ (az ◁ ay ◁ z.hom) ≫ (az ◁ (ρ_ ay).hom) ≫ k ≫
        (ax ◁ (ρ_ aw).inv) ≫ (ax ◁ aw ◁ z.inv) ≫ (ax ◁ Ew.inv) ≫ t =
      (α_ az n Uy).inv ≫ (s ▷ Uy) ≫ (α_ n az Uy).hom ≫ (n ◁ az ◁ Ey.hom) ≫ (n ◁ az ◁ ay ◁ z.hom) ≫
        (n ◁ az ◁ (ρ_ ay).hom) ≫ (n ◁ k) ≫ (n ◁ ax ◁ (ρ_ aw).inv) ≫ (n ◁ ax ◁ aw ◁ z.inv) ≫ (n ◁ ax ◁ Ew.inv) ≫
          (α_ n ax Uw).inv ≫ (lx ▷ Uw) ≫ t := by
  have e1 : (n ◁ Ey.hom) ≫ (α_ n ay V).inv ≫ (ly ▷ V) ≫ (ay ◁ z.hom) ≫ (ρ_ ay).hom =
      (n ◁ (Ey.hom ≫ (ay ◁ z.hom) ≫ (ρ_ ay).hom)) ≫ ly := by
    rw [← whisker_exchange_assoc, rightUnitor_naturality]
    monoidal
  have e2 : (α_ n ax aw).inv ≫ (lx ▷ aw) ≫ (ax ◁ ((ρ_ aw).inv ≫ (aw ◁ z.inv) ≫ Ew.inv)) =
      (n ◁ ax ◁ ((ρ_ aw).inv ≫ (aw ◁ z.inv) ≫ Ew.inv)) ≫ (α_ n ax Uw).inv ≫ (lx ▷ Uw) := by
    rw [← whisker_exchange, associator_inv_naturality_right_assoc]
  calc _ = (az ◁ ((n ◁ Ey.hom) ≫ (α_ n ay V).inv ≫ (ly ▷ V) ≫ (ay ◁ z.hom) ≫ (ρ_ ay).hom)) ≫ k ≫
        (ax ◁ ((ρ_ aw).inv ≫ (aw ◁ z.inv) ≫ Ew.inv)) ≫ t := by
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = (az ◁ n ◁ (Ey.hom ≫ (ay ◁ z.hom) ≫ (ρ_ ay).hom)) ≫ (az ◁ ly) ≫ k ≫
        (ax ◁ ((ρ_ aw).inv ≫ (aw ◁ z.inv) ≫ Ew.inv)) ≫ t := by
        rw [e1, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = (α_ az n Uy).inv ≫ (s ▷ Uy) ≫ (α_ n az Uy).hom ≫ (n ◁ az ◁ (Ey.hom ≫ (ay ◁ z.hom) ≫ (ρ_ ay).hom)) ≫
        (n ◁ k) ≫ ((α_ n ax aw).inv ≫ (lx ▷ aw) ≫ (ax ◁ ((ρ_ aw).inv ≫ (aw ◁ z.inv) ≫ Ew.inv))) ≫ t := by
        rw [reassoc_of% (passHead21_conj Ey z ly ((α_ n ax aw).inv ≫ (lx ▷ aw)) s k hm)]
        simp only [Category.assoc]
    _ = _ := by
        rw [e2]
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- **The module law of the line exchange, right factor, through the readings of the words of the last input and of
the last output.** -/
theorem passOut22_word {n a b y z V Ub Uz Unz W T : C} (Eb : Ub ≅ b ⊗ V) (Ez : Uz ≅ z ⊗ V) (z0 : V ≅ 𝟙_ C)
    (EnZ : Unz ≅ n ⊗ Uz) (EyNZ : W ≅ y ⊗ Unz) (rb : b ⊗ n ⟶ b) (ry : y ⊗ n ⟶ y) (sz : z ⊗ n ⟶ n ⊗ z)
    (k : a ⊗ b ⟶ y ⊗ z)
    (hm : (a ◁ rb) ≫ k = (α_ _ _ _).inv ≫ (k ▷ n) ≫ (α_ _ _ _).hom ≫ (y ◁ sz) ≫ (α_ _ _ _).inv ≫ (ry ▷ z))
    (t : y ⊗ Uz ⟶ T) :
    (α_ a Ub n).hom ≫ (a ◁ Eb.hom ▷ n) ≫ (a ◁ (b ◁ z0.hom) ▷ n) ≫ (a ◁ (ρ_ b).hom ▷ n) ≫ (a ◁ rb) ≫ k ≫
        (y ◁ (ρ_ z).inv) ≫ (y ◁ z ◁ z0.inv) ≫ (y ◁ Ez.inv) ≫ t =
      ((a ◁ Eb.hom) ▷ n) ≫ ((a ◁ b ◁ z0.hom) ▷ n) ≫ ((a ◁ (ρ_ b).hom) ▷ n) ≫ (k ▷ n) ≫ ((y ◁ (ρ_ z).inv) ▷ n) ≫
        ((y ◁ z ◁ z0.inv) ▷ n) ≫ ((y ◁ Ez.inv) ▷ n) ≫ (α_ y Uz n).hom ≫ (y ◁ Ez.hom ▷ n) ≫ (y ◁ (α_ z V n).hom) ≫
          (y ◁ z ◁ z0.hom ▷ n) ≫ (y ◁ z ◁ (λ_ n).hom) ≫ (y ◁ sz) ≫ (y ◁ n ◁ (ρ_ z).inv) ≫ (y ◁ n ◁ z ◁ z0.inv) ≫
            (y ◁ n ◁ Ez.inv) ≫ (y ◁ EnZ.inv) ≫ EyNZ.inv ≫ EyNZ.hom ≫ (y ◁ EnZ.hom) ≫ (α_ y n Uz).inv ≫ (ry ▷ Uz) ≫
              t := by
  have hG : ((ρ_ z).inv ≫ (z ◁ z0.inv) ≫ Ez.inv) ≫ (Ez.hom ≫ (z ◁ z0.hom) ≫ (ρ_ z).hom) = 𝟙 z := by
    simp only [Category.assoc, Iso.inv_hom_id_assoc, MonoidalCategory.whiskerLeft_inv_hom_assoc, Iso.inv_hom_id]
  have hT : (Ez.hom ▷ n) ≫ (α_ z V n).hom ≫ (z ◁ z0.hom ▷ n) ≫ (z ◁ (λ_ n).hom) =
      (Ez.hom ≫ (z ◁ z0.hom) ≫ (ρ_ z).hom) ▷ n := by
    simp only [comp_whiskerRight]
    monoidal
  have hX : (α_ y n z).inv ≫ (ry ▷ z) ≫ (y ◁ ((ρ_ z).inv ≫ (z ◁ z0.inv) ≫ Ez.inv)) =
      (y ◁ n ◁ ((ρ_ z).inv ≫ (z ◁ z0.inv) ≫ Ez.inv)) ≫ (α_ y n Uz).inv ≫ (ry ▷ Uz) := by
    rw [← whisker_exchange, associator_inv_naturality_right_assoc]
  have hA : (α_ a Ub n).hom ≫ (a ◁ ((Eb.hom ≫ (b ◁ z0.hom) ≫ (ρ_ b).hom) ▷ n)) ≫ (α_ a b n).inv =
      (a ◁ (Eb.hom ≫ (b ◁ z0.hom) ≫ (ρ_ b).hom)) ▷ n := by
    rw [← associator_naturality_middle_assoc, Iso.hom_inv_id, Category.comp_id]
  have hB : (((y ◁ ((ρ_ z).inv ≫ (z ◁ z0.inv) ≫ Ez.inv)) ▷ n) ≫ (α_ y Uz n).hom ≫
      (y ◁ ((Ez.hom ≫ (z ◁ z0.hom) ≫ (ρ_ z).hom) ▷ n))) = (α_ y z n).hom := by
    rw [associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp, ← comp_whiskerRight, hG,
      id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.comp_id]
  calc _ = (α_ a Ub n).hom ≫ (a ◁ ((Eb.hom ≫ (b ◁ z0.hom) ≫ (ρ_ b).hom) ▷ n)) ≫ ((a ◁ rb) ≫ k) ≫
        (y ◁ ((ρ_ z).inv ≫ (z ◁ z0.inv) ≫ Ez.inv)) ≫ t := by
        simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = ((a ◁ (Eb.hom ≫ (b ◁ z0.hom) ≫ (ρ_ b).hom)) ▷ n) ≫ (k ▷ n) ≫ (α_ y z n).hom ≫ (y ◁ sz) ≫
        (y ◁ n ◁ ((ρ_ z).inv ≫ (z ◁ z0.inv) ≫ Ez.inv)) ≫ (α_ y n Uz).inv ≫ (ry ▷ Uz) ≫ t := by
        rw [hm]
        simp only [Category.assoc]
        rw [reassoc_of% hX, reassoc_of% hA]
    _ = ((a ◁ (Eb.hom ≫ (b ◁ z0.hom) ≫ (ρ_ b).hom)) ▷ n) ≫ (k ▷ n) ≫
        (((y ◁ ((ρ_ z).inv ≫ (z ◁ z0.inv) ≫ Ez.inv)) ▷ n) ≫ (α_ y Uz n).hom ≫
          (y ◁ ((Ez.hom ≫ (z ◁ z0.hom) ≫ (ρ_ z).hom) ▷ n))) ≫ (y ◁ sz) ≫
        (y ◁ n ◁ ((ρ_ z).inv ≫ (z ◁ z0.inv) ≫ Ez.inv)) ≫ (α_ y n Uz).inv ≫ (ry ▷ Uz) ≫ t := by
        rw [hB]
    _ = _ := by
        rw [← hT]
        simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc, Iso.inv_hom_id_assoc,
          MonoidalCategory.whiskerLeft_inv_hom_assoc]

/-- **The module law of the line multiplication read in the ranges**, through mutually inverse maps of the
letters. -/
theorem conj_pass21 {n x z y n' x' z' y' : C} (in_ : n' ⟶ n) (on : n ⟶ n') (ix : x' ⟶ x) (ox : x ⟶ x')
    (iz : z' ⟶ z) (oz : z ⟶ z') (iy : y' ⟶ y) (oy : y ⟶ y') (hn : on ≫ in_ = 𝟙 n) (hx : ox ≫ ix = 𝟙 x)
    (hz : oz ≫ iz = 𝟙 z) (hy : oy ≫ iy = 𝟙 y) (hy' : iy ≫ oy = 𝟙 y') (ly : n ⊗ y ⟶ y) (lx : n ⊗ x ⟶ x)
    (s : z ⊗ n ⟶ n ⊗ z) (k : z ⊗ y ⟶ x)
    (h : (z ◁ ly) ≫ k = (α_ _ _ _).inv ≫ (s ▷ y) ≫ (α_ _ _ _).hom ≫ (n ◁ k) ≫ lx) :
    (z' ◁ ((in_ ⊗ₘ iy) ≫ ly ≫ oy)) ≫ ((iz ⊗ₘ iy) ≫ k ≫ ox) =
      (α_ _ _ _).inv ≫ (((iz ⊗ₘ in_) ≫ s ≫ (on ⊗ₘ oz)) ▷ y') ≫ (α_ _ _ _).hom ≫
        (n' ◁ ((iz ⊗ₘ iy) ≫ k ≫ ox)) ≫ ((in_ ⊗ₘ ix) ≫ lx ≫ ox) := by
  have e1 : (z' ◁ ((in_ ⊗ₘ iy) ≫ ly ≫ oy)) ≫ (iz ⊗ₘ iy) = (iz ⊗ₘ (in_ ⊗ₘ iy)) ≫ (z ◁ ly) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, Category.assoc, Category.assoc, hy,
      Category.comp_id, ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
  have e2 : (n' ◁ ((iz ⊗ₘ iy) ≫ k ≫ ox)) ≫ (in_ ⊗ₘ ix) = (in_ ⊗ₘ (iz ⊗ₘ iy)) ≫ (n ◁ k) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, Category.assoc, Category.assoc, hx,
      Category.comp_id, ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
  have e3 : (((iz ⊗ₘ in_) ≫ s ≫ (on ⊗ₘ oz)) ▷ y') ≫ (α_ _ _ _).hom ≫ (in_ ⊗ₘ (iz ⊗ₘ iy)) =
      ((iz ⊗ₘ in_) ⊗ₘ iy) ≫ (s ▷ y) ≫ (α_ _ _ _).hom := by
    rw [conj_whiskerRight (iz ⊗ₘ in_) (on ⊗ₘ oz) iy oy hy' s]
    simp only [Category.assoc]
    rw [associator_naturality_assoc, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hn, hz, hy,
      id_tensorHom_id, id_tensorHom_id, Category.comp_id]
  rw [reassoc_of% e1, reassoc_of% h, reassoc_of% e2, reassoc_of% e3, ← associator_inv_naturality_assoc]

/-- **The module law of the line exchange read in the ranges**, through mutually inverse maps of the letters. -/
theorem conj_pass22 {n x w z y n' x' w' z' y' : C} (in_ : n' ⟶ n) (on : n ⟶ n') (ix : x' ⟶ x) (ox : x ⟶ x')
    (iw : w' ⟶ w) (ow : w ⟶ w') (iz : z' ⟶ z) (oz : z ⟶ z') (iy : y' ⟶ y) (oy : y ⟶ y') (hn : on ≫ in_ = 𝟙 n)
    (hn' : in_ ≫ on = 𝟙 n') (hx : ox ≫ ix = 𝟙 x) (hw : ow ≫ iw = 𝟙 w) (hw' : iw ≫ ow = 𝟙 w')
    (hz : oz ≫ iz = 𝟙 z) (hy : oy ≫ iy = 𝟙 y) (hy' : iy ≫ oy = 𝟙 y') (ly : n ⊗ y ⟶ y) (lx : n ⊗ x ⟶ x)
    (s : z ⊗ n ⟶ n ⊗ z) (k : z ⊗ y ⟶ x ⊗ w)
    (h : (z ◁ ly) ≫ k = (α_ _ _ _).inv ≫ (s ▷ y) ≫ (α_ _ _ _).hom ≫ (n ◁ k) ≫ (α_ _ _ _).inv ≫ (lx ▷ w)) :
    (z' ◁ ((in_ ⊗ₘ iy) ≫ ly ≫ oy)) ≫ ((iz ⊗ₘ iy) ≫ k ≫ (ox ⊗ₘ ow)) =
      (α_ _ _ _).inv ≫ (((iz ⊗ₘ in_) ≫ s ≫ (on ⊗ₘ oz)) ▷ y') ≫ (α_ _ _ _).hom ≫
        (n' ◁ ((iz ⊗ₘ iy) ≫ k ≫ (ox ⊗ₘ ow))) ≫ (α_ _ _ _).inv ≫ (((in_ ⊗ₘ ix) ≫ lx ≫ ox) ▷ w') := by
  have e1 : (z' ◁ ((in_ ⊗ₘ iy) ≫ ly ≫ oy)) ≫ (iz ⊗ₘ iy) = (iz ⊗ₘ (in_ ⊗ₘ iy)) ≫ (z ◁ ly) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, Category.assoc, Category.assoc, hy,
      Category.comp_id, ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
  have e0 : (on ⊗ₘ (ox ⊗ₘ ow)) ≫ (α_ _ _ _).inv ≫ ((in_ ⊗ₘ ix) ⊗ₘ iw) = (α_ _ _ _).inv := by
    rw [associator_inv_naturality_assoc, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hn, hx, hw]
    simp
  have e2 : (n' ◁ ((iz ⊗ₘ iy) ≫ k ≫ (ox ⊗ₘ ow))) ≫ (α_ _ _ _).inv ≫ (((in_ ⊗ₘ ix) ≫ lx ≫ ox) ▷ w') =
      (in_ ⊗ₘ (iz ⊗ₘ iy)) ≫ (n ◁ k) ≫ (α_ _ _ _).inv ≫ (lx ▷ w) ≫ (ox ⊗ₘ ow) := by
    rw [conj_whiskerLeft (iz ⊗ₘ iy) (ox ⊗ₘ ow) in_ on hn', conj_whiskerRight (in_ ⊗ₘ ix) ox iw ow hw']
    simp only [Category.assoc]
    rw [reassoc_of% e0]
  have e3 : (((iz ⊗ₘ in_) ≫ s ≫ (on ⊗ₘ oz)) ▷ y') ≫ (α_ _ _ _).hom ≫ (in_ ⊗ₘ (iz ⊗ₘ iy)) =
      ((iz ⊗ₘ in_) ⊗ₘ iy) ≫ (s ▷ y) ≫ (α_ _ _ _).hom := by
    rw [conj_whiskerRight (iz ⊗ₘ in_) (on ⊗ₘ oz) iy oy hy' s]
    simp only [Category.assoc]
    rw [associator_naturality_assoc, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hn, hz, hy,
      id_tensorHom_id, id_tensorHom_id, Category.comp_id]
  rw [reassoc_of% e1, reassoc_of% h, e2, reassoc_of% e3, ← associator_inv_naturality_assoc]

/-- **The module law of the line exchange, right factor, read in the ranges**, through mutually inverse maps of
the letters. -/
theorem conj_out22 {n a b y z n' a' b' y' z' : C} (in_ : n' ⟶ n) (on : n ⟶ n') (ia : a' ⟶ a) (ib : b' ⟶ b)
    (ob : b ⟶ b') (iy : y' ⟶ y) (oy : y ⟶ y') (iz : z' ⟶ z) (oz : z ⟶ z') (hn : on ≫ in_ = 𝟙 n)
    (hn' : in_ ≫ on = 𝟙 n') (hb : ob ≫ ib = 𝟙 b) (hy : oy ≫ iy = 𝟙 y) (hy' : iy ≫ oy = 𝟙 y')
    (hz : oz ≫ iz = 𝟙 z) (hz' : iz ≫ oz = 𝟙 z') (rb : b ⊗ n ⟶ b) (ry : y ⊗ n ⟶ y) (s : z ⊗ n ⟶ n ⊗ z)
    (k : a ⊗ b ⟶ y ⊗ z)
    (h : (a ◁ rb) ≫ k = (α_ _ _ _).inv ≫ (k ▷ n) ≫ (α_ _ _ _).hom ≫ (y ◁ s) ≫ (α_ _ _ _).inv ≫ (ry ▷ z)) :
    (a' ◁ ((ib ⊗ₘ in_) ≫ rb ≫ ob)) ≫ ((ia ⊗ₘ ib) ≫ k ≫ (oy ⊗ₘ oz)) =
      (α_ _ _ _).inv ≫ (((ia ⊗ₘ ib) ≫ k ≫ (oy ⊗ₘ oz)) ▷ n') ≫ (α_ _ _ _).hom ≫
        (y' ◁ ((iz ⊗ₘ in_) ≫ s ≫ (on ⊗ₘ oz))) ≫ (α_ _ _ _).inv ≫ (((iy ⊗ₘ in_) ≫ ry ≫ oy) ▷ z') := by
  have f1 : (a' ◁ ((ib ⊗ₘ in_) ≫ rb ≫ ob)) ≫ (ia ⊗ₘ ib) = (ia ⊗ₘ (ib ⊗ₘ in_)) ≫ (a ◁ rb) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, Category.assoc, Category.assoc, hb,
      Category.comp_id, ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
  have f2 : ((oy ⊗ₘ oz) ⊗ₘ on) ≫ (α_ _ _ _).hom ≫ (iy ⊗ₘ (iz ⊗ₘ in_)) = (α_ _ _ _).hom := by
    rw [associator_naturality_assoc, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hy, hz, hn]
    simp
  have f3 : (oy ⊗ₘ (on ⊗ₘ oz)) ≫ (α_ _ _ _).inv ≫ ((iy ⊗ₘ in_) ⊗ₘ iz) = (α_ _ _ _).inv := by
    rw [associator_inv_naturality_assoc, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hy, hn, hz]
    simp
  rw [reassoc_of% f1, reassoc_of% h, conj_whiskerRight (ia ⊗ₘ ib) (oy ⊗ₘ oz) in_ on hn',
    conj_whiskerLeft (iz ⊗ₘ in_) (on ⊗ₘ oz) iy oy hy', conj_whiskerRight (iy ⊗ₘ in_) oy iz oz hz']
  simp only [Category.assoc]
  rw [reassoc_of% f2, reassoc_of% f3, ← associator_inv_naturality_assoc]

end Coherence

section Coupon21

variable {n : ℕ} (σ : Fin n → L)

/-- **A coupon from two letters to one carries the left action on its last input, after the exchange of the strand
past its first input, to the left action on its output**, when its reading does so Lemma 17.8. -/
theorem passHead21 {N : Word L} (x z y : Fin n) (w₁ w₂ : List (Fin n)) (hw₁ : w₁ = [z, y]) (hw₂ : w₂ = [x])
    (c : F.homSpan (ofList σ w₁) (ofList σ w₂))
    (act : ∀ w : Fin n, F.homSpan (.tensor N (.letter (σ w))) (.letter (σ w)))
    (pass : ∀ w : Fin n, F.homSpan (.tensor (.letter (σ w)) N) (.tensor N (.letter (σ w))))
    (lx : Rd.w N ⊗ Rd.w (.letter (σ x)) ⟶ Rd.w (.letter (σ x)))
    (ly : Rd.w N ⊗ Rd.w (.letter (σ y)) ⟶ Rd.w (.letter (σ y)))
    (sz : Rd.w (.letter (σ z)) ⊗ Rd.w N ⟶ Rd.w N ⊗ Rd.w (.letter (σ z)))
    (k : Rd.w (.letter (σ z)) ⊗ Rd.w (.letter (σ y)) ⟶ Rd.w (.letter (σ x)))
    (hx : Rd.G (act x) = (Rd.e _ _).hom ≫ lx) (hy : Rd.G (act y) = (Rd.e _ _).hom ≫ ly)
    (hs : Rd.G (pass z) = (Rd.e _ _).hom ≫ sz ≫ (Rd.e _ _).inv)
    (hc : Rd.G c = (wordTwo Rd σ w₁ z y hw₁).hom ≫ k ≫ (wordOne Rd σ w₂ x hw₂).inv)
    (hm : (_ ◁ ly) ≫ k = (α_ _ _ _).inv ≫ (sz ▷ _) ≫ (α_ _ _ _).hom ≫ (_ ◁ k) ≫ lx) :
    c.1 * (RegularFibre.balL σ act w₁).1 =
      (RegularFibre.headActW σ act w₂).1 * (((1 : Mat F.dim N N) ⊗ₖ c.1) * (RegularFibre.passHeadW σ pass w₁).1) := by
  subst hw₁ hw₂
  have key : Rd.G (⟨c.1 * (RegularFibre.balL σ act [z, y]).1,
        F.comp_mem (RegularFibre.balL σ act [z, y]).2 c.2⟩ :
        F.homSpan (RegularFibre.insWord σ N [z, y]) (ofList σ [x])) =
      Rd.G ⟨(RegularFibre.headActW σ act [x]).1 * (((1 : Mat F.dim N N) ⊗ₖ c.1) *
          (RegularFibre.passHeadW σ pass [z, y]).1),
        F.comp_mem (F.comp_mem (RegularFibre.passHeadW σ pass [z, y]).2 (F.tensor_mem (F.one_mem _) c.2))
          (RegularFibre.headActW σ act [x]).2⟩ := by
    rw [Rd.G_comp (RegularFibre.balL σ act [z, y]) c]
    have h1 := Rd.G_comp (RegularFibre.passHeadW σ pass [z, y]) ⟨_, F.tensor_mem (F.one_mem N) c.2⟩
    have h2 := Rd.G_comp (⟨_, F.comp_mem (RegularFibre.passHeadW σ pass [z, y]).2
      (F.tensor_mem (F.one_mem N) c.2)⟩ : F.homSpan (RegularFibre.insWord σ N [z, y]) (.tensor N (ofList σ [x])))
      (RegularFibre.headActW σ act [x])
    rw [h2, h1, G_oneKron]
    erw [G_oneKron, G_passHead, G_headAct, G_headAct]
    rw [hc, hx, hy, hs]
    simp only [ofList, wordOne, wordTwo, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, MonoidalCategory.whiskerLeft_comp,
      MonoidalCategory.inv_hom_whiskerRight_assoc, comp_whiskerRight]
    repeat erw [Category.assoc]
    simp only [Iso.inv_hom_id_assoc, MonoidalCategory.whiskerLeft_inv_hom_assoc]
    congr 2
    exact passHead21_word (Rd.e (.letter (σ y)) .empty) Rd.e₀ ly lx sz k hm _
  exact congrArg Subtype.val (Palette.reading_G_injective Rd key)

/-- **A coupon from two letters to two carries the left action on its last input, after the exchange of the strand
past its first input, to the left action on its first output**, when its reading does so Lemma 17.8. -/
theorem passHead22 {N : Word L} (x w z y : Fin n) (w₁ w₂ : List (Fin n)) (hw₁ : w₁ = [z, y]) (hw₂ : w₂ = [x, w])
    (c : F.homSpan (ofList σ w₁) (ofList σ w₂))
    (act : ∀ w : Fin n, F.homSpan (.tensor N (.letter (σ w))) (.letter (σ w)))
    (pass : ∀ w : Fin n, F.homSpan (.tensor (.letter (σ w)) N) (.tensor N (.letter (σ w))))
    (lx : Rd.w N ⊗ Rd.w (.letter (σ x)) ⟶ Rd.w (.letter (σ x)))
    (ly : Rd.w N ⊗ Rd.w (.letter (σ y)) ⟶ Rd.w (.letter (σ y)))
    (sz : Rd.w (.letter (σ z)) ⊗ Rd.w N ⟶ Rd.w N ⊗ Rd.w (.letter (σ z)))
    (k : Rd.w (.letter (σ z)) ⊗ Rd.w (.letter (σ y)) ⟶ Rd.w (.letter (σ x)) ⊗ Rd.w (.letter (σ w)))
    (hx : Rd.G (act x) = (Rd.e _ _).hom ≫ lx) (hy : Rd.G (act y) = (Rd.e _ _).hom ≫ ly)
    (hs : Rd.G (pass z) = (Rd.e _ _).hom ≫ sz ≫ (Rd.e _ _).inv)
    (hc : Rd.G c = (wordTwo Rd σ w₁ z y hw₁).hom ≫ k ≫ (wordTwo Rd σ w₂ x w hw₂).inv)
    (hm : (_ ◁ ly) ≫ k = (α_ _ _ _).inv ≫ (sz ▷ _) ≫ (α_ _ _ _).hom ≫ (_ ◁ k) ≫ (α_ _ _ _).inv ≫ (lx ▷ _)) :
    c.1 * (RegularFibre.balL σ act w₁).1 =
      (RegularFibre.headActW σ act w₂).1 * (((1 : Mat F.dim N N) ⊗ₖ c.1) * (RegularFibre.passHeadW σ pass w₁).1) := by
  subst hw₁ hw₂
  have key : Rd.G (⟨c.1 * (RegularFibre.balL σ act [z, y]).1,
        F.comp_mem (RegularFibre.balL σ act [z, y]).2 c.2⟩ :
        F.homSpan (RegularFibre.insWord σ N [z, y]) (ofList σ [x, w])) =
      Rd.G ⟨(RegularFibre.headActW σ act [x, w]).1 * (((1 : Mat F.dim N N) ⊗ₖ c.1) *
          (RegularFibre.passHeadW σ pass [z, y]).1),
        F.comp_mem (F.comp_mem (RegularFibre.passHeadW σ pass [z, y]).2 (F.tensor_mem (F.one_mem _) c.2))
          (RegularFibre.headActW σ act [x, w]).2⟩ := by
    rw [Rd.G_comp (RegularFibre.balL σ act [z, y]) c]
    have h1 := Rd.G_comp (RegularFibre.passHeadW σ pass [z, y]) ⟨_, F.tensor_mem (F.one_mem N) c.2⟩
    have h2 := Rd.G_comp (⟨_, F.comp_mem (RegularFibre.passHeadW σ pass [z, y]).2
      (F.tensor_mem (F.one_mem N) c.2)⟩ : F.homSpan (RegularFibre.insWord σ N [z, y]) (.tensor N (ofList σ [x, w])))
      (RegularFibre.headActW σ act [x, w])
    rw [h2, h1, G_oneKron]
    erw [G_oneKron, G_passHead, G_headAct, G_headAct]
    rw [hc, hx, hy, hs]
    simp only [ofList, wordOne, wordTwo, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, MonoidalCategory.whiskerLeft_comp,
      MonoidalCategory.inv_hom_whiskerRight_assoc, comp_whiskerRight]
    repeat erw [Category.assoc]
    simp only [Iso.inv_hom_id_assoc, MonoidalCategory.whiskerLeft_inv_hom_assoc]
    congr 2
    exact passHead22_word (Rd.e (.letter (σ y)) .empty) (Rd.e (.letter (σ w)) .empty) Rd.e₀ ly lx sz k hm _
  exact congrArg Subtype.val (Palette.reading_G_injective Rd key)

/-- **A coupon from two letters to two carries the right action on its last input to the right action on its first
output after the exchange of the strand past its last output**, when its reading does so (Lemma 17.8, right
factor). -/
theorem passOut22 {N : Word L} (y z a b : Fin n) (w₁ w₂ : List (Fin n)) (hw₁ : w₁ = [a, b]) (hw₂ : w₂ = [y, z])
    (c : F.homSpan (ofList σ w₁) (ofList σ w₂))
    (act : ∀ w : Fin n, F.homSpan (.tensor (.letter (σ w)) N) (.letter (σ w)))
    (pass : ∀ w : Fin n, F.homSpan (.tensor (.letter (σ w)) N) (.tensor N (.letter (σ w))))
    (ry : Rd.w (.letter (σ y)) ⊗ Rd.w N ⟶ Rd.w (.letter (σ y)))
    (rb : Rd.w (.letter (σ b)) ⊗ Rd.w N ⟶ Rd.w (.letter (σ b)))
    (sz : Rd.w (.letter (σ z)) ⊗ Rd.w N ⟶ Rd.w N ⊗ Rd.w (.letter (σ z)))
    (k : Rd.w (.letter (σ a)) ⊗ Rd.w (.letter (σ b)) ⟶ Rd.w (.letter (σ y)) ⊗ Rd.w (.letter (σ z)))
    (hy : Rd.G (act y) = (Rd.e _ _).hom ≫ ry) (hb : Rd.G (act b) = (Rd.e _ _).hom ≫ rb)
    (hs : Rd.G (pass z) = (Rd.e _ _).hom ≫ sz ≫ (Rd.e _ _).inv)
    (hc : Rd.G c = (wordTwo Rd σ w₁ a b hw₁).hom ≫ k ≫ (wordTwo Rd σ w₂ y z hw₂).inv)
    (hm : (_ ◁ rb) ≫ k = (α_ _ _ _).inv ≫ (k ▷ _) ≫ (α_ _ _ _).hom ≫ (_ ◁ sz) ≫ (α_ _ _ _).inv ≫ (ry ▷ _)) :
    c.1 * (RegularFibre.tailActW σ act w₁).1 =
      (RegularFibre.passOutW σ act pass w₂).1 * (c.1 ⊗ₖ (1 : Mat F.dim N N)) := by
  subst hw₁ hw₂
  have key : Rd.G (⟨c.1 * (RegularFibre.tailActW σ act [a, b]).1,
        F.comp_mem (RegularFibre.tailActW σ act [a, b]).2 c.2⟩ :
        F.homSpan (.tensor (ofList σ [a, b]) N) (ofList σ [y, z])) =
      Rd.G ⟨(RegularFibre.passOutW σ act pass [y, z]).1 * (c.1 ⊗ₖ (1 : Mat F.dim N N)),
        F.comp_mem (F.tensor_mem c.2 (F.one_mem _)) (RegularFibre.passOutW σ act pass [y, z]).2⟩ := by
    rw [Rd.G_comp (RegularFibre.tailActW σ act [a, b]) c,
      Rd.G_comp ⟨_, F.tensor_mem c.2 (F.one_mem _)⟩ (RegularFibre.passOutW σ act pass [y, z]), G_kronOne]
    change Rd.G (RegularFibre.tailCons _ (RegularFibre.tailOne (act b))) ≫ _ =
      _ ≫ Rd.G (RegularFibre.homComp (RegularFibre.homComp _ _) (RegularFibre.balR σ act [y, z]))
    rw [G_tailCons, G_tailOne, RegularFibre.homComp, Rd.G_comp, RegularFibre.homComp, Rd.G_comp, G_balRCons]
    erw [G_oneKron, Rd.G_assoc, G_passT]
    rw [hc, hy, hb, hs]
    simp only [ofList, wordOne, wordTwo, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight]
    repeat erw [Category.assoc]
    simp only [Iso.inv_hom_id_assoc, MonoidalCategory.inv_hom_whiskerRight_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    congr 2
    exact passOut22_word (Rd.e (.letter (σ b)) .empty) (Rd.e (.letter (σ z)) .empty) Rd.e₀ _ _ rb ry sz k hm _
  exact congrArg Subtype.val (Palette.reading_G_injective Rd key)

end Coupon21

end SymPlGH.Evaluation.Ordinary.TypedRecord
