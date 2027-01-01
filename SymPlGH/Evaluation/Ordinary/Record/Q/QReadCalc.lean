module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QBitLawsB
public import SymPlGH.Evaluation.Ordinary.Record.GeneratedProductRead
public import SymPlGH.Evaluation.Ordinary.Record.GeneratedAdjoint

/-!
# The readings of the word actions and the module laws of coupons

Lemma 17.16 (`F'` is a dagger tensor functor with the tensor structure `J`),
Lemma 17.27.

At a generated reading the actions of a letter on the head or the last letter of a word read as the action whiskered
beside the rest of the word, between the tensor comparisons of the reading (`G_headAct`, `G_tailOne`, `G_tailCons`).
A generated map is determined by its reading, so the module identities of a coupon are the identities of its reading
between the readings of its words of one and two letters: for a coupon from one letter to two (`head_nat12`,
`tail_nat12`, and `mid_nat_adj12` for its adjoint), from two letters to one (`head_nat21`, `tail_nat21`) and from two
letters to none (`mid_nat20`, and its factorization `cap_factor12`). The adjoint of a coupon from one letter to two
between the unitors (`adj12`) and the contraction of a cup with a cap (`contract12`) read as the adjoint and the
contraction of the readings (`G_adj12`, `G_contract12`).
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

/-- The adjoint of the inverse tensorator is the tensorator. -/
alias adjoint_e_inv' := SymPlGH.Evaluation.Symmetric.GeneratedReading.adjoint_e_inv

/-- The adjoint of the inverse unit isomorphism is the unit isomorphism. -/
alias adjoint_e₀_inv' := SymPlGH.Evaluation.Symmetric.GeneratedReading.adjoint_e₀_inv

/-- The adjoint of the inverse right unitor is the right unitor. -/
theorem adjoint_rhoInv (X : Q) : d.adjoint (ρ_ X).inv = (ρ_ X).hom := by
  rw [← d.adjoint_rightUnitor, d.adjoint_adjoint]

/-- The inverse associator of words reads as the inverse associator between the tensor comparisons. -/
theorem G_assocInv (X Y Z : Word L) :
    Rd.G (RegularFibre.assocInv (F := F) X Y Z) = (Rd.e X (.tensor Y Z)).hom ≫ (Rd.w X ◁ (Rd.e Y Z).hom) ≫
      (α_ _ _ _).inv ≫ ((Rd.e X Y).inv ▷ Rd.w Z) ≫ (Rd.e (.tensor X Y) Z).inv := by
  have h := Rd.G_adjoint (⟨ofEquiv (Equiv.prodAssoc (Index F.dim X) (Index F.dim Y) (Index F.dim Z)),
    F.read_mem (.assoc X Y Z)⟩ : F.homSpan (.tensor (.tensor X Y) Z) (.tensor X (.tensor Y Z)))
  refine h.trans ?_
  rw [Rd.G_assoc]
  simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_associator, Rd.e_unitary,
    adjoint_e_inv', Category.assoc]

/-- The identity beside a map reads as the identity whiskered beside its reading. -/
theorem G_oneKron (X : Word L) {Y Y' : Word L} (f : F.homSpan Y Y') :
    Rd.G ⟨(1 : Mat F.dim X X) ⊗ₖ f.1, F.tensor_mem (F.one_mem X) f.2⟩ =
      (Rd.e X Y).hom ≫ (Rd.w X ◁ Rd.G f) ≫ (Rd.e X Y').inv := by
  rw [Rd.G_tensor ⟨1, F.one_mem X⟩ f, Rd.G_one, id_tensorHom]

/-- A map beside the identity reads as its reading whiskered beside the identity. -/
theorem G_kronOne {X X' : Word L} (f : F.homSpan X X') (Y : Word L) :
    Rd.G ⟨f.1 ⊗ₖ (1 : Mat F.dim Y Y), F.tensor_mem f.2 (F.one_mem Y)⟩ =
      (Rd.e X Y).hom ≫ (Rd.G f ▷ Rd.w Y) ≫ (Rd.e X' Y).inv := by
  rw [Rd.G_tensor f ⟨1, F.one_mem Y⟩, Rd.G_one, tensorHom_id]

/-- **The action on the head of a word reads as the action beside the rest of the word.** -/
theorem G_headAct {N Y : Word L} (μ : F.homSpan (.tensor N Y) Y) (W : Word L) :
    Rd.G (RegularFibre.headAct μ W) = (Rd.e N (.tensor Y W)).hom ≫ (Rd.w N ◁ (Rd.e Y W).hom) ≫
      (α_ _ _ _).inv ≫ (((Rd.e N Y).inv ≫ Rd.G μ) ▷ Rd.w W) ≫ (Rd.e Y W).inv := by
  have h := Rd.G_comp (RegularFibre.assocInv (F := F) N Y W) ⟨_, F.tensor_mem μ.2 (F.one_mem W)⟩
  refine h.trans ?_
  rw [G_assocInv, G_kronOne]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, comp_whiskerRight]



/-- The inverse right unitor of a word reads as the inverse right unitor between the comparisons. -/
theorem G_unitRInv (X : Word L) :
    Rd.G (RegularFibre.unitRInv (F := F) X) = (ρ_ (Rd.w X)).inv ≫ (Rd.w X ◁ Rd.e₀.inv) ≫ (Rd.e X .empty).inv := by
  have h := Rd.G_adjoint (⟨ofEquiv (Equiv.prodUnique (Index F.dim X) Unit), F.read_mem (.unitR X)⟩ :
    F.homSpan (.tensor X .empty) X)
  refine h.trans ?_
  rw [Rd.G_unitR]
  simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_rightUnitor, Rd.e_unitary, Rd.e₀_unitary,
    Category.assoc]

/-- **The action on the only letter of a word of one letter reads as the action before the unitor.** -/
theorem G_tailOne {N Y : Word L} (ν : F.homSpan (.tensor Y N) Y) :
    Rd.G (RegularFibre.tailOne ν) = (Rd.e (.tensor Y .empty) N).hom ≫
      (((Rd.e Y .empty).hom ≫ (Rd.w Y ◁ Rd.e₀.hom) ≫ (ρ_ (Rd.w Y)).hom) ▷ Rd.w N) ≫ (Rd.e Y N).inv ≫ Rd.G ν ≫
        (ρ_ (Rd.w Y)).inv ≫ (Rd.w Y ◁ Rd.e₀.inv) ≫ (Rd.e Y .empty).inv := by
  have h1 := Rd.G_comp (⟨_, F.tensor_mem (F.read_mem (.unitR Y)) (F.one_mem N)⟩ :
    F.homSpan (.tensor (.tensor Y .empty) N) (.tensor Y N)) ν
  have h2 := Rd.G_comp (⟨_, F.comp_mem (F.tensor_mem (F.read_mem (.unitR Y)) (F.one_mem N)) ν.2⟩ :
    F.homSpan (.tensor (.tensor Y .empty) N) Y) (RegularFibre.unitRInv (F := F) Y)
  refine h2.trans ?_
  erw [h1, G_unitRInv]
  have h3 := Rd.G_tensor (⟨_, F.read_mem (.unitR Y)⟩ : F.homSpan (.tensor Y .empty) Y) ⟨1, F.one_mem N⟩
  erw [h3, Rd.G_one, Rd.G_unitR, tensorHom_id]
  simp only [Category.assoc]

/-- **The action on the last letter of a longer word reads as the action beside the first letter.** -/
theorem G_tailCons {N W : Word L} (X : Word L) (ν : F.homSpan (.tensor W N) W) :
    Rd.G (RegularFibre.tailCons X ν) = (Rd.e (.tensor X W) N).hom ≫ ((Rd.e X W).hom ▷ Rd.w N) ≫
      (α_ _ _ _).hom ≫ (Rd.w X ◁ ((Rd.e W N).inv ≫ Rd.G ν)) ≫ (Rd.e X W).inv := by
  have h := Rd.G_comp (⟨_, F.read_mem (.assoc X W N)⟩ : F.homSpan (.tensor (.tensor X W) N) (.tensor X (.tensor W N)))
    ⟨_, F.tensor_mem (F.one_mem X) ν.2⟩
  refine h.trans ?_
  erw [Rd.G_assoc, G_oneKron]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, MonoidalCategory.whiskerLeft_comp]

section Coherence

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- An action after the reading of the word of one letter is the action after the unitor. -/
theorem act_one_conj {n a U V : C} (E : U ≅ a ⊗ V) (z : V ≅ 𝟙_ C) (l : n ⊗ a ⟶ a) :
    (n ◁ E.hom) ≫ (α_ _ _ _).inv ≫ (l ▷ V) ≫ (a ◁ z.hom) ≫ (ρ_ a).hom =
      (n ◁ (E.hom ≫ (a ◁ z.hom) ≫ (ρ_ a).hom)) ≫ l := by
  have h1 : (l ▷ V) ≫ (a ◁ z.hom) ≫ (ρ_ a).hom = ((n ⊗ a) ◁ z.hom) ≫ (ρ_ (n ⊗ a)).hom ≫ l := by
    rw [← whisker_exchange_assoc, rightUnitor_naturality]
  rw [h1]
  monoidal

/-- **A coupon from one letter to two carrying a left action to the action on its first output**, moved through
the readings of the words of one and two letters. -/
theorem head12_conj {n ax az ay Ux Uy V : C} (Ex : Ux ≅ ax ⊗ V) (Ey : Uy ≅ ay ⊗ V) (z : V ≅ 𝟙_ C)
    (lx : n ⊗ ax ⟶ ax) (lz : n ⊗ az ⟶ az) (g : ax ⟶ az ⊗ ay)
    (hm : (n ◁ g) ≫ (α_ _ _ _).inv ≫ (lz ▷ ay) = lx ≫ g) :
    (n ◁ Ex.hom) ≫ (α_ _ _ _).inv ≫ (lx ▷ V) ≫ (ax ◁ z.hom) ≫ (ρ_ ax).hom ≫ g ≫ (az ◁ (ρ_ ay).inv) ≫
        (az ◁ ay ◁ z.inv) ≫ (az ◁ Ey.inv) =
      (n ◁ Ex.hom) ≫ (n ◁ ax ◁ z.hom) ≫ (n ◁ (ρ_ ax).hom) ≫ (n ◁ g) ≫ (n ◁ az ◁ (ρ_ ay).inv) ≫
        (n ◁ az ◁ ay ◁ z.inv) ≫ (n ◁ az ◁ Ey.inv) ≫ (α_ _ _ _).inv ≫ (lz ▷ Uy) := by
  have h2 : (α_ n az ay).inv ≫ (lz ▷ ay) ≫ (az ◁ ((ρ_ ay).inv ≫ (ay ◁ z.inv) ≫ Ey.inv)) =
      (n ◁ az ◁ ((ρ_ ay).inv ≫ (ay ◁ z.inv) ≫ Ey.inv)) ≫ (α_ n az Uy).inv ≫ (lz ▷ Uy) := by
    rw [← whisker_exchange, associator_inv_naturality_right_assoc]
  calc _ = (n ◁ (Ex.hom ≫ (ax ◁ z.hom) ≫ (ρ_ ax).hom)) ≫ lx ≫ g ≫
        (az ◁ ((ρ_ ay).inv ≫ (ay ◁ z.inv) ≫ Ey.inv)) := by
        rw [reassoc_of% (act_one_conj Ex z lx)]; simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = (n ◁ (Ex.hom ≫ (ax ◁ z.hom) ≫ (ρ_ ax).hom)) ≫ (n ◁ g) ≫ (α_ n az ay).inv ≫ (lz ▷ ay) ≫
        (az ◁ ((ρ_ ay).inv ≫ (ay ◁ z.inv) ≫ Ey.inv)) := by rw [← reassoc_of% hm]
    _ = (n ◁ (Ex.hom ≫ (ax ◁ z.hom) ≫ (ρ_ ax).hom)) ≫ (n ◁ g) ≫
        (n ◁ az ◁ ((ρ_ ay).inv ≫ (ay ◁ z.inv) ≫ Ey.inv)) ≫ (α_ n az Uy).inv ≫ (lz ▷ Uy) := by rw [h2]
    _ = _ := by simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- **A coupon from one letter to two carrying a right action to the action on its last output**, moved through an
isomorphism of the last output. -/
theorem tail12_conj {n ax az ay Ux Uy : C} (φx : Ux ≅ ax) (φy : Uy ≅ ay) (rx : ax ⊗ n ⟶ ax) (ry : ay ⊗ n ⟶ ay)
    (g : ax ⟶ az ⊗ ay) (hm : (g ▷ n) ≫ (α_ _ _ _).hom ≫ (az ◁ ry) = rx ≫ g) :
    (φx.hom ▷ n) ≫ rx ≫ g ≫ (az ◁ φy.inv) =
      (φx.hom ▷ n) ≫ (g ▷ n) ≫ ((az ◁ φy.inv) ▷ n) ≫ (α_ _ _ _).hom ≫ (az ◁ (φy.hom ▷ n)) ≫ (az ◁ ry) ≫
        (az ◁ φy.inv) := by
  rw [associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, ← comp_whiskerRight,
    φy.inv_hom_id, id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp, reassoc_of% hm]

/-- **An adjoint coupon from two letters to one balanced on its inputs**, moved through the reading of the word of one
letter. -/
theorem mid12_conj {n ax az ay Uy V : C} (Ey : Uy ≅ ay ⊗ V) (z : V ≅ 𝟙_ C) (rz : az ⊗ n ⟶ az)
    (ly : n ⊗ ay ⟶ ay) (ga : az ⊗ ay ⟶ ax) (hm : (α_ _ _ _).inv ≫ (rz ▷ ay) ≫ ga = (az ◁ ly) ≫ ga) :
    (α_ _ _ _).inv ≫ (rz ▷ Uy) ≫ (az ◁ Ey.hom) ≫ (az ◁ ay ◁ z.hom) ≫ (az ◁ (ρ_ ay).hom) ≫ ga =
      (az ◁ n ◁ Ey.hom) ≫ (az ◁ (α_ _ _ _).inv) ≫ (az ◁ ly ▷ V) ≫ (az ◁ ay ◁ z.hom) ≫ (az ◁ (ρ_ ay).hom) ≫ ga := by
  have hr := congrArg (fun f => (az ◁ f) ≫ ga) (act_one_conj Ey z ly)
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc] at hr
  rw [hr]
  calc _ = (α_ _ _ _).inv ≫ (rz ▷ Uy) ≫ (az ◁ (Ey.hom ≫ (ay ◁ z.hom) ≫ (ρ_ ay).hom)) ≫ ga := by
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = (α_ _ _ _).inv ≫ ((az ⊗ n) ◁ (Ey.hom ≫ (ay ◁ z.hom) ≫ (ρ_ ay).hom)) ≫ (rz ▷ ay) ≫ ga := by
        rw [← whisker_exchange_assoc]
    _ = (az ◁ n ◁ (Ey.hom ≫ (ay ◁ z.hom) ≫ (ρ_ ay).hom)) ≫ (α_ _ _ _).inv ≫ (rz ▷ ay) ≫ ga := by
        rw [associator_inv_naturality_right_assoc]
    _ = _ := by rw [hm]; simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- An isomorphism and its inverse beside two identities cancel. -/
theorem whiskerLeft₂_inv_hom_assoc {X Y A B Z : C} (f : A ≅ B) (h : X ⊗ (Y ⊗ B) ⟶ Z) :
    (X ◁ Y ◁ f.inv) ≫ (X ◁ Y ◁ f.hom) ≫ h = h := by
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id,
    MonoidalCategory.whiskerLeft_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- An inverse isomorphism in the middle factor cancels its isomorphism across the associator. -/
theorem whiskerMid_inv_hom_assoc {X Y W Z V : C} (f : Y ≅ W) (h : X ⊗ (W ⊗ Z) ⟶ V) :
    ((X ◁ f.inv) ▷ Z) ≫ (α_ X Y Z).hom ≫ (X ◁ (f.hom ▷ Z)) ≫ h = (α_ X W Z).hom ≫ h := by
  rw [associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, ← comp_whiskerRight,
    Iso.inv_hom_id, id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- The reading of a word of one letter and its inverse in the middle factor cancel across the associator. -/
theorem whiskerMid_word_assoc {X x' U V Z T : C} (E : U ≅ x' ⊗ V) (z : V ≅ 𝟙_ C) (h : X ⊗ (x' ⊗ Z) ⟶ T) :
    ((X ◁ (ρ_ x').inv) ▷ Z) ≫ ((X ◁ x' ◁ z.inv) ▷ Z) ≫ ((X ◁ E.inv) ▷ Z) ≫ (α_ X U Z).hom ≫
        (X ◁ E.hom ▷ Z) ≫ (X ◁ (x' ◁ z.hom) ▷ Z) ≫ (X ◁ (ρ_ x').hom ▷ Z) ≫ h = (α_ X x' Z).hom ≫ h := by
  have := whiskerMid_inv_hom_assoc (E ≪≫ whiskerLeftIso _ z ≪≫ ρ_ _) h (X := X) (Z := Z)
  simp only [Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, comp_whiskerRight,
    MonoidalCategory.whiskerLeft_comp, Category.assoc] at this
  exact this

/-- An isomorphism and its inverse beside an identity on each side cancel. -/
theorem whiskerLR_inv_hom_assoc {X A B Z T : C} (f : A ≅ B) (h : (X ⊗ B) ⊗ Z ⟶ T) :
    ((X ◁ f.inv) ▷ Z) ≫ ((X ◁ f.hom) ▷ Z) ≫ h = h := by
  rw [← comp_whiskerRight_assoc, ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id,
    MonoidalCategory.whiskerLeft_id, id_whiskerRight, Category.id_comp]

/-- An isomorphism and its inverse beside three identities cancel. -/
theorem whiskerLeft₃_inv_hom_assoc {X Y W A B T : C} (f : A ≅ B) (h : X ⊗ (Y ⊗ (W ⊗ B)) ⟶ T) :
    (X ◁ Y ◁ W ◁ f.inv) ≫ (X ◁ Y ◁ W ◁ f.hom) ≫ h = h := by
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp,
    ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
    MonoidalCategory.whiskerLeft_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- An action after a map followed by the inverse reading of the word of one letter. -/
theorem act_one_conj_inv {n a V : C} (z : V ≅ 𝟙_ C) (l : n ⊗ a ⟶ a) :
    l ≫ (ρ_ a).inv ≫ (a ◁ z.inv) = (n ◁ (ρ_ a).inv) ≫ (n ◁ a ◁ z.inv) ≫ (α_ _ _ _).inv ≫ (l ▷ V) := by
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange]
  monoidal

/-- **A coupon from two letters to one carrying a left action to the action on its output**, moved through the
readings of the words. -/
theorem head21_conj {n ax az ay Uy V T : C} (Ey : Uy ≅ ay ⊗ V) (z : V ≅ 𝟙_ C) (lz : n ⊗ az ⟶ az)
    (lx : n ⊗ ax ⟶ ax) (k : az ⊗ ay ⟶ ax) (hm : (α_ _ _ _).inv ≫ (lz ▷ ay) ≫ k = (n ◁ k) ≫ lx)
    (t : ax ⊗ V ⟶ T) :
    (α_ _ _ _).inv ≫ (lz ▷ Uy) ≫ (az ◁ Ey.hom) ≫ (az ◁ ay ◁ z.hom) ≫ (az ◁ (ρ_ ay).hom) ≫ k ≫
        (ρ_ ax).inv ≫ (ax ◁ z.inv) ≫ t =
      (n ◁ az ◁ Ey.hom) ≫ (n ◁ az ◁ ay ◁ z.hom) ≫ (n ◁ az ◁ (ρ_ ay).hom) ≫ (n ◁ k) ≫
        (n ◁ (ρ_ ax).inv) ≫ (n ◁ ax ◁ z.inv) ≫ (α_ _ _ _).inv ≫ (lx ▷ V) ≫ t := by
  have h1 : (α_ n az Uy).inv ≫ (lz ▷ Uy) ≫ (az ◁ (Ey.hom ≫ (ay ◁ z.hom) ≫ (ρ_ ay).hom)) =
      (n ◁ az ◁ (Ey.hom ≫ (ay ◁ z.hom) ≫ (ρ_ ay).hom)) ≫ (α_ n az ay).inv ≫ (lz ▷ ay) := by
    rw [← whisker_exchange, associator_inv_naturality_right_assoc]
  calc _ = ((α_ n az Uy).inv ≫ (lz ▷ Uy) ≫ (az ◁ (Ey.hom ≫ (ay ◁ z.hom) ≫ (ρ_ ay).hom))) ≫ k ≫
        (ρ_ ax).inv ≫ (ax ◁ z.inv) ≫ t := by simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = (n ◁ az ◁ (Ey.hom ≫ (ay ◁ z.hom) ≫ (ρ_ ay).hom)) ≫ (n ◁ k) ≫ (lx ≫ (ρ_ ax).inv ≫ (ax ◁ z.inv)) ≫ t := by
        rw [h1]; simp only [Category.assoc]; rw [reassoc_of% hm]
    _ = _ := by rw [act_one_conj_inv]; simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- **A coupon from two letters to one carrying a right action to the action on its output**, moved through the
reading of the word of its last input. -/
theorem tail21_conj {n ax az ay Uy V T : C} (Ey : Uy ≅ ay ⊗ V) (z : V ≅ 𝟙_ C) (ry : ay ⊗ n ⟶ ay)
    (rx : ax ⊗ n ⟶ ax) (k : az ⊗ ay ⟶ ax) (hm : (α_ _ _ _).hom ≫ (az ◁ ry) ≫ k = (k ▷ n) ≫ rx) (t : ax ⟶ T) :
    (α_ _ _ _).hom ≫ (az ◁ Ey.hom ▷ n) ≫ (az ◁ (ay ◁ z.hom) ▷ n) ≫ (az ◁ (ρ_ ay).hom ▷ n) ≫ (az ◁ ry) ≫ k ≫ t =
      ((az ◁ Ey.hom) ▷ n) ≫ ((az ◁ ay ◁ z.hom) ▷ n) ≫ ((az ◁ (ρ_ ay).hom) ▷ n) ≫ (k ▷ n) ≫ rx ≫ t := by
  have h : (α_ az Uy n).hom ≫ (az ◁ ((Ey.hom ≫ (ay ◁ z.hom) ≫ (ρ_ ay).hom) ▷ n)) =
      ((az ◁ (Ey.hom ≫ (ay ◁ z.hom) ≫ (ρ_ ay).hom)) ▷ n) ≫ (α_ az ay n).hom :=
    (associator_naturality_middle _ _ _).symm
  calc _ = ((α_ az Uy n).hom ≫ (az ◁ ((Ey.hom ≫ (ay ◁ z.hom) ≫ (ρ_ ay).hom) ▷ n))) ≫ (az ◁ ry) ≫ k ≫ t := by
        simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = ((az ◁ (Ey.hom ≫ (ay ◁ z.hom) ≫ (ρ_ ay).hom)) ▷ n) ≫ (k ▷ n) ≫ rx ≫ t := by
        rw [h, Category.assoc, reassoc_of% hm]
    _ = _ := by simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]

end Coherence

section Coupon12

variable {n : ℕ} (σ : Fin n → L)

/-- **A coupon from one letter to two is a map of left modules** when its reading carries the action on its input
to the action on its first output. -/
theorem head_nat12 {N : Word L} (x z y : Fin n) (w₁ w₂ : List (Fin n)) (hw₁ : w₁ = [x]) (hw₂ : w₂ = [z, y])
    (c : F.homSpan (ofList σ w₁) (ofList σ w₂))
    (act : ∀ w : Fin n, F.homSpan (.tensor N (.letter (σ w))) (.letter (σ w)))
    (lx : Rd.w N ⊗ Rd.w (.letter (σ x)) ⟶ Rd.w (.letter (σ x)))
    (lz : Rd.w N ⊗ Rd.w (.letter (σ z)) ⟶ Rd.w (.letter (σ z)))
    (g : Rd.w (.letter (σ x)) ⟶ Rd.w (.letter (σ z)) ⊗ Rd.w (.letter (σ y)))
    (hx : Rd.G (act x) = (Rd.e _ _).hom ≫ lx) (hz : Rd.G (act z) = (Rd.e _ _).hom ≫ lz)
    (hc : Rd.G c = (wordOne Rd σ w₁ x hw₁).hom ≫ g ≫ (wordTwo Rd σ w₂ z y hw₂).inv)
    (hm : (Rd.w N ◁ g) ≫ (α_ _ _ _).inv ≫ (lz ▷ Rd.w (.letter (σ y))) = lx ≫ g) :
    c.1 * (RegularFibre.headActW σ act w₁).1 =
      (RegularFibre.headActW σ act w₂).1 * ((1 : Mat F.dim N N) ⊗ₖ c.1) := by
  subst hw₁ hw₂
  have key : Rd.G (⟨c.1 * (RegularFibre.headActW σ act [x]).1,
        F.comp_mem (RegularFibre.headActW σ act [x]).2 c.2⟩ :
        F.homSpan (.tensor N (ofList σ [x])) (ofList σ [z, y])) =
      Rd.G ⟨(RegularFibre.headActW σ act [z, y]).1 * ((1 : Mat F.dim N N) ⊗ₖ c.1),
        F.comp_mem (F.tensor_mem (F.one_mem _) c.2) (RegularFibre.headActW σ act [z, y]).2⟩ := by
    rw [Rd.G_comp (RegularFibre.headActW σ act [x]) c,
      Rd.G_comp ⟨_, F.tensor_mem (F.one_mem _) c.2⟩ (RegularFibre.headActW σ act [z, y]), G_oneKron]
    change Rd.G (RegularFibre.headAct (act x) _) ≫ _ = _ ≫ Rd.G (RegularFibre.headAct (act z) _)
    rw [G_headAct, G_headAct, hc, hx, hz]
    simp only [ofList, wordOne, wordTwo, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
      Category.assoc, Iso.inv_hom_id_assoc, MonoidalCategory.whiskerLeft_comp,
      MonoidalCategory.whiskerLeft_inv_hom_assoc]
    congr 1
    have h := head12_conj (Rd.e (.letter (σ x)) .empty) (Rd.e (.letter (σ y)) .empty) Rd.e₀ lx lz g hm =≫
      (Rd.e (.letter (σ z)) (.tensor (.letter (σ y)) .empty)).inv
    simp only [Category.assoc] at h
    exact h
  exact congrArg Subtype.val (Palette.reading_G_injective Rd key)

/-- **A coupon from one letter to two is a map of right modules** when its reading carries the action on its input
to the action on its last output. -/
theorem tail_nat12 {N : Word L} (x z y : Fin n) (w₁ w₂ : List (Fin n)) (hw₁ : w₁ = [x]) (hw₂ : w₂ = [z, y])
    (c : F.homSpan (ofList σ w₁) (ofList σ w₂))
    (act : ∀ w : Fin n, F.homSpan (.tensor (.letter (σ w)) N) (.letter (σ w)))
    (rx : Rd.w (.letter (σ x)) ⊗ Rd.w N ⟶ Rd.w (.letter (σ x)))
    (ry : Rd.w (.letter (σ y)) ⊗ Rd.w N ⟶ Rd.w (.letter (σ y)))
    (g : Rd.w (.letter (σ x)) ⟶ Rd.w (.letter (σ z)) ⊗ Rd.w (.letter (σ y)))
    (hx : Rd.G (act x) = (Rd.e _ _).hom ≫ rx) (hy : Rd.G (act y) = (Rd.e _ _).hom ≫ ry)
    (hc : Rd.G c = (wordOne Rd σ w₁ x hw₁).hom ≫ g ≫ (wordTwo Rd σ w₂ z y hw₂).inv)
    (hm : (g ▷ Rd.w N) ≫ (α_ _ _ _).hom ≫ (Rd.w (.letter (σ z)) ◁ ry) = rx ≫ g) :
    c.1 * (RegularFibre.tailActW σ act w₁).1 =
      (RegularFibre.tailActW σ act w₂).1 * (c.1 ⊗ₖ (1 : Mat F.dim N N)) := by
  subst hw₁ hw₂
  have key : Rd.G (⟨c.1 * (RegularFibre.tailActW σ act [x]).1,
        F.comp_mem (RegularFibre.tailActW σ act [x]).2 c.2⟩ :
        F.homSpan (.tensor (ofList σ [x]) N) (ofList σ [z, y])) =
      Rd.G ⟨(RegularFibre.tailActW σ act [z, y]).1 * (c.1 ⊗ₖ (1 : Mat F.dim N N)),
        F.comp_mem (F.tensor_mem c.2 (F.one_mem _)) (RegularFibre.tailActW σ act [z, y]).2⟩ := by
    rw [Rd.G_comp (RegularFibre.tailActW σ act [x]) c,
      Rd.G_comp ⟨_, F.tensor_mem c.2 (F.one_mem _)⟩ (RegularFibre.tailActW σ act [z, y]), G_kronOne]
    change Rd.G (RegularFibre.tailOne (act x)) ≫ _ = _ ≫ Rd.G (RegularFibre.tailCons _ (RegularFibre.tailOne (act y)))
    rw [G_tailCons, G_tailOne, G_tailOne, hc, hx, hy]
    simp only [ofList, wordOne, wordTwo, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
      Category.assoc, Iso.inv_hom_id_assoc, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight,
      MonoidalCategory.whiskerLeft_inv_hom_assoc, MonoidalCategory.inv_hom_whiskerRight_assoc]
    have h := (Rd.e (ofList σ [x]) N).hom ≫=
      tail12_conj (Rd.e (.letter (σ x)) .empty ≪≫ whiskerLeftIso _ Rd.e₀ ≪≫ ρ_ _)
        (Rd.e (.letter (σ y)) .empty ≪≫ whiskerLeftIso _ Rd.e₀ ≪≫ ρ_ _) rx ry g hm =≫
        (Rd.e (.letter (σ z)) (ofList σ [y])).inv
    simp only [Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
      comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc] at h
    exact h
  exact congrArg Subtype.val (Palette.reading_G_injective Rd key)

/-- **An adjoint coupon from two letters to one is balanced on its inputs** when its reading is balanced for the right
action on its first input and the left action on its last input. -/
theorem mid_nat_adj12 {N : Word L} (x z y : Fin n) (w₁ w₂ : List (Fin n)) (hw₁ : w₁ = [x]) (hw₂ : w₂ = [z, y])
    (c : F.homSpan (ofList σ w₁) (ofList σ w₂))
    (actL : ∀ w : Fin n, F.homSpan (.tensor N (.letter (σ w))) (.letter (σ w)))
    (actR : ∀ w : Fin n, F.homSpan (.tensor (.letter (σ w)) N) (.letter (σ w)))
    (rz : Rd.w (.letter (σ z)) ⊗ Rd.w N ⟶ Rd.w (.letter (σ z)))
    (ly : Rd.w N ⊗ Rd.w (.letter (σ y)) ⟶ Rd.w (.letter (σ y)))
    (g : Rd.w (.letter (σ x)) ⟶ Rd.w (.letter (σ z)) ⊗ Rd.w (.letter (σ y)))
    (hz : Rd.G (actR z) = (Rd.e _ _).hom ≫ rz) (hy : Rd.G (actL y) = (Rd.e _ _).hom ≫ ly)
    (hc : Rd.G c = (wordOne Rd σ w₁ x hw₁).hom ≫ g ≫ (wordTwo Rd σ w₂ z y hw₂).inv)
    (hm : (α_ _ _ _).inv ≫ (rz ▷ Rd.w (.letter (σ y))) ≫ d.adjoint g = (Rd.w (.letter (σ z)) ◁ ly) ≫ d.adjoint g) :
    c.1ᴴ * (RegularFibre.balR σ actR w₂).1 = c.1ᴴ * (RegularFibre.balL σ actL w₂).1 := by
  subst hw₁ hw₂
  have key : Rd.G (⟨c.1ᴴ * (RegularFibre.balR σ actR [z, y]).1,
        F.comp_mem (RegularFibre.balR σ actR [z, y]).2 (F.adjoint_mem c.2)⟩ :
        F.homSpan (RegularFibre.insWord σ N [z, y]) (ofList σ [x])) =
      Rd.G ⟨c.1ᴴ * (RegularFibre.balL σ actL [z, y]).1,
        F.comp_mem (RegularFibre.balL σ actL [z, y]).2 (F.adjoint_mem c.2)⟩ := by
    rw [Rd.G_comp (RegularFibre.balR σ actR [z, y]) ⟨_, F.adjoint_mem c.2⟩,
      Rd.G_comp (RegularFibre.balL σ actL [z, y]) ⟨_, F.adjoint_mem c.2⟩, Rd.G_adjoint]
    have hRr : Rd.G (RegularFibre.balR σ actR [z, y]) = Rd.G (RegularFibre.assocInv (F := F) (.letter (σ z))
        N (ofList σ [y])) ≫ Rd.G ⟨_, F.tensor_mem (actR z).2 (F.one_mem (ofList σ [y]))⟩ :=
      Rd.G_comp (RegularFibre.assocInv (F := F) _ _ _) ⟨_, F.tensor_mem (actR z).2 (F.one_mem _)⟩
    have hLr : Rd.G (RegularFibre.balL σ actL [z, y]) = Rd.G ⟨_, F.tensor_mem (F.one_mem (.letter (σ z)))
        (RegularFibre.headAct (actL y) (ofList σ [])).2⟩ := rfl
    rw [hRr, hLr, G_oneKron, G_kronOne, G_assocInv, G_headAct, hc, hz, hy]
    simp only [ofList, RegularFibre.insWord, wordOne, wordTwo, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom,
      whiskerLeftIso_inv, d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_rightUnitor,
      Rd.e_unitary, Rd.e₀_unitary, adjoint_e_inv', adjoint_e₀_inv', adjoint_rhoInv, Category.assoc,
      Iso.inv_hom_id_assoc, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight,
      MonoidalCategory.inv_hom_whiskerRight_assoc, MonoidalCategory.whiskerLeft_inv_hom_assoc]
    rw [reassoc_of% (mid12_conj (Rd.e (.letter (σ y)) .empty) Rd.e₀ rz ly (d.adjoint g) hm)]
  exact congrArg Subtype.val (Palette.reading_G_injective Rd key)

/-- **The adjoint of a coupon from one letter to two reads as the adjoint of its reading.** -/
theorem G_adj12 [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)] (w₁ w₂ : List (Fin n)) (x z y : Fin n) (hw₁ : w₁ = [x])
    (hw₂ : w₂ = [z, y])
    (c : F.homSpan (ofList σ w₁) (ofList σ w₂))
    (g : Rd.w (.letter (σ x)) ⟶ Rd.w (.letter (σ z)) ⊗ Rd.w (.letter (σ y)))
    (hc : Rd.G c = (wordOne Rd σ w₁ x hw₁).hom ≫ g ≫ (wordTwo Rd σ w₂ z y hw₂).inv) :
    Rd.G (adj12 σ w₁ w₂ x z y hw₁ hw₂ c) = (Rd.e _ _).hom ≫ d.adjoint g := by
  subst hw₁ hw₂
  have h1 := Rd.G_comp (⟨(1 : Mat F.dim (.letter (σ z)) (.letter (σ z))) ⊗ₖ (oneRead σ y).1ᴴ,
      F.tensor_mem (F.one_mem _) (F.adjoint_mem (oneRead σ y).2)⟩ :
      F.homSpan (.tensor (.letter (σ z)) (.letter (σ y))) (ofList σ [z, y])) ⟨c.1ᴴ, F.adjoint_mem c.2⟩
  have h2 := Rd.G_comp (⟨c.1ᴴ * ((1 : Mat F.dim (.letter (σ z)) (.letter (σ z))) ⊗ₖ (oneRead σ y).1ᴴ),
      F.comp_mem (F.tensor_mem (F.one_mem _) (F.adjoint_mem (oneRead σ y).2)) (F.adjoint_mem c.2)⟩ :
      F.homSpan (.tensor (.letter (σ z)) (.letter (σ y))) (ofList σ [x])) (oneRead σ x)
  have ht := Rd.G_tensor (⟨1, F.one_mem _⟩ : F.homSpan (.letter (σ z)) (.letter (σ z)))
    (⟨(oneRead σ y).1ᴴ, F.adjoint_mem (oneRead σ y).2⟩ : F.homSpan (.letter (σ y)) (ofList σ [y]))
  have ha := Rd.G_adjoint c
  have hr := Rd.G_adjoint (oneRead σ y)
  rw [Rd.G_one, hr, G_oneRead, adjoint_wordOne_hom] at ht
  rw [hc, d.adjoint_comp, d.adjoint_comp, adjoint_wordTwo_inv, adjoint_wordOne_hom] at ha
  change Rd.G ⟨_, _⟩ = _
  erw [h2, h1, ht, ha, G_oneRead]
  simp only [wordTwo, Iso.trans_hom, whiskerLeftIso_hom, Category.assoc, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id, Category.comp_id]
  rw [id_tensorHom, ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
    Category.id_comp]

/-- **The contraction of a cup with a cap reads as the contraction of their readings.** -/
theorem G_contract12 [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)] (w₁ w₂ w₃ w₄ : List (Fin n)) (a x x' : Fin n)
    (h₁ : w₁ = [a]) (h₂ : w₂ = [x, x']) (h₃ : w₃ = [x', x]) (h₄ : w₄ = [])
    (cup : F.homSpan (ofList σ w₁) (ofList σ w₂)) (cap : F.homSpan (ofList σ w₃) (ofList σ w₄))
    (g : Rd.w (.letter (σ a)) ⟶ Rd.w (.letter (σ x)) ⊗ Rd.w (.letter (σ x')))
    (k : Rd.w (.letter (σ x')) ⊗ Rd.w (.letter (σ x)) ⟶ 𝟙_ Q)
    (hcup : Rd.G cup = (wordOne Rd σ w₁ a h₁).hom ≫ g ≫ (wordTwo Rd σ w₂ x x' h₂).inv)
    (hcap : Rd.G cap = (wordTwo Rd σ w₃ x' x h₃).hom ≫ k ≫ (wordZero Rd σ w₄ h₄).inv) :
    Rd.G (contract12 σ w₁ w₂ w₃ w₄ a x x' h₁ h₂ h₃ h₄ cup cap) =
      (Rd.e _ _).hom ≫ (g ▷ _) ≫ (α_ _ _ _).hom ≫ (_ ◁ k) ≫ (ρ_ _).hom := by
  subst h₁ h₂ h₃ h₄
  simp only [contract12, Rd.G_comp]
  have hr1 := Rd.G_adjoint (oneRead σ a)
  have hr2 := Rd.G_adjoint (oneRead σ x)
  rw [G_oneRead, adjoint_wordOne_hom] at hr1 hr2
  have hp1 := G_kronOne Rd (⟨_, F.adjoint_mem (oneRead σ a).2⟩ : F.homSpan (.letter (σ a)) (ofList σ [a]))
    (.letter (σ x))
  have hp4 := G_oneKron Rd (.letter (σ x)) (⟨_, F.tensor_mem (oneRead σ x').2 (F.one_mem (.letter (σ x)))⟩ :
    F.homSpan (.tensor (ofList σ [x']) (.letter (σ x))) (.tensor (.letter (σ x')) (.letter (σ x))))
  have hp4' := G_kronOne Rd (oneRead σ x') (.letter (σ x))
  have hp5 := G_oneKron Rd (.letter (σ x)) (⟨_, F.tensor_mem (F.one_mem (.letter (σ x')))
    (F.adjoint_mem (oneRead σ x).2)⟩ : F.homSpan (.tensor (.letter (σ x')) (.letter (σ x))) (ofList σ [x', x]))
  have hp5' := G_oneKron Rd (.letter (σ x')) (⟨_, F.adjoint_mem (oneRead σ x).2⟩ :
    F.homSpan (.letter (σ x)) (ofList σ [x]))
  have hp6 := G_oneKron Rd (.letter (σ x)) cap
  have hp2 := G_kronOne Rd cup (.letter (σ x))
  erw [hp1, hp2, Rd.G_assoc, hp4, hp4', hp5, hp5', hp6, Rd.G_unitR, hr1, hr2, G_oneRead, hcup, hcap]
  simp only [ofList, wordOne, wordTwo, wordZero, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv, Category.assoc, Iso.inv_hom_id_assoc, MonoidalCategory.whiskerLeft_comp,
    comp_whiskerRight, MonoidalCategory.whiskerLeft_inv_hom_assoc, MonoidalCategory.inv_hom_whiskerRight_assoc,
    whiskerLeft₂_inv_hom_assoc, whiskerMid_word_assoc, whiskerLR_inv_hom_assoc, whiskerLeft₃_inv_hom_assoc]

/-- **A coupon from two letters to one is a map of left modules** when its reading carries the action on its first
input to the action on its output. -/
theorem head_nat21 {N : Word L} (x z y : Fin n) (w₁ w₂ : List (Fin n)) (hw₁ : w₁ = [z, y]) (hw₂ : w₂ = [x])
    (c : F.homSpan (ofList σ w₁) (ofList σ w₂))
    (act : ∀ w : Fin n, F.homSpan (.tensor N (.letter (σ w))) (.letter (σ w)))
    (lx : Rd.w N ⊗ Rd.w (.letter (σ x)) ⟶ Rd.w (.letter (σ x)))
    (lz : Rd.w N ⊗ Rd.w (.letter (σ z)) ⟶ Rd.w (.letter (σ z)))
    (k : Rd.w (.letter (σ z)) ⊗ Rd.w (.letter (σ y)) ⟶ Rd.w (.letter (σ x)))
    (hx : Rd.G (act x) = (Rd.e _ _).hom ≫ lx) (hz : Rd.G (act z) = (Rd.e _ _).hom ≫ lz)
    (hc : Rd.G c = (wordTwo Rd σ w₁ z y hw₁).hom ≫ k ≫ (wordOne Rd σ w₂ x hw₂).inv)
    (hm : (α_ _ _ _).inv ≫ (lz ▷ Rd.w (.letter (σ y))) ≫ k = (Rd.w N ◁ k) ≫ lx) :
    c.1 * (RegularFibre.headActW σ act w₁).1 =
      (RegularFibre.headActW σ act w₂).1 * ((1 : Mat F.dim N N) ⊗ₖ c.1) := by
  subst hw₁ hw₂
  have key : Rd.G (⟨c.1 * (RegularFibre.headActW σ act [z, y]).1,
        F.comp_mem (RegularFibre.headActW σ act [z, y]).2 c.2⟩ :
        F.homSpan (.tensor N (ofList σ [z, y])) (ofList σ [x])) =
      Rd.G ⟨(RegularFibre.headActW σ act [x]).1 * ((1 : Mat F.dim N N) ⊗ₖ c.1),
        F.comp_mem (F.tensor_mem (F.one_mem _) c.2) (RegularFibre.headActW σ act [x]).2⟩ := by
    rw [Rd.G_comp (RegularFibre.headActW σ act [z, y]) c,
      Rd.G_comp ⟨_, F.tensor_mem (F.one_mem _) c.2⟩ (RegularFibre.headActW σ act [x]), G_oneKron]
    change Rd.G (RegularFibre.headAct (act z) _) ≫ _ = _ ≫ Rd.G (RegularFibre.headAct (act x) _)
    rw [G_headAct, G_headAct, hc, hx, hz]
    simp only [ofList, wordOne, wordTwo, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
      Category.assoc, Iso.inv_hom_id_assoc, MonoidalCategory.whiskerLeft_comp,
      MonoidalCategory.whiskerLeft_inv_hom_assoc]
    congr 2
    exact head21_conj (Rd.e (.letter (σ y)) .empty) Rd.e₀ lz lx k hm _
  exact congrArg Subtype.val (Palette.reading_G_injective Rd key)

/-- **A coupon from two letters to one is a map of right modules** when its reading carries the action on its last
input to the action on its output. -/
theorem tail_nat21 {N : Word L} (x z y : Fin n) (w₁ w₂ : List (Fin n)) (hw₁ : w₁ = [z, y]) (hw₂ : w₂ = [x])
    (c : F.homSpan (ofList σ w₁) (ofList σ w₂))
    (act : ∀ w : Fin n, F.homSpan (.tensor (.letter (σ w)) N) (.letter (σ w)))
    (rx : Rd.w (.letter (σ x)) ⊗ Rd.w N ⟶ Rd.w (.letter (σ x)))
    (ry : Rd.w (.letter (σ y)) ⊗ Rd.w N ⟶ Rd.w (.letter (σ y)))
    (k : Rd.w (.letter (σ z)) ⊗ Rd.w (.letter (σ y)) ⟶ Rd.w (.letter (σ x)))
    (hx : Rd.G (act x) = (Rd.e _ _).hom ≫ rx) (hy : Rd.G (act y) = (Rd.e _ _).hom ≫ ry)
    (hc : Rd.G c = (wordTwo Rd σ w₁ z y hw₁).hom ≫ k ≫ (wordOne Rd σ w₂ x hw₂).inv)
    (hm : (α_ _ _ _).hom ≫ (Rd.w (.letter (σ z)) ◁ ry) ≫ k = (k ▷ Rd.w N) ≫ rx) :
    c.1 * (RegularFibre.tailActW σ act w₁).1 =
      (RegularFibre.tailActW σ act w₂).1 * (c.1 ⊗ₖ (1 : Mat F.dim N N)) := by
  subst hw₁ hw₂
  have key : Rd.G (⟨c.1 * (RegularFibre.tailActW σ act [z, y]).1,
        F.comp_mem (RegularFibre.tailActW σ act [z, y]).2 c.2⟩ :
        F.homSpan (.tensor (ofList σ [z, y]) N) (ofList σ [x])) =
      Rd.G ⟨(RegularFibre.tailActW σ act [x]).1 * (c.1 ⊗ₖ (1 : Mat F.dim N N)),
        F.comp_mem (F.tensor_mem c.2 (F.one_mem _)) (RegularFibre.tailActW σ act [x]).2⟩ := by
    rw [Rd.G_comp (RegularFibre.tailActW σ act [z, y]) c,
      Rd.G_comp ⟨_, F.tensor_mem c.2 (F.one_mem _)⟩ (RegularFibre.tailActW σ act [x]), G_kronOne]
    change Rd.G (RegularFibre.tailCons _ (RegularFibre.tailOne (act y))) ≫ _ = _ ≫ Rd.G (RegularFibre.tailOne (act x))
    rw [G_tailCons, G_tailOne, G_tailOne, hc, hx, hy]
    simp only [ofList, wordOne, wordTwo, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
      Category.assoc, Iso.inv_hom_id_assoc, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight,
      MonoidalCategory.whiskerLeft_inv_hom_assoc, MonoidalCategory.inv_hom_whiskerRight_assoc,
      whiskerLeft₂_inv_hom_assoc, whiskerLR_inv_hom_assoc]
    congr 2
    exact tail21_conj (Rd.e (.letter (σ y)) .empty) Rd.e₀ ry rx k hm _
  exact congrArg Subtype.val (Palette.reading_G_injective Rd key)

/-- **A coupon from two letters to none is balanced on its inputs** when its reading is balanced for the right action
on its first input and the left action on its last input. -/
theorem mid_nat20 {N : Word L} (z y : Fin n) (w₁ w₂ : List (Fin n)) (hw₁ : w₁ = [z, y]) (hw₂ : w₂ = [])
    (c : F.homSpan (ofList σ w₁) (ofList σ w₂))
    (actL : ∀ w : Fin n, F.homSpan (.tensor N (.letter (σ w))) (.letter (σ w)))
    (actR : ∀ w : Fin n, F.homSpan (.tensor (.letter (σ w)) N) (.letter (σ w)))
    (rz : Rd.w (.letter (σ z)) ⊗ Rd.w N ⟶ Rd.w (.letter (σ z)))
    (ly : Rd.w N ⊗ Rd.w (.letter (σ y)) ⟶ Rd.w (.letter (σ y)))
    (k : Rd.w (.letter (σ z)) ⊗ Rd.w (.letter (σ y)) ⟶ 𝟙_ Q)
    (hz : Rd.G (actR z) = (Rd.e _ _).hom ≫ rz) (hy : Rd.G (actL y) = (Rd.e _ _).hom ≫ ly)
    (hc : Rd.G c = (wordTwo Rd σ w₁ z y hw₁).hom ≫ k ≫ (wordZero Rd σ w₂ hw₂).inv)
    (hm : (α_ _ _ _).inv ≫ (rz ▷ Rd.w (.letter (σ y))) ≫ k = (Rd.w (.letter (σ z)) ◁ ly) ≫ k) :
    c.1 * (RegularFibre.balR σ actR w₁).1 = c.1 * (RegularFibre.balL σ actL w₁).1 := by
  subst hw₁ hw₂
  have key : Rd.G (⟨c.1 * (RegularFibre.balR σ actR [z, y]).1,
        F.comp_mem (RegularFibre.balR σ actR [z, y]).2 c.2⟩ :
        F.homSpan (RegularFibre.insWord σ N [z, y]) (ofList σ [])) =
      Rd.G ⟨c.1 * (RegularFibre.balL σ actL [z, y]).1, F.comp_mem (RegularFibre.balL σ actL [z, y]).2 c.2⟩ := by
    rw [Rd.G_comp (RegularFibre.balR σ actR [z, y]) c, Rd.G_comp (RegularFibre.balL σ actL [z, y]) c]
    have hRr : Rd.G (RegularFibre.balR σ actR [z, y]) = Rd.G (RegularFibre.assocInv (F := F) (.letter (σ z))
        N (ofList σ [y])) ≫ Rd.G ⟨_, F.tensor_mem (actR z).2 (F.one_mem (ofList σ [y]))⟩ :=
      Rd.G_comp (RegularFibre.assocInv (F := F) _ _ _) ⟨_, F.tensor_mem (actR z).2 (F.one_mem _)⟩
    have hLr : Rd.G (RegularFibre.balL σ actL [z, y]) = Rd.G ⟨_, F.tensor_mem (F.one_mem (.letter (σ z)))
        (RegularFibre.headAct (actL y) (ofList σ [])).2⟩ := rfl
    rw [hRr, hLr, G_oneKron, G_kronOne, G_assocInv, G_headAct, hc, hz, hy]
    simp only [ofList, RegularFibre.insWord, wordOne, wordTwo, wordZero, Iso.trans_hom,
      whiskerLeftIso_hom, Category.assoc, Iso.inv_hom_id_assoc,
      MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, MonoidalCategory.inv_hom_whiskerRight_assoc,
      MonoidalCategory.whiskerLeft_inv_hom_assoc]
    rw [reassoc_of% (mid12_conj (Rd.e (.letter (σ y)) .empty) Rd.e₀ rz ly k hm)]
  exact congrArg Subtype.val (Palette.reading_G_injective Rd key)

/-- **A generated map is a composite when it reads as the composite of the readings.** -/
theorem eq_comp_of_read {X Y Z : Word L} (c : F.homSpan X Z) (Φ : F.homSpan X Y) (e : F.homSpan Y Z)
    (h : Rd.G c = Rd.G Φ ≫ Rd.G e) : c.1 = e.1 * Φ.1 :=
  congrArg Subtype.val (Palette.reading_G_injective Rd (h.trans (Rd.G_comp Φ e).symm))

/-- **A coupon from two letters to none factors through a coupon to one letter as a map of modules**: the cap is the
counit after the adjoint cup, and the adjoint cup is a map of left and right modules; the factor is the counit, so it
has every property of the counit. -/
theorem cap_factor12 [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)] {N : Word L} (z y a : Fin n)
    (w₁ w₂ w₃ w₄ w₅ w₆ : List (Fin n)) (h₁ : w₁ = [z, y]) (h₂ : w₂ = []) (h₃ : w₃ = [a]) (h₄ : w₄ = [z, y])
    (h₅ : w₅ = [a]) (h₆ : w₆ = []) (cap : F.homSpan (ofList σ w₁) (ofList σ w₂))
    (cup : F.homSpan (ofList σ w₃) (ofList σ w₄)) (cou : F.homSpan (ofList σ w₅) (ofList σ w₆))
    (actL : ∀ w : Fin n, F.homSpan (.tensor N (.letter (σ w))) (.letter (σ w)))
    (actR : ∀ w : Fin n, F.homSpan (.tensor (.letter (σ w)) N) (.letter (σ w)))
    (g : Rd.w (.letter (σ a)) ⟶ Rd.w (.letter (σ z)) ⊗ Rd.w (.letter (σ y)))
    (k : Rd.w (.letter (σ z)) ⊗ Rd.w (.letter (σ y)) ⟶ 𝟙_ Q) (q : Rd.w (.letter (σ a)) ⟶ 𝟙_ Q)
    (lz : Rd.w N ⊗ Rd.w (.letter (σ z)) ⟶ Rd.w (.letter (σ z)))
    (la : Rd.w N ⊗ Rd.w (.letter (σ a)) ⟶ Rd.w (.letter (σ a)))
    (ry : Rd.w (.letter (σ y)) ⊗ Rd.w N ⟶ Rd.w (.letter (σ y)))
    (ra : Rd.w (.letter (σ a)) ⊗ Rd.w N ⟶ Rd.w (.letter (σ a)))
    (hcap : Rd.G cap = (wordTwo Rd σ w₁ z y h₁).hom ≫ k ≫ (wordZero Rd σ w₂ h₂).inv)
    (hcup : Rd.G cup = (wordOne Rd σ w₃ a h₃).hom ≫ g ≫ (wordTwo Rd σ w₄ z y h₄).inv)
    (hcou : Rd.G cou = (wordOne Rd σ w₅ a h₅).hom ≫ q ≫ (wordZero Rd σ w₆ h₆).inv)
    (hk : k = d.adjoint g ≫ q)
    (hlz : Rd.G (actL z) = (Rd.e _ _).hom ≫ lz) (hla : Rd.G (actL a) = (Rd.e _ _).hom ≫ la)
    (hry : Rd.G (actR y) = (Rd.e _ _).hom ≫ ry) (hra : Rd.G (actR a) = (Rd.e _ _).hom ≫ ra)
    (hh : (α_ _ _ _).inv ≫ (lz ▷ Rd.w (.letter (σ y))) ≫ d.adjoint g = (Rd.w N ◁ d.adjoint g) ≫ la)
    (ht : (α_ _ _ _).hom ≫ (Rd.w (.letter (σ z)) ◁ ry) ≫ d.adjoint g = (d.adjoint g ▷ Rd.w N) ≫ ra) :
    ∃ (Φ : F.homSpan (ofList σ w₁) (ofList σ [a])) (e : F.homSpan (ofList σ [a]) (ofList σ w₂)),
      cap.1 = e.1 * Φ.1 ∧
      Φ.1 * (RegularFibre.headActW σ actL w₁).1 =
        (RegularFibre.headActW σ actL [a]).1 * ((1 : Mat F.dim N N) ⊗ₖ Φ.1) ∧
      Φ.1 * (RegularFibre.tailActW σ actR w₁).1 =
        (RegularFibre.tailActW σ actR [a]).1 * (Φ.1 ⊗ₖ (1 : Mat F.dim N N)) ∧
      ∀ Q : (∀ {W₁ W₂ : List (Fin n)}, F.homSpan (ofList σ W₁) (ofList σ W₂) → Prop), Q cou → Q e := by
  subst h₁ h₂ h₃ h₄ h₅ h₆
  have hΦ : Rd.G (⟨cup.1ᴴ, F.adjoint_mem cup.2⟩ : F.homSpan (ofList σ [z, y]) (ofList σ [a])) =
      (wordTwo Rd σ [z, y] z y rfl).hom ≫ d.adjoint g ≫ (wordOne Rd σ [a] a rfl).inv := by
    rw [Rd.G_adjoint, hcup, d.adjoint_comp, d.adjoint_comp, adjoint_wordTwo_inv, adjoint_wordOne_hom,
      Category.assoc]
  refine ⟨⟨cup.1ᴴ, F.adjoint_mem cup.2⟩, cou, ?_, ?_, ?_, fun Q h => h⟩
  · refine eq_comp_of_read Rd cap _ cou ?_
    rw [hcap, hΦ, hcou, hk]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  · exact head_nat21 Rd σ a z y _ _ rfl rfl _ actL la lz _ hla hlz hΦ hh
  · exact tail_nat21 Rd σ a z y _ _ rfl rfl _ actR ra ry _ hra hry hΦ ht

end Coupon12

end SymPlGH.Evaluation.Ordinary.TypedRecord
