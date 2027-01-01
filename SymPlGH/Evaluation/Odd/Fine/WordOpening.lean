module

public import SymPlGH.Evaluation.Odd.Fine.CarrierOpeningLinear
public import SymPlGH.Evaluation.Odd.Fine.WordPassing
public import SymPlGH.Evaluation.Odd.Fine.BalDetector

@[expose] public section

attribute [local simp] Function.swap

/-!
# Maps of words of opened carriers as openings of natural maps of carriers (Lemma 13.19)

Lemma 13.19 (`F(P) ⊗_K F(Q) ≅ F(P ⊗ Q)`, the openings of natural maps, and a word passes by
successive passages).

For carriers `P a` passed by a component, the balanced word category over their openings `F(P a)` has the balanced
product of the letters of a word `w` as its objects. That product is the opening of the word carrier `wordCar P w`
(`wordOpenIso`, built from the comparisons `F(P) ⊗ F(Q) ≅ F(P ⊗ Q)` and the opened seed `𝟙 ≅ F(ℂ)`); it is unitary
(`adj_wordOpenIso`). A map `f` of words *opens* a natural map `g` of the word carriers (`Opens f g`) when `f` is `g`
opened, through these isomorphisms. Openings are closed under composition, the tensor product, whiskering,
associators, unitors, sums, scalars and adjoints, and under the passage of an object through every word cabled from
its passages through the letters (`Opens.wordPass`). At positive rank a map opens at most one natural map
(`Opens.unique`), so an identity of maps of words is the identity of the carrier maps they open (`Opens.eq`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair
open scoped Kronecker

section Core

universe u₁ v₁ u₂ v₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  (G : C ⥤ D)

/-- Opening squares compose: if `f` opens to `g` and `f'` opens to `g'`, then `f ≫ f'` opens to `g
    ≫ g'`. -/
theorem opensCore_comp {X Z W : D} {x z w : C} {eX : X ⟶ G.obj x} {eZ : Z ⟶ G.obj z} {eW : W ⟶ G.obj w}
    {f : X ⟶ Z} {f' : Z ⟶ W} {g : x ⟶ z} {g' : z ⟶ w} (h : f ≫ eZ = eX ≫ G.map g) (h' : f' ≫ eW = eZ ≫ G.map g') :
    (f ≫ f') ≫ eW = eX ≫ G.map (g ≫ g') := by
  rw [G.map_comp, Category.assoc, h', ← Category.assoc, h, Category.assoc]

/-- If `f` opens to `g`, and `f'` and `g'` are one-sided inverses of `f` and `g`, then `f'` opens
    to `g'`. -/
theorem opensCore_of_inv {X Z : D} {x z : C} {eX : X ⟶ G.obj x} {eZ : Z ⟶ G.obj z} {f : X ⟶ Z} {f' : Z ⟶ X}
    {g : x ⟶ z} {g' : z ⟶ x} (h : f ≫ eZ = eX ≫ G.map g) (hf : f' ≫ f = 𝟙 Z) (hg : g ≫ g' = 𝟙 x) :
    f' ≫ eX = eZ ≫ G.map g' := by
  calc f' ≫ eX = f' ≫ eX ≫ G.map g ≫ G.map g' := by rw [← G.map_comp, hg, G.map_id, Category.comp_id]
    _ = (f' ≫ f) ≫ eZ ≫ G.map g' := by rw [← Category.assoc eX, ← h]; simp only [Category.assoc]
    _ = eZ ≫ G.map g' := by rw [hf, Category.id_comp]

variable [G.LaxMonoidal]

/-- Opening squares are closed under tensor products, using the lax structure map of `G`. -/
theorem opensCore_tensor {X X' Z Z' : D} {x x' z z' : C} {eX : X ⟶ G.obj x} {eX' : X' ⟶ G.obj x'}
    {eZ : Z ⟶ G.obj z} {eZ' : Z' ⟶ G.obj z'} {f : X ⟶ Z} {f' : X' ⟶ Z'} {g : x ⟶ z} {g' : x' ⟶ z'}
    (h : f ≫ eZ = eX ≫ G.map g) (h' : f' ≫ eZ' = eX' ≫ G.map g') :
    (f ⊗ₘ f') ≫ ((eZ ⊗ₘ eZ') ≫ Functor.LaxMonoidal.μ G z z') =
      ((eX ⊗ₘ eX') ≫ Functor.LaxMonoidal.μ G x x') ≫ G.map (g ⊗ₘ g') := by
  rw [← Category.assoc, tensorHom_comp_tensorHom, h, h', ← tensorHom_comp_tensorHom, Category.assoc,
    Functor.LaxMonoidal.μ_natural, Category.assoc]

/-- Opening squares are closed under right whiskering. -/
theorem opensCore_whiskerRight {X Z W : D} {x z w : C} {eX : X ⟶ G.obj x} {eZ : Z ⟶ G.obj z}
    (eW : W ⟶ G.obj w) {f : X ⟶ Z} {g : x ⟶ z} (h : f ≫ eZ = eX ≫ G.map g) :
    (f ▷ W) ≫ ((eZ ⊗ₘ eW) ≫ Functor.LaxMonoidal.μ G z w) =
      ((eX ⊗ₘ eW) ≫ Functor.LaxMonoidal.μ G x w) ≫ G.map (g ▷ w) := by
  have e := opensCore_tensor G h (show 𝟙 W ≫ eW = eW ≫ G.map (𝟙 w) by rw [G.map_id, Category.id_comp,
    Category.comp_id])
  rwa [tensorHom_id, tensorHom_id] at e

/-- Opening squares are closed under left whiskering. -/
theorem opensCore_whiskerLeft {X Z W : D} {x z w : C} (eW : W ⟶ G.obj w) {eX : X ⟶ G.obj x}
    {eZ : Z ⟶ G.obj z} {f : X ⟶ Z} {g : x ⟶ z} (h : f ≫ eZ = eX ≫ G.map g) :
    (W ◁ f) ≫ ((eW ⊗ₘ eZ) ≫ Functor.LaxMonoidal.μ G w z) =
      ((eW ⊗ₘ eX) ≫ Functor.LaxMonoidal.μ G w x) ≫ G.map (w ◁ g) := by
  have e := opensCore_tensor G (show 𝟙 W ≫ eW = eW ≫ G.map (𝟙 w) by rw [G.map_id, Category.id_comp,
    Category.comp_id]) h
  rwa [id_tensorHom, id_tensorHom] at e

/-- The associator opens to the image of the associator under `G`. -/
theorem opensCore_associator {X Z W : D} {x z w : C} (eX : X ⟶ G.obj x) (eZ : Z ⟶ G.obj z) (eW : W ⟶ G.obj w) :
    (α_ X Z W).hom ≫ ((eX ⊗ₘ ((eZ ⊗ₘ eW) ≫ Functor.LaxMonoidal.μ G z w)) ≫ Functor.LaxMonoidal.μ G x (z ⊗ w)) =
      ((((eX ⊗ₘ eZ) ≫ Functor.LaxMonoidal.μ G x z) ⊗ₘ eW) ≫ Functor.LaxMonoidal.μ G (x ⊗ z) w) ≫
        G.map (α_ x z w).hom := by
  have l : eX ⊗ₘ ((eZ ⊗ₘ eW) ≫ Functor.LaxMonoidal.μ G z w) =
      (eX ⊗ₘ (eZ ⊗ₘ eW)) ≫ (G.obj x ◁ Functor.LaxMonoidal.μ G z w) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
  have rr : ((eX ⊗ₘ eZ) ≫ Functor.LaxMonoidal.μ G x z) ⊗ₘ eW =
      ((eX ⊗ₘ eZ) ⊗ₘ eW) ≫ (Functor.LaxMonoidal.μ G x z ▷ G.obj w) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
  rw [l, rr]
  simp only [Category.assoc]
  rw [Functor.LaxMonoidal.associativity, associator_naturality_assoc]

/-- The left unitor opens to the image of the left unitor under `G`. -/
theorem opensCore_leftUnitor {X : D} {x : C} (eX : X ⟶ G.obj x) :
    (λ_ X).hom ≫ eX = ((Functor.LaxMonoidal.ε G ⊗ₘ eX) ≫ Functor.LaxMonoidal.μ G (𝟙_ C) x) ≫
      G.map (λ_ x).hom := by
  have l : Functor.LaxMonoidal.ε G ⊗ₘ eX = (𝟙_ D ◁ eX) ≫ (Functor.LaxMonoidal.ε G ▷ G.obj x) := by
    rw [← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
  rw [l]
  simp only [Category.assoc]
  rw [← Functor.LaxMonoidal.left_unitality, leftUnitor_naturality]

/-- The right unitor opens to the image of the right unitor under `G`. -/
theorem opensCore_rightUnitor {X : D} {x : C} (eX : X ⟶ G.obj x) :
    (ρ_ X).hom ≫ eX = ((eX ⊗ₘ Functor.LaxMonoidal.ε G) ≫ Functor.LaxMonoidal.μ G x (𝟙_ C)) ≫
      G.map (ρ_ x).hom := by
  have l : eX ⊗ₘ Functor.LaxMonoidal.ε G = (eX ▷ 𝟙_ D) ≫ (G.obj x ◁ Functor.LaxMonoidal.ε G) := by
    rw [← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
  rw [l]
  simp only [Category.assoc]
  rw [← Functor.LaxMonoidal.right_unitality, rightUnitor_naturality]

end Core

/-- The adjoint of `(a ⊗ b) ≫ c` is computed from given adjoints of `a`, `b` and `c`. -/
theorem adj_core {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {Fr : RefFrobenius K}
    {M M' N N' Q : BimCat Fr} {a : M ⟶ M'} {b : N ⟶ N'} {c : M' ⊗ N' ⟶ Q} {a' : M' ⟶ M} {b' : N' ⟶ N}
    {c' : Q ⟶ M' ⊗ N'} (ha : BimCat.adj a = a') (hb : BimCat.adj b = b') (hc : BimCat.adj c = c') :
    BimCat.adj ((a ⊗ₘ b) ≫ c) = c' ≫ (a' ⊗ₘ b') := by
  subst ha hb hc
  rw [BimWordRealization.adj_comp, BimWordRealization.adj_tensorHom]

/-- Opening squares along unitary isomorphisms pass to adjoints: if `f` opens to `G` and `G'` is
    the adjoint of `G`, then the adjoint of `f` opens to `G'`. -/
theorem adj_opens_core {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {Fr : RefFrobenius K}
    {X Z FX FZ : BimCat Fr} (eX : X ≅ FX) (eZ : Z ≅ FZ) {f : X ⟶ Z} {G : FX ⟶ FZ} {G' : FZ ⟶ FX}
    (h : f ≫ eZ.hom = eX.hom ≫ G) (haX : BimCat.adj eX.hom = eX.inv) (haZ : BimCat.adj eZ.hom = eZ.inv)
    (hG : BimCat.adj G = G') : BimCat.adj f ≫ eX.hom = eZ.hom ≫ G' := by
  have h' := congrArg BimCat.adj h
  rw [BimWordRealization.adj_comp, BimWordRealization.adj_comp, haX, haZ, hG] at h'
  calc BimCat.adj f ≫ eX.hom = eZ.hom ≫ (eZ.inv ≫ BimCat.adj f) ≫ eX.hom := by simp
    _ = eZ.hom ≫ G' := by rw [h']; simp

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  {L : Type} {Y : L → Type} [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)] (P : ∀ a, F.Carrier (Y a))
  (pass : ∀ a, CPass R V (P a))

/-- The openings of the letter carriers. -/
abbrev carrierLetters : L → BimCat (cornerRefFrobenius hV) := fun a => FO R hV hp (P a) (pass a)

/-- **The carrier of a word, passed by the component**: the tensor carrier of its letters, the unit carrier when
empty. -/
def wordPassed : Word L → PassedCarrier R hV hp
  | .empty => 𝟙_ (PassedCarrier R hV hp)
  | .letter a => ⟨Y a, P a, pass a⟩
  | .tensor u v => wordPassed u ⊗ wordPassed v

/-- **The balanced product of the letters of a word is the opening of its carrier** (Lemma 13.19). -/
def wordOpenIso : ∀ w : Word L,
    (⟨w⟩ : BalObj (carrierLetters R hV hp P pass)).bo ≅ (carrierOpening R hV hp).obj (wordPassed R hV hp P pass w)
  | .empty => unitCarrierIso R hV hp (passesCarrier_unitC R hV hp)
  | .letter _ => Iso.refl _
  | .tensor u v => MonoidalCategory.tensorIso (wordOpenIso u) (wordOpenIso v) ≪≫
      carrierTensorIso R (wordPassed R hV hp P pass u).car (wordPassed R hV hp P pass v).car hV hp
        (wordPassed R hV hp P pass u).pass (wordPassed R hV hp P pass v).pass
        (passesCarrier_tensor R hV hp _ _ (wordPassed R hV hp P pass u).pass (wordPassed R hV hp P pass v).pass)

/-- **The isomorphism of a word with the opening of its carrier is unitary.** -/
theorem adj_wordOpenIso : ∀ w : Word L,
    BimCat.adj (wordOpenIso R hV hp P pass w).hom = (wordOpenIso R hV hp P pass w).inv
  | .empty => rfl
  | .letter _ => BimHom.ext Matrix.conjTranspose_one
  | .tensor u v => adj_core (adj_wordOpenIso u) (adj_wordOpenIso v) rfl

variable {R hV hp P pass}

/-- **A map of words opens a natural map of their carriers**: it is the opening, through the isomorphisms of the
words with the openings of their carriers. -/
def Opens {X Z : BalObj (carrierLetters R hV hp P pass)} (f : X ⟶ Z)
    (g : wordPassed R hV hp P pass X.word ⟶ wordPassed R hV hp P pass Z.word) : Prop :=
  BalObj.hom f ≫ (wordOpenIso R hV hp P pass Z.word).hom =
    (wordOpenIso R hV hp P pass X.word).hom ≫ (carrierOpening R hV hp).map g

namespace Opens

variable {X X' Z Z' W : BalObj (carrierLetters R hV hp P pass)}

/-- Identities open identities. -/
theorem id (X : BalObj (carrierLetters R hV hp P pass)) : Opens (𝟙 X) (𝟙 (wordPassed R hV hp P pass X.word)) :=
  (Category.id_comp _).trans ((Category.comp_id _).symm.trans
    (congrArg _ ((carrierOpening R hV hp).map_id _).symm))

/-- Opening is preserved by composition. -/
theorem comp {f : X ⟶ Z} {g} {f' : Z ⟶ W} {g'} (h : Opens f g) (h' : Opens f' g') : Opens (f ≫ f') (g ≫ g') :=
  opensCore_comp (carrierOpening R hV hp) h h'

/-- Opening is preserved by tensor products. -/
theorem tensor {f : X ⟶ Z} {g} {f' : X' ⟶ Z'} {g'} (h : Opens f g) (h' : Opens f' g') :
    Opens (f ⊗ₘ f') (g ⊗ₘ g') :=
  opensCore_tensor (carrierOpening R hV hp) h h'

/-- Opening is preserved by left whiskering. -/
theorem whiskerLeft (X : BalObj (carrierLetters R hV hp P pass)) {f : Z ⟶ Z'} {g} (h : Opens f g) :
    Opens (X ◁ f) (wordPassed R hV hp P pass X.word ◁ g) :=
  opensCore_whiskerLeft (carrierOpening R hV hp) (wordOpenIso R hV hp P pass X.word).hom h

/-- Opening is preserved by right whiskering. -/
theorem whiskerRight {f : Z ⟶ Z'} {g} (h : Opens f g) (X : BalObj (carrierLetters R hV hp P pass)) :
    Opens (f ▷ X) (g ▷ wordPassed R hV hp P pass X.word) :=
  opensCore_whiskerRight (carrierOpening R hV hp) (wordOpenIso R hV hp P pass X.word).hom h

/-- A map opening a natural map with a left inverse opening its right inverse. -/
theorem of_inv {f : X ⟶ Z} {g} {f' : Z ⟶ X} {g'} (h : Opens f g) (hf : f' ≫ f = 𝟙 Z) (hg : g ≫ g' = 𝟙 _) :
    Opens f' g' :=
  opensCore_of_inv (carrierOpening R hV hp) h hf hg

/-- Associators open associators. -/
theorem associator (X Z W : BalObj (carrierLetters R hV hp P pass)) :
    Opens (α_ X Z W).hom (α_ (wordPassed R hV hp P pass X.word) (wordPassed R hV hp P pass Z.word)
      (wordPassed R hV hp P pass W.word)).hom :=
  opensCore_associator (carrierOpening R hV hp) (wordOpenIso R hV hp P pass X.word).hom
    (wordOpenIso R hV hp P pass Z.word).hom (wordOpenIso R hV hp P pass W.word).hom

/-- Left unitors open left unitors. -/
theorem leftUnitor (X : BalObj (carrierLetters R hV hp P pass)) :
    Opens (λ_ X).hom (λ_ (wordPassed R hV hp P pass X.word)).hom :=
  opensCore_leftUnitor (carrierOpening R hV hp) (wordOpenIso R hV hp P pass X.word).hom

/-- Right unitors open right unitors. -/
theorem rightUnitor (X : BalObj (carrierLetters R hV hp P pass)) :
    Opens (ρ_ X).hom (ρ_ (wordPassed R hV hp P pass X.word)).hom :=
  opensCore_rightUnitor (carrierOpening R hV hp) (wordOpenIso R hV hp P pass X.word).hom

/-- Inverse associators open inverse associators. -/
theorem associator_inv (X Z W : BalObj (carrierLetters R hV hp P pass)) :
    Opens (α_ X Z W).inv (α_ (wordPassed R hV hp P pass X.word) (wordPassed R hV hp P pass Z.word)
      (wordPassed R hV hp P pass W.word)).inv :=
  (associator X Z W).of_inv (Iso.inv_hom_id _) (Iso.hom_inv_id _)

/-- Inverse left unitors open inverse left unitors. -/
theorem leftUnitor_inv (X : BalObj (carrierLetters R hV hp P pass)) :
    Opens (λ_ X).inv (λ_ (wordPassed R hV hp P pass X.word)).inv :=
  (leftUnitor X).of_inv (Iso.inv_hom_id _) (Iso.hom_inv_id _)

/-- Inverse right unitors open inverse right unitors. -/
theorem rightUnitor_inv (X : BalObj (carrierLetters R hV hp P pass)) :
    Opens (ρ_ X).inv (ρ_ (wordPassed R hV hp P pass X.word)).inv :=
  (rightUnitor X).of_inv (Iso.inv_hom_id _) (Iso.hom_inv_id _)

/-- Opening is preserved by addition. -/
theorem add {f f' : X ⟶ Z} {g g'} (h : Opens f g) (h' : Opens f' g') : Opens (f + f') (g + g') := by
  unfold Opens at *
  change (BalObj.hom f + BalObj.hom f') ≫ _ = _
  rw [Preadditive.add_comp, h, h', CategoryTheory.Functor.map_add, Preadditive.comp_add]

/-- Opening is preserved by scalar multiplication. -/
theorem smul (c : ℂ) {f : X ⟶ Z} {g} (h : Opens f g) : Opens (c • f) (c • g) := by
  unfold Opens at *
  change (c • BalObj.hom f) ≫ _ = _
  rw [Linear.smul_comp, h, CategoryTheory.Functor.map_smul, Linear.comp_smul]

/-- Zero opens zero. -/
theorem zero : Opens (0 : X ⟶ Z) 0 := by
  unfold Opens
  change (0 : X.bo ⟶ Z.bo) ≫ _ = _
  rw [Limits.zero_comp, CategoryTheory.Functor.map_zero, Limits.comp_zero]

/-- Opening is preserved by finite sums. -/
theorem sum {ι : Type*} (s : Finset ι) {f : ι → (X ⟶ Z)} {g : ι → _} (h : ∀ i ∈ s, Opens (f i) (g i)) :
    Opens (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (zero : Opens (0 : X ⟶ Z) 0)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- **The adjoint of a map opening a natural map opens its adjoint**, the isomorphisms of the words with the
openings being unitary. -/
theorem adjoint {f : X ⟶ Z} {g} (h : Opens f g) :
    Opens ((BalObj.monoidalDagger (carrierLetters R hV hp P pass)).adjoint f) (PassedCarrier.adj g) :=
  adj_opens_core (wordOpenIso R hV hp P pass X.word) (wordOpenIso R hV hp P pass Z.word) h
    (adj_wordOpenIso R hV hp P pass X.word) (adj_wordOpenIso R hV hp P pass Z.word) (carrierOpening_map_adj g).symm

/-- **At positive rank a map of words opens at most one natural map.** -/
theorem unique (hr : 0 < r) {f : X ⟶ Z} {g g'} (h : Opens f g) (h' : Opens f g') : g = g' := by
  unfold Opens at h h'
  have e : (carrierOpening R hV hp).map g = (carrierOpening R hV hp).map g' :=
    (cancel_epi (wordOpenIso R hV hp P pass X.word).hom).mp (h.symm.trans h')
  exact PassedCarrier.hom_ext (carrierOpening_pullback hr e)

/-- **An identity of maps of words is the identity of the natural maps they open**, at positive rank. -/
theorem eq (hr : 0 < r) {f f' : X ⟶ Z} {g g'} (h : Opens f g) (h' : Opens f' g') (e : f = f') : g = g' := by
  subst e
  exact h.unique hr h'

end Opens

/-! ### The passage of an object through every word -/

variable (P pass) in
/-- **The cabled passage of a word carrier through every word carrier**, from its passages through the letters. -/
def cWordPass (z : Word L)
    (clp : ∀ l, wordPassed R hV hp P pass z ⊗ wordPassed R hV hp P pass (.letter l) ⟶
      wordPassed R hV hp P pass (.letter l) ⊗ wordPassed R hV hp P pass z) :
    ∀ w : Word L, wordPassed R hV hp P pass z ⊗ wordPassed R hV hp P pass w ⟶
      wordPassed R hV hp P pass w ⊗ wordPassed R hV hp P pass z
  | .empty => (ρ_ (wordPassed R hV hp P pass z)).hom ≫ (λ_ (wordPassed R hV hp P pass z)).inv
  | .letter l => clp l
  | .tensor U W => cablePass' (cWordPass z clp U) (cWordPass z clp W)

/-- **The cabled passage of an object through every word opens the cabled passage of its carrier**, when its
passages through the letters open the passages of the carrier. -/
theorem Opens.wordPass (z : Word L)
    (lp : ∀ l, (⟨z⟩ : BalObj (carrierLetters R hV hp P pass)) ⊗ letterObj (carrierLetters R hV hp P pass) l ⟶
      letterObj (carrierLetters R hV hp P pass) l ⊗ ⟨z⟩)
    (clp : ∀ l, wordPassed R hV hp P pass z ⊗ wordPassed R hV hp P pass (.letter l) ⟶
      wordPassed R hV hp P pass (.letter l) ⊗ wordPassed R hV hp P pass z)
    (h : ∀ l, Opens (lp l) (clp l)) :
    ∀ w : Word L, Opens (wordPass ⟨z⟩ lp w) (cWordPass P pass z clp w)
  | .empty => (Opens.rightUnitor _).comp (Opens.leftUnitor_inv _)
  | .letter l => h l
  | .tensor U W =>
    (Opens.associator_inv _ _ _).comp (((Opens.wordPass z lp clp h U).whiskerRight _).comp
      ((Opens.associator _ _ _).comp (((Opens.wordPass z lp clp h W).whiskerLeft _).comp
        (Opens.associator_inv _ _ _))))

end SymPlGH.Evaluation.Odd.Fine
