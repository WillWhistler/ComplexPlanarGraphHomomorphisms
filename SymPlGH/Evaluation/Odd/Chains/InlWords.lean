module

public import SymPlGH.Evaluation.Odd.Chains.RangeLetters
public import SymPlGH.Evaluation.Odd.Chains.ChainData

/-!
# Words with more letters: the chains carried over (Lemma 15.16)

See Lemma 15.16 (a supported actual map is the restriction of an actual map to the
ranges of actual orthogonal projections at its two ends; these ranges, on words, are objects of the category of
the chains).

For words in letters `L` read by `B` and further letters `Ξ` read by `B'`:

* `inlWord`: a word in `L` as a word in `L ⊕ Ξ`; `realIso`: its two readings, compared letter by letter
  (unitary, `realIso_unitary`); `inlHom`: a map of words in `L` as a map of their images, the same map
  of the readings, compatible with composition, whiskerings, associators, unitors, adjoints and the
  linear structure (`inlHom_comp`, …, `inlHom_sum`);
* `frobeniusInl`, `passageInl` and the transport of the product and unit naturality, the
  transparency of a state, the passage of a cup and the commutation of a position;
* `ChainData.inl`: **chain data of the words in `L` are chain data of the words in `L ⊕ Ξ`**, for
  every actual class there containing the images of the actual maps and with whole finite type;
* `jSum`, `baseWord_inl`, `liftJ_inl`, `rangeLetterAct_inl`: for range letters on both sides
  (`RangeLetters`), the supported actual maps of words in `L` stay supported actual maps (with
  `eqToHom_tensorHom'`, `eqToHom_conj_mem`: the identifications of equal objects and words, through tensor
  products and around actual maps).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains.ReadWords

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Spaces

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

section Relabel

variable {L Ξ : Type}

/-- A word in `L` as a word in `L ⊕ Ξ`. -/
def inlWord : Word L → Word (L ⊕ Ξ)
  | .empty => .empty
  | .letter a => .letter (.inl a)
  | .tensor u v => .tensor (inlWord u) (inlWord v)

variable (B : L → C) (B' : Ξ → C)

/-- The reading of a word in `L` and the reading of its image in `L ⊕ Ξ`. -/
def realIso : ∀ w : Word L, Words.real (Sum.elim B B') (inlWord w) ≅ Words.real B w
  | .empty => Iso.refl _
  | .letter _ => Iso.refl _
  | .tensor u w => tensorIso (realIso u) (realIso w)

/-- The realization comparison of a tensor word is the tensor product of the comparisons. -/
theorem realIso_tensor_hom (u w : Word L) :
    (realIso B B' (.tensor u w)).hom = (realIso B B' u).hom ⊗ₘ (realIso B B' w).hom := rfl

/-- The inverse realization comparison of a tensor word is the tensor product of the inverses. -/
theorem realIso_tensor_inv (u w : Word L) :
    (realIso B B' (.tensor u w)).inv = (realIso B B' u).inv ⊗ₘ (realIso B B' w).inv := rfl

/-- The realization comparison of the empty word is the identity. -/
theorem realIso_empty_hom : (realIso B B' .empty).hom = 𝟙 _ := rfl

/-- The inverse realization comparison of the empty word is the identity. -/
theorem realIso_empty_inv : (realIso B B' .empty).inv = 𝟙 _ := rfl

/-- The comparison of the readings is unitary. -/
theorem realIso_unitary : ∀ w : Word L, d.adjoint (realIso B B' w).hom = (realIso B B' w).inv
  | .empty => d.adjoint_id _
  | .letter _ => d.adjoint_id _
  | .tensor u w => by
      change d.adjoint ((realIso B B' u).hom ⊗ₘ (realIso B B' w).hom) =
        (realIso B B' u).inv ⊗ₘ (realIso B B' w).inv
      rw [adjoint_tensorHom', realIso_unitary u, realIso_unitary w]

/-- The adjoint of the inverse realization comparison is the comparison. -/
theorem realIso_unitary_inv (w : Word L) : d.adjoint (realIso B B' w).inv = (realIso B B' w).hom := by
  rw [← realIso_unitary (d := d) B B' w, d.adjoint_adjoint]

variable {B B'}

/-- **A map of words in `L` as a map of their images in `L ⊕ Ξ`**: the same map of the readings,
compared by `realIso`. -/
def inlHom {u w : Words B} (f : u ⟶ w) :
    @Quiver.Hom (Words (Sum.elim B B')) _ (inlWord u) (inlWord w) :=
  InducedCategory.homMk ((realIso B B' u).hom ≫ f.hom ≫ (realIso B B' w).inv)

/-- The underlying map of the inclusion of a word map into words with more letters is the original
    map conjugated by the realization comparisons. -/
theorem inlHom_hom {u w : Words B} (f : u ⟶ w) :
    (inlHom (B' := B') f).hom = (realIso B B' u).hom ≫ f.hom ≫ (realIso B B' w).inv := rfl

/-- The inclusion into words with more letters preserves identities. -/
theorem inlHom_id (u : Words B) : inlHom (B' := B') (𝟙 u) = 𝟙 _ := by
  ext; simp [inlHom_hom]

/-- The inclusion into words with more letters preserves composites. -/
theorem inlHom_comp {u w x : Words B} (f : u ⟶ w) (g : w ⟶ x) :
    inlHom (B' := B') (f ≫ g) = inlHom f ≫ inlHom g := by
  ext; simp [inlHom_hom]

/-- The inclusion into words with more letters preserves left whiskering. -/
theorem inlHom_whiskerLeft (x : Words B) {u w : Words B} (f : u ⟶ w) :
    inlHom (B' := B') (x ◁ f) =
      @MonoidalCategoryStruct.whiskerLeft (Words (Sum.elim B B')) _ _ (inlWord x) (inlWord u) (inlWord w)
        (inlHom f) := by
  ext
  change ((realIso B B' x).hom ⊗ₘ (realIso B B' u).hom) ≫ (Words.real B x ◁ f.hom) ≫
      ((realIso B B' x).inv ⊗ₘ (realIso B B' w).inv) =
    Words.real (Sum.elim B B') (inlWord x) ◁ ((realIso B B' u).hom ≫ f.hom ≫ (realIso B B' w).inv)
  rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.id_comp,
    Iso.hom_inv_id]

/-- The inclusion into words with more letters preserves right whiskering. -/
theorem inlHom_whiskerRight {u w : Words B} (f : u ⟶ w) (x : Words B) :
    inlHom (B' := B') (f ▷ x) =
      @MonoidalCategoryStruct.whiskerRight (Words (Sum.elim B B')) _ _ (inlWord u) (inlWord w)
        (inlHom f) (inlWord x) := by
  ext
  change ((realIso B B' u).hom ⊗ₘ (realIso B B' x).hom) ≫ (f.hom ▷ Words.real B x) ≫
      ((realIso B B' w).inv ⊗ₘ (realIso B B' x).inv) =
    ((realIso B B' u).hom ≫ f.hom ≫ (realIso B B' w).inv) ▷ Words.real (Sum.elim B B') (inlWord x)
  rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.id_comp,
    Iso.hom_inv_id]

/-- The inclusion into words with more letters preserves associators. -/
theorem inlHom_associator_hom (u w x : Words B) :
    inlHom (B' := B') (α_ u w x).hom =
      (@MonoidalCategoryStruct.associator (Words (Sum.elim B B')) _ _ (inlWord u) (inlWord w)
        (inlWord x)).hom := by
  ext
  change (((realIso B B' u).hom ⊗ₘ (realIso B B' w).hom) ⊗ₘ (realIso B B' x).hom) ≫ (α_ _ _ _).hom ≫
      ((realIso B B' u).inv ⊗ₘ ((realIso B B' w).inv ⊗ₘ (realIso B B' x).inv)) = (α_ _ _ _).hom
  rw [associator_naturality_assoc, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Iso.hom_inv_id,
    Iso.hom_inv_id, Iso.hom_inv_id, id_tensorHom_id, id_tensorHom_id, Category.comp_id]

/-- The inclusion into words with more letters preserves inverse associators. -/
theorem inlHom_associator_inv (u w x : Words B) :
    inlHom (B' := B') (α_ u w x).inv =
      (@MonoidalCategoryStruct.associator (Words (Sum.elim B B')) _ _ (inlWord u) (inlWord w)
        (inlWord x)).inv := by
  ext
  change ((realIso B B' u).hom ⊗ₘ ((realIso B B' w).hom ⊗ₘ (realIso B B' x).hom)) ≫ (α_ _ _ _).inv ≫
      (((realIso B B' u).inv ⊗ₘ (realIso B B' w).inv) ⊗ₘ (realIso B B' x).inv) = (α_ _ _ _).inv
  rw [associator_inv_naturality_assoc, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Iso.hom_inv_id,
    Iso.hom_inv_id, Iso.hom_inv_id, id_tensorHom_id, id_tensorHom_id, Category.comp_id]

/-- The inclusion into words with more letters preserves left unitors. -/
theorem inlHom_leftUnitor_hom (u : Words B) :
    inlHom (B' := B') (λ_ u).hom =
      (@MonoidalCategoryStruct.leftUnitor (Words (Sum.elim B B')) _ _ (inlWord u)).hom := by
  ext
  change (𝟙 (𝟙_ C) ⊗ₘ (realIso B B' u).hom) ≫ (λ_ _).hom ≫ (realIso B B' u).inv = (λ_ _).hom
  rw [id_tensorHom, leftUnitor_naturality_assoc, Iso.hom_inv_id, Category.comp_id]

/-- The inclusion into words with more letters preserves inverse left unitors. -/
theorem inlHom_leftUnitor_inv (u : Words B) :
    inlHom (B' := B') (λ_ u).inv =
      (@MonoidalCategoryStruct.leftUnitor (Words (Sum.elim B B')) _ _ (inlWord u)).inv := by
  ext
  change (realIso B B' u).hom ≫ (λ_ _).inv ≫ (𝟙 (𝟙_ C) ⊗ₘ (realIso B B' u).inv) = (λ_ _).inv
  rw [id_tensorHom, ← leftUnitor_inv_naturality, Iso.hom_inv_id_assoc]

/-- The inclusion into words with more letters preserves right unitors. -/
theorem inlHom_rightUnitor_hom (u : Words B) :
    inlHom (B' := B') (ρ_ u).hom =
      (@MonoidalCategoryStruct.rightUnitor (Words (Sum.elim B B')) _ _ (inlWord u)).hom := by
  ext
  change ((realIso B B' u).hom ⊗ₘ 𝟙 (𝟙_ C)) ≫ (ρ_ _).hom ≫ (realIso B B' u).inv = (ρ_ _).hom
  rw [tensorHom_id, rightUnitor_naturality_assoc, Iso.hom_inv_id, Category.comp_id]

/-- The inclusion into words with more letters preserves inverse right unitors. -/
theorem inlHom_rightUnitor_inv (u : Words B) :
    inlHom (B' := B') (ρ_ u).inv =
      (@MonoidalCategoryStruct.rightUnitor (Words (Sum.elim B B')) _ _ (inlWord u)).inv := by
  ext
  change (realIso B B' u).hom ≫ (ρ_ _).inv ≫ ((realIso B B' u).inv ⊗ₘ 𝟙 (𝟙_ C)) = (ρ_ _).inv
  rw [tensorHom_id, ← rightUnitor_inv_naturality, Iso.hom_inv_id_assoc]

/-- The inclusion into words with more letters commutes with adjoints. -/
theorem inlHom_adjoint {u w : Words B} (f : u ⟶ w) :
    inlHom (B' := B') ((dagger B d).adjoint f) = (dagger (Sum.elim B B') d).adjoint (inlHom f) := by
  ext
  change (realIso B B' w).hom ≫ d.adjoint f.hom ≫ (realIso B B' u).inv =
    d.adjoint ((realIso B B' u).hom ≫ f.hom ≫ (realIso B B' w).inv)
  rw [d.adjoint_comp, d.adjoint_comp, realIso_unitary, realIso_unitary_inv, Category.assoc]

/-- `inlHom` as a linear map. -/
def inlHomₗ (u w : Words B) :
    (u ⟶ w) →ₗ[ℂ] @Quiver.Hom (Words (Sum.elim B B')) _ (inlWord u) (inlWord w) where
  toFun f := inlHom f
  map_add' f g := by
    ext; simp [inlHom_hom, Preadditive.add_comp, Preadditive.comp_add]
  map_smul' c f := by
    ext; simp [inlHom_hom, Linear.smul_comp, Linear.comp_smul]

/-- The inclusion into words with more letters preserves zero maps. -/
theorem inlHom_zero (u w : Words B) : inlHom (B' := B') (0 : u ⟶ w) = 0 :=
  (inlHomₗ (B' := B') u w).map_zero

/-- The inclusion into words with more letters is additive over finite sums. -/
theorem inlHom_sum {ι : Type} (s : Finset ι) {u w : Words B} (f : ι → (u ⟶ w)) :
    inlHom (B' := B') (∑ i ∈ s, f i) = ∑ i ∈ s, inlHom (f i) :=
  map_sum (inlHomₗ (B' := B') u w) f s

end Relabel

section Transport

variable {L Ξ : Type} {B : L → C} {B' : Ξ → C}

/-- A Frobenius algebra of the words in `L`, on the words in `L ⊕ Ξ`. -/
def frobeniusInl (A : FrobeniusAlgebra (dagger B d)) : FrobeniusAlgebra (dagger (Sum.elim B B') d) where
  obj := inlWord A.obj
  mul := inlHom A.mul
  unit := inlHom A.unit
  mul_assoc := by
    have h := congrArg (inlHom (B' := B')) A.mul_assoc
    simp only [inlHom_comp, inlHom_whiskerLeft, inlHom_whiskerRight, inlHom_associator_hom] at h
    exact h
  unit_mul := by
    have h := congrArg (inlHom (B' := B')) A.unit_mul
    simp only [inlHom_comp, inlHom_whiskerRight, inlHom_leftUnitor_inv, inlHom_id] at h
    exact h
  mul_unit := by
    have h := congrArg (inlHom (B' := B')) A.mul_unit
    simp only [inlHom_comp, inlHom_whiskerLeft, inlHom_rightUnitor_inv, inlHom_id] at h
    exact h
  special := by
    have h := congrArg (inlHom (B' := B')) A.special
    simp only [inlHom_comp, inlHom_adjoint, inlHom_id] at h
    exact h
  frobenius := by
    have h := congrArg (inlHom (B' := B')) A.frobenius
    simp only [inlHom_comp, inlHom_whiskerLeft, inlHom_whiskerRight, inlHom_adjoint,
      inlHom_associator_inv] at h
    exact h

/-- A passage of words in `L`, on the words in `L ⊕ Ξ`. -/
def passageInl {X Y : Words B} (P : Passage (dagger B d) X Y) :
    Passage (dagger (Sum.elim B B') d) (inlWord X) (inlWord Y) where
  map := inlHom P.map
  unitary_left := by
    have h := congrArg (inlHom (B' := B')) P.unitary_left
    simp only [inlHom_comp, inlHom_adjoint, inlHom_id] at h
    exact h
  unitary_right := by
    have h := congrArg (inlHom (B' := B')) P.unitary_right
    simp only [inlHom_comp, inlHom_adjoint, inlHom_id] at h
    exact h

/-- A passage natural for the multiplication of a Frobenius algebra stays natural after inclusion
    into words with more letters. -/
theorem mulNatural_inl {X : Words B} {A : FrobeniusAlgebra (dagger B d)} {P : Passage (dagger B d) A.obj X}
    (h : P.MulNatural A) : (passageInl (B' := B') P).MulNatural (frobeniusInl A) := by
  have h' := congrArg (inlHom (B' := B')) h
  simp only [inlHom_comp, inlHom_whiskerLeft, inlHom_whiskerRight, inlHom_associator_hom,
    inlHom_associator_inv] at h'
  exact h'

/-- A passage respecting the unit of a Frobenius algebra still does after inclusion into words with
    more letters. -/
theorem unitFlip_inl {X : Words B} {A : FrobeniusAlgebra (dagger B d)} {P : Passage (dagger B d) A.obj X}
    (h : P.UnitFlip A) : (passageInl (B' := B') P).UnitFlip (frobeniusInl A) := by
  have h' := congrArg (inlHom (B' := B')) h
  simp only [inlHom_comp, inlHom_whiskerLeft, inlHom_whiskerRight, inlHom_leftUnitor_inv,
    inlHom_rightUnitor_inv] at h'
  exact h'

/-- Transparency of a passage to a state survives inclusion into words with more letters. -/
theorem transparent_inl {X Y : Words B} {P : Passage (dagger B d) X Y} {v : 𝟙_ (Words B) ⟶ Y}
    (h : P.Transparent v) : (passageInl (B' := B') P).Transparent (inlHom v) := by
  have h' := congrArg (inlHom (B' := B')) h
  simp only [inlHom_comp, inlHom_whiskerLeft, inlHom_whiskerRight, inlHom_leftUnitor_inv,
    inlHom_rightUnitor_inv] at h'
  exact h'

/-- Passing of a cup survives inclusion into words with more letters. -/
theorem cupPasses_inl {X W Wd : Words B} {cup : 𝟙_ (Words B) ⟶ Wd ⊗ W} {r : Passage (dagger B d) X W}
    {rd : Passage (dagger B d) X Wd} (h : CupPasses cup r rd) :
    CupPasses (inlHom (B' := B') cup) (passageInl r) (passageInl rd) := by
  have h' := congrArg (inlHom (B' := B')) h
  simp only [inlHom_comp, inlHom_whiskerLeft, inlHom_whiskerRight, inlHom_associator_hom,
    inlHom_associator_inv, inlHom_leftUnitor_inv, inlHom_rightUnitor_inv] at h'
  exact h'

/-- Commutation of a unit endomorphism with an object survives inclusion into words with more
    letters. -/
theorem unitCommutes_inl {z : 𝟙_ (Words B) ⟶ 𝟙_ (Words B)} {X : Words B} (h : UnitCommutes z X) :
    UnitCommutes (inlHom (B' := B') z) (inlWord X) := by
  have h' := congrArg (inlHom (B' := B')) h
  simp only [inlHom_comp, inlHom_whiskerLeft, inlHom_whiskerRight, inlHom_leftUnitor_inv,
    inlHom_leftUnitor_hom, inlHom_rightUnitor_inv, inlHom_rightUnitor_hom] at h'
  exact h'

/-- **The chains of the words in `L` on the words in `L ⊕ Ξ`** (Lemma 15.16: the ranges of actual
orthogonal projections on words are objects): every object is read as before and every map is the
same map of the readings, so the chain data carry over to any actual class of the larger words that
contains the images of the actual maps and has whole finite type. -/
def _root_.SymPlGH.Evaluation.Odd.Chains.ChainData.inl {act : ActualClass (dagger B d)} (D : ChainData (dagger B d) act)
    (act' : ActualClass (dagger (Sum.elim B B') d))
    (hact : ∀ {u w : Words B} (f : u ⟶ w), f ∈ act.actual → inlHom (B' := B') f ∈ act'.actual)
    (finite' : ActualFiniteRays act') : ChainData (dagger (Sum.elim B B') d) act' where
  W := inlWord D.W
  Wd := inlWord D.Wd
  cup := inlHom D.cup
  cap := inlHom D.cap
  cup_actual := hact _ D.cup_actual
  cap_actual := hact _ D.cap_actual
  snake_W := by
    have h := congrArg (inlHom (B' := B')) D.snake_W
    simp only [inlHom_comp, inlHom_whiskerLeft, inlHom_whiskerRight, inlHom_associator_inv,
      inlHom_leftUnitor_hom, inlHom_rightUnitor_inv, inlHom_id] at h
    exact h
  snake_Wd := by
    have h := congrArg (inlHom (B' := B')) D.snake_Wd
    simp only [inlHom_comp, inlHom_whiskerLeft, inlHom_whiskerRight, inlHom_associator_hom,
      inlHom_leftUnitor_inv, inlHom_rightUnitor_hom, inlHom_id] at h
    exact h
  seed := inlHom D.seed
  seed_actual := hact _ D.seed_actual
  seed_iso := by
    have h := congrArg (inlHom (B' := B')) D.seed_iso
    simp only [inlHom_comp, inlHom_adjoint, inlHom_id] at h
    exact h
  hL := D.hL
  hR := D.hR
  zL i := inlHom (D.zL i)
  zR j := inlHom (D.zR j)
  zL_idem i j := by
    have h := congrArg (inlHom (B' := B')) (D.zL_idem i j)
    rw [inlHom_comp] at h
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte] at h ⊢
      exact h
    · simp only [hij, ↓reduceIte] at h ⊢
      rw [inlHom_zero] at h
      exact h
  zR_idem i j := by
    have h := congrArg (inlHom (B' := B')) (D.zR_idem i j)
    rw [inlHom_comp] at h
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte] at h ⊢
      exact h
    · simp only [hij, ↓reduceIte] at h ⊢
      rw [inlHom_zero] at h
      exact h
  zL_sum := by
    have h := congrArg (inlHom (B' := B')) D.zL_sum
    rw [inlHom_sum, inlHom_id] at h
    exact h
  zR_sum := by
    have h := congrArg (inlHom (B' := B')) D.zR_sum
    rw [inlHom_sum, inlHom_id] at h
    exact h
  zL_actual i := hact _ (D.zL_actual i)
  zR_actual j := hact _ (D.zR_actual j)
  P := frobeniusInl D.P
  Q := frobeniusInl D.Q
  P_mul_actual := hact _ D.P_mul_actual
  P_unit_actual := hact _ D.P_unit_actual
  Q_mul_actual := hact _ D.Q_mul_actual
  Q_unit_actual := hact _ D.Q_unit_actual
  P_positions := ⟨fun i => unitCommutes_inl (D.P_positions.1 i), fun j => unitCommutes_inl (D.P_positions.2 j)⟩
  Q_positions := ⟨fun i => unitCommutes_inl (D.Q_positions.1 i), fun j => unitCommutes_inl (D.Q_positions.2 j)⟩
  R := passageInl D.R
  Rd := passageInl D.Rd
  S := passageInl D.S
  Sd := passageInl D.Sd
  R_actual := hact _ D.R_actual
  Rd_actual := hact _ D.Rd_actual
  S_actual := hact _ D.S_actual
  Sd_actual := hact _ D.Sd_actual
  R_mul := mulNatural_inl D.R_mul
  R_unit := unitFlip_inl D.R_unit
  Rd_mul := mulNatural_inl D.Rd_mul
  Rd_unit := unitFlip_inl D.Rd_unit
  S_mul := mulNatural_inl D.S_mul
  S_unit := unitFlip_inl D.S_unit
  Sd_mul := mulNatural_inl D.Sd_mul
  Sd_unit := unitFlip_inl D.Sd_unit
  R_seed := transparent_inl D.R_seed
  S_seed := transparent_inl D.S_seed
  R_mate := cupPasses_inl D.R_mate
  S_mate := cupPasses_inl D.S_mate
  finite := finite'

end Transport

section RangeLetters

variable {L₀ : Type} {read₀ : L₀ → C} (act₀ : ActualClass (dagger read₀ d))
  {L Ξ : Type} {B : L → C} {B' : Ξ → C} {β : L → Word L₀} {β' : Ξ → Word L₀}

/-- The isometries of the letters of `L ⊕ Ξ` into their base words. -/
def jSum (j : ∀ a, B a ⟶ Words.real read₀ (β a)) (j' : ∀ x, B' x ⟶ Words.real read₀ (β' x)) :
    ∀ a : L ⊕ Ξ, Sum.elim B B' a ⟶ Words.real read₀ (Sum.elim β β' a)
  | .inl a => j a
  | .inr x => j' x

/-- The base word of an included word is the base word of the original word. -/
theorem baseWord_inl : ∀ u : Word L, baseWord (Sum.elim β β') (inlWord (Ξ := Ξ) u) = baseWord β u
  | .empty => rfl
  | .letter _ => rfl
  | .tensor u w => by
      change Word.tensor (baseWord (Sum.elim β β') (inlWord u)) (baseWord (Sum.elim β β') (inlWord w)) =
        Word.tensor (baseWord β u) (baseWord β w)
      rw [baseWord_inl u, baseWord_inl w]

omit [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- The tensor product of the identifications of equal objects is the identification of their tensor products. -/
theorem eqToHom_tensorHom' {X X' Y Y' : C} (h₁ : X = X') (h₂ : Y = Y') :
    eqToHom h₁ ⊗ₘ eqToHom h₂ = eqToHom (congrArg₂ (· ⊗ ·) h₁ h₂) := by
  subst h₁ h₂; simp

/-- The lifted isometry of an included word is the realization comparison followed by the original
    lifted isometry. -/
theorem liftJ_inl (j : ∀ a, B a ⟶ Words.real read₀ (β a)) (j' : ∀ x, B' x ⟶ Words.real read₀ (β' x)) :
    ∀ u : Word L, liftJ (Sum.elim B B') (Sum.elim β β') (jSum j j') (inlWord u) ≫
      eqToHom (congrArg (Words.real read₀) (baseWord_inl u)) = (realIso B B' u).hom ≫ liftJ B β j u
  | .empty => by
      change 𝟙 _ ≫ eqToHom _ = 𝟙 _ ≫ 𝟙 _
      simp
  | .letter a => by
      change j a ≫ eqToHom _ = 𝟙 _ ≫ j a
      simp
  | .tensor u w => by
      have hu := liftJ_inl j j' u
      have hw := liftJ_inl j j' w
      change (liftJ (Sum.elim B B') (Sum.elim β β') (jSum j j') (inlWord u) ⊗ₘ
          liftJ (Sum.elim B B') (Sum.elim β β') (jSum j j') (inlWord w)) ≫
          eqToHom (congrArg₂ (· ⊗ ·) (congrArg (Words.real read₀) (baseWord_inl u))
            (congrArg (Words.real read₀) (baseWord_inl w))) =
        ((realIso B B' u).hom ⊗ₘ (realIso B B' w).hom) ≫ (liftJ B β j u ⊗ₘ liftJ B β j w)
      rw [← eqToHom_tensorHom' (congrArg (Words.real read₀) (baseWord_inl u))
        (congrArg (Words.real read₀) (baseWord_inl w)), tensorHom_comp_tensorHom, hu, hw,
        tensorHom_comp_tensorHom]

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
private theorem adjoint_eqToHom {X Y : C} (h : X = Y) : d.adjoint (eqToHom h) = eqToHom h.symm := by
  subst h; simp [d.adjoint_id]

/-- An actual map, conjugated by the identifications of equal words at its two ends, is actual. -/
theorem eqToHom_conj_mem {x x' y y' : Words read₀} (hx : x = x') (hy : y = y') (g : x' ⟶ y')
    (hg : g ∈ act₀.actual) : eqToHom hx ≫ g ≫ eqToHom hy.symm ∈ act₀.actual := by
  subst hx hy
  simpa using hg

private theorem eqToHom_words_hom {x y : Words read₀} (h : x = y) :
    (eqToHom h).hom = eqToHom (congrArg (Words.real read₀) h) := by
  subst h; rfl

variable {act₀} {j : ∀ a, B a ⟶ Words.real read₀ (β a)} {j' : ∀ x, B' x ⟶ Words.real read₀ (β' x)}

/-- The combined letter isometries are isometries when both families are. -/
theorem jSum_iso (hj : ∀ a, j a ≫ d.adjoint (j a) = 𝟙 _) (hj' : ∀ x, j' x ≫ d.adjoint (j' x) = 𝟙 _) :
    ∀ a, jSum j j' a ≫ d.adjoint (jSum j j' a) = 𝟙 _
  | .inl a => hj a
  | .inr x => hj' x

/-- The range projections of the combined letter isometries are actual when those of both families
    are. -/
theorem jSum_proj
    (hp : ∀ a, (InducedCategory.homMk (d.adjoint (j a) ≫ j a) : @Quiver.Hom (Words read₀) _ (β a) (β a)) ∈
      act₀.actual)
    (hp' : ∀ x, (InducedCategory.homMk (d.adjoint (j' x) ≫ j' x) :
      @Quiver.Hom (Words read₀) _ (β' x) (β' x)) ∈ act₀.actual) :
    ∀ a, (InducedCategory.homMk (d.adjoint (jSum j j' a) ≫ jSum j j' a) :
      @Quiver.Hom (Words read₀) _ (Sum.elim β β' a) (Sum.elim β β' a)) ∈ act₀.actual
  | .inl a => hp a
  | .inr x => hp' x

/-- **The supported actual maps of words in `L` stay supported actual maps in `L ⊕ Ξ`.** -/
theorem rangeLetterAct_inl (hj : ∀ a, j a ≫ d.adjoint (j a) = 𝟙 _)
    (hp : ∀ a, (InducedCategory.homMk (d.adjoint (j a) ≫ j a) : @Quiver.Hom (Words read₀) _ (β a) (β a)) ∈
      act₀.actual)
    (hj' : ∀ x, j' x ≫ d.adjoint (j' x) = 𝟙 _)
    (hp' : ∀ x, (InducedCategory.homMk (d.adjoint (j' x) ≫ j' x) :
      @Quiver.Hom (Words read₀) _ (β' x) (β' x)) ∈ act₀.actual)
    {u w : Words B} (f : u ⟶ w) (hf : f ∈ (rangeLetterAct act₀ B β j hj hp).actual) :
    inlHom (B' := B') f ∈ (rangeLetterAct act₀ (Sum.elim B B') (Sum.elim β β') (jSum j j')
      (jSum_iso hj hj') (jSum_proj hp hp')).actual := by
  obtain ⟨g, hg, ef⟩ := hf
  refine ⟨eqToHom (baseWord_inl u) ≫ g ≫ eqToHom (baseWord_inl w).symm,
    eqToHom_conj_mem act₀ (baseWord_inl u) (baseWord_inl w) g hg, ?_⟩
  change (realIso B B' u).hom ≫ f.hom ≫ (realIso B B' w).inv =
    liftJ (Sum.elim B B') (Sum.elim β β') (jSum j j') (inlWord u) ≫
      ((eqToHom (C := Words read₀) (baseWord_inl u)).hom ≫ g.hom ≫
        (eqToHom (C := Words read₀) (baseWord_inl w).symm).hom) ≫
      d.adjoint (liftJ (Sum.elim B B') (Sum.elim β β') (jSum j j') (inlWord w))
  have hu := liftJ_inl j j' u
  have hw := congrArg d.adjoint (liftJ_inl j j' w)
  rw [d.adjoint_comp, d.adjoint_comp, adjoint_eqToHom, realIso_unitary] at hw
  rw [eqToHom_words_hom, eqToHom_words_hom, ef]
  simp only [Category.assoc]
  rw [← Category.assoc (liftJ (Sum.elim B B') (Sum.elim β β') (jSum j j') (inlWord u)), hu,
    ← hw]
  simp only [Category.assoc]

end RangeLetters

end SymPlGH.Evaluation.Odd.Chains.ReadWords
