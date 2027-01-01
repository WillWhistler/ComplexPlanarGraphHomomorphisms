module

public import SymPlGH.Evaluation.Odd.Fine.FineReaderCovariance
public import SymPlGH.Evaluation.Odd.Fine.WordInstances

@[expose] public section

attribute [local simp] Function.swap

/-!
# The point class of the opened code from an opened bank (Section 15)

Lemma 15.16 (an opened map is actual when it is a composite of openings of actual
maps of the palette, of the merges, and of their adjoints), Lemma 15.16, Lemma 17.24 (restriction there is a
single linear map).

The letters of the balanced word category at a component (`FineCodeData.codeLetters`) are the
openings of carriers of the fine code family: the fine strands and the copies of the codes. So the
words in them are words in carriers (`FineCodeData.codeCar`), every word carrier is passed by the
component (`FineCodeData.code_word_pass`), and the reading of a word in the balanced word category is the
reading of the word in the carriers, through unitary isomorphisms built from identities
(`FineCodeData.codeWordIso`). An opened bank on these words gives an actual class there; its maps
read through these isomorphisms, with their scalar multiples, form a point class of the opened code
that is closed under adjoints and has finitely many rays at every boundary
(`FineCodeData.bankPointClass`, `bankPointClass_adjoint`, `bankPointClass_finite`). The class of
actual arrows `CodeActual` follows from the membership of the product, unit, reader, COPY, counit,
passages and unit sum of the opened code (`FineCodeData.codeActualOfBank`), and with the covariance of the
readers the strand component follows (`FineCodeData.strandComponentOfBank`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix
open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Frames
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces
open SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Chains.ReadWords SymPlGH.Even.Record
open scoped Kronecker

section Conj

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- Left whiskering of a conjugated map is the conjugated left whiskering. -/
theorem whiskerLeft_conj {A A' B B' D D' : C} (a : A ≅ A') (b : B ≅ B') (c : D ≅ D') (h : B' ⟶ D') :
    A ◁ (b.hom ≫ h ≫ c.inv) = (a ⊗ᵢ b).hom ≫ (A' ◁ h) ≫ (a ⊗ᵢ c).inv := by
  calc A ◁ (b.hom ≫ h ≫ c.inv) = (a.hom ≫ a.inv) ▷ B ≫ A ◁ (b.hom ≫ h ≫ c.inv) := by
        rw [Iso.hom_inv_id, id_whiskerRight, Category.id_comp]
    _ = a.hom ▷ B ≫ (A' ◁ (b.hom ≫ h ≫ c.inv) ≫ a.inv ▷ D) := by
        rw [comp_whiskerRight, Category.assoc, whisker_exchange]
    _ = _ := by
        rw [tensorIso_hom, tensorIso_inv, MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def']
        simp only [whiskerLeft_comp, Category.assoc]

/-- Right whiskering of a conjugated map is the conjugated right whiskering. -/
theorem whiskerRight_conj {A A' B B' D D' : C} (a : A ≅ A') (b : B ≅ B') (c : D ≅ D') (h : B' ⟶ D') :
    (b.hom ≫ h ≫ c.inv) ▷ A = (b ⊗ᵢ a).hom ≫ (h ▷ A') ≫ (c ⊗ᵢ a).inv := by
  calc (b.hom ≫ h ≫ c.inv) ▷ A = B ◁ (a.hom ≫ a.inv) ≫ (b.hom ≫ h ≫ c.inv) ▷ A := by
        rw [Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]
    _ = B ◁ a.hom ≫ ((b.hom ≫ h ≫ c.inv) ▷ A' ≫ D ◁ a.inv) := by
        rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, ← whisker_exchange]
    _ = _ := by
        rw [tensorIso_hom, tensorIso_inv, MonoidalCategory.tensorHom_def', MonoidalCategory.tensorHom_def]
        simp only [comp_whiskerRight, Category.assoc]

end Conj

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCodeData

variable (d : FineCodeData X CR CL) {n : ℕ} (sort : Fin (n + 2) → Bool)

/-- The coordinates of the letters: the labels of a strand, the copies of a code. -/
def codeTy : Bool ⊕ Bool → Type
  | .inl b => FineProbeLabel S T b
  | .inr b => Fin (d.codeFamily.slotCount sort b)

/-- For every `l`, `d.codeTy sort l` is finite. -/
instance codeTy_fintype : ∀ l, Fintype (d.codeTy sort l)
  | .inl b => inferInstanceAs (Fintype (FineProbeLabel S T b))
  | .inr b => inferInstanceAs (Fintype (Fin (d.codeFamily.slotCount sort b)))

/-- For every `l`, equality on `d.codeTy sort l` is decidable. -/
instance codeTy_decEq : ∀ l, DecidableEq (d.codeTy sort l)
  | .inl b => inferInstanceAs (DecidableEq (FineProbeLabel S T b))
  | .inr b => inferInstanceAs (DecidableEq (Fin (d.codeFamily.slotCount sort b)))

/-- **The letters as carriers of the fine code family**: the strands and the copies. -/
def codeCar : ∀ l : Bool ⊕ Bool, d.codeFamily.Carrier (d.codeTy sort l)
  | .inl b => d.strandCarrier b
  | .inr b => d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort b))

variable {sort} {k : ℕ} (R : d.codeFamily.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  (pass : ∀ p : Bool, PassesCarrier (d.codeFamily.compMulOf sort R.ι) R.unitCol
      (d.codeFamily.compPass (d.strandCarrier p) sort R.ι) (V * Vᴴ))

include hV hp pass in
/-- **The component passes every word carrier.** -/
theorem code_word_pass : ∀ w : Word (Bool ⊕ Bool), PassesCarrier (d.codeFamily.compMulOf sort R.ι) R.unitCol
    (d.codeFamily.compPass (wordCar (d.codeCar sort) w) sort R.ι) (V * Vᴴ)
  | .empty => d.passes_unitC R hV
  | .letter (.inl b) => pass b
  | .letter (.inr _) => copies_passes R hV _
  | .tensor u v => passesCarrier_tensor R hV hp _ _ (code_word_pass u) (code_word_pass v)

/-- The reading of the words in the carriers of the letters. -/
abbrev codeWordRead : Bool ⊕ Bool → BimCat (cornerRefFrobenius hV) :=
  letterRead R hV hp (d.codeCar sort) (d.code_word_pass R hV hp pass)

/-- The code word reading is the opened letter. -/
theorem codeWordRead_eq : ∀ l, d.codeWordRead R hV hp pass l = openedLetters (d.codeLetters R hV hp pass) l
  | .inl _ => rfl
  | .inr _ => rfl

/-- **The reading of a word in the balanced word category is its reading in the carriers.** -/
def codeWordIso : ∀ w : Word (Bool ⊕ Bool),
    (⟨w⟩ : BalObj (openedLetters (d.codeLetters R hV hp pass))).bo ≅ Words.real (d.codeWordRead R hV hp pass) w
  | .empty => Iso.refl _
  | .letter l => eqToIso (d.codeWordRead_eq R hV hp pass l).symm
  | .tensor u v => tensorIso (codeWordIso u) (codeWordIso v)

/-- The code word isomorphisms are unitary. -/
theorem codeWordIso_adj : ∀ w : Word (Bool ⊕ Bool),
    BimCat.adj (d.codeWordIso R hV hp pass w).hom = (d.codeWordIso R hV hp pass w).inv
  | .empty => BimHom.ext Matrix.conjTranspose_one
  | .letter l => by
      cases l <;> exact BimHom.ext Matrix.conjTranspose_one
  | .tensor u v => by
      change BimCat.adj ((d.codeWordIso R hV hp pass u).hom ⊗ₘ (d.codeWordIso R hV hp pass v).hom) =
        (d.codeWordIso R hV hp pass u).inv ⊗ₘ (d.codeWordIso R hV hp pass v).inv
      rw [BimWordRealization.adj_tensorHom, codeWordIso_adj u, codeWordIso_adj v]

/-- The adjoint inverse code word isomorphism is the isomorphism. -/
theorem codeWordIso_adj_inv (w : Word (Bool ⊕ Bool)) :
    BimCat.adj (d.codeWordIso R hV hp pass w).inv = (d.codeWordIso R hV hp pass w).hom := by
  rw [← codeWordIso_adj, BimWordRealization.adj_adj]

variable {d R hV hp pass}

local notation "Wd" => Words (d.codeWordRead R hV hp pass)

/-- A word of the balanced word category as a word in the carriers. -/
abbrev wd (Xw : BalObj (openedLetters (d.codeLetters R hV hp pass))) : Wd := Xw.word

/-- The map of the balanced word category read from a map of the words in the carriers. -/
def fromWords {Xw Yw : BalObj (openedLetters (d.codeLetters R hV hp pass))} (g : wd Xw ⟶ wd Yw) :
    Xw ⟶ Yw :=
  show Xw.bo ⟶ Yw.bo from
  (d.codeWordIso R hV hp pass Xw.word).hom ≫ g.hom ≫ (d.codeWordIso R hV hp pass Yw.word).inv

section Laws

variable {Xw Yw Zw : BalObj (openedLetters (d.codeLetters R hV hp pass))}

/-- Reading from words preserves composites. -/
theorem fromWords_comp (g : wd Xw ⟶ wd Yw) (g' : wd Yw ⟶ wd Zw) :
    fromWords g ≫ fromWords g' = fromWords (g ≫ g') := by
  change ((d.codeWordIso R hV hp pass Xw.word).hom ≫ g.hom ≫ (d.codeWordIso R hV hp pass Yw.word).inv) ≫
      ((d.codeWordIso R hV hp pass Yw.word).hom ≫ g'.hom ≫ (d.codeWordIso R hV hp pass Zw.word).inv) =
    (d.codeWordIso R hV hp pass Xw.word).hom ≫ (g.hom ≫ g'.hom) ≫ (d.codeWordIso R hV hp pass Zw.word).inv
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- Reading from words preserves left whiskering. -/
theorem whiskerLeft_fromWords (Ww : BalObj (openedLetters (d.codeLetters R hV hp pass)))
    (g : wd Xw ⟶ wd Yw) :
    Ww ◁ fromWords g = fromWords (Yw := Ww ⊗ Yw) (Xw := Ww ⊗ Xw) (wd Ww ◁ g) :=
  whiskerLeft_conj (d.codeWordIso R hV hp pass Ww.word) (d.codeWordIso R hV hp pass Xw.word)
    (d.codeWordIso R hV hp pass Yw.word) g.hom

/-- Reading from words preserves right whiskering. -/
theorem fromWords_whiskerRight (g : wd Xw ⟶ wd Yw)
    (Ww : BalObj (openedLetters (d.codeLetters R hV hp pass))) :
    fromWords g ▷ Ww = fromWords (Yw := Yw ⊗ Ww) (Xw := Xw ⊗ Ww) (g ▷ wd Ww) :=
  whiskerRight_conj (d.codeWordIso R hV hp pass Ww.word) (d.codeWordIso R hV hp pass Xw.word)
    (d.codeWordIso R hV hp pass Yw.word) g.hom

/-- The associator is read from words. -/
theorem associator_fromWords :
    (α_ Xw Yw Zw).hom = fromWords (Xw := (Xw ⊗ Yw) ⊗ Zw) (Yw := Xw ⊗ (Yw ⊗ Zw))
      (α_ (wd Xw) (wd Yw) (wd Zw)).hom := by
  change (α_ Xw.bo Yw.bo Zw.bo).hom = (((d.codeWordIso R hV hp pass Xw.word) ⊗ᵢ
      (d.codeWordIso R hV hp pass Yw.word)) ⊗ᵢ (d.codeWordIso R hV hp pass Zw.word)).hom ≫
    (α_ _ _ _).hom ≫ ((d.codeWordIso R hV hp pass Xw.word) ⊗ᵢ
      ((d.codeWordIso R hV hp pass Yw.word) ⊗ᵢ (d.codeWordIso R hV hp pass Zw.word))).inv
  simp

/-- The inverse associator is read from words. -/
theorem associator_inv_fromWords :
    (α_ Xw Yw Zw).inv = fromWords (Xw := Xw ⊗ (Yw ⊗ Zw)) (Yw := (Xw ⊗ Yw) ⊗ Zw)
      (α_ (wd Xw) (wd Yw) (wd Zw)).inv := by
  change (α_ Xw.bo Yw.bo Zw.bo).inv = ((d.codeWordIso R hV hp pass Xw.word) ⊗ᵢ
      ((d.codeWordIso R hV hp pass Yw.word) ⊗ᵢ (d.codeWordIso R hV hp pass Zw.word))).hom ≫
    (α_ _ _ _).inv ≫ (((d.codeWordIso R hV hp pass Xw.word) ⊗ᵢ
      (d.codeWordIso R hV hp pass Yw.word)) ⊗ᵢ (d.codeWordIso R hV hp pass Zw.word)).inv
  simp

/-- The left unitor is read from words. -/
theorem leftUnitor_fromWords :
    (λ_ Xw).hom = fromWords (Xw := 𝟙_ _ ⊗ Xw) (Yw := Xw) (λ_ (wd Xw)).hom := by
  change (λ_ Xw.bo).hom = ((Iso.refl _) ⊗ᵢ (d.codeWordIso R hV hp pass Xw.word)).hom ≫
    (λ_ _).hom ≫ (d.codeWordIso R hV hp pass Xw.word).inv
  simp

/-- The inverse left unitor is read from words. -/
theorem leftUnitor_inv_fromWords :
    (λ_ Xw).inv = fromWords (Xw := Xw) (Yw := 𝟙_ _ ⊗ Xw) (λ_ (wd Xw)).inv := by
  change (λ_ Xw.bo).inv = (d.codeWordIso R hV hp pass Xw.word).hom ≫
    (λ_ _).inv ≫ ((Iso.refl _) ⊗ᵢ (d.codeWordIso R hV hp pass Xw.word)).inv
  simp

/-- The right unitor is read from words. -/
theorem rightUnitor_fromWords :
    (ρ_ Xw).hom = fromWords (Xw := Xw ⊗ 𝟙_ _) (Yw := Xw) (ρ_ (wd Xw)).hom := by
  change (ρ_ Xw.bo).hom = ((d.codeWordIso R hV hp pass Xw.word) ⊗ᵢ (Iso.refl _)).hom ≫
    (ρ_ _).hom ≫ (d.codeWordIso R hV hp pass Xw.word).inv
  simp

/-- The inverse right unitor is read from words. -/
theorem rightUnitor_inv_fromWords :
    (ρ_ Xw).inv = fromWords (Xw := Xw) (Yw := Xw ⊗ 𝟙_ _) (ρ_ (wd Xw)).inv := by
  change (ρ_ Xw.bo).inv = (d.codeWordIso R hV hp pass Xw.word).hom ≫
    (ρ_ _).inv ≫ ((d.codeWordIso R hV hp pass Xw.word) ⊗ᵢ (Iso.refl _)).inv
  simp

/-- Reading from words commutes with adjoints. -/
theorem adjoint_fromWords (g : wd Xw ⟶ wd Yw) :
    (d.codeDagger R hV hp pass).adjoint (fromWords g) =
      fromWords ((ReadWords.dagger (d.codeWordRead R hV hp pass) BimCat.bimMonoidalDagger).adjoint g) := by
  change BimCat.adj ((d.codeWordIso R hV hp pass Xw.word).hom ≫ g.hom ≫
      (d.codeWordIso R hV hp pass Yw.word).inv) =
    (d.codeWordIso R hV hp pass Yw.word).hom ≫ BimCat.adj g.hom ≫ (d.codeWordIso R hV hp pass Xw.word).inv
  rw [BimWordRealization.adj_comp, BimWordRealization.adj_comp, codeWordIso_adj, codeWordIso_adj_inv,
    Category.assoc]

end Laws

variable (d R hV hp pass)

set_option backward.proofsInPublic true in
/-- **The point class of an opened bank**: the scalar multiples of the maps read from the actual
class of the bank on the words in the carriers. -/
def bankPointClass (B : OpenedBank R hV hp (d.codeCar sort) (d.code_word_pass R hV hp pass)) (p : Bool) :
    PointClass (d.codeLine R hV hp pass p) (Fin (d.codeFamily.slotCount sort p)) (d.codePos R hV hp pass p) where
  mem {Xw Yw} f := ∃ (c : ℂ) (g : wd Xw ⟶ wd Yw),
    g ∈ (wordAct R hV hp (d.codeCar sort) (d.code_word_pass R hV hp pass) B).actual ∧ f = c • fromWords g
  comp := by
    rintro _ _ _ _ _ ⟨c, g, hg, rfl⟩ ⟨c', g', hg', rfl⟩
    refine ⟨c * c', g ≫ g', (wordAct R hV hp _ _ B).comp_mem hg hg', ?_⟩
    rw [Linear.smul_comp, Linear.comp_smul, fromWords_comp, smul_smul, mul_comm]
  whiskerLeft := by
    rintro Ww _ _ _ ⟨c, g, hg, rfl⟩
    exact ⟨c, wd Ww ◁ g, (wordAct R hV hp _ _ B).whiskerLeft_mem _ hg, by
      rw [MonoidalLinear.whiskerLeft_smul, whiskerLeft_fromWords]⟩
  whiskerRight := by
    rintro _ _ _ ⟨c, g, hg, rfl⟩ Ww
    exact ⟨c, g ▷ wd Ww, (wordAct R hV hp _ _ B).whiskerRight_mem _ hg, by
      rw [MonoidalLinear.smul_whiskerRight, fromWords_whiskerRight]⟩
  smul := by
    rintro _ _ c' _ ⟨c, g, hg, rfl⟩
    exact ⟨c' * c, g, hg, by rw [smul_smul]⟩
  associator_hom Xw Yw Zw := ⟨1, _, (wordAct R hV hp _ _ B).associator_mem _ _ _, by
    rw [one_smul, associator_fromWords]⟩
  associator_inv Xw Yw Zw := ⟨1, _, by
      have h := (wordAct R hV hp _ _ B).adjoint_mem ((wordAct R hV hp _ _ B).associator_mem
        (wd Xw) (wd Yw) (wd Zw))
      rwa [MonoidalDagger.adjoint_associator] at h, by
    rw [one_smul, associator_inv_fromWords]⟩
  leftUnitor_hom Xw := ⟨1, _, (wordAct R hV hp _ _ B).leftUnitor_mem _, by
    rw [one_smul, leftUnitor_fromWords]⟩
  leftUnitor_inv Xw := ⟨1, _, by
      have h := (wordAct R hV hp _ _ B).adjoint_mem ((wordAct R hV hp _ _ B).leftUnitor_mem (wd Xw))
      rwa [MonoidalDagger.adjoint_leftUnitor] at h, by
    rw [one_smul, leftUnitor_inv_fromWords]⟩
  rightUnitor_hom Xw := ⟨1, _, (wordAct R hV hp _ _ B).rightUnitor_mem _, by
    rw [one_smul, rightUnitor_fromWords]⟩
  rightUnitor_inv Xw := ⟨1, _, by
      have h := (wordAct R hV hp _ _ B).adjoint_mem ((wordAct R hV hp _ _ B).rightUnitor_mem (wd Xw))
      rwa [MonoidalDagger.adjoint_rightUnitor] at h, by
    rw [one_smul, rightUnitor_inv_fromWords]⟩

variable {d R hV hp pass}

/-- Reading from words is additive. -/
theorem fromWords_add {Xw Yw : BalObj (openedLetters (d.codeLetters R hV hp pass))} (g g' : wd Xw ⟶ wd Yw) :
    fromWords (g + g') = fromWords g + fromWords g' := by
  change (d.codeWordIso R hV hp pass Xw.word).hom ≫ (g.hom + g'.hom) ≫
      (d.codeWordIso R hV hp pass Yw.word).inv =
    (d.codeWordIso R hV hp pass Xw.word).hom ≫ g.hom ≫ (d.codeWordIso R hV hp pass Yw.word).inv +
      (d.codeWordIso R hV hp pass Xw.word).hom ≫ g'.hom ≫ (d.codeWordIso R hV hp pass Yw.word).inv
  rw [Preadditive.add_comp, Preadditive.comp_add]

/-- Reading from words is homogeneous. -/
theorem fromWords_smul {Xw Yw : BalObj (openedLetters (d.codeLetters R hV hp pass))} (c : ℂ)
    (g : wd Xw ⟶ wd Yw) : fromWords (c • g) = c • fromWords g := by
  change (d.codeWordIso R hV hp pass Xw.word).hom ≫ (c • g.hom) ≫ (d.codeWordIso R hV hp pass Yw.word).inv =
    c • ((d.codeWordIso R hV hp pass Xw.word).hom ≫ g.hom ≫ (d.codeWordIso R hV hp pass Yw.word).inv)
  rw [Linear.smul_comp, Linear.comp_smul]

/-- The map read from the zero word map is zero. -/
theorem fromWords_zero {Xw Yw : BalObj (openedLetters (d.codeLetters R hV hp pass))} :
    fromWords (0 : wd Xw ⟶ wd Yw) = 0 := by
  have h := fromWords_smul (0 : ℂ) (0 : wd Xw ⟶ wd Yw)
  rwa [zero_smul, zero_smul] at h

/-- The reading from the words as a linear map. -/
def fromWordsLin (Xw Yw : BalObj (openedLetters (d.codeLetters R hV hp pass))) :
    (wd Xw ⟶ wd Yw) →ₗ[ℂ] (Xw ⟶ Yw) where
  toFun := fromWords
  map_add' := fromWords_add
  map_smul' := fromWords_smul

variable (B : OpenedBank R hV hp (d.codeCar sort) (d.code_word_pass R hV hp pass)) (p : Bool)

/-- **The point class of an opened bank is closed under adjoints.** -/
theorem bankPointClass_adjoint {Xw Yw : BalObj (openedLetters (d.codeLetters R hV hp pass))} {f : Xw ⟶ Yw}
    (hf : (d.bankPointClass R hV hp pass B p).mem f) :
    (d.bankPointClass R hV hp pass B p).mem ((d.codeDagger R hV hp pass).adjoint f) := by
  obtain ⟨c, g, hg, rfl⟩ := hf
  refine ⟨starRingEnd ℂ c, _, (wordAct R hV hp _ _ B).adjoint_mem hg, ?_⟩
  rw [LinearMap.map_smulₛₗ, adjoint_fromWords]

/-- **The point class of an opened bank has finitely many rays at every closed boundary** (Lemma 17.24:
the class there is the image of the bank under one linear map). -/
theorem bankPointClass_finite (Yw : BalObj (openedLetters (d.codeLetters R hV hp pass))) :
    (projectiveRay ℂ '' {f : Yw ⟶ 𝟙_ _ | (d.bankPointClass R hV hp pass B p).mem f}).Finite := by
  have hfin := wordAct_finite R hV hp (d.codeCar sort) (d.code_word_pass R hV hp pass) B (wd Yw)
    (wd (𝟙_ (BalObj (openedLetters (d.codeLetters R hV hp pass)))))
  refine ((hfin.image (fun l => l.map (fromWordsLin Yw (𝟙_ _)))).insert ⊥).subset ?_
  rintro _ ⟨f, ⟨c, g, hg, rfl⟩, rfl⟩
  by_cases h0 : c = 0 ∨ g = 0
  · left
    rcases h0 with h0 | h0 <;> simp [projectiveRay, h0, fromWords_zero]
  · right
    rw [not_or] at h0
    refine ⟨ℂ ∙ g, ⟨g, hg, h0.2, rfl⟩, ?_⟩
    change Submodule.map (fromWordsLin Yw (𝟙_ _)) (ℂ ∙ g) = projectiveRay ℂ (c • fromWords g)
    rw [Submodule.map_span, Set.image_singleton, projectiveRay,
      Submodule.span_singleton_smul_eq (IsUnit.mk0 _ h0.1)]
    rfl

variable (d R hV hp pass)

/-- **The class of actual arrows of the opened code from an opened bank** (Lemma 15.16): the
point class of the bank, closed under adjoints and of finite type, gives `CodeActual` once it contains
the product, unit, reader, COPY, counit, passages and unit sum of the opened code. -/
def codeActualOfBank
    (unit_act : (d.bankPointClass R hV hp pass B p).mem (d.codeAlgebra R hV hp pass p).unit)
    (mul_act : (d.bankPointClass R hV hp pass B p).mem (d.codeAlgebra R hV hp pass p).mul)
    (reader_act : (d.bankPointClass R hV hp pass B p).mem (copiesReader (d.codeDagger R hV hp pass)
      (d.codePos R hV hp pass p) (d.codeAlgebra R hV hp pass p).obj (d.codeProj R hV hp pass p)))
    (copy_act : (d.bankPointClass R hV hp pass B p).mem
      (copiesCopy (d.codeDagger R hV hp pass) (d.codePos R hV hp pass p)))
    (counit_act : (d.bankPointClass R hV hp pass B p).mem
      (copiesCounit (d.codeDagger R hV hp pass) (d.codePos R hV hp pass p)))
    (passStrand_act : (d.bankPointClass R hV hp pass B p).mem (copiesPass (d.codeDagger R hV hp pass)
      (d.codePos R hV hp pass p) (d.codeAlgebra R hV hp pass p).obj))
    (passCode_act : (d.bankPointClass R hV hp pass B p).mem (copiesPass (d.codeDagger R hV hp pass)
      (d.codePos R hV hp pass p) (d.codeLine R hV hp pass p)))
    (unitSum_act : (d.bankPointClass R hV hp pass B p).mem (∑ a, d.codePos R hV hp pass p a)) :
    CodeActual (d := d) (R := R) (hV := hV) (hp := hp) (pass := pass) p where
  act := d.bankPointClass R hV hp pass B p
  act_adjoint := bankPointClass_adjoint B p
  unit_act := unit_act
  mul_act := mul_act
  reader_act := reader_act
  copy_act := copy_act
  counit_act := counit_act
  passStrand_act := passStrand_act
  passCode_act := passCode_act
  unitSum_act := unitSum_act
  finite := bankPointClass_finite B p

/-- **The opened fine strand at a component is a strand component, from an opened bank on the words in
the strands and the copies** (Lemma 15.16) containing the product, unit, reader, COPY, counit,
passages and unit sum of the opened code. -/
def strandComponentOfBank (hk : 0 < (cornerRefFrobenius hV).k)
    (full : ∀ s, d.codeFamily.slotCount sort s = Fintype.card (d.codeFamily.X s))
    (vac : Fin (d.codeFamily.slotCount sort p))
    (hz : Vᴴ * rightMulM (d.codeFamily.compMulOf sort R.ι) (slotIdem R p vac (d.root p)) = Vᴴ)
    (hmin : ∀ z, PassingProj (d.codeFamily.compMulOf sort R.ι) R.unitCol R.specialDaggerFrobenius
      (d.strandPassages R) z → z * (V * Vᴴ) = V * Vᴴ ∨ z * (V * Vᴴ) = 0)
    (unit_act : (d.bankPointClass R hV hp pass B p).mem (d.codeAlgebra R hV hp pass p).unit)
    (mul_act : (d.bankPointClass R hV hp pass B p).mem (d.codeAlgebra R hV hp pass p).mul)
    (reader_act : (d.bankPointClass R hV hp pass B p).mem (copiesReader (d.codeDagger R hV hp pass)
      (d.codePos R hV hp pass p) (d.codeAlgebra R hV hp pass p).obj (d.codeProj R hV hp pass p)))
    (copy_act : (d.bankPointClass R hV hp pass B p).mem
      (copiesCopy (d.codeDagger R hV hp pass) (d.codePos R hV hp pass p)))
    (counit_act : (d.bankPointClass R hV hp pass B p).mem
      (copiesCounit (d.codeDagger R hV hp pass) (d.codePos R hV hp pass p)))
    (passStrand_act : (d.bankPointClass R hV hp pass B p).mem (copiesPass (d.codeDagger R hV hp pass)
      (d.codePos R hV hp pass p) (d.codeAlgebra R hV hp pass p).obj))
    (passCode_act : (d.bankPointClass R hV hp pass B p).mem (copiesPass (d.codeDagger R hV hp pass)
      (d.codePos R hV hp pass p) (d.codeLine R hV hp pass p)))
    (unitSum_act : (d.bankPointClass R hV hp pass B p).mem (∑ a, d.codePos R hV hp pass p a)) :
    StrandComponent (d.fineRead R hV hp pass hk) :=
  d.strandComponentOfFineActual R hV hp pass hk p full vac hz hmin
    (d.codeActualOfBank R hV hp pass B p unit_act mul_act reader_act copy_act counit_act passStrand_act
      passCode_act unitSum_act)

end FineCodeData

end SymPlGH.Evaluation.Odd.Fine
