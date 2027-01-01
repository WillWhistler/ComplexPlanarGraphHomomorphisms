module

public import SymPlGH.Evaluation.Odd.Chains.WordsCableTransport

/-!
# Composing maps carried along equalities of objects

Agreement along equalities of objects (`HomTr`) is transitive and symmetric, is implied by equality, holds between a
map and its conjugate by coherences of equal objects, and passes from words read as bimodules to their readings.
For words read as bimodules the forms with products of readings (`Re A ⊗ Re B`) are stated separately, so that maps
of products of words compose with maps of products of readings without unfolding the readings.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure

section Cat

variable {C : Type*} [Category C]

namespace HomTr

/-- Agreement along equalities is transitive. -/
theorem trans' {X₁ Y₁ X₂ Y₂ X₃ Y₃ : C} {a : X₁ = X₂} {b : Y₁ = Y₂} {c : X₂ = X₃} {d : Y₂ = Y₃}
    {f₁ : X₁ ⟶ Y₁} {f₂ : X₂ ⟶ Y₂} {f₃ : X₃ ⟶ Y₃} (h : HomTr a b f₁ f₂) (h' : HomTr c d f₂ f₃) :
    HomTr (a.trans c) (b.trans d) f₁ f₃ := by
  subst a b c d
  exact (HomTr.eq h).trans h'

/-- Agreement along equalities is symmetric. -/
theorem symm {X₁ Y₁ X₂ Y₂ : C} {a : X₁ = X₂} {b : Y₁ = Y₂} {f₁ : X₁ ⟶ Y₁} {f₂ : X₂ ⟶ Y₂}
    (h : HomTr a b f₁ f₂) : HomTr a.symm b.symm f₂ f₁ := by
  subst a b
  unfold HomTr at *
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at *
  exact h.symm

/-- Equal maps agree along reflexive equalities. -/
theorem of_eq {X Y : C} {f₁ f₂ : X ⟶ Y} (h : f₁ = f₂) : HomTr rfl rfl f₁ f₂ := by
  subst h
  exact HomTr.refl _

/-- A map agrees with its conjugate by the coherences of equal objects. -/
theorem conj {X Y X' Y' : C} (a : X = X') (b : Y = Y') (f : X ⟶ Y) :
    HomTr a b f (eqToHom a.symm ≫ f ≫ eqToHom b) := by
  subst a b
  unfold HomTr
  simp

/-- A map equal to `g` followed by two transport maps agrees with `g` along the composite equality. -/
theorem of_comp_eqToHom {X Y Z Z' : C} {f : X ⟶ Z'} {g : X ⟶ Y} (e₁ : Y = Z) (e₂ : Z = Z')
    (h : f = g ≫ eqToHom e₁ ≫ eqToHom e₂) : HomTr rfl (e₁.trans e₂).symm f g := by
  subst e₁ e₂ h
  simp [HomTr]

/-- Agreement of maps of an induced category gives agreement of the underlying maps. -/
theorem induced {𝒟 𝒞' : Type*} [Category 𝒞'] {G : 𝒟 → 𝒞'} {X₁ Y₁ X₂ Y₂ : InducedCategory 𝒞' G} {a : X₁ = X₂}
    {b : Y₁ = Y₂} {f₁ : X₁ ⟶ Y₁} {f₂ : X₂ ⟶ Y₂} (h : HomTr a b f₁ f₂) :
    HomTr (congrArg G a) (congrArg G b) f₁.hom f₂.hom := by
  subst a b
  rw [HomTr.eq h]
  exact HomTr.refl _

end HomTr

/-- Three coherences around a coherence are one coherence. -/
theorem eqToHom_three {X X' Y' Y : C} {f : X ⟶ Y} {g : X' ⟶ Y'} (a : X = X') (b : X' = Y') (c : Y' = Y)
    (h : f = eqToHom a ≫ g ≫ eqToHom c) (hg : g = eqToHom b) : f = eqToHom ((a.trans b).trans c) := by
  rw [h, hg]
  simp

end Cat

section Monoidal

variable {C : Type*} [Category C] [MonoidalCategory C]

namespace HomTr

/-- A crossing agrees with its conjugate by coherences of equal objects on both factors. -/
theorem conj₂ {X Y X' Y' : C} (a : X = X') (b : Y = Y') (f : X ⊗ Y ⟶ Y ⊗ X) :
    HomTr (congrArg₂ (· ⊗ ·) a b) (congrArg₂ (· ⊗ ·) b a) f
      ((eqToHom a.symm ⊗ₘ eqToHom b.symm) ≫ f ≫ (eqToHom b ⊗ₘ eqToHom a)) := by
  subst a b
  unfold HomTr
  simp

/-- A crossing carried along two coherences of the crossed object agrees with the crossing. -/
theorem cross {W T T' T'' : C} (τ : T = T') (κ : T' = T'') {c : W ⊗ T'' ⟶ T'' ⊗ W} {r : T' ⟶ T''}
    {ra : T'' ⟶ T'} {m : W ⊗ T' ⟶ T' ⊗ W} {P : W ⊗ T ⟶ T ⊗ W}
    (h₁ : P = (W ◁ eqToHom τ) ≫ m ≫ (eqToHom τ.symm ▷ W)) (h₂ : m = (W ◁ r) ≫ c ≫ (ra ▷ W))
    (hr : r = eqToHom κ) (hra : ra = eqToHom κ.symm) :
    HomTr (congrArg₂ (· ⊗ ·) (rfl : W = W) (τ.trans κ)) (congrArg₂ (· ⊗ ·) (τ.trans κ) (rfl : W = W)) P c := by
  subst h₁ h₂ hr hra τ κ
  unfold HomTr
  simp

/-- A crossing `(Kᴴ ▷ T) P (T ◁ K)` agrees with `(K'ᴴ ▷ T') c (T' ◁ K')` when `K`, `Kᴴ` and `P` agree with
`K'`, `K'ᴴ` and `c`. -/
theorem sandwich {W U U' T T' : C} {s : U = U'} {p : W ⊗ T = W ⊗ T'} {q : T ⊗ W = T' ⊗ W} {K : W ⟶ U}
    {K' : W ⟶ U'} {Ka : U ⟶ W} {Ka' : U' ⟶ W} {P : W ⊗ T ⟶ T ⊗ W} {c : W ⊗ T' ⟶ T' ⊗ W}
    (hK : HomTr rfl s K K') (hKa : HomTr s rfl Ka Ka') (hP : HomTr p q P c) (t : T = T') :
    HomTr (congrArg₂ (· ⊗ ·) s t) (congrArg₂ (· ⊗ ·) t s) ((Ka ▷ T) ≫ P ≫ (T ◁ K))
      ((Ka' ▷ T') ≫ c ≫ (T' ◁ K')) := by
  subst s t
  unfold HomTr at *
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at *
  rw [hK, hKa, hP]

end HomTr

end Monoidal

section Words

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {L : Type} {read : L → BimCat F}

local notation "Re" => SymPlGH.Decision.Spaces.Words.real read


/-- Conjugating by an isomorphism of words and reading back through it returns the reading of the map. -/
theorem iso_conj_hom {P Q : ReadWords.Words read} (i : P ≅ Q) (R : P ⟶ P) :
    i.hom.hom ≫ (i.inv ≫ R ≫ i.hom).hom ≫ i.inv.hom = R.hom :=
  congrArg InducedCategory.Hom.hom (show i.hom ≫ (i.inv ≫ R ≫ i.hom) ≫ i.inv = R by simp)

namespace HomTr

/-- Agreement with the reading of `f` passes to any map equal to that reading. -/
theorem trans_eq_reading {A B A' B' : ReadWords.Words read} {X₁ Y₁ : BimCat F} {p : X₁ = Re A ⊗ Re B}
    {q : Y₁ = Re A' ⊗ Re B'} {f : A ⊗ B ⟶ A' ⊗ B'} {k : Re A ⊗ Re B ⟶ Re A' ⊗ Re B'} {h : X₁ ⟶ Y₁}
    (e' : HomTr p q h (f.hom : Re A ⊗ Re B ⟶ Re A' ⊗ Re B')) (e : f.hom = k) : HomTr p q h k := by
  rw [← e]
  exact e'

/-- Agreement with `k` passes to the reading of any word map whose reading is `k`. -/
theorem trans_reading_eq {A B A' B' : ReadWords.Words read} {X₁ Y₁ : BimCat F} {p : X₁ = Re A ⊗ Re B}
    {q : Y₁ = Re A' ⊗ Re B'} {g : A ⊗ B ⟶ A' ⊗ B'} {k : Re A ⊗ Re B ⟶ Re A' ⊗ Re B'} {h : X₁ ⟶ Y₁}
    (e' : HomTr p q h k) (e : g.hom = k) : HomTr p q h (g.hom : Re A ⊗ Re B ⟶ Re A' ⊗ Re B') := by
  rw [e]
  exact e'

/-- Agreement of crossings of words gives agreement of the crossings of their readings. -/
theorem induced_tensor {A B A₂ B₂ : ReadWords.Words read} (ρ : A = A₂) (σ : B = B₂) {f : A ⊗ B ⟶ B ⊗ A}
    {g : A₂ ⊗ B₂ ⟶ B₂ ⊗ A₂} (h : HomTr (congrArg₂ (· ⊗ ·) ρ σ) (congrArg₂ (· ⊗ ·) σ ρ) f g) :
    HomTr (congrArg₂ (· ⊗ ·) (congrArg Re ρ) (congrArg Re σ)) (congrArg₂ (· ⊗ ·) (congrArg Re σ) (congrArg Re ρ))
      (f.hom : Re A ⊗ Re B ⟶ Re B ⊗ Re A) (g.hom : Re A₂ ⊗ Re B₂ ⟶ Re B₂ ⊗ Re A₂) := by
  subst ρ σ
  rw [HomTr.eq h]
  exact HomTr.refl _

variable {act : ActualClass (ReadWords.dagger read (BimCat.bimMonoidalDagger (F := F)))}
  {D : ChainData (ReadWords.dagger read (BimCat.bimMonoidalDagger (F := F))) act}

/-- Agreement of passages through a word, along an equality of the lists of the passing words, gives agreement of
their readings. -/
theorem induced_list {l₁ l₂ : List Bool} {h : l₁ = l₂} (T : List Bool)
    {f : D.wordObj l₁ ⊗ D.wordObj T ⟶ D.wordObj T ⊗ D.wordObj l₁}
    {g : D.wordObj l₂ ⊗ D.wordObj T ⟶ D.wordObj T ⊗ D.wordObj l₂}
    (e : HomTr (congrArg (fun l => D.wordObj l ⊗ D.wordObj T) h) (congrArg (fun l => D.wordObj T ⊗ D.wordObj l) h)
      f g) :
    HomTr (congrArg₂ (· ⊗ ·) (congrArg (fun l => Re (D.wordObj l)) h) (rfl : Re (D.wordObj T) = _))
      (congrArg₂ (· ⊗ ·) (rfl : Re (D.wordObj T) = _) (congrArg (fun l => Re (D.wordObj l)) h))
      (f.hom : Re (D.wordObj l₁) ⊗ Re (D.wordObj T) ⟶ Re (D.wordObj T) ⊗ Re (D.wordObj l₁))
      (g.hom : Re (D.wordObj l₂) ⊗ Re (D.wordObj T) ⟶ Re (D.wordObj T) ⊗ Re (D.wordObj l₂)) := by
  subst h
  rw [HomTr.eq e]
  exact HomTr.refl _

end HomTr

end Words

end SymPlGH.Evaluation.Odd.Chains
