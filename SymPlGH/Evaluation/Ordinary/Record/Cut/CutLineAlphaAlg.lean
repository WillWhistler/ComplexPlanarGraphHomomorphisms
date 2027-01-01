module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutLineAlpha
public import SymPlGH.Evaluation.Ordinary.Record.Strands.UnitImplBlocks

/-!
# The neutral isomorphism of a field line is an isomorphism of algebras

See Lemma 17.19.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Symmetric
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter CompiledRole LineLetter)
open scoped Matrix Kronecker

universe u v

section Generic

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {Lo Lb A : C} (c₁ : 𝟙_ C ⟶ Lo ⊗ Lb)
  (k₁ : Lo ⊗ Lb ⟶ 𝟙_ C)

/-- **A point beside the line is recovered by the cup and the cap** when the cap closes the cup. -/
theorem linePoint_whisker (hck : c₁ ≫ k₁ = 𝟙 _) (g : 𝟙_ C ⟶ A) :
    linePoint c₁ k₁ ((λ_ Lo).inv ≫ (g ▷ Lo)) = g := by
  unfold linePoint
  calc c₁ ≫ (((λ_ Lo).inv ≫ (g ▷ Lo)) ▷ Lb) ≫ (α_ A Lo Lb).hom ≫ (A ◁ k₁) ≫ (ρ_ A).hom
      = c₁ ≫ ((λ_ Lo).inv ▷ Lb) ≫ (α_ (𝟙_ C) Lo Lb).hom ≫ (g ▷ (Lo ⊗ Lb)) ≫ (A ◁ k₁) ≫ (ρ_ A).hom := by
        rw [comp_whiskerRight, Category.assoc, associator_naturality_left_assoc]
    _ = c₁ ≫ ((λ_ Lo).inv ▷ Lb) ≫ (α_ (𝟙_ C) Lo Lb).hom ≫ ((𝟙_ C) ◁ k₁) ≫ (g ▷ 𝟙_ C) ≫ (ρ_ A).hom := by
        rw [← whisker_exchange_assoc]
    _ = (c₁ ≫ k₁) ≫ (ρ_ (𝟙_ C)).inv ≫ (g ▷ 𝟙_ C) ≫ (ρ_ A).hom := by monoidal
    _ = g := by rw [hck, Category.id_comp, rightUnitor_naturality, Iso.inv_hom_id_assoc]

/-- **The point of a map into a strand beside a line on its right**: the dual cup, the map, and the dual cap. -/
def linePointR (c₂ : 𝟙_ C ⟶ Lb ⊗ Lo) (k₂ : Lb ⊗ Lo ⟶ 𝟙_ C) (ψ : Lo ⟶ Lo ⊗ A) : 𝟙_ C ⟶ A :=
  c₂ ≫ (Lb ◁ ψ) ≫ (α_ Lb Lo A).inv ≫ (k₂ ▷ A) ≫ (λ_ A).hom

/-- **Every map from a line into the line beside a strand is a point of the strand beside the line**, the mirror of
`linePoint_spec`. -/
theorem linePointR_spec (c₂ : 𝟙_ C ⟶ Lb ⊗ Lo) (k₂ : Lb ⊗ Lo ⟶ 𝟙_ C)
    (hz : (ρ_ Lo).inv ≫ (Lo ◁ c₂) ≫ (α_ Lo Lb Lo).inv ≫ (k₁ ▷ Lo) ≫ (λ_ Lo).hom = 𝟙 Lo)
    (hs : (k₁ ▷ Lo) ≫ (λ_ Lo).hom = (α_ Lo Lb Lo).hom ≫ (Lo ◁ k₂) ≫ (ρ_ Lo).hom) (ψ : Lo ⟶ Lo ⊗ A) :
    ψ = (ρ_ Lo).inv ≫ (Lo ◁ linePointR c₂ k₂ ψ) := by
  have glue : (α_ Lo Lb (Lo ⊗ A)).inv ≫ (k₁ ▷ (Lo ⊗ A)) ≫ (λ_ (Lo ⊗ A)).hom =
      (Lo ◁ (α_ Lb Lo A).inv) ≫ (Lo ◁ (k₂ ▷ A)) ≫ (Lo ◁ (λ_ A).hom) ≫ (ρ_ _).inv ≫
        (𝟙 (Lo ⊗ A) ▷ 𝟙_ C) ≫ (ρ_ _).hom := by
    calc _ = (α_ Lo Lb (Lo ⊗ A)).inv ≫ (α_ (Lo ⊗ Lb) Lo A).inv ≫ (((k₁ ▷ Lo) ≫ (λ_ Lo).hom) ▷ A) ≫
          (𝟙 Lo ▷ A) := by monoidal
      _ = (α_ Lo Lb (Lo ⊗ A)).inv ≫ (α_ (Lo ⊗ Lb) Lo A).inv ≫
          (((α_ Lo Lb Lo).hom ≫ (Lo ◁ k₂) ≫ (ρ_ Lo).hom) ▷ A) ≫ (𝟙 Lo ▷ A) := by rw [hs]
      _ = _ := by monoidal
  calc ψ = ((ρ_ Lo).inv ≫ (Lo ◁ c₂) ≫ (α_ Lo Lb Lo).inv ≫ (k₁ ▷ Lo) ≫ (λ_ Lo).hom) ≫ ψ := by
        rw [hz, Category.id_comp]
    _ = (ρ_ Lo).inv ≫ (Lo ◁ (c₂ ≫ (Lb ◁ ψ))) ≫ (α_ Lo Lb (Lo ⊗ A)).inv ≫ (k₁ ▷ (Lo ⊗ A)) ≫
          (λ_ (Lo ⊗ A)).hom := by
        simp only [Category.assoc]
        rw [← leftUnitor_naturality, ← whisker_exchange_assoc, ← associator_inv_naturality_right_assoc,
          ← MonoidalCategory.whiskerLeft_comp_assoc]
    _ = _ := by
        rw [glue]
        simp only [linePointR, MonoidalCategory.whiskerLeft_comp, Category.assoc]
        monoidal

/-- **A point beside the line on its right is recovered by the dual cup and cap.** -/
theorem linePointR_whisker (c₂ : 𝟙_ C ⟶ Lb ⊗ Lo) (k₂ : Lb ⊗ Lo ⟶ 𝟙_ C) (hck : c₂ ≫ k₂ = 𝟙 _) (g : 𝟙_ C ⟶ A) :
    linePointR c₂ k₂ ((ρ_ Lo).inv ≫ (Lo ◁ g)) = g := by
  unfold linePointR
  calc c₂ ≫ (Lb ◁ ((ρ_ Lo).inv ≫ (Lo ◁ g))) ≫ (α_ Lb Lo A).inv ≫ (k₂ ▷ A) ≫ (λ_ A).hom
      = c₂ ≫ (Lb ◁ (ρ_ Lo).inv) ≫ (α_ Lb Lo (𝟙_ C)).inv ≫ ((Lb ⊗ Lo) ◁ g) ≫ (k₂ ▷ A) ≫ (λ_ A).hom := by
        rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, associator_inv_naturality_right_assoc]
    _ = c₂ ≫ (Lb ◁ (ρ_ Lo).inv) ≫ (α_ Lb Lo (𝟙_ C)).inv ≫ (k₂ ▷ 𝟙_ C) ≫ (𝟙_ C ◁ g) ≫ (λ_ A).hom := by
        rw [whisker_exchange_assoc]
    _ = (c₂ ≫ k₂) ≫ (λ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ g) ≫ (λ_ A).hom := by monoidal
    _ = g := by rw [hck, Category.id_comp, leftUnitor_naturality, Iso.inv_hom_id_assoc]

end Generic

section Dagger

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] (d : MonoidalDagger Q)

/-- **A unitary intertwining two maps intertwines their adjoints.** -/
theorem unitary_adjoint_intertwine {X Y : Q} (σ : X ⟶ Y) (h1 : σ ≫ d.adjoint σ = 𝟙 _)
    (h2 : d.adjoint σ ≫ σ = 𝟙 _) (f : X ⟶ X) (g : Y ⟶ Y) (h : f ≫ σ = σ ≫ g) :
    d.adjoint f ≫ σ = σ ≫ d.adjoint g := by
  have h' : d.adjoint σ ≫ d.adjoint f = d.adjoint g ≫ d.adjoint σ := by
    rw [← d.adjoint_comp, h, d.adjoint_comp]
  calc d.adjoint f ≫ σ = (σ ≫ d.adjoint σ) ≫ d.adjoint f ≫ σ := by rw [h1, Category.id_comp]
    _ = σ ≫ (d.adjoint σ ≫ d.adjoint f) ≫ σ := by simp only [Category.assoc]
    _ = σ ≫ d.adjoint g ≫ (d.adjoint σ ≫ σ) := by rw [h']; simp only [Category.assoc]
    _ = σ ≫ d.adjoint g := by rw [h2, Category.comp_id]

/-- **A map with a left inverse adjoint cancels on the left.** -/
theorem unitary_cancel {X Y Z : Q} (σ : X ⟶ Y) (h2 : d.adjoint σ ≫ σ = 𝟙 _) (f g : Y ⟶ Z)
    (h : σ ≫ f = σ ≫ g) : f = g := by
  calc f = (d.adjoint σ ≫ σ) ≫ f := by rw [h2, Category.id_comp]
    _ = (d.adjoint σ ≫ σ) ≫ g := by rw [Category.assoc, h, ← Category.assoc]
    _ = g := by rw [h2, Category.id_comp]

end Dagger

section Reading

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} {P : PaletteData L}
  {W : Type} {words : W → List (LineLetter L.period)}
  {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading d (statePalette P words))

variable (P words) in
/-- **The exchange of the strand past a line is natural for every matrix of the strand** Lemma 17.8. -/
theorem lineSwap_natural_mat (ℓ : LineLetter L.period) (o : Bool)
    (x : Mat (statePalette P words).dim (.letter (some CompiledLetter.even)) (.letter (some CompiledLetter.even))) :
    (statePalette P words).read' (lineSwapDiag P words ℓ o) *
        (Matrix.kroneckerMap (· * ·) (1 : Mat (statePalette P words).dim (.letter (some (CompiledLetter.line ℓ.1 ℓ.2)))
          (.letter (some (CompiledLetter.line ℓ.1 ℓ.2)))) x : Mat (statePalette P words).dim
            (.tensor (.letter (some (CompiledLetter.line ℓ.1 ℓ.2))) (.letter (some CompiledLetter.even)))
            (.tensor (.letter (some (CompiledLetter.line ℓ.1 ℓ.2))) (.letter (some CompiledLetter.even)))) =
      (Matrix.kroneckerMap (· * ·) x (1 : Mat (statePalette P words).dim (.letter (some (CompiledLetter.line ℓ.1 ℓ.2)))
          (.letter (some (CompiledLetter.line ℓ.1 ℓ.2)))) : Mat (statePalette P words).dim
            (.tensor (.letter (some CompiledLetter.even)) (.letter (some (CompiledLetter.line ℓ.1 ℓ.2))))
            (.tensor (.letter (some CompiledLetter.even)) (.letter (some (CompiledLetter.line ℓ.1 ℓ.2))))) *
        (statePalette P words).read' (lineSwapDiag P words ℓ o) := by
  refine stateExp_injective P words (X := .tensor (.letter (some (CompiledLetter.line ℓ.1 ℓ.2)))
    (.letter (some CompiledLetter.even))) (Y := .tensor (.letter (some CompiledLetter.even))
    (.letter (some (CompiledLetter.line ℓ.1 ℓ.2)))) ?_
  obtain ⟨r, dd⟩ := ℓ
  have hlc : (lineCol P (r, dd))ᴴ * lineCol P (r, dd) = 1 := by
    have h := congrFun (congrFun (palLineState_isometry P (r, dd)) ()) ()
    ext i j
    fin_cases i
    fin_cases j
    simpa [Matrix.mul_apply, palLineState] using h
  rw [stateExp_mul P words
      (Y := .tensor (.letter (some (CompiledLetter.line r dd))) (.letter (some CompiledLetter.even))),
    stateExp_mul P words
      (Y := .tensor (.letter (some CompiledLetter.even)) (.letter (some (CompiledLetter.line r dd)))),
    stateExp_kron, stateExp_kron, stateExp_one, stateExp_lineSwapDiag, stateRange_line]
  exact swap_nat_host _ (lineCol P (r, dd)) hlc

/-- **The exchange past the line is natural for the product at a reading** (the naturality of the exchange for the
product). -/
theorem swapRead_mul (ℓ : LineLetter L.period) (o : Bool) :
    (_ ◁ mulReadA P words R) ≫ swapRead R ℓ o =
      (α_ _ _ _).inv ≫ (swapRead R ℓ o ▷ _) ≫ (α_ _ _ _).hom ≫ (_ ◁ swapRead R ℓ o) ≫ (α_ _ _ _).inv ≫
        (mulReadA P words R ▷ _) := by
  have h := diag_eq_of_read' P words R (lineSwap_natural₂ P words ℓ o (.gen (mulAGen P words)))
  have he : ∀ X Y : Word (PLetter L.period), d.adjoint (R.e X Y).inv = (R.e X Y).hom := fun X Y => by
    rw [← R.e_unitary, d.adjoint_adjoint]
  simp only [GeneratedReading.diag, d.adjoint_comp, he, R.e_unitary, d.adjoint_whiskerRight,
    d.adjoint_whiskerLeft, d.adjoint_associator, Category.assoc, Iso.inv_hom_id_assoc, tensorHom_id,
    id_tensorHom] at h
  have h' := (cancel_epi _).mp h
  simp only [mulReadA, stateMulA_eq, swapRead, rd, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight,
    Category.assoc]
  rw [reassoc_of% h']
  simp only [← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
    Category.id_comp, Category.comp_id]

/-- **The exchange past the line carries a left multiplication to that by the neutral image.** -/
theorem swapRead_lmulA (r : Fin L.period) (dd o : Bool) (a : 𝟙_ Q ⟶ R.w (.letter (some CompiledLetter.even))) :
    (_ ◁ lmulA P words R a) ≫ swapRead R (r, dd) o =
      swapRead R (r, dd) o ≫ (lmulA P words R (lineAlpha R r dd o a) ▷ _) := by
  have h := lineMul_lmul (swapRead R (r, dd) o) (swapRead R (r, dd) o) (mulReadA P words R)
    ((α_ _ _ _).inv ≫ (mulReadA P words R ▷ _)) (by simpa only [Category.assoc] using swapRead_mul R (r, dd) o)
    a _ (lineAlpha_spec R r dd o a)
  rw [lmulA, h, lmulA]
  simp only [comp_whiskerRight, Category.assoc]
  monoidal

/-- **The cup of a line is closed by its adjoint at a reading.** -/
theorem lineCupRead_adj (r : Fin L.period) (dd : Bool) :
    lineCupRead R r dd ≫ d.adjoint (lineCupRead R r dd) = 𝟙 _ := by
  have h0 : d.adjoint R.e₀.inv = R.e₀.hom := by rw [← R.e₀_unitary, d.adjoint_adjoint]
  have hc : rd R (.gen (lineCupGen P words r dd)) ≫ d.adjoint (rd R (.gen (lineCupGen P words r dd))) = 𝟙 _ := by
    change R.G (stateLineCup P words r dd) ≫ d.adjoint (R.G (stateLineCup P words r dd)) = 𝟙 _
    rw [← R.G_adjoint, ← R.G_comp]
    convert R.G_one Word.empty using 2
    exact Subtype.ext (stateLineCup_adj_mul P words r dd)
  simp only [lineCupRead, d.adjoint_comp, R.e_unitary, h0, Category.assoc, Iso.hom_inv_id_assoc]
  rw [reassoc_of% hc, Iso.inv_hom_id]

/-- **The neutral image is the unique point beside the line**: a point whose exchange past the line is `g` beside
the line has neutral image `g`. -/
theorem lineAlpha_unique (r : Fin L.period) (dd o : Bool) (a g : 𝟙_ Q ⟶ R.w (.letter (some CompiledLetter.even)))
    (h : (ρ_ _).inv ≫ (_ ◁ a) ≫ swapRead R (r, dd) o = (λ_ _).inv ≫ (g ▷ _)) : lineAlpha R r dd o a = g := by
  rw [lineAlpha, h]
  exact linePoint_whisker _ _ (lineCupRead_adj R r dd) g

/-- **The neutral image is multiplicative**: on the product of two points through the left multiplication. -/
theorem lineAlpha_comp_lmulA (r : Fin L.period) (dd o : Bool)
    (a b : 𝟙_ Q ⟶ R.w (.letter (some CompiledLetter.even))) :
    lineAlpha R r dd o (b ≫ lmulA P words R a) = lineAlpha R r dd o b ≫ lmulA P words R (lineAlpha R r dd o a) := by
  apply lineAlpha_unique
  rw [MonoidalCategory.whiskerLeft_comp_assoc, swapRead_lmulA, ← Category.assoc, ← Category.assoc,
    Category.assoc _ _ (swapRead R (r, dd) o), lineAlpha_spec, Category.assoc, ← comp_whiskerRight]

/-- **The exchange past the line is natural for every generated map of the strand at a reading** (Lemma 17.19). -/
theorem swapRead_natural (ℓ : LineLetter L.period) (o : Bool)
    (x : (statePalette P words).homSpan (.letter (some CompiledLetter.even)) (.letter (some CompiledLetter.even))) :
    (_ ◁ R.G x) ≫ swapRead R ℓ o = swapRead R ℓ o ≫ (R.G x ▷ _) := by
  have h1 := R.G_one (.letter (some (CompiledLetter.line ℓ.1 ℓ.2)))
  have hL := R.G_tensor ⟨1, (statePalette P words).one_mem (.letter (some (CompiledLetter.line ℓ.1 ℓ.2)))⟩ x
  have hR := R.G_tensor x ⟨1, (statePalette P words).one_mem (.letter (some (CompiledLetter.line ℓ.1 ℓ.2)))⟩
  rw [h1, id_tensorHom] at hL
  rw [h1, tensorHom_id] at hR
  have hS : rd R (lineSwapDiag P words ℓ o) =
      R.G ⟨(statePalette P words).read' (lineSwapDiag P words ℓ o),
        (statePalette P words).read_mem (lineSwapDiag P words ℓ o)⟩ := (R.G_read' _ _).symm
  have key := (R.G_comp ⟨_, (statePalette P words).tensor_mem
      ((statePalette P words).one_mem (.letter (some (CompiledLetter.line ℓ.1 ℓ.2)))) x.2⟩
    ⟨(statePalette P words).read' (lineSwapDiag P words ℓ o),
      (statePalette P words).read_mem (lineSwapDiag P words ℓ o)⟩).symm.trans
    ((R.G_congr (lineSwap_natural_mat P words ℓ o x.1)).trans
      (R.G_comp ⟨(statePalette P words).read' (lineSwapDiag P words ℓ o),
        (statePalette P words).read_mem (lineSwapDiag P words ℓ o)⟩
        ⟨_, (statePalette P words).tensor_mem x.2
          ((statePalette P words).one_mem (.letter (some (CompiledLetter.line ℓ.1 ℓ.2))))⟩))
  rw [hL, hR, ← hS] at key
  simp only [swapRead, Category.assoc] at key ⊢
  have key' := congrArg (fun t => (R.e _ _).inv ≫ t ≫ (R.e _ _).hom) key
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id] at key'
  exact key'

/-- **The neutral image commutes with every generated map of the strand.** -/
theorem lineAlpha_comp_G (r : Fin L.period) (dd o : Bool) (a : 𝟙_ Q ⟶ R.w (.letter (some CompiledLetter.even)))
    (x : (statePalette P words).homSpan (.letter (some CompiledLetter.even)) (.letter (some CompiledLetter.even))) :
    lineAlpha R r dd o (a ≫ R.G x) = lineAlpha R r dd o a ≫ R.G x := by
  apply lineAlpha_unique
  rw [MonoidalCategory.whiskerLeft_comp_assoc, swapRead_natural, ← Category.assoc, ← Category.assoc,
    Category.assoc _ _ (swapRead R (r, dd) o), lineAlpha_spec, Category.assoc, ← comp_whiskerRight]

/-- **The neutral image is additive.** -/
theorem lineAlpha_add (r : Fin L.period) (dd o : Bool) (a b : 𝟙_ Q ⟶ R.w (.letter (some CompiledLetter.even))) :
    lineAlpha R r dd o (a + b) = lineAlpha R r dd o a + lineAlpha R r dd o b := by
  apply lineAlpha_unique
  rw [MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp, Preadditive.comp_add, lineAlpha_spec,
    lineAlpha_spec, MonoidalPreadditive.add_whiskerRight, Preadditive.comp_add]

/-- **The neutral image is linear.** -/
theorem lineAlpha_smul (r : Fin L.period) (dd o : Bool) (c : ℂ) (a : 𝟙_ Q ⟶ R.w (.letter (some CompiledLetter.even))) :
    lineAlpha R r dd o (c • a) = c • lineAlpha R r dd o a := by
  apply lineAlpha_unique
  rw [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, lineAlpha_spec,
    MonoidalLinear.smul_whiskerRight, Linear.comp_smul]

/-- **The neutral image of the read unit is the read unit** (the naturality of the exchange for the unit). -/
theorem lineAlpha_unit (r : Fin L.period) (dd o : Bool) :
    lineAlpha R r dd o (unitReadA P words R) = unitReadA P words R := by
  apply lineAlpha_unique
  have h := diag_eq_of_read' P words R (lineSwap_natural₀ P words (r, dd) o (.gen (unitAGen P words)))
  simp only [GeneratedReading.diag, d.adjoint_comp, R.e_unitary, d.adjoint_whiskerRight,
    d.adjoint_leftUnitor, Category.assoc, Iso.inv_hom_id_assoc, tensorHom_id, id_tensorHom] at h
  simp only [unitReadA, stateUnitA_eq, swapRead, rd, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight,
    Category.assoc]
  have h0 : d.adjoint R.e₀.hom = R.e₀.inv := R.e₀_unitary
  rw [h0] at h
  have h' := (cancel_epi _).mp h
  rw [reassoc_of% h']
  simp only [← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
    Category.id_comp, Iso.inv_hom_id_assoc, Category.comp_id]

/-- **The exchange past the line is unitary at a reading.** -/
theorem swapRead_unitary (ℓ : LineLetter L.period) (o : Bool) :
    swapRead R ℓ o ≫ d.adjoint (swapRead R ℓ o) = 𝟙 _ ∧ d.adjoint (swapRead R ℓ o) ≫ swapRead R ℓ o = 𝟙 _ := by
  have he : ∀ X Y : Word (PLetter L.period), d.adjoint (R.e X Y).inv = (R.e X Y).hom := fun X Y => by
    rw [← R.e_unitary, d.adjoint_adjoint]
  have h1 := diag_eq_of_read' P words R (lineSwap_unitary P words ℓ o).1
  have h2 := diag_eq_of_read' P words R (lineSwap_unitary P words ℓ o).2
  simp only [GeneratedReading.diag] at h1 h2
  simp only [swapRead, rd, d.adjoint_comp, he, R.e_unitary, Category.assoc, Iso.hom_inv_id_assoc]
  constructor
  · rw [reassoc_of% h1, Iso.inv_hom_id]
  · rw [reassoc_of% h2, Iso.inv_hom_id]

/-- **The neutral image preserves the involution** (Lemma 17.19: the exchange intertwines the two left regular
representations unitarily). -/
theorem lineAlpha_star (r : Fin L.period) (dd o : Bool) (a : 𝟙_ Q ⟶ R.w (.letter (some CompiledLetter.even))) :
    lineAlpha R r dd o (starState P words R a) = starState P words R (lineAlpha R r dd o a) := by
  obtain ⟨hu1, hu2⟩ := swapRead_unitary R (r, dd) o
  have h2 := unitary_adjoint_intertwine d _ hu1 hu2 _ _ (swapRead_lmulA R r dd o a)
  rw [d.adjoint_whiskerLeft, d.adjoint_whiskerRight, lmulA_adjoint, lmulA_adjoint, swapRead_lmulA] at h2
  have h4 := unitary_cancel d _ hu2 _ _ h2
  have h5 : (lineAlpha R r dd o (starState P words R a) ▷ R.w (.letter (some (CompiledLetter.line r dd)))) =
      (starState P words R (lineAlpha R r dd o a) ▷ _) := by
    have h' := congrArg ((unitReadA P words R ▷ _) ≫ ·) h4
    simpa only [← comp_whiskerRight, unitReadA_lmulA] using h'
  rw [← linePoint_whisker (lineCupRead R r dd) (d.adjoint (lineCupRead R r dd)) (lineCupRead_adj R r dd)
    (lineAlpha R r dd o (starState P words R a)), h5, linePoint_whisker _ _ (lineCupRead_adj R r dd)]

/-- **The transport of a closed scalar across a line**: the closed scalar on the left of the line that acts on the line
as the given scalar acts on its right. -/
def lineTheta (r : Fin L.period) (dd : Bool) (κ : 𝟙_ Q ⟶ 𝟙_ Q) : 𝟙_ Q ⟶ 𝟙_ Q :=
  linePoint (lineCupRead R r dd) (d.adjoint (lineCupRead R r dd))
    ((ρ_ _).inv ≫ (R.w (.letter (some (CompiledLetter.line r dd))) ◁ κ) ≫ (ρ_ _).hom ≫ (λ_ _).inv)

/-- **A closed scalar on the right of a line is its transport on the left.** -/
theorem lineTheta_spec (r : Fin L.period) (dd : Bool) (κ : 𝟙_ Q ⟶ 𝟙_ Q) :
    (ρ_ _).inv ≫ (R.w (.letter (some (CompiledLetter.line r dd))) ◁ κ) ≫ (ρ_ _).hom ≫ (λ_ _).inv =
      (λ_ _).inv ≫ (lineTheta R r dd κ ▷ _) := by
  obtain ⟨c, hc⟩ := exists_dualCup P words r dd
  exact linePoint_spec (lineCupRead R r dd) (d.adjoint (lineCupRead R r dd))
    (d.adjoint (R.e₀.inv ≫ rd R (.gen c) ≫ (R.e _ _).hom)) (line_zigzag_read R r dd c hc)
    (line_cap_swap_read R r dd c hc) _

/-- **The neutral image is semilinear over the closed scalars**, through their transport across the line. -/
theorem lineAlpha_scalar (r : Fin L.period) (dd o : Bool) (κ : 𝟙_ Q ⟶ 𝟙_ Q)
    (a : 𝟙_ Q ⟶ R.w (.letter (some CompiledLetter.even))) :
    lineAlpha R r dd o (κ ≫ a) = lineTheta R r dd κ ≫ lineAlpha R r dd o a := by
  apply lineAlpha_unique
  calc (ρ_ _).inv ≫ (_ ◁ (κ ≫ a)) ≫ swapRead R (r, dd) o
      = ((ρ_ _).inv ≫ (R.w (.letter (some (CompiledLetter.line r dd))) ◁ κ) ≫ (ρ_ _).hom ≫ (λ_ _).inv) ≫
          (λ_ _).hom ≫ ((ρ_ _).inv ≫ (_ ◁ a) ≫ swapRead R (r, dd) o) := by
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]
    _ = (λ_ _).inv ≫ ((lineTheta R r dd κ ≫ lineAlpha R r dd o a) ▷ _) := by
        rw [lineTheta_spec, lineAlpha_spec, comp_whiskerRight]
        simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- The dual cup of a line, as chosen. -/
def lineDualCup (r : Fin L.period) (dd : Bool) : (statePalette P words).Gen .empty
    (.tensor (.letter (some (CompiledLetter.line (-r) (!dd)))) (.letter (some (CompiledLetter.line r dd)))) :=
  Classical.choose (exists_dualCup P words r dd)

/-- The reading of the dual line cup is the all-ones column. -/
theorem lineDualCup_read (r : Fin L.period) (dd : Bool) :
    (statePalette P words).read (lineDualCup (P := P) (words := words) r dd) = Matrix.of fun _ _ => 1 :=
  Classical.choose_spec (exists_dualCup P words r dd)

/-- **The dual cup of a line at a reading.** -/
abbrev lineDualCupRead (r : Fin L.period) (dd : Bool) :
    𝟙_ Q ⟶ R.w (.letter (some (CompiledLetter.line (-r) (!dd)))) ⊗ R.w (.letter (some (CompiledLetter.line r dd))) :=
  R.e₀.inv ≫ rd R (.gen (lineDualCup r dd)) ≫ (R.e _ _).hom

/-- **The inverse neutral image**: the point read off on the right from the inverse exchange. -/
def lineAlphaInv (r : Fin L.period) (dd o : Bool) (b : 𝟙_ Q ⟶ R.w (.letter (some CompiledLetter.even))) :
    𝟙_ Q ⟶ R.w (.letter (some CompiledLetter.even)) :=
  linePointR (lineDualCupRead R r dd) (d.adjoint (lineDualCupRead R r dd))
    ((λ_ _).inv ≫ (b ▷ _) ≫ d.adjoint (swapRead R (r, dd) o))

/-- The inverse neutral isomorphism of a line undoes the isomorphism on states of the strand. -/
theorem lineAlphaInv_spec (r : Fin L.period) (dd o : Bool) (b : 𝟙_ Q ⟶ R.w (.letter (some CompiledLetter.even))) :
    (λ_ _).inv ≫ (b ▷ _) ≫ d.adjoint (swapRead R (r, dd) o) = (ρ_ _).inv ≫ (_ ◁ lineAlphaInv R r dd o b) := by
  have hz := congrArg d.adjoint (line_zigzag_read R r dd (lineDualCup r dd) (lineDualCup_read r dd))
  have hs := line_cap_swap_read R r dd (lineDualCup r dd) (lineDualCup_read r dd)
  have ha : ∀ X Y Z : Q, d.adjoint (α_ X Y Z).hom = (α_ X Y Z).inv := fun X Y Z => d.adjoint_associator X Y Z
  simp only [d.adjoint_comp, d.adjoint_whiskerRight, d.adjoint_whiskerLeft, ha, adjoint_leftUnitor_inv',
    d.adjoint_rightUnitor, d.adjoint_adjoint, d.adjoint_id, Category.assoc] at hz
  refine linePointR_spec (d.adjoint (lineCupRead R r dd)) (lineDualCupRead R r dd)
    (d.adjoint (lineDualCupRead R r dd)) ?_ ?_ _
  · simp only [lineCupRead, lineDualCupRead, d.adjoint_comp, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
      Category.assoc] at hz ⊢
    exact hz
  · rw [hs]
    simp only [Iso.hom_inv_id_assoc]

/-- **The inverse neutral image is a right inverse.** -/
theorem lineAlpha_lineAlphaInv (r : Fin L.period) (dd o : Bool)
    (b : 𝟙_ Q ⟶ R.w (.letter (some CompiledLetter.even))) :
    lineAlpha R r dd o (lineAlphaInv R r dd o b) = b := by
  apply lineAlpha_unique
  rw [← Category.assoc, ← lineAlphaInv_spec, Category.assoc, Category.assoc, (swapRead_unitary R (r, dd) o).2,
    Category.comp_id]

/-- **The dual cup of a line is closed by its adjoint at a reading.** -/
theorem lineDualCupRead_adj (r : Fin L.period) (dd : Bool) :
    lineDualCupRead R r dd ≫ d.adjoint (lineDualCupRead R r dd) = 𝟙 _ := by
  have h0 : d.adjoint R.e₀.inv = R.e₀.hom := by rw [← R.e₀_unitary, d.adjoint_adjoint]
  have hc : rd R (.gen (lineDualCup (P := P) (words := words) r dd)) ≫
      d.adjoint (rd R (.gen (lineDualCup (P := P) (words := words) r dd))) = 𝟙 _ := by
    change R.G (stateGenH P words (lineDualCup r dd)) ≫ d.adjoint (R.G (stateGenH P words (lineDualCup r dd))) = 𝟙 _
    rw [← R.G_adjoint, ← R.G_comp]
    convert R.G_one Word.empty using 2
    apply Subtype.ext
    change ((statePalette P words).read (lineDualCup r dd))ᴴ * (statePalette P words).read (lineDualCup r dd) = 1
    rw [lineDualCup_read]
    ext u v
    cases u
    cases v
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, star_one, mul_one,
      Finset.sum_const, Finset.card_univ, Matrix.one_apply_eq]
    change Fintype.card (Fin 1 × Fin 1) • (1 : ℂ) = 1
    simp
  simp only [lineDualCupRead, d.adjoint_comp, R.e_unitary, h0, Category.assoc, Iso.hom_inv_id_assoc]
  rw [reassoc_of% hc, Iso.inv_hom_id]

/-- **The inverse neutral image is a left inverse.** -/
theorem lineAlphaInv_lineAlpha (r : Fin L.period) (dd o : Bool)
    (a : 𝟙_ Q ⟶ R.w (.letter (some CompiledLetter.even))) :
    lineAlphaInv R r dd o (lineAlpha R r dd o a) = a := by
  have h : (λ_ _).inv ≫ (lineAlpha R r dd o a ▷ _) ≫ d.adjoint (swapRead R (r, dd) o) =
      (ρ_ _).inv ≫ (R.w (.letter (some (CompiledLetter.line r dd))) ◁ a) := by
    rw [← Category.assoc, ← lineAlpha_spec, Category.assoc, Category.assoc, (swapRead_unitary R (r, dd) o).1,
      Category.comp_id]
  unfold lineAlphaInv
  rw [h]
  exact linePointR_whisker _ _ (lineDualCupRead_adj R r dd) a

/-- **The inverse neutral image commutes with every generated map of the strand.** -/
theorem lineAlphaInv_comp_G (r : Fin L.period) (dd o : Bool) (b : 𝟙_ Q ⟶ R.w (.letter (some CompiledLetter.even)))
    (x : (statePalette P words).homSpan (.letter (some CompiledLetter.even)) (.letter (some CompiledLetter.even))) :
    lineAlphaInv R r dd o (b ≫ R.G x) = lineAlphaInv R r dd o b ≫ R.G x := by
  conv_lhs => rw [← lineAlpha_lineAlphaInv R r dd o b, ← lineAlpha_comp_G, lineAlphaInv_lineAlpha]

variable {k : ℕ} (u : Fin k → (𝟙_ Q ⟶ R.w (.letter (some CompiledLetter.even))))

/-- **The neutral image preserves the range of a projection read from the palette up to a nonzero scale on the
states** (Lemma 17.19: `alpha_b(N) ⊆ N`, the exchange being natural for the neutral pin). -/
theorem lineAlpha_mem_range {x : (statePalette P words).homSpan (.letter (some CompiledLetter.even))
      (.letter (some CompiledLetter.even))} {c : ℂ} (hc : c ≠ 0)
    (hx : ∀ a : 𝟙_ Q ⟶ R.w (.letter (some CompiledLetter.even)), a ≫ R.G x = c • (a ≫ pointsProj d u))
    (r : Fin L.period) (dd o : Bool) {a : 𝟙_ Q ⟶ R.w (.letter (some CompiledLetter.even))}
    (ha : a ≫ pointsProj d u = a) : lineAlpha R r dd o a ≫ pointsProj d u = lineAlpha R r dd o a := by
  have h := lineAlpha_comp_G R r dd o a x
  rw [hx a, hx (lineAlpha R r dd o a), ha, lineAlpha_smul] at h
  exact smul_right_injective _ hc h.symm

/-- **The inverse neutral image preserves the range of a projection read from the palette up to a nonzero scale on
the states.** -/
theorem lineAlphaInv_mem_range {x : (statePalette P words).homSpan (.letter (some CompiledLetter.even))
      (.letter (some CompiledLetter.even))} {c : ℂ} (hc : c ≠ 0)
    (hx : ∀ a : 𝟙_ Q ⟶ R.w (.letter (some CompiledLetter.even)), a ≫ R.G x = c • (a ≫ pointsProj d u))
    (r : Fin L.period) (dd o : Bool) {b : 𝟙_ Q ⟶ R.w (.letter (some CompiledLetter.even))}
    (hb : b ≫ pointsProj d u = b) : lineAlphaInv R r dd o b ≫ pointsProj d u = lineAlphaInv R r dd o b := by
  have h := lineAlphaInv_comp_G R r dd o b x
  have hs : lineAlphaInv R r dd o (c • b) = c • lineAlphaInv R r dd o b := by
    conv_lhs => rw [← lineAlpha_lineAlphaInv R r dd o b, ← lineAlpha_smul, lineAlphaInv_lineAlpha]
  rw [hx b, hx (lineAlphaInv R r dd o b), hb, hs] at h
  exact smul_right_injective _ hc h.symm

end Reading

end SymPlGH.Evaluation.Ordinary.Palette
