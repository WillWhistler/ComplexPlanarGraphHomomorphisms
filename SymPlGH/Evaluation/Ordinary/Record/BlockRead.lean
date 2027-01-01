module

public import SymPlGH.Evaluation.Ordinary.Record.BlockReading

/-!
# The collected block at a reading

See Lemma 17.9.

At a reading of the palette with every line on its state, the splitting of the word of a block reads as an isometry
`splitR` (`splitR_isometry`) through which a family acting at the last letter passes to the strand
(`wordLast_splitR`). `n` times the block followed by the splitting is the left unitor followed by the state of its lines
beside the strand (`blockRead_split`, from `read'_blockStateD`), so the block is `β ⊗ id_A` and every family acting at
the last letter passes it by interchange (`blockRead_wordLast`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Symmetric
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter CompiledRole LineLetter wordLast wordLast_one
  wordLast_cons)
open scoped Matrix Kronecker

universe u v

section Generic

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] (d : MonoidalDagger Q)

/-- A morphism acting on the last factor passes the inverse associator followed by a morphism of the first two. -/
theorem whiskerLeft_assoc_pass {A B Z D : Q} (k : Z ⟶ Z) (g : A ⊗ B ⟶ D) :
    (A ◁ B ◁ k) ≫ (α_ A B Z).inv ≫ (g ▷ Z) = (α_ A B Z).inv ≫ (g ▷ Z) ≫ (D ◁ k) := by
  rw [associator_inv_naturality_right_assoc, whisker_exchange]

/-- The split of an empty block in a general dagger category. -/
theorem split_nil_gen {T E X : Q} (e : T ≅ E ⊗ X) (e₀ : E ≅ 𝟙_ Q) (he : d.adjoint e.hom = e.inv)
    (he₀ : d.adjoint e₀.hom = e₀.inv) :
    d.adjoint (e.hom ≫ (e₀.hom ▷ X) ≫ (λ_ X).hom) ≫ e.hom = (λ_ X).inv ≫ (e₀.inv ▷ X) := by
  rw [d.adjoint_comp, d.adjoint_comp, he, d.adjoint_whiskerRight, he₀, d.adjoint_leftUnitor]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The split of a nonempty block in a general dagger category. -/
theorem split_cons_gen {T T' U TXY YZ X B Y Z : Q} (e₁ : T ≅ X ⊗ B) (e₂ : T' ≅ X ⊗ YZ) (e₃ : U ≅ TXY ⊗ Z)
    (e₄ : TXY ≅ X ⊗ Y) (e₅ : YZ ≅ Y ⊗ Z) (h₂ : d.adjoint e₂.inv = e₂.hom) (h₃ : d.adjoint e₃.hom = e₃.inv)
    (h₄ : d.adjoint e₄.hom = e₄.inv) (h₅ : d.adjoint e₅.inv = e₅.hom) (D : B ⟶ YZ) :
    ((e₁.hom ≫ (𝟙 X ⊗ₘ D) ≫ e₂.inv) ≫
        d.adjoint (e₃.hom ≫ (e₄.hom ▷ Z) ≫ (α_ X Y Z).hom ≫ (X ◁ e₅.inv) ≫ e₂.inv)) ≫ e₃.hom =
      e₁.hom ≫ (𝟙 X ⊗ₘ (D ≫ e₅.hom)) ≫ (α_ X Y Z).inv ≫ (e₄.inv ▷ Z) := by
  rw [d.adjoint_comp, d.adjoint_comp, d.adjoint_comp, d.adjoint_comp, h₂, d.adjoint_whiskerLeft, h₅,
    d.adjoint_associator, d.adjoint_whiskerRight, h₄, h₃]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id, id_tensorHom,
    MonoidalCategory.whiskerLeft_comp]

/-- The last-letter action on an empty block. -/
theorem last_nil_gen {A E : Q} (g : 𝟙_ Q ⟶ E) (k k' : A ⟶ A) (hk : k = k') :
    k ≫ (λ_ A).inv ≫ (g ▷ A) = ((λ_ A).inv ≫ (g ▷ A)) ≫ (𝟙 E ⊗ₘ k') := by
  subst hk
  rw [id_tensorHom, Category.assoc, ← whisker_exchange, leftUnitor_inv_naturality_assoc]

/-- The last-letter action on a nonempty block. -/
theorem last_cons_gen {T TXY X B Y Z : Q} (e : T ≅ X ⊗ B) (e₄ : TXY ≅ X ⊗ Y) (Lb : B ⟶ B) (s : B ⟶ Y ⊗ Z)
    (k : Z ⟶ Z) (ih : Lb ≫ s = s ≫ (𝟙 Y ⊗ₘ k)) :
    (e.hom ≫ (𝟙 X ⊗ₘ Lb) ≫ e.inv) ≫ (e.hom ≫ (𝟙 X ⊗ₘ s) ≫ (α_ X Y Z).inv ≫ (e₄.inv ▷ Z)) =
      (e.hom ≫ (𝟙 X ⊗ₘ s) ≫ (α_ X Y Z).inv ≫ (e₄.inv ▷ Z)) ≫ (𝟙 TXY ⊗ₘ k) := by
  rw [id_tensorHom] at ih
  simp only [Category.assoc, Iso.inv_hom_id_assoc, id_tensorHom]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, ih, MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_assoc_pass]

/-- An isometry composed with a unitary is an isometry. -/
theorem isometry_gen {A T U : Q} (D : A ⟶ T) (e : T ≅ U) (hD : D ≫ d.adjoint D = 𝟙 A)
    (he : d.adjoint e.hom = e.inv) : (D ≫ e.hom) ≫ d.adjoint (D ≫ e.hom) = 𝟙 A := by
  rw [d.adjoint_comp, he, Category.assoc, Iso.hom_inv_id_assoc, hD]

/-- The unitor state of a block. -/
theorem unitor_state_gen {T T₂ E X Ln : Q} (e : T ≅ E ⊗ X) (e₀ : E ≅ 𝟙_ Q) (e₂ : T₂ ≅ Ln ⊗ X)
    (he : d.adjoint e.hom = e.inv) (he₀ : d.adjoint e₀.hom = e₀.inv) (b : E ⟶ Ln) :
    d.adjoint (e.hom ≫ (e₀.hom ▷ X) ≫ (λ_ X).hom) ≫ e.hom ≫ (b ⊗ₘ 𝟙 X) ≫ e₂.inv =
      (λ_ X).inv ≫ ((e₀.inv ≫ b) ▷ X) ≫ e₂.inv := by
  rw [d.adjoint_comp, d.adjoint_comp, he, d.adjoint_whiskerRight, he₀, d.adjoint_leftUnitor]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, tensorHom_id, comp_whiskerRight]

/-- The final split of a block as a scalar multiple of a state. -/
theorem split_final_gen {A B T Ln : Q} (c : ℂ) (Gb : A ⟶ B) (Sp : B ⟶ T) (e : T ≅ Ln ⊗ A) (DR : A ⟶ T)
    (β : 𝟙_ Q ⟶ Ln) (hd : DR = c • (Gb ≫ Sp)) (hR : DR = (λ_ A).inv ≫ (β ▷ A) ≫ e.inv) :
    c • (Gb ≫ Sp ≫ e.hom) = (λ_ A).inv ≫ (β ▷ A) := by
  rw [← Category.assoc, ← Linear.smul_comp, ← hd, hR]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The final passage of a block. -/
theorem pass_final_gen {A B Ln : Q} (G : A ⟶ B) (Lw : B ⟶ B) (k : A ⟶ A) (sR : B ⟶ Ln ⊗ A) (β : 𝟙_ Q ⟶ Ln)
    (c : ℂ) (hc : c ≠ 0) (hiso : sR ≫ d.adjoint sR = 𝟙 B) (hL : Lw ≫ sR = sR ≫ (𝟙 Ln ⊗ₘ k))
    (hB : c • (G ≫ sR) = (λ_ A).inv ≫ (β ▷ A)) : G ≫ Lw = k ≫ G := by
  have l1 : c • ((G ≫ Lw) ≫ sR) = ((λ_ A).inv ≫ (β ▷ A)) ≫ (𝟙 Ln ⊗ₘ k) := by
    rw [Category.assoc, hL, ← Category.assoc, ← Linear.smul_comp, hB]
  have l2 : c • ((k ≫ G) ≫ sR) = k ≫ (λ_ A).inv ≫ (β ▷ A) := by
    rw [Category.assoc, ← Linear.comp_smul, hB]
  have l3 : ((λ_ A).inv ≫ (β ▷ A)) ≫ (𝟙 Ln ⊗ₘ k) = k ≫ (λ_ A).inv ≫ (β ▷ A) := by
    rw [id_tensorHom, Category.assoc, ← whisker_exchange, leftUnitor_inv_naturality_assoc]
  have key := congrArg (fun f => c⁻¹ • f) (l1.trans (l3.trans l2.symm))
  simp only [smul_smul, inv_mul_cancel₀ hc, one_smul] at key
  have k2 := congrArg (· ≫ d.adjoint sR) key
  simpa only [Category.assoc, hiso, Category.comp_id] using k2

end Generic

/-- A scalar multiple tensored with the `Unit` identity. -/
theorem smul_kron_unit {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] (c : ℂ)
    (O : Matrix α Unit ℂ) :
    ((c • O) ⊗ₖ (1 : Matrix β β ℂ)) * (ofEquiv (Equiv.uniqueProd β Unit))ᴴ =
      c • ((O ⊗ₖ (1 : Matrix β β ℂ)) * (ofEquiv (Equiv.uniqueProd β Unit))ᴴ) := by
  rw [Matrix.smul_kronecker, Matrix.smul_mul]

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))
  {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading d (statePalette P words))

/-- **The splitting of the reading of the word of a block** into the readings of the lines and of the strand. -/
def splitR (ls : List (LineLetter L.period)) :
    R.w (blockOut ls) ⟶ R.w (roleWord (ls.map CompiledLetter.ofLine)) ⊗ R.w (roleWord [CompiledLetter.even]) :=
  R.diag (fun g => stateGenH P words g) (splitD P words ls) ≫ (R.e _ _).hom

/-- The adjoint of the inverse tensorator is the tensorator. -/
theorem adjoint_e_inv' (X Y : Word (PLetter L.period)) : d.adjoint (R.e X Y).inv = (R.e X Y).hom := by
  rw [← R.e_unitary, d.adjoint_adjoint]

/-- The split of the empty block is the inverse left unitor. -/
theorem splitR_nil : splitR P words R [] = (λ_ _).inv ≫ (R.e₀.inv ▷ _) :=
  split_nil_gen d (R.e _ _) R.e₀ (R.e_unitary _ _) R.e₀_unitary

/-- The split of a block `ℓ :: ls` is the tensorator followed by the split of `ls`, reassociated. -/
theorem splitR_cons (ℓ : LineLetter L.period) (ls : List (LineLetter L.period)) :
    splitR P words R (ℓ :: ls) =
      (R.e _ _).hom ≫ (𝟙 _ ⊗ₘ splitR P words R ls) ≫ (α_ _ _ _).inv ≫ ((R.e _ _).inv ▷ _) :=
  split_cons_gen d (R.e _ _) (R.e _ _) (R.e _ _) (R.e _ _) (R.e _ _) (adjoint_e_inv' P words R _ _)
    (R.e_unitary _ _) (R.e_unitary _ _) (adjoint_e_inv' P words R _ _) _

/-- The splitting of the reading of the word of a block is an isometry. -/
theorem splitR_isometry (ls : List (LineLetter L.period)) :
    splitR P words R ls ≫ d.adjoint (splitR P words R ls) = 𝟙 _ :=
  isometry_gen d _ (R.e _ _) (diag_eq_of_read' P words R (D₁ := .comp (splitD P words ls)
    (.adjoint (splitD P words ls))) (D₂ := .id _)
    ((congrArg (fun A => Aᴴ * A) (read'_splitD P words ls)).trans (ofEquiv_adj_mul_self _))) (R.e_unitary _ _)

/-- **A family acting at the last letter passes the splitting of the word of a block** to the strand. -/
theorem wordLast_splitR (H : ∀ a : PLetter L.period, R.w (.letter a) ⟶ R.w (.letter a)) :
    ∀ ls : List (LineLetter L.period),
      wordLast R H (blockOut ls) ≫ splitR P words R ls =
        splitR P words R ls ≫ (𝟙 _ ⊗ₘ wordLast R H (roleWord [CompiledLetter.even]))
  | [] => by
    rw [splitR_nil]
    exact last_nil_gen _ _ _ rfl
  | ℓ :: ls => by
    have hw : wordLast R H (blockOut (ℓ :: ls)) =
        (R.e _ _).hom ≫ (𝟙 _ ⊗ₘ wordLast R H (blockOut ls)) ≫ (R.e _ _).inv := by
      cases ls with
      | nil => exact wordLast_cons R H _ _ _
      | cons z ls => exact wordLast_cons R H _ _ _
    rw [hw, splitR_cons]
    exact last_cons_gen (R.e _ _) (R.e _ _) _ _ _ (wordLast_splitR H ls)

/-- The state of the lines of a block at a reading. -/
def blockStateR (w : W) (hk : RoleParity (CompiledRole.block w : CompiledRole L.period W)) :
    𝟙_ Q ⟶ R.w (roleWord ((words w).map CompiledLetter.ofLine)) :=
  R.e₀.inv ≫ R.diag (fun g => stateGenH P words g) (blockStateD P words w hk)

/-- **`n` times the block followed by the splitting is the state of its lines beside the strand** (Lemma 17.9). -/
theorem blockRead_split (w : W) (hk : RoleParity (CompiledRole.block w : CompiledRole L.period W)) :
    (L.order : ℂ) • (R.G (stateGenH P words (statePaletteGen P words (PalGen.role (.block w) hk))) ≫
      splitR P words R (words w)) = (λ_ _).inv ≫ (blockStateR P words R w hk ▷ _) := by
  have hfm : blockMat P words (words w) ∈ (statePalette P words).homSpan (roleWord [CompiledLetter.even])
      (blockOut (words w)) :=
    blockGen_read P words w hk ▸ (statePalette P words).gen_mem (statePaletteGen P words (PalGen.role (.block w) hk))
  have hsm : ofEquiv (splitE P words (words w)) ∈ (statePalette P words).homSpan (blockOut (words w))
      (.tensor (roleWord ((words w).map CompiledLetter.ofLine)) (roleWord [CompiledLetter.even])) :=
    read'_splitD P words (words w) ▸ (statePalette P words).read_mem (splitD P words (words w))
  have hGf : R.G ⟨blockMat P words (words w), hfm⟩ =
      R.G (stateGenH P words (statePaletteGen P words (PalGen.role (.block w) hk))) :=
    R.G_congr (blockGen_read P words w hk).symm
  have hGs : R.G ⟨ofEquiv (splitE P words (words w)), hsm⟩ =
      R.diag (fun g => stateGenH P words g) (splitD P words (words w)) :=
    (R.G_congr (read'_splitD P words (words w)).symm).trans (R.G_read' _ _)
  have hm : (statePalette P words).read' (.comp (.adjoint (.unitL _)) (.tensor (blockStateD P words w hk)
      (.id (roleWord [CompiledLetter.even])))) =
      (L.order : ℂ) • (ofEquiv (splitE P words (words w)) * blockMat P words (words w)) := by
    change ((statePalette P words).read' (blockStateD P words w hk) ⊗ₖ (1 : Matrix _ _ ℂ)) *
      (ofEquiv (Equiv.uniqueProd _ Unit))ᴴ = _
    rw [read'_blockStateD]
    exact (smul_kron_unit _ _).trans (congrArg _ (splitD_block P words (words w)).symm)
  have hd : R.diag (fun g => stateGenH P words g) (.comp (.adjoint (.unitL _)) (.tensor (blockStateD P words w hk)
      (.id (roleWord [CompiledLetter.even])))) =
      (L.order : ℂ) • (R.G (stateGenH P words (statePaletteGen P words (PalGen.role (.block w) hk))) ≫
        R.diag (fun g => stateGenH P words g) (splitD P words (words w))) := by
    have h1 := R.G_comp (⟨_, hfm⟩ : (statePalette P words).homSpan _ _) (⟨_, hsm⟩ : (statePalette P words).homSpan _ _)
    refine (R.G_read' _ _).symm.trans ((R.G_congr (g := (L.order : ℂ) •
      (⟨ofEquiv (splitE P words (words w)) * blockMat P words (words w), (statePalette P words).comp_mem hfm hsm⟩ :
        (statePalette P words).homSpan (roleWord [CompiledLetter.even])
          (.tensor (roleWord ((words w).map CompiledLetter.ofLine)) (roleWord [CompiledLetter.even])))) hm).trans
      ((R.G_smul _ _).trans (congrArg ((L.order : ℂ) • ·) (h1.trans ?_))))
    exact congrArg₂ (· ≫ ·) hGf hGs
  have hR : R.diag (fun g => stateGenH P words g) (.comp (.adjoint (.unitL _)) (.tensor (blockStateD P words w hk)
      (.id (roleWord [CompiledLetter.even])))) =
      (λ_ _).inv ≫ (blockStateR P words R w hk ▷ _) ≫ (R.e _ _).inv :=
    unitor_state_gen d (R.e _ _) R.e₀ (R.e _ _) (R.e_unitary _ _) R.e₀_unitary _
  exact split_final_gen _ _ _ (R.e _ _) _ _ hd hR

/-- **A family acting at the last letter passes the collected block**: the block is the state of its lines beside the
strand, so every endomorphism of `A` commutes with it by interchange. -/
theorem blockRead_wordLast (w : W) (hk : RoleParity (CompiledRole.block w : CompiledRole L.period W))
    (H : ∀ a : PLetter L.period, R.w (.letter a) ⟶ R.w (.letter a)) :
    R.G (stateGenH P words (statePaletteGen P words (PalGen.role (.block w) hk))) ≫ wordLast R H (blockOut (words w)) =
      wordLast R H (roleWord [CompiledLetter.even]) ≫
        R.G (stateGenH P words (statePaletteGen P words (PalGen.role (.block w) hk))) :=
  pass_final_gen d _ _ _ _ _ _ (by exact_mod_cast L.order_pos.ne') (splitR_isometry P words R (words w))
    (wordLast_splitR P words R H (words w)) (blockRead_split P words R w hk)

end SymPlGH.Evaluation.Ordinary.Palette
