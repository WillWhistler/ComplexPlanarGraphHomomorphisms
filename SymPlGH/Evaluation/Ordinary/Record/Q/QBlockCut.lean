module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QBlockRead
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutBlockLaw
public import SymPlGH.Evaluation.Ordinary.Record.Q.QLeafCapRead
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The bit law of the block at the cut

Lemma 17.9 (the block is the state of its lines beside the strand),
Section 17.

A map from `[x]` to `ls ++ [x]` whose reading, split, is a state of `ls` beside the identity is, in the palette, its
split state beside the identity, scaled by the closed value of the costate after the point (`split_state_of_read`);
so the operators on the last letter pass it on every fibre (`block_law_of_read`). At the cut the block reads, split, as
`1/n` times the state of its lines beside the strand (`cutBlock_split_core`, from the splitting of the block of the
reading, `Palette.blockRead_split`, and the projections onto the ranges passing the split, `wordOutC_splitC`); the
counit after the root reads as `n` (`unitCutAt_norm`). Hence the operators on the strand pass the block
(`cutBlock_shape`), and the block carries the left and the right generator of its input to its output, the left one
untwisted (`bit_block_state`; when the identity of the unit is zero every fibre is empty,
`fibre_empty_of_unit_zero`).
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

section Generic

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  {L : Type} {F : Alphabet L} (Rd : GeneratedReading d F) {n : ℕ} (σ : Fin n → L)

/-- **The state of a split map**: the map after a point of its source, split, and the costate on the last letter. -/
abbrev splitState (x : Fin n) (ls : List (Fin n)) (B : F.homSpan (ofList σ [x]) (ofList σ (ls ++ [x])))
    (η : F.homSpan .empty (ofList σ [x])) (ε : F.homSpan (ofList σ [x]) .empty) : F.homSpan .empty (ofList σ ls) :=
  qcomp (qcomp (qcomp η B) (RegularFibre.splitH σ x ls))
    (qcomp (⟨(1 : Mat F.dim (ofList σ ls) (ofList σ ls)) ⊗ₖ ε.1, F.tensor_mem (F.one_mem _) ε.2⟩ :
      F.homSpan (.tensor (ofList σ ls) (ofList σ [x])) (.tensor (ofList σ ls) .empty))
      (RegularFibre.unitRMap (ofList σ ls)))

/-- **A map whose split reading is a state beside the identity is its split state beside the identity**, up to the
closed value of the costate after the point. -/
theorem split_state_of_read [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)] (x : Fin n) (ls : List (Fin n))
    (B : F.homSpan (ofList σ [x]) (ofList σ (ls ++ [x]))) (η : F.homSpan .empty (ofList σ [x]))
    (ε : F.homSpan (ofList σ [x]) .empty) (c : ℂ) (b : 𝟙_ Q ⟶ Rd.w (ofList σ ls))
    (hB : Rd.G B ≫ splitC Rd σ x ls = c • ((λ_ _).inv ≫ (b ▷ _))) :
    (ε.1 * η.1) () () • ((RegularFibre.splitH σ x ls).1 * B.1) =
      (RegularFibre.kronOneH (splitState σ x ls B η ε) (ofList σ [x])).1 *
        (RegularFibre.unitLInv (ofList σ [x])).1 := by
  set z := (ε.1 * η.1) () ()
  have hz : Rd.G η ≫ Rd.G ε = Rd.e₀.hom ≫ (z • 𝟙 (𝟙_ Q)) ≫ Rd.e₀.inv := by
    rw [← Rd.G_comp]
    exact Rd.G_closed _
  have hz' : Rd.G η ≫ Rd.G ε ≫ Rd.e₀.hom = z • Rd.e₀.hom := by
    rw [← Category.assoc, hz]
    simp
  have hBr : ∀ {Z : Q} (h : Rd.w (ofList σ ls) ⊗ Rd.w (ofList σ [x]) ⟶ Z),
      Rd.G B ≫ splitC Rd σ x ls ≫ h = c • ((λ_ _).inv ≫ (b ▷ _) ≫ h) := fun h => by
    rw [← Category.assoc, hB, Linear.smul_comp, Category.assoc]
  have hS : Rd.G (splitState σ x ls B η ε) = c • (z • (Rd.e₀.hom ≫ b)) := by
    refine (Rd.G_comp (qcomp (qcomp η B) (RegularFibre.splitH σ x ls))
      (qcomp (⟨(1 : Mat F.dim (ofList σ ls) (ofList σ ls)) ⊗ₖ ε.1, F.tensor_mem (F.one_mem _) ε.2⟩ :
        F.homSpan (.tensor (ofList σ ls) (ofList σ [x])) (.tensor (ofList σ ls) .empty))
        (RegularFibre.unitRMap (ofList σ ls)))).trans ?_
    rw [Rd.G_comp (qcomp η B) (RegularFibre.splitH σ x ls), Rd.G_comp η B]
    erw [Rd.G_comp, G_oneKron, Rd.G_unitR]
    rw [G_splitH]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [hBr]
    rw [Linear.comp_smul]
    congr 1
    rw [← whisker_exchange_assoc, ← whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
      ← leftUnitor_inv_naturality_assoc]
    simp only [Category.assoc]
    rw [reassoc_of% hz', Linear.smul_comp]
    congr 1
    rw [rightUnitor_naturality, unitors_inv_equal, Iso.inv_hom_id_assoc]
  have key : Rd.G (z • qcomp B (RegularFibre.splitH σ x ls)) =
      Rd.G (qcomp (RegularFibre.unitLInv (ofList σ [x]))
        (RegularFibre.kronOneH (splitState σ x ls B η ε) (ofList σ [x]))) := by
    rw [Rd.G_smul, Rd.G_comp, G_splitH, Rd.G_comp, G_unitLInv]
    erw [G_kronOne, hS]
    rw [hBr]
    simp only [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul, smul_smul, Category.assoc,
      comp_whiskerRight, Iso.inv_hom_id_assoc, MonoidalCategory.inv_hom_whiskerRight_assoc]
    rw [mul_comm]
  have h := congrArg Subtype.val (Palette.reading_G_injective Rd key)
  exact h

/-- **The operators on the last letter pass a map whose split reading is a state beside the identity**, on every
fibre, when the closed value of the costate after the point is not zero. -/
theorem block_law_of_read [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)] {Lab : Type} [Fintype Lab] [DecidableEq Lab]
    (Rg : RegularFibre F Lab) {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
    (Pp : PlainPalette Rg line neutral evenSort reader) (x : Fin n) (ls : List (Fin n))
    (w₁ w₂ w₃ w₄ w₅ w₆ : List (Fin n)) (h₁ : w₁ = [x]) (h₂ : w₂ = ls ++ [x]) (h₃ : w₃ = []) (h₄ : w₄ = [x])
    (h₅ : w₅ = [x]) (h₆ : w₆ = []) (B : F.homSpan (ofList σ w₁) (ofList σ w₂))
    (η : F.homSpan (ofList σ w₃) (ofList σ w₄)) (ε : F.homSpan (ofList σ w₅) (ofList σ w₆)) (c : ℂ)
    (b : 𝟙_ Q ⟶ Rd.w (ofList σ ls))
    (hB : eqToHom (congrArg Rd.w (congrArg (ofList σ) h₁)).symm ≫ Rd.G B ≫
        eqToHom (congrArg Rd.w (congrArg (ofList σ) h₂)) ≫ splitC Rd σ x ls = c • ((λ_ _).inv ≫ (b ▷ _)))
    (hz : eqToHom (congrArg Rd.w (congrArg (ofList σ) h₃)).symm ≫ Rd.G η ≫
        eqToHom (congrArg Rd.w (congrArg (ofList σ) h₄)) ≫ eqToHom (congrArg Rd.w (congrArg (ofList σ) h₅)).symm ≫
          Rd.G ε ≫ eqToHom (congrArg Rd.w (congrArg (ofList σ) h₆)) ≠ 0)
    (H : ∀ x : Fin n, ∀ a b : Lab, Matrix (Rg.Idx (.letter (σ x)) a b) (Rg.Idx (.letter (σ x)) a b) ℂ) (a c' : Lab) :
    shapeAt Pp.fibre σ H w₂ ls.length a c' * Rg.map B a c' = Rg.map B a c' * shapeAt Pp.fibre σ H w₁ 0 a c' := by
  subst h₁ h₂ h₃ h₄ h₅ h₆
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hB hz
  have hz0 : (ε.1 * η.1) () () ≠ 0 := by
    intro h0
    apply hz
    have := Rd.G_comp η ε
    rw [← this, Rd.G_closed]
    have h0' : ((⟨ε.1 * η.1, F.comp_mem η.2 ε.2⟩ : F.homSpan .empty .empty).1 () ()) = 0 := h0
    rw [h0']
    simp
  have hfac := split_state_of_read Rd σ x ls B η ε c b hB
  refine Rg.block_shape_of_split σ Pp x ls B (splitState σ x ls B η ε) ((ε.1 * η.1) () ())⁻¹ ?_ H a c'
  rw [← hfac, smul_smul, inv_mul_cancel₀ hz0, one_smul]

/-- **A closed value read through words** is nonzero when the composite of the readings is. -/
theorem closed_word_ne_zero [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)] (x : Fin n) (w₃ w₄ w₅ w₆ : List (Fin n))
    (h₃ : w₃ = []) (h₄ : w₄ = [x]) (h₅ : w₅ = [x]) (h₆ : w₆ = []) (η : F.homSpan (ofList σ w₃) (ofList σ w₄))
    (ε : F.homSpan (ofList σ w₅) (ofList σ w₆)) (e : 𝟙_ Q ⟶ Rd.w (.letter (σ x))) (e' : Rd.w (.letter (σ x)) ⟶ 𝟙_ Q)
    (hη : Rd.G η = (wordZero Rd σ w₃ h₃).hom ≫ e ≫ (wordOne Rd σ w₄ x h₄).inv)
    (hε : Rd.G ε = (wordOne Rd σ w₅ x h₅).hom ≫ e' ≫ (wordZero Rd σ w₆ h₆).inv) (he : e ≫ e' ≠ 0) :
    eqToHom (congrArg Rd.w (congrArg (ofList σ) h₃)).symm ≫ Rd.G η ≫
        eqToHom (congrArg Rd.w (congrArg (ofList σ) h₄)) ≫ eqToHom (congrArg Rd.w (congrArg (ofList σ) h₅)).symm ≫
          Rd.G ε ≫ eqToHom (congrArg Rd.w (congrArg (ofList σ) h₆)) ≠ 0 := by
  subst h₃ h₄ h₅ h₆
  rw [hη, hε]
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id, Category.assoc, Iso.inv_hom_id_assoc]
  intro h0
  apply he
  have := congrArg (fun g => (wordZero Rd σ [] rfl).inv ≫ g ≫ (wordZero Rd σ [] rfl).hom) h0
  simpa using this

include Rd in
/-- **When the identity of the unit is zero, every fibre is empty**: the reading is faithful. -/
theorem fibre_empty_of_unit_zero [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)] (h1 : 𝟙 (𝟙_ Q) = 0) {Lab : Type}
    [Fintype Lab] [DecidableEq Lab] (Rg : RegularFibre F Lab) (X : Word L) (a c : Lab) : IsEmpty (Rg.Idx X a c) := by
  have hY : ∀ Y : Q, 𝟙 Y = 0 := fun Y => by
    have h := id_whiskerRight (𝟙_ Q) Y
    rw [h1, MonoidalPreadditive.zero_whiskerRight] at h
    rw [← Category.id_comp (𝟙 Y), ← Iso.inv_hom_id (λ_ Y), Category.assoc, ← Category.id_comp (λ_ Y).hom, ← h]
    simp
  have hG : Rd.G (⟨1, F.one_mem X⟩ : F.homSpan X X) = Rd.G 0 := by
    rw [Rd.G_one, hY, show (0 : F.homSpan X X) = (0 : ℂ) • ⟨1, F.one_mem X⟩ from (zero_smul ℂ _).symm, Rd.G_smul,
      zero_smul]
  have h10 := Palette.reading_G_injective Rd hG
  have hm : (1 : Matrix (Rg.Idx X a c) (Rg.Idx X a c) ℂ) = 0 := by
    rw [← Rg.map_one X a c, h10, show (0 : F.homSpan X X) = (0 : ℂ) • ⟨1, F.one_mem X⟩ from (zero_smul ℂ _).symm,
      Rg.map_smul, zero_smul]
  refine ⟨fun i => ?_⟩
  have := congrFun (congrFun hm i) i
  simp at this

/-- An isometry preserves the norm. -/
theorem norm_of_iso {α β γ : Type} [Fintype α] [Fintype β] [DecidableEq α] (A : Matrix α β ℂ) (hA : A * Aᴴ = 1)
    (u : Matrix α γ ℂ) : (Aᴴ * u)ᴴ * (Aᴴ * u) = uᴴ * u := by
  rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc A, hA, Matrix.one_mul]

end Generic

section Coherence

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A monoidal family passes the split of a word with one more letter in front. -/
theorem out_split_cons_gen {a a' W W' V V' X X' TW TW' TV TV' : C} (e1 : TW ≅ a ⊗ W) (e1' : TW' ≅ a' ⊗ W')
    (e2 : TV ≅ a ⊗ V) (e2' : TV' ≅ a' ⊗ V') (Oa : a ⟶ a') (OW : W ⟶ W') (OV : V ⟶ V') (OX : X ⟶ X')
    (spd : W ⟶ V ⊗ X) (spz : W' ⟶ V' ⊗ X') (ih : OW ≫ spz = spd ≫ (OV ⊗ₘ OX)) :
    (e1.hom ≫ (Oa ⊗ₘ OW) ≫ e1'.inv) ≫ (e1'.hom ≫ (a' ◁ spz) ≫ (α_ _ _ _).inv ≫ (e2'.inv ▷ X')) =
      (e1.hom ≫ (a ◁ spd) ≫ (α_ _ _ _).inv ≫ (e2.inv ▷ X)) ≫ ((e2.hom ≫ (Oa ⊗ₘ OV) ≫ e2'.inv) ⊗ₘ OX) := by
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  congr 1
  rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id, ih, ← Category.id_comp Oa,
    ← tensorHom_comp_tensorHom_assoc, Category.id_comp, id_tensorHom, associator_inv_naturality_assoc]
  congr 1
  rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.comp_id,
    Iso.inv_hom_id_assoc, Category.id_comp]

/-- A monoidal family passes the split of a word of one letter. -/
theorem out_split_nil_gen {X X' E E' : C} (e₀ : E ≅ 𝟙_ C) (e₀' : E' ≅ 𝟙_ C) (O : X ⟶ X') :
    O ≫ (λ_ X').inv ≫ (e₀'.inv ▷ X') = ((λ_ X).inv ≫ (e₀.inv ▷ X)) ≫ ((e₀.hom ≫ e₀'.inv) ⊗ₘ O) := by
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange, MonoidalCategory.tensorHom_def, Category.assoc,
    ← comp_whiskerRight_assoc,
    Iso.inv_hom_id_assoc]

/-- A map from the unit beside an object, followed by a map with a section beside it, is a state beside the object. -/
theorem state_beside_gen {X Y S S' : C} (g : X ⟶ Y) (st : 𝟙_ C ⟶ S) (p : S ⟶ S') (q : Y ⟶ X) (hgq : g ≫ q = 𝟙 X) :
    g ≫ (λ_ Y).inv ≫ (st ▷ Y) ≫ (p ⊗ₘ q) = (λ_ X).inv ≫ ((st ≫ p) ▷ X) := by
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, ← id_tensorHom, tensorHom_comp_tensorHom,
    Category.id_comp, hgq, tensorHom_id, ← comp_whiskerRight]

end Coherence

namespace Ribbon

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Odd.Record LabelProp Strand CodeLegs
open SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity statePalette stateGenH statePaletteGen PalGen roleWord)
open PlanarCounting.Statement SymPlGH.GHStatement

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear
attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀)
  {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (Rd : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))
  [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]

open scoped Notation.PD_PW

/-- The inclusion of the range of a word followed by the projection onto it is the identity. -/
theorem wordInclC_wordOutC (X : Word (PLetter Lf.period)) (hX : Palette.codeFree X) :
    wordInclC pd Rd X hX ≫ wordOutC pd Rd X hX = 𝟙 _ := by
  unfold wordInclC wordOutC Palette.inclW Palette.outW
  erw [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  exact GeneratedReading.rangeIncl_out _ _ Rd X

/-- **The projection onto the range of a word passes the split.** -/
theorem wordOutC_splitC {n : ℕ} (τ : Fin n → CompiledLetter Lf.period) (x : Fin n) :
    ∀ ls : List (Fin n),
      wordOutC pd Rd (ofList (someL τ) (ls ++ [x])) (Palette.codeFree_ofList τ _) ≫
          splitC (cutReadingB pd Rd) (someL τ) x ls =
        splitC Rd (someL τ) x ls ≫ (wordOutC pd Rd (ofList (someL τ) ls) (Palette.codeFree_ofList τ ls) ⊗ₘ
          wordOutC pd Rd (ofList (someL τ) [x]) (Palette.codeFree_ofList τ [x]))
  | [] => by
    rw [splitC, splitC]
    erw [wordOutC_empty pd Rd]
    exact out_split_nil_gen _ _ _
  | l :: ls => by
    rw [splitC, splitC]
    erw [wordOutC_tensor pd Rd _ _ (Palette.codeFree_ofList τ (l :: (ls ++ [x]))).1
        (Palette.codeFree_ofList τ (ls ++ [x])),
      wordOutC_tensor pd Rd _ _ (Palette.codeFree_ofList τ (l :: ls)).1 (Palette.codeFree_ofList τ ls)]
    exact out_split_cons_gen _ _ _ _ _ _ _ _ _ _ (wordOutC_splitC τ x ls)

/-- **The block of the reading, between the ranges of its words, splits as `1/n` times the state of its lines beside
the strand** (Lemma 17.9). -/
theorem cutBlock_split_core {n : ℕ} (τ : Fin n → CompiledLetter Lf.period)
    (b : PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (w₁ w₂ : List (Fin n)) (k : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀))
    (hk : k = .block b) (hpar : RoleParity k) (x₀ : Fin n) (f : LineLetter Lf.period → Fin n)
    (hf : ∀ ℓ, someL τ (f ℓ) = some (CompiledLetter.ofLine ℓ)) (hx : someL τ x₀ = some CompiledLetter.even)
    (h₁ : w₁ = [x₀]) (h₂ : w₂ = (PW b).map f ++ [x₀])
    (hIn : ofList (someL τ) w₁ = roleWord k.input) (hOut : ofList (someL τ) w₂ = roleWord (k.output (PW))) :
    ∃ bst : 𝟙_ _ ⟶ (cutReadingB pd Rd).w (ofList (someL τ) ((PW b).map f)),
      eqToHom (congrArg (cutReadingB pd Rd).w (congrArg (ofList (someL τ)) h₁)).symm ≫
        (wordInclC pd Rd (ofList (someL τ) w₁) (Palette.codeFree_ofList τ w₁) ≫ eqToHom (congrArg Rd.w hIn) ≫
          Rd.G (stateGenH (PD) (PW) (statePaletteGen (PD) (PW) (PalGen.role k hpar))) ≫
            eqToHom (congrArg Rd.w hOut).symm ≫ wordOutC pd Rd (ofList (someL τ) w₂) (Palette.codeFree_ofList τ w₂)) ≫
        eqToHom (congrArg (cutReadingB pd Rd).w (congrArg (ofList (someL τ)) h₂)) ≫
          splitC (cutReadingB pd Rd) (someL τ) x₀ ((PW b).map f) =
      (Lf.order : ℂ)⁻¹ • ((λ_ _).inv ≫ (bst ▷ _)) := by
  subst hk h₁ h₂
  refine ⟨Palette.blockStateR (PD) (PW) Rd b hpar ≫
    eqToHom (congrArg Rd.w (Palette.ofList_lines (someL τ) f hf (PW b))).symm ≫
      wordOutC pd Rd (ofList (someL τ) ((PW b).map f)) (Palette.codeFree_ofList τ _), ?_⟩
  simp only [eqToHom_refl, Category.id_comp, Category.assoc]
  rw [wordOutC_splitC pd Rd τ x₀ ((PW b).map f)]
  have hsp := Palette.splitR_eq_splitC Rd (someL τ) f hf x₀ hx (PW b)
  have hsp' : eqToHom (congrArg Rd.w hOut).symm ≫ splitC Rd (someL τ) x₀ ((PW b).map f) =
      Palette.splitR (PD) (PW) Rd (PW b) ≫
        (eqToHom (congrArg Rd.w (Palette.ofList_lines (someL τ) f hf (PW b))).symm ⊗ₘ
          eqToHom (congrArg Rd.w (Palette.ofList_strand (someL τ) x₀ hx)).symm) := by
    refine (cancel_epi (eqToHom (congrArg Rd.w hOut))).mp ?_
    erw [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp, reassoc_of% hsp,
      tensorHom_comp_tensorHom, eqToHom_trans, eqToHom_trans, eqToHom_refl, eqToHom_refl, id_tensorHom_id,
      Category.comp_id]
  have hbs := Palette.blockRead_split (PD) (PW) Rd b hpar
  have hn : (Lf.order : ℂ) ≠ 0 := by exact_mod_cast Lf.order_pos.ne'
  have hG : Rd.G (stateGenH (PD) (PW) (statePaletteGen (PD) (PW) (PalGen.role (.block b) hpar))) ≫
      Palette.splitR (PD) (PW) Rd (PW b) =
      (Lf.order : ℂ)⁻¹ • ((λ_ _).inv ≫ (Palette.blockStateR (PD) (PW) Rd b hpar ▷ _)) := by
    erw [← hbs, smul_smul, inv_mul_cancel₀ hn, one_smul]
  have hG' : ∀ {Z : DaggerKaroubi d.toComplexDagger}
      (g : Rd.w (roleWord ((PW b).map CompiledLetter.ofLine)) ⊗ Rd.w (roleWord [CompiledLetter.even]) ⟶ Z),
      Rd.G (stateGenH (PD) (PW) (statePaletteGen (PD) (PW) (PalGen.role (.block b) hpar))) ≫
        Palette.splitR (PD) (PW) Rd (PW b) ≫ g =
      (Lf.order : ℂ)⁻¹ • ((λ_ _).inv ≫ (Palette.blockStateR (PD) (PW) Rd b hpar ▷ _) ≫ g) := fun g => by
    erw [← Category.assoc, hG, Linear.smul_comp, Category.assoc]
    rfl
  erw [reassoc_of% hsp', Category.assoc (Palette.splitR (PD) (PW) Rd (PW b)), hG']
  erw [Linear.comp_smul, Linear.comp_smul]
  congr 1
  erw [tensorHom_comp_tensorHom, ← Category.assoc (wordInclC pd Rd _ _)]
  refine (state_beside_gen _ _ _ _ ?_).trans ?_
  · erw [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    exact wordInclC_wordOutC pd Rd _ _
  · rfl

include Rd in
/-- **The unit of the strand at the cut has norm `n`.** -/
theorem unitCutAt_norm (c₀ : CompiledLetter Lf.period) (hc : c₀ = .even) :
    unitCutAt pd Rd c₀ hc ≫ (DaggerKaroubi.monoidalDagger d).adjoint (unitCutAt pd Rd c₀ hc) =
      (Lf.order : ℂ) • 𝟙 _ := by
  subst hc
  change (Palette.unitReadA _ _ Rd ≫ cutOut pd Rd .even) ≫
    (DaggerKaroubi.monoidalDagger d).adjoint (Palette.unitReadA _ _ Rd ≫ cutOut pd Rd .even) = _
  rw [(DaggerKaroubi.monoidalDagger d).adjoint_comp]
  erw [GeneratedReading.adjoint_rangeOut _ (Palette.stateZRealization_expands pd.Z)]
  rw [Category.assoc]
  erw [reassoc_of% (cutOut_incl' (pd := pd) (Rd := Rd) .even)]
  simp only [Palette.unitReadA, (DaggerKaroubi.monoidalDagger d).adjoint_comp, adjoint_e₀_inv', Category.assoc]
  rw [← Rd.G_adjoint, ← Category.assoc (Rd.G _), ← Rd.G_comp, Rd.G_closed]
  have hn : ((Palette.stateUnitA (PD) (PW)).1ᴴ * (Palette.stateUnitA (PD) (PW)).1) () () = (Lf.order : ℂ) := by
    have h := Palette.unitWord_norm (PD) (PW)
    have e : (statePalette (PD) (PW)).read' (Palette.unitWordD (PD) (PW)) =
        (ofEquiv (Equiv.prodUnique (Index (statePalette (PD) (PW)).dim (.letter (some CompiledLetter.even))) Unit))ᴴ *
          (Palette.stateUnitA (PD) (PW)).1 := rfl
    have h2 : (Palette.stateUnitA (PD) (PW)).1ᴴ * (Palette.stateUnitA (PD) (PW)).1 =
        (Lf.order : ℂ) • (1 : Matrix Unit Unit ℂ) := by
      calc _ = ((ofEquiv (Equiv.prodUnique (Index (statePalette (PD) (PW)).dim (.letter (some CompiledLetter.even)))
              Unit))ᴴ * (Palette.stateUnitA (PD) (PW)).1)ᴴ * ((ofEquiv (Equiv.prodUnique
              (Index (statePalette (PD) (PW)).dim (.letter (some CompiledLetter.even))) Unit))ᴴ *
                (Palette.stateUnitA (PD) (PW)).1) := (norm_of_iso _ (ofEquiv_mul_adj_self _) _).symm
        _ = _ := by rw [← e]; exact h
    rw [h2]
    simp
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
    Iso.inv_hom_id]
  congr 1

include Rd in
/-- The unit of the strand at the cut is not zero when the identity of the unit is not. -/
theorem unitCut_adj_ne (h1 : 𝟙 (𝟙_ (DaggerKaroubi d.toComplexDagger)) ≠ 0) :
    unitCut pd Rd ≫ (DaggerKaroubi.monoidalDagger d).adjoint (unitCut pd Rd) ≠ 0 := by
  rw [unitCutAt_norm pd Rd]
  intro h0
  apply h1
  have hn : (Lf.order : ℂ) ≠ 0 := by exact_mod_cast Lf.order_pos.ne'
  have := congrArg (fun g => (Lf.order : ℂ)⁻¹ • g) h0
  simpa [smul_smul, inv_mul_cancel₀ hn] using this

variable (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀)

section Laws

variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {line neutral evenSort : PLetter Lf.period → Prop}
  {reader : ∀ W : Word (PLetter Lf.period), Set (Mat (cutPalB pd).dim W W)} {Rg : RegularFibre (cutPalB pd) J₀}
  (Pp : PlainPalette Rg line neutral evenSort reader)

include Rd in
/-- **The operators on the strand pass the collected block** at the cut, on every fibre (Lemma 17.9: the block is the
state of its lines beside the strand), when the unit of the strand at the cut is not zero. -/
theorem cutBlock_shape (hunit : unitCut pd Rd ≫ (DaggerKaroubi.monoidalDagger d).adjoint (unitCut pd Rd) ≠ 0)
    {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) (w : PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (h : RoleParity (physRoleOf T R ((physRoles T R).coupon (.block w))))
    (H : ∀ y : PLetter Lf.period, ∀ a b : J₀, Matrix (Rg.Idx (.letter y) a b) (Rg.Idx (.letter y) a b) ℂ) (a c : J₀) :
    shapeAt Pp.fibre (someL (physLetterT T R)) (fun y a b => H (someL (physLetterT T R) y) a b)
        (cutSigOut T R (.block w)) ((physRoles T R).words w).length a c * cutRoleF T R Pp (.block w) h a c =
      cutRoleF T R Pp (.block w) h a c *
        shapeAt Pp.fibre (someL (physLetterT T R)) (fun y a b => H (someL (physLetterT T R) y) a b)
          (cutSigIn T R (.block w)) 0 a c := by
  have hf : ∀ ℓ : LineLetter Lf.period, someL (physLetterT T R) ((physRoles T R).letter (CompiledLetter.ofLine ℓ)) =
      some (CompiledLetter.ofLine ℓ) := fun ℓ => congrArg some (cutL_eq _)
  have hx : someL (physLetterT T R) ((physRoles T R).letter .even) = some CompiledLetter.even :=
    congrArg some (cutL_eq _)
  have hη : RoleParity (physRoleOf T R ((physRoles T R).coupon .root)) := by
    rw [physRoles_roleOf_coupon]; trivial
  have hε : RoleParity (physRoleOf T R ((physRoles T R).coupon .counit)) := by
    rw [physRoles_roleOf_coupon]; trivial
  obtain ⟨s, hs⟩ := cutReadingB_G_block pd Rd T R w h
  obtain ⟨bst, hcore⟩ := cutBlock_split_core pd Rd (physLetterT T R) w (cutSigIn T R (.block w))
    (cutSigOut T R (.block w)) _ (physRoles_roleOf_coupon T R (.block w)) h ((physRoles T R).letter .even)
    (fun ℓ => (physRoles T R).letter (CompiledLetter.ofLine ℓ)) hf hx (lineSigIn_block T R w)
    (lineSigOut_block T R w) (ofList_physσ_map Lf (physRoleOf T R ((physRoles T R).coupon (.block w))).input)
    (ofList_physσ_map Lf ((physRoleOf T R ((physRoles T R).coupon (.block w))).output (PW)))
  have hlen : ((physRoles T R).words w).length =
      (((physRoles T R).words w).map fun ℓ => (physRoles T R).letter (CompiledLetter.ofLine ℓ)).length :=
    (List.length_map _).symm
  rw [hlen]
  refine block_law_of_read (cutReadingB pd Rd) (someL (physLetterT T R)) Rg Pp ((physRoles T R).letter .even)
    _ _ _ _ _ _ _ (lineSigIn_block T R w) (lineSigOut_block T R w) (cutSigIn_root T R) (cutSigOut_root T R)
    (cutSigIn_counit T R) (cutSigOut_counit T R) (cutCoupon (pd := pd) T R (.block w) h)
    (cutCoupon (pd := pd) T R .root hη) (cutCoupon (pd := pd) T R .counit hε) (s * (Lf.order : ℂ)⁻¹) bst ?_ ?_ _ a c
  · erw [hs, Linear.smul_comp, Linear.comp_smul, hcore, smul_smul]
    rfl
  · exact closed_word_ne_zero (cutReadingB pd Rd) (someL (physLetterT T R)) _ _ _ _ _ _ _ _ _ _ _ _ _
      (cutReadingB_G_root_one pd Rd T R hη) (cutReadingB_G_counit_one pd Rd T R hε) hunit

variable {carrier : PLetter Lf.period → Prop} [DecidablePred carrier]
  {actL : ∀ y : PLetter Lf.period, (cutPalB pd).homSpan (.tensor (.letter qStrandL) (.letter y)) (.letter y)}
  {actR : ∀ y : PLetter Lf.period, (cutPalB pd).homSpan (.tensor (.letter y) (.letter qStrandL)) (.letter y)}
  {u : ∀ a : J₀, Rg.Idx (.letter qStrandL) a a → ℂ}

include Rd in
/-- **The bit law of the block** (Section 17): the collected block carries the left and the right generator of
its input `A` to its output `A`, the left one untwisted, since the block is the state of its lines beside the strand
Lemma 17.9; when the unit of the strand at the cut is not zero. -/
theorem bit_block_cut (hunit : unitCut pd Rd ≫ (DaggerKaroubi.monoidalDagger d).adjoint (unitCut pd Rd) ≠ 0) :
    BitLawBlock T Pp (oddGenL carrier actL u) (oddGenR carrier actR u) (fun _ => oddGenL carrier actL u) :=
  fun R w h a c => ⟨cutBlock_shape pd Rd T Pp hunit R w h (fun y a b => oddGenL carrier actL u y () 0 0 a b) a c,
    cutBlock_shape pd Rd T Pp hunit R w h (fun y a b => oddGenR carrier actR u y () 0 0 a b) a c⟩

include Rd in
/-- **The bit law of the block** (Lemma 17.9: the block is the state of its lines beside the
strand): the collected block carries the left and the right generator of its input `A` to its output `A`, the left one
untwisted. -/
theorem bit_block_state :
    BitLawBlock T Pp (oddGenL carrier actL u) (oddGenR carrier actR u) (fun _ => oddGenL carrier actL u) := by
  by_cases h1 : 𝟙 (𝟙_ (DaggerKaroubi d.toComplexDagger)) = 0
  · intro R w h a c
    have := fibre_empty_of_unit_zero (cutReadingB pd Rd) h1 Rg
      (ofList (someL (physLetterT T R)) (cutSigIn T R (.block w))) a c
    exact ⟨Matrix.ext fun _ j => isEmptyElim j, Matrix.ext fun _ j => isEmptyElim j⟩
  · exact bit_block_cut pd Rd T Pp (unitCut_adj_ne pd Rd h1)

end Laws

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
