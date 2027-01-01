module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QCutBridges
public import SymPlGH.Evaluation.Ordinary.Record.Q.QCutBends
public import SymPlGH.Evaluation.Ordinary.Record.Q.QBitLawsE

@[expose] public section

attribute [local simp] Function.swap

/-!
# The bimodule law and the slide of the cups of the odd letter at the cut, in the fibre

Lemma 17.27 (a pure cup has entry
`[J(a) = rev c]`), Lemma 17.7.

At a reading the left action of the strand on the odd letter commutes with the right action through the split
(`leftReadX_split`), so at the cut the generated left and right actions satisfy the bimodule law as matrices
(`actLX_actRX_comm`, by the injectivity of the reading). In a fibre, a left and a right action satisfying the bimodule
law give commuting left and right multiplications (`RegularFibre.leftMulMat_rightMulMat_comm`); at the cut these are
the left and right multiplications through the generated actions of any record field (`cut_leftMulMat_rightMulMat_X`).

The cup of a letter acted on is central for the strand (`QBendOuter`), so the left multiplication on its first letter
slides through the block of the cup to the transposed right multiplication on its last letter (`bend_slide_outer`); at
the cut, for the typed `X` and its dual (`cut_bend_slide_X`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix
open scoped Kronecker

namespace RegularFibre

variable {L : Type} {F : Alphabet L} {Lab : Type} [Fintype Lab] [DecidableEq Lab] (R : RegularFibre F Lab)

/-- **A left and a right action satisfying the bimodule law commute**: multiplying on the right by `y` and then on
the left by `x` is multiplying on the left and then on the right. -/
theorem leftMul_rightMul_comm {N N' X : Word L} (lam : F.homSpan (.tensor N X) X) (ν : F.homSpan (.tensor X N') X)
    (h : ν.1 * (lam.1 ⊗ₖ (1 : Mat F.dim N' N')) =
      lam.1 * ((1 : Mat F.dim N N) ⊗ₖ ν.1) * ofEquiv (Equiv.prodAssoc (Index F.dim N) (Index F.dim X) (Index F.dim N')))
    {a m m' b : Lab} (x : R.Idx N a m → ℂ) (y : R.Idx N' m' b → ℂ) (v : R.Idx X m m' → ℂ) :
    R.leftMul lam x b (R.rightMul ν y m v) = R.rightMul ν y a (R.leftMul lam x m' v) := by
  simp only [leftMul, rightMul]
  have h1 := R.j_natural ⟨1, F.one_mem N⟩ ν a b m x
    (R.J X N' m b *ᵥ relTensorVec (I₁ := fun k => R.Idx X m k) (I₂ := fun k => R.Idx N' k b) m' v y)
  have h2 := R.j_natural lam ⟨1, F.one_mem N'⟩ a b m'
    (R.J N X a m' *ᵥ relTensorVec (I₁ := fun k => R.Idx N a k) (I₂ := fun k => R.Idx X k m') m x v) y
  rw [R.map_one, one_mulVec] at h1 h2
  have key : R.map lam a b * R.map (⟨(1 : Mat F.dim N N) ⊗ₖ ν.1, F.tensor_mem (F.one_mem N) ν.2⟩ :
        F.homSpan (.tensor N (.tensor X N')) (.tensor N X)) a b *
      R.map (⟨ofEquiv (Equiv.prodAssoc (Index F.dim N) (Index F.dim X) (Index F.dim N')), F.read_mem (.assoc N X N')⟩ :
        F.homSpan (.tensor (.tensor N X) N') (.tensor N (.tensor X N'))) a b =
      R.map ν a b * R.map (⟨lam.1 ⊗ₖ (1 : Mat F.dim N' N'), F.tensor_mem lam.2 (F.one_mem N')⟩ :
        F.homSpan (.tensor (.tensor N X) N') (.tensor X N')) a b := by
    rw [← R.map_comp, ← R.map_comp, ← R.map_comp]
    congr 1
    exact Subtype.ext (by simp only [Matrix.mul_assoc] at h ⊢; exact h.symm)
  rw [← h1, ← R.J_assoc N X N' a m m' b x v y, ← h2]
  simp only [mulVec_mulVec]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, key, Matrix.mul_assoc]

/-- **Left and right multiplications through actions satisfying the bimodule law commute**, as matrices. -/
theorem leftMulMat_rightMulMat_comm {N N' X : Word L} (lam : F.homSpan (.tensor N X) X)
    (ν : F.homSpan (.tensor X N') X)
    (h : ν.1 * (lam.1 ⊗ₖ (1 : Mat F.dim N' N')) =
      lam.1 * ((1 : Mat F.dim N N) ⊗ₖ ν.1) * ofEquiv (Equiv.prodAssoc (Index F.dim N) (Index F.dim X) (Index F.dim N')))
    {a b : Lab} (x : R.Idx N a a → ℂ) (y : R.Idx N' b b → ℂ) :
    R.leftMulMat lam x b * R.rightMulMat ν y a = R.rightMulMat ν y a * R.leftMulMat lam x b := by
  refine Matrix.ext_of_mulVec_single fun j => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, R.rightMulMat_mulVec, R.leftMulMat_mulVec, R.leftMulMat_mulVec,
    R.rightMulMat_mulVec, R.leftMul_rightMul_comm lam ν h]

end RegularFibre

end SymPlGH.Evaluation.Ordinary

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open CategoryTheory MonoidalCategory
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity statePalette splitReadX leftReadX)
open PlanarCounting.Statement SymPlGH.GHStatement
open OrderedCoordinateMatrix Matrix
open scoped Matrix Kronecker

universe u v

section Coherence

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- **The bimodule law of a left and a right action, read in the ranges.** -/
theorem conj_bimod {n x n' x' : C} (in_ : n' ⟶ n) (on : n ⟶ n') (ix : x' ⟶ x) (ox : x ⟶ x')
    (hn : on ≫ in_ = 𝟙 n) (hn' : in_ ≫ on = 𝟙 n') (hx : ox ≫ ix = 𝟙 x) (l : n ⊗ x ⟶ x) (r : x ⊗ n ⟶ x)
    (h : (l ▷ n) ≫ r = (α_ _ _ _).hom ≫ (n ◁ r) ≫ l) :
    (((in_ ⊗ₘ ix) ≫ l ≫ ox) ▷ n') ≫ ((ix ⊗ₘ in_) ≫ r ≫ ox) =
      (α_ _ _ _).hom ≫ (n' ◁ ((ix ⊗ₘ in_) ≫ r ≫ ox)) ≫ ((in_ ⊗ₘ ix) ≫ l ≫ ox) := by
  have e1 : (((in_ ⊗ₘ ix) ≫ l ≫ ox) ▷ n') ≫ (ix ⊗ₘ in_) = ((in_ ⊗ₘ ix) ⊗ₘ in_) ≫ (l ▷ n) := by
    rw [conj_whiskerRight (in_ ⊗ₘ ix) ox in_ on hn', Category.assoc, Category.assoc, tensorHom_comp_tensorHom, hx,
      hn, tensorHom_id, id_whiskerRight, Category.comp_id]
  have e2 : (n' ◁ ((ix ⊗ₘ in_) ≫ r ≫ ox)) ≫ (in_ ⊗ₘ ix) = (in_ ⊗ₘ (ix ⊗ₘ in_)) ≫ (n ◁ r) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, Category.assoc, Category.assoc, hx,
      Category.comp_id, ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
  rw [reassoc_of% e1, reassoc_of% h, associator_naturality_assoc, ← reassoc_of% e2]

end Coherence

section ReadingBimod

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q} {L₀ : Type} {F : Alphabet L₀}

/-- **A bimodule law read in a generated reading is a bimodule law of matrices**: when the readings of a left and a
right action, read in the ranges of the tensor comparisons, satisfy the bimodule law, so do the actions,
`ν (λ ⊗ 1) = λ (1 ⊗ ν) α`, by the injectivity of the reading. -/
theorem matrix_bimod_of_reading (Rb : GeneratedReading d F) {N X : Word L₀} (lam : F.homSpan (.tensor N X) X)
    (ν : F.homSpan (.tensor X N) X)
    (h : (((Rb.e N X).inv ≫ Rb.G lam) ▷ Rb.w N) ≫ ((Rb.e X N).inv ≫ Rb.G ν) =
      (α_ _ _ _).hom ≫ (Rb.w N ◁ ((Rb.e X N).inv ≫ Rb.G ν)) ≫ ((Rb.e N X).inv ≫ Rb.G lam)) :
    ν.1 * (lam.1 ⊗ₖ (1 : Mat F.dim N N)) =
      lam.1 * ((1 : Mat F.dim N N) ⊗ₖ ν.1) * ofEquiv (Equiv.prodAssoc (Index F.dim N) (Index F.dim X) (Index F.dim N))
      := by
  set Ll := (Rb.e N X).inv ≫ Rb.G lam with hLl
  set Ln := (Rb.e X N).inv ≫ Rb.G ν with hLn
  have hl : Rb.G lam = (Rb.e N X).hom ≫ Ll := by rw [hLl, Iso.hom_inv_id_assoc]
  have hn : Rb.G ν = (Rb.e X N).hom ≫ Ln := by rw [hLn, Iso.hom_inv_id_assoc]
  have key : Rb.G (⟨ν.1 * (lam.1 ⊗ₖ (1 : Mat F.dim N N)),
      F.comp_mem (F.tensor_mem lam.2 (F.one_mem N)) ν.2⟩ : F.homSpan _ _) =
      Rb.G (⟨lam.1 * (((1 : Mat F.dim N N) ⊗ₖ ν.1) *
        ofEquiv (Equiv.prodAssoc (Index F.dim N) (Index F.dim X) (Index F.dim N))),
        F.comp_mem (F.comp_mem (F.read_mem (.assoc N X N)) (F.tensor_mem (F.one_mem N) ν.2)) lam.2⟩ :
          F.homSpan (.tensor (.tensor N X) N) X) := by
    rw [Rb.G_comp (⟨lam.1 ⊗ₖ (1 : Mat F.dim N N), F.tensor_mem lam.2 (F.one_mem N)⟩ :
        F.homSpan (.tensor (.tensor N X) N) (.tensor X N)) ν,
      Rb.G_comp (⟨((1 : Mat F.dim N N) ⊗ₖ ν.1) *
        ofEquiv (Equiv.prodAssoc (Index F.dim N) (Index F.dim X) (Index F.dim N)),
        F.comp_mem (F.read_mem (.assoc N X N)) (F.tensor_mem (F.one_mem N) ν.2)⟩ :
          F.homSpan (.tensor (.tensor N X) N) (.tensor N X)) lam,
      Rb.G_comp (⟨ofEquiv (Equiv.prodAssoc (Index F.dim N) (Index F.dim X) (Index F.dim N)),
        F.read_mem (.assoc N X N)⟩ : F.homSpan (.tensor (.tensor N X) N) (.tensor N (.tensor X N)))
        (⟨(1 : Mat F.dim N N) ⊗ₖ ν.1, F.tensor_mem (F.one_mem N) ν.2⟩ :
          F.homSpan (.tensor N (.tensor X N)) (.tensor N X)),
      G_kronOne Rb lam N, G_oneKron Rb N ν, Rb.G_assoc, hl, hn]
    simp only [Category.assoc, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id_assoc,
      MonoidalCategory.whiskerLeft_inv_hom_assoc]
    rw [h]
  have e := congrArg Subtype.val (Palette.reading_G_injective Rb key)
  simpa only [Matrix.mul_assoc] using e

end ReadingBimod

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

namespace Ribbon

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

/-- **The left action of the strand on the odd letter commutes with the right action through the split** at the cut,
read in the ranges of letters equal to `A` and `X`. -/
theorem cut_bimod_at (o : Bool) (cA : CompiledLetter Lf.period) (hA : cA = .even) (cX : CompiledLetter Lf.period)
    (hX : cX = .odd o) :
    (conjAt21 pd Rd cA _ hA cX _ hX cX _ hX (leftReadX _ _ Rd o) ▷ _) ≫
        (DaggerKaroubi.monoidalDagger d).adjoint (conjAt12 pd Rd cX _ hX cX _ hX cA _ hA (splitReadX _ _ Rd o)) =
      (α_ _ _ _).hom ≫ (_ ◁ (DaggerKaroubi.monoidalDagger d).adjoint
          (conjAt12 pd Rd cX _ hX cX _ hX cA _ hA (splitReadX _ _ Rd o))) ≫
        conjAt21 pd Rd cA _ hA cX _ hX cX _ hX (leftReadX _ _ Rd o) := by
  subst hX hA
  rw [adjoint_conj12]
  exact conj_bimod (cutIncl pd Rd .even) (cutOut pd Rd .even) (cutIncl pd Rd (.odd o)) (cutOut pd Rd (.odd o))
    (cutOut_incl' _) (cutIncl_out pd Rd _) (cutOut_incl' _) _ _ (Palette.leftReadX_split _ _ Rd o)

variable (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))

include Rd T R in
/-- **The generated actions of the strand on the odd letter at the cut satisfy the bimodule law** (Lemma 17.19):
`ν (λ ⊗ 1) = λ (1 ⊗ ν) α`, as matrices. -/
theorem actLX_actRX_comm (o : Bool) :
    (actRX pd o).1 * ((actLX pd o).1 ⊗ₖ (1 : Mat (cutPalB pd).dim (.letter (cutL .even)) (.letter (cutL .even)))) =
      (actLX pd o).1 * ((1 : Mat (cutPalB pd).dim (.letter (cutL .even)) (.letter (cutL .even))) ⊗ₖ (actRX pd o).1) *
        ofEquiv (Equiv.prodAssoc (Index (cutPalB pd).dim (.letter (cutL .even)))
          (Index (cutPalB pd).dim (.letter (cutL (.odd o)))) (Index (cutPalB pd).dim (.letter (cutL .even)))) :=
  matrix_bimod_of_reading (cutReadingB pd Rd) (actLX pd o) (actRX pd o) (by
    rw [G_actLX pd Rd T R o, G_actRX pd Rd T R o, Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc]
    exact cut_bimod_at pd Rd o _ (cutL_eq .even) _ (cutL_eq (.odd o)))


section Bend

variable {pd} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {line neutral evenSort : PLetter Lf.period → Prop}
  {reader : ∀ W : Word (PLetter Lf.period), Set (Mat (cutPalB pd).dim W W)} {Rg : RegularFibre (cutPalB pd) J₀}
  (Pp : PlainPalette Rg line neutral evenSort reader)
  (actL : ∀ y : PLetter Lf.period, (cutPalB pd).homSpan (.tensor (.letter qStrandL) (.letter y)) (.letter y))
  (actR : ∀ y : PLetter Lf.period, (cutPalB pd).homSpan (.tensor (.letter y) (.letter qStrandL)) (.letter y))
  (u : ∀ a : J₀, Rg.Idx (.letter qStrandL) a a → ℂ)

/-- **A cup central for the strand slides the left multiplication on its first letter to the transposed right
multiplication on its last** (Lemma 17.27, a pure cup has entry `[J(a) = rev c]`): in Kronecker coordinates,
`L_u(l, m) · cupKB(l, m) = cupKB(l, m) · R_u(m, l)ᵀ`. -/
theorem bend_slide_outer (x : CompiledLetter Lf.period) (hO : QBendOuter T actL actR R x) (l m : J₀) :
    Rg.leftMulMat (actL (someL (physLetterT T R) ((physRoles T R).letter (CompiledLetter.dualL x)))) (u l) m *
        cupKB (physRoles T R) Pp.fibre (physLetterT T R) (cutLB T R) x l m =
      cupKB (physRoles T R) Pp.fibre (physLetterT T R) (cutLB T R) x l m *
        (Rg.rightMulMat (actR (someL (physLetterT T R) ((physRoles T R).letter x))) (u l) m)ᵀ := by
  set σ := someL (physLetterT T R)
  set ω : (cutPalB pd).homSpan .empty (ofList σ [(physRoles T R).letter (CompiledLetter.dualL x),
      (physRoles T R).letter x]) := ⟨(cutLB T R).cupF x, ((cutLB T R).cupF_real x).mem⟩
  have hO1 := oneIso_conjTranspose_mul Pp.fibre σ ((physRoles T R).letter x) m l
  have hO2 := oneIso_mul_conjTranspose Pp.fibre σ ((physRoles T R).letter x) m l
  rw [cupKB_eq_cupComp (physRoles T R) Pp (cutLB T R) x l m]
  set HL : ∀ z : Fin (physTables T R).letters, ∀ a b : J₀, Matrix (Rg.Idx (.letter (σ z)) a b)
      (Rg.Idx (.letter (σ z)) a b) ℂ := fun z a b => Rg.leftMulMat (actL (σ z)) (u a) b with hHL
  set HR : ∀ z : Fin (physTables T R).letters, ∀ a b : J₀, Matrix (Rg.Idx (.letter (σ z)) a b)
      (Rg.Idx (.letter (σ z)) a b) ℂ := fun z a b => Rg.rightMulMat (actR (σ z)) (u b) a with hHR
  have hv := RegularFibre.cup_outer Rg σ Pp (fun z => actL (σ z)) (fun z => actR (σ z)) u HL HR _ _ ω hO
    (fun _ _ => rfl) (fun _ _ => rfl) l
  have hb := RegularFibre.cup_blocks Rg σ Pp HL HR _ _ ω l hv m
  have hs := RegularFibre.shapeAt_single_unitRInv Rg σ Pp HR ((physRoles T R).letter x) m l
  rw [← oneIso_eq_unitRInv] at hs
  rw [← Matrix.mul_assoc, hb, Matrix.mul_assoc, RegularFibre.slide_transpose hO1 hO2 hs, ← Matrix.mul_assoc]

end Bend

section Fibre

variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀] (Rg : RegularFibre (cutPalB pd) J₀)

include Rd in
/-- **At the cut the left and right multiplications through the generated actions on an odd letter commute**
(Section 17), for the coupons of any record field. -/
theorem cut_leftMulMat_rightMulMat_X (o : Bool)
    (hcu : RoleParity (physRoleOf T R ((physRoles T R).coupon (.cup o))))
    (hca : RoleParity (physRoleOf T R ((physRoles T R).coupon (.cap (!o)))))
    (h₁ : cutSigIn T R (.cup o) = [(physRoles T R).letter .even])
    (h₂ : cutSigOut T R (.cup o) = [(physRoles T R).letter (.odd o), (physRoles T R).letter (.odd (!o))])
    (h₃ : cutSigIn T R (.cap (!o)) = [(physRoles T R).letter (.odd (!o)), (physRoles T R).letter (.odd o)])
    (h₄ : cutSigOut T R (.cap (!o)) = [])
    (hs : RoleParity (physRoleOf T R ((physRoles T R).coupon (.split o))))
    (hs₁ : cutSigIn T R (.split o) = [(physRoles T R).letter (.odd o)])
    (hs₂ : cutSigOut T R (.split o) = [(physRoles T R).letter (.odd o), (physRoles T R).letter .even])
    {a b : J₀} (x : Rg.Idx (.letter (cutL .even)) a a → ℂ) (y : Rg.Idx (.letter (cutL .even)) b b → ℂ) :
    Rg.leftMulMat (cutActLXG pd T R o hcu hca h₁ h₂ h₃ h₄) x b *
        Rg.rightMulMat (cutActRXG pd T R o hs hs₁ hs₂) y a =
      Rg.rightMulMat (cutActRXG pd T R o hs hs₁ hs₂) y a *
        Rg.leftMulMat (cutActLXG pd T R o hcu hca h₁ h₂ h₃ h₄) x b := by
  have h := actLX_actRX_comm pd Rd T R o
  rw [actLX_eq_gRZ pd Rd T R o hcu hca h₁ h₂ h₃ h₄, actRX_eq_gRZ pd Rd T R o hs hs₁ hs₂] at h
  exact Rg.leftMulMat_rightMulMat_comm _ _ h x y

end Fibre

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
