module

public import SymPlGH.Paper.Section17SlotsGradePerm
public import SymPlGH.Paper.Section17GradingCut
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionGradeMul
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionSuperCarry
public import SymPlGH.Evaluation.Ordinary.FermionPairParts
public import SymPlGH.Evaluation.Symmetric.PairLabelSupport

/-!
# Lemma 17.21 (i) at the fermionic cut: the products of the parts of two inverse grades reach the part of grade zero

Let `B = colwire_γ(a, b)` and `B' = colwire_{γ'}(b, a)` be the parts of two inverse grades of the colour wire, with
`b = γ a`. The product `pr : B ⊗ B' → A_0^a` is onto (proof of Lemma 17.21 (i), by Lemma 17.15(a)): the product is a
scaled coisometry from the parts of grades `γ` and `γ'` onto the part of grade `γγ'`, and its coordinates between `a`
and `a` are a coisometry from the sum over the face label between the two wires, in which only the label `b` of the
pair support of `γ` contributes.

* `pairAt`: a vector of the fibre over the pairs with one part, of the exponent `u` of the right label;
* `pairFibre_vecProd_part`: the part of exponent `u` of a product on the fibre over the pairs: the fermion of the part
  of exponent `s` of the first factor moved through the second factor, and the regular product;
* `pairAt_mem_span_products`: on a regular fibre with the move of the fermion, a product of two point vectors of the
  ranges of the projections `π_a`, `π_b` (the second commuting with the move) at an intermediate label of the pair `r`
  is a product of a vector of the range of `π_a` between `l` and `r` and one of the range of `π_b` between `r` and
  `l'` on the fibre over the pairs;
* `mem_span_pairProducts`: so a vector whose parts are combinations of such products lies in the span of the products
  of the two ranges on the fibre over the pairs;
* `coisometry_conj`: the coisometry relation of a product passes to compressions by an isometry onto a range;
* `cut_mem_span_gradeProducts`: **at the fermionic cut, every vector of the part of grade `γγ'` between `l` and `l'`
  lies in the span of the products of the parts of grades `γ` between `l` and `σ l` and `γ'` between `σ l` and
  `l'`**, when the grade factors are a scaled coisometry for the product and `γ` has the pair support `σ`;
* `cut_unit_mem_span_gradeProducts_left`, `cut_unit_mem_span_gradeProducts_right`: the matrix-unit vectors
  `x_{j00}` of grade zero at `l` and at `r = γ l` lie in the spans of the products of the parts of grades `γ` and
  `γ⁻¹`, in the two orders.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section17

open Module Matrix
open SymPlGH.Decision.Spaces SymPlGH.Evaluation.Ordinary

/-! ## On a regular fibre with the move of the fermion -/

section Pairs

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] (Rf : RegularFermionFibre F J₀)
  {A : Word L}

/-- **A vector of the fibre over the pairs with one part**, of the exponent `u` of the right label. -/
def pairAt {l l' : J₀} : (u : Bool) → (Rf.Idx A (l, false) (l', u) → ℂ) → Rf.fermionIdx A l l' → ℂ
  | false, z => Rf.pairMk z 0
  | true, z => Rf.pairMk 0 z

theorem pairAt_zero {l l' : J₀} (u : Bool) : pairAt Rf u (0 : Rf.Idx A (l, false) (l', u) → ℂ) = 0 := by
  cases u <;> exact Rf.pairMk_zero

theorem pairAt_sum_smul {l l' : J₀} {κ : Type} [Fintype κ] (u : Bool) (c : κ → ℂ)
    (z : κ → Rf.Idx A (l, false) (l', u) → ℂ) :
    pairAt Rf u (∑ k, c k • z k) = ∑ k, c k • pairAt Rf u (z k) := by
  cases u
  · exact Rf.pairMk_sum_smul_left _ c z
  · exact Rf.pairMk_sum_smul_right _ c z

theorem eq_pairAt_add {l l' : J₀} (w : Rf.fermionIdx A l l' → ℂ) :
    w = pairAt Rf false (fun o => w ⟨false, o⟩) + pairAt Rf true (fun o => w ⟨true, o⟩) := by
  funext ⟨s, i⟩
  cases s <;> simp [pairAt, RegularFermionFibre.pairMk]

/-- A family read block by block on a vector with two parts acts part by part. -/
theorem liftPair_pairMk {l l' : J₀} (H : ∀ a c : J₀ × Bool, Matrix (Rf.Idx A a c) (Rf.Idx A a c) ℂ)
    (x₀ : Rf.Idx A (l, false) (l', false) → ℂ) (x₁ : Rf.Idx A (l, false) (l', true) → ℂ) :
    Rf.liftPair H l l' *ᵥ Rf.pairMk x₀ x₁ = Rf.pairMk (H (l, false) (l', false) *ᵥ x₀) (H (l, false) (l', true) *ᵥ x₁) := by
  funext ⟨s, i⟩
  cases s
  · exact Rf.liftPair_apply_mulVec H l l' _ false i
  · exact Rf.liftPair_apply_mulVec H l l' _ true i

/-- A family commuting with the move commutes with the adjoint of the move. -/
theorem mul_move_adjoint {H : ∀ a c : J₀ × Bool, Matrix (Rf.Idx A a c) (Rf.Idx A a c) ℂ} (hH : Rf.MoveEquivariant H)
    (a c : J₀ × Bool) :
    H a c * (Rf.move A a c)ᴴ = (Rf.move A a c)ᴴ * H (flipLabel a) (flipLabel c) := by
  have hu := Rf.move_unitary A a c
  calc H a c * (Rf.move A a c)ᴴ = ((Rf.move A a c)ᴴ * Rf.move A a c) * H a c * (Rf.move A a c)ᴴ := by
        rw [hu.1, Matrix.one_mul]
    _ = (Rf.move A a c)ᴴ * (Rf.move A a c * H a c) * (Rf.move A a c)ᴴ := by simp only [Matrix.mul_assoc]
    _ = (Rf.move A a c)ᴴ * (H (flipLabel a) (flipLabel c) * Rf.move A a c) * (Rf.move A a c)ᴴ := by rw [← hH a c]
    _ = (Rf.move A a c)ᴴ * H (flipLabel a) (flipLabel c) * (Rf.move A a c * (Rf.move A a c)ᴴ) := by
        simp only [Matrix.mul_assoc]
    _ = (Rf.move A a c)ᴴ * H (flipLabel a) (flipLabel c) := by rw [hu.2, Matrix.mul_one]

theorem moveBlock_false_fun (c b : J₀) (y : (Σ t : Bool, Rf.Idx A (b, false) (c, t)) → ℂ) :
    (fun j => (Rf.moveBlock A c b *ᵥ y) ⟨false, j⟩) = Rf.move A (b, false) (c, true) *ᵥ fun i => y ⟨true, i⟩ :=
  funext fun j => Rf.moveBlock_mulVec_false A c b y j

theorem moveBlock_true_fun (c b : J₀) (y : (Σ t : Bool, Rf.Idx A (b, false) (c, t)) → ℂ) :
    (fun j => (Rf.moveBlock A c b *ᵥ y) ⟨true, j⟩) = Rf.move A (b, false) (c, false) *ᵥ fun i => y ⟨false, i⟩ :=
  funext fun j => Rf.moveBlock_mulVec_true A c b y j

variable (m : F.homSpan (.tensor A A) A)

/-- **The part of exponent `u` of a product on the fibre over the pairs**: the fermion of the part of exponent `s` of
the first factor is moved through the second factor, and the regular product is taken. -/
theorem pairFibre_vecProd_part {l r l' : J₀} (ξ : Rf.fermionIdx A l r → ℂ) (ζ : Rf.fermionIdx A r l' → ℂ) (u : Bool) :
    (fun o => Rf.pairFibre.vecProd (fun a c => Rf.pairFibre.map m a c) ξ ζ ⟨u, o⟩) =
      Rf.map m (l, false) (l', u) *ᵥ ∑ s : Bool, Rf.J A A (l, false) (l', u) *ᵥ
        relTensorVec (I₁ := fun bs => Rf.Idx A (l, false) bs) (I₂ := fun bs => Rf.Idx A bs (l', u))
          (r, s) (fun i => ξ ⟨s, i⟩) (fun j => (Rf.moveBy A l' (r, s) *ᵥ ζ) ⟨u, j⟩) := by
  have h := Rf.fermionMap_mulVec m l l' (Rf.fermionJ A A l l' *ᵥ relTensorVec r ξ ζ) u
  refine h.trans ?_
  rw [Rf.fermionJ_mulVec']

/-- The regular product of two vectors at an intermediate label. -/
abbrev regProd {l l' : J₀} (u : Bool) (k : J₀ × Bool) (y₁ : Rf.Idx A (l, false) k → ℂ) (y₂ : Rf.Idx A k (l', u) → ℂ) :
    Rf.Idx A (l, false) (l', u) → ℂ :=
  Rf.map m (l, false) (l', u) *ᵥ (Rf.J A A (l, false) (l', u) *ᵥ
    relTensorVec (I₁ := fun bs => Rf.Idx A (l, false) bs) (I₂ := fun bs => Rf.Idx A bs (l', u)) k y₁ y₂)

/-- The products on the fibre over the pairs of a vector of the range of `π_a` between `l` and `r` and one of the
range of `π_b` between `r` and `l'`. -/
def pairProducts (Pa Pb : ∀ a c : J₀ × Bool, Matrix (Rf.Idx A a c) (Rf.Idx A a c) ℂ) (l r l' : J₀) :
    Set (Rf.fermionIdx A l l' → ℂ) :=
  {v | ∃ (ξ : Rf.fermionIdx A l r → ℂ) (ζ : Rf.fermionIdx A r l' → ℂ), Rf.liftPair Pa l r *ᵥ ξ = ξ ∧
    Rf.liftPair Pb r l' *ᵥ ζ = ζ ∧ v = Rf.pairFibre.vecProd (fun a c => Rf.pairFibre.map m a c) ξ ζ}

variable {Pa Pb : ∀ a c : J₀ × Bool, Matrix (Rf.Idx A a c) (Rf.Idx A a c) ℂ}
  (hPb : Rf.MoveEquivariant Pb)

include hPb in
/-- **A product of two point vectors at an intermediate label of the pair `r` is a product on the fibre over the
pairs** of a vector of the range of `π_a` and one of the range of `π_b`. -/
theorem pairAt_mem_pairProducts {l r l' : J₀} (u s : Bool) (y₁ : Rf.Idx A (l, false) (r, s) → ℂ)
    (y₂ : Rf.Idx A (r, s) (l', u) → ℂ) (h₁ : Pa (l, false) (r, s) *ᵥ y₁ = y₁) (h₂ : Pb (r, s) (l', u) *ᵥ y₂ = y₂) :
    pairAt Rf u (regProd Rf m u (r, s) y₁ y₂) ∈ pairProducts Rf m Pa Pb l r l' := by
  cases s <;> cases u
  · refine ⟨Rf.pairMk y₁ 0, Rf.pairMk y₂ 0, ?_, ?_, ?_⟩
    · rw [liftPair_pairMk, h₁, Matrix.mulVec_zero]
    · rw [liftPair_pairMk, h₂, Matrix.mulVec_zero]
    · rw [← Rf.pairMk_parts (Rf.pairFibre.vecProd _ _ _), pairFibre_vecProd_part, pairFibre_vecProd_part]
      simp only [Fintype.sum_bool, RegularFermionFibre.moveBy, Matrix.one_mulVec, moveBlock_false_fun,
        moveBlock_true_fun, Rf.pairMk_false, Rf.pairMk_true, RegularFermionFibre.relTensorVec_zero_left,
        RegularFermionFibre.relTensorVec_zero_right, Matrix.mulVec_zero, add_zero, zero_add, pairAt]
  · refine ⟨Rf.pairMk y₁ 0, Rf.pairMk 0 y₂, ?_, ?_, ?_⟩
    · rw [liftPair_pairMk, h₁, Matrix.mulVec_zero]
    · rw [liftPair_pairMk, h₂, Matrix.mulVec_zero]
    · rw [← Rf.pairMk_parts (Rf.pairFibre.vecProd _ _ _), pairFibre_vecProd_part, pairFibre_vecProd_part]
      simp only [Fintype.sum_bool, RegularFermionFibre.moveBy, Matrix.one_mulVec, moveBlock_false_fun,
        moveBlock_true_fun, Rf.pairMk_false, Rf.pairMk_true, RegularFermionFibre.relTensorVec_zero_left,
        RegularFermionFibre.relTensorVec_zero_right, Matrix.mulVec_zero, add_zero, zero_add, pairAt]
  · refine ⟨Rf.pairMk 0 y₁, Rf.pairMk 0 ((Rf.move A (r, false) (l', true))ᴴ *ᵥ y₂), ?_, ?_, ?_⟩
    · rw [liftPair_pairMk, h₁, Matrix.mulVec_zero]
    · rw [liftPair_pairMk, Matrix.mulVec_zero, Matrix.mulVec_mulVec, mul_move_adjoint Rf hPb, ← Matrix.mulVec_mulVec]
      exact congrArg _ (congrArg _ h₂)
    · rw [← Rf.pairMk_parts (Rf.pairFibre.vecProd _ _ _), pairFibre_vecProd_part, pairFibre_vecProd_part]
      simp only [Fintype.sum_bool, RegularFermionFibre.moveBy, Matrix.one_mulVec, moveBlock_false_fun,
        moveBlock_true_fun, Rf.pairMk_false, Rf.pairMk_true, RegularFermionFibre.relTensorVec_zero_left,
        RegularFermionFibre.relTensorVec_zero_right, Matrix.mulVec_zero, add_zero, pairAt,
        Matrix.mulVec_mulVec, (Rf.move_unitary A (r, false) (l', true)).2, Matrix.one_mulVec]
  · refine ⟨Rf.pairMk 0 y₁, Rf.pairMk ((Rf.move A (r, false) (l', false))ᴴ *ᵥ y₂) 0, ?_, ?_, ?_⟩
    · rw [liftPair_pairMk, h₁, Matrix.mulVec_zero]
    · rw [liftPair_pairMk, Matrix.mulVec_zero, Matrix.mulVec_mulVec, mul_move_adjoint Rf hPb, ← Matrix.mulVec_mulVec]
      exact congrArg (fun z => Rf.pairMk z 0) (congrArg _ h₂)
    · rw [← Rf.pairMk_parts (Rf.pairFibre.vecProd _ _ _), pairFibre_vecProd_part, pairFibre_vecProd_part]
      simp only [Fintype.sum_bool, RegularFermionFibre.moveBy, Matrix.one_mulVec, moveBlock_false_fun,
        moveBlock_true_fun, Rf.pairMk_false, Rf.pairMk_true, RegularFermionFibre.relTensorVec_zero_left,
        RegularFermionFibre.relTensorVec_zero_right, Matrix.mulVec_zero, add_zero, pairAt,
        Matrix.mulVec_mulVec, (Rf.move_unitary A (r, false) (l', false)).2, Matrix.one_mulVec]

variable (hPa : ∀ a c, Pa a c * Pa a c = Pa a c) (hPb' : ∀ a c, Pb a c * Pb a c = Pb a c)

include hPb hPa hPb' in
/-- A product of the point vectors of the ranges of `π_a` and `π_b` at any intermediate label lies in the span of the
products on the fibre over the pairs, when `π_a` vanishes from `l` to the labels outside the pair `r`. -/
theorem pairAt_mem_span_products {l r l' : J₀} (hz : ∀ k : J₀ × Bool, k.1 ≠ r → Pa (l, false) k = 0) (u : Bool)
    (k : J₀ × Bool) (i : Rf.Idx A (l, false) k) (j : Rf.Idx A k (l', u)) :
    pairAt Rf u (regProd Rf m u k (Pa (l, false) k *ᵥ Pi.single i 1) (Pb k (l', u) *ᵥ Pi.single j 1)) ∈
      Submodule.span ℂ (pairProducts Rf m Pa Pb l r l') := by
  obtain ⟨k₁, s⟩ := k
  by_cases hk : k₁ = r
  · subst hk
    refine Submodule.subset_span (pairAt_mem_pairProducts Rf m hPb u s _ _ ?_ ?_)
    · rw [Matrix.mulVec_mulVec, hPa]
    · rw [Matrix.mulVec_mulVec, hPb']
  · simp only [regProd, hz (k₁, s) hk, Matrix.zero_mulVec, RegularFermionFibre.relTensorVec_zero_left,
      Matrix.mulVec_zero, pairAt_zero]
    exact Submodule.zero_mem _

include hPb hPa hPb' in
/-- **A vector whose parts are combinations of products of point vectors of the ranges of `π_a` and `π_b` lies in
the span of the products of the two ranges on the fibre over the pairs.** -/
theorem mem_span_pairProducts {l r l' : J₀} (hz : ∀ k : J₀ × Bool, k.1 ≠ r → Pa (l, false) k = 0)
    (w : Rf.fermionIdx A l l' → ℂ)
    (hw : ∀ u : Bool, ∃ c : (Σ k : J₀ × Bool, Rf.Idx A (l, false) k × Rf.Idx A k (l', u)) → ℂ,
      (fun o => w ⟨u, o⟩) = ∑ x, c x • regProd Rf m u x.1 (Pa (l, false) x.1 *ᵥ Pi.single x.2.1 1)
        (Pb x.1 (l', u) *ᵥ Pi.single x.2.2 1)) :
    w ∈ Submodule.span ℂ (pairProducts Rf m Pa Pb l r l') := by
  have hu : ∀ u : Bool, pairAt Rf u (fun o => w ⟨u, o⟩) ∈ Submodule.span ℂ (pairProducts Rf m Pa Pb l r l') := by
    intro u
    obtain ⟨c, hc⟩ := hw u
    rw [hc, pairAt_sum_smul]
    exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _
      (pairAt_mem_span_products Rf m hPb hPa hPb' hz u x.1 x.2.1 x.2.2)
  rw [eq_pairAt_add Rf w]
  exact Submodule.add_mem _ (hu false) (hu true)

end Pairs

/-! ## Compressions of a scaled coisometry -/

section Compress

open CategoryTheory MonoidalCategory SymPlGH.ComplexDagger SymPlGH.CompactOpening

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] (d : MonoidalDagger C)

theorem adjoint_tensorHom_compress {X Y X' Y' : C} (f : X ⟶ Y) (g : X' ⟶ Y') :
    d.adjoint (f ⊗ₘ g) = d.adjoint f ⊗ₘ d.adjoint g := by
  rw [MonoidalCategory.tensorHom_def, d.adjoint_comp, d.adjoint_whiskerRight, d.adjoint_whiskerLeft]
  exact (tensorHom_def' _ _).symm

/-- **The coisometry relation of a product passes to compressions** by an isometry `I` onto a range with the
projection `O = I*`, `O I = 1`. -/
theorem coisometry_conj {X Y : C} (I : Y ⟶ X) (O : X ⟶ Y) (hOI : O ≫ I = 𝟙 X) (hO : d.adjoint O = I)
    (hI : d.adjoint I = O) (m : X ⊗ X ⟶ X) (pa pb pab : X ⟶ X) (k : ℂ)
    (hco : k • (d.adjoint ((pa ⊗ₘ pb) ≫ m) ≫ ((pa ⊗ₘ pb) ≫ m)) = pab) :
    k • (d.adjoint (((I ≫ pa ≫ O) ⊗ₘ (I ≫ pb ≫ O)) ≫ ((I ⊗ₘ I) ≫ m ≫ O)) ≫
      (((I ≫ pa ≫ O) ⊗ₘ (I ≫ pb ≫ O)) ≫ ((I ⊗ₘ I) ≫ m ≫ O))) = I ≫ pab ≫ O := by
  have e : ((I ≫ pa ≫ O) ⊗ₘ (I ≫ pb ≫ O)) ≫ ((I ⊗ₘ I) ≫ m ≫ O) = (I ⊗ₘ I) ≫ ((pa ⊗ₘ pb) ≫ m) ≫ O := by
    rw [← Category.assoc, tensorHom_comp_tensorHom]
    simp only [Category.assoc, hOI, Category.comp_id]
    rw [← tensorHom_comp_tensorHom_assoc]
  have hOI' : ∀ {Z : C} (h : X ⟶ Z), O ≫ I ≫ h = h := fun h => by rw [reassoc_of% hOI]
  rw [e, d.adjoint_comp, d.adjoint_comp, adjoint_tensorHom_compress d, hI, hO, ← hco]
  simp only [Category.assoc, tensorHom_comp_tensorHom_assoc, hOI', Linear.smul_comp, Linear.comp_smul]

end Compress

/-! ## At the fermionic cut -/

section Cut

open CategoryTheory MonoidalCategory Idempotents SymPlGH.ComplexDagger SymPlGH.CompactOpening
open SymPlGH.Evaluation.Ordinary.TypedRecord SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural Word
open SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Symmetric SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (PLetter statePalette GradeFactorsA)
open PlanarCounting.Statement SymPlGH.GHStatement

universe u v

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀)
  {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))
  [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] (Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) (J₀ × Bool))
  {fo : DaggerKaroubi d.toComplexDagger} {ε : fo ⊗ fo ≅ 𝟙_ (DaggerKaroubi d.toComplexDagger)}
  (Mv : FermionMove Pl fo ε)

set_option hygiene false in
local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter Lf.period))

set_option hygiene false in
local notation "PD" => physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀

set_option hygiene false in
local notation "PW" => physWords Lf hdiag scale frt hr₀ hrh₀ hW₀

/-- **The grade reader of a morphism of the strand on the fibre over the pairs at the cut**: its fibre read in the
range of `A`, block by block, between `l` and `r`. -/
abbrev cutGradeReader (f : R.w αA ⟶ R.w αA) (l r : J₀) :
    Matrix ((cutFibreF pd R Mv).Idx (.letter (cutL .even)) l r) ((cutFibreF pd R Mv).Idx (.letter (cutL .even)) l r)
      ℂ :=
  (cutFermionFibre pd R Mv).liftPair (fun b c => (cutReadingB pd R).fibreMor Pl (strandConj pd R f) b c) l r

/-- A morphism of the strand read in the range of a letter equal to `A` is its compression by the inclusion of the
range. -/
theorem strandConjAt_eq_compress (c : CompiledLetter Lf.period) (hc : c = .even) (f : R.w αA ⟶ R.w αA) :
    strandConjAt pd R c hc f = cutInclEven pd R c hc ≫ f ≫ cutOutEven pd R c hc := by
  subst hc
  rfl

/-- The coisometry relation of the product of the strand passes to its reading in the range of a letter equal to
`A`. -/
theorem cut_coisometryAt (c : CompiledLetter Lf.period) (hc : c = .even) (pa pb pab : R.w αA ⟶ R.w αA) (k : ℂ)
    (hco : k • ((DaggerKaroubi.monoidalDagger d).adjoint ((pa ⊗ₘ pb) ≫ Palette.mulReadA PD PW R) ≫
      ((pa ⊗ₘ pb) ≫ Palette.mulReadA PD PW R)) = pab) :
    k • ((DaggerKaroubi.monoidalDagger d).adjoint
      ((strandConjAt pd R c hc pa ⊗ₘ strandConjAt pd R c hc pb) ≫ mulCutAt pd R c hc) ≫
      ((strandConjAt pd R c hc pa ⊗ₘ strandConjAt pd R c hc pb) ≫ mulCutAt pd R c hc)) =
        strandConjAt pd R c hc pab := by
  have hO := adjoint_cutOutEven pd R c hc
  have hI : (DaggerKaroubi.monoidalDagger d).adjoint (cutInclEven pd R c hc) = cutOutEven pd R c hc := by
    rw [← hO, (DaggerKaroubi.monoidalDagger d).adjoint_adjoint]
  rw [strandConjAt_eq_compress, strandConjAt_eq_compress, strandConjAt_eq_compress, mulCutAt_eq]
  exact coisometry_conj _ _ _ (cutOutEven_incl pd R c hc) hO hI _ pa pb pab k hco

/-- The coisometry relation of the product of the strand passes to its reading in the range of `A`. -/
theorem cut_coisometry (pa pb pab : R.w αA ⟶ R.w αA) (k : ℂ)
    (hco : k • ((DaggerKaroubi.monoidalDagger d).adjoint ((pa ⊗ₘ pb) ≫ Palette.mulReadA PD PW R) ≫
      ((pa ⊗ₘ pb) ≫ Palette.mulReadA PD PW R)) = pab) :
    k • ((DaggerKaroubi.monoidalDagger d).adjoint ((strandConj pd R pa ⊗ₘ strandConj pd R pb) ≫ mulCut pd R) ≫
      ((strandConj pd R pa ⊗ₘ strandConj pd R pb) ≫ mulCut pd R)) = strandConj pd R pab :=
  cut_coisometryAt pd R _ cutL_even_eq pa pb pab k hco

variable {D : ℕ} {gr : Fin D → (R.w αA ⟶ R.w αA)} (HG : GradeFactorsA _ _ R gr) {mulIdx : Fin D → Fin D → Fin D}
  {k : ℂ} (hco : CoisometryFamily PD PW R gr k mulIdx)
  (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ} (Rf : PhysRecordField P (physCover T extra))

set_option hygiene false in
local notation "Gr" => fun t => cutGradeReader pd R Pl Mv (gr t)

set_option hygiene false in
local notation "mF" => (cutFibreF pd R Mv).mulFam (mulF pd)

include HG hco T Rf in
/-- **Lemma 17.21 (i), the products are onto, at the fermionic cut**: when the grade factors are a scaled coisometry
for the product of the strand (Lemma 17.15(a)) and the factor of grade `γ` has the pair support `σ`, every vector of
the part of grade `γγ'` between `l` and `l'` lies in the span of the products of the parts of grades `γ` between `l`
and `σ l` and `γ'` between `σ l` and `l'`. -/
theorem cut_mem_span_gradeProducts (γ γ' : Fin D) {σ : J₀ → J₀} (hσ : Pl.PairLabelSupport (gr γ) σ) (l l' : J₀)
    (w : (cutFibreF pd R Mv).Idx (.letter (cutL .even)) l l' → ℂ)
    (hw : cutGradeReader pd R Pl Mv (gr (mulIdx γ γ')) l l' *ᵥ w = w) :
    w ∈ Submodule.span ℂ {v | ∃ (ξ : gradePartF Gr γ l (σ l)) (ζ : gradePartF Gr γ' (σ l) l'),
      v = (cutFibreF pd R Mv).vecProd mF ξ.1 ζ.1} := by
  set Pa : ∀ a c : J₀ × Bool, Matrix _ _ ℂ := fun a c => (cutReadingB pd R).fibreMor Pl (strandConj pd R (gr γ)) a c
  set Pb : ∀ a c : J₀ × Bool, Matrix _ _ ℂ := fun a c => (cutReadingB pd R).fibreMor Pl (strandConj pd R (gr γ')) a c
  have hidem : ∀ t a c, (cutReadingB pd R).fibreMor Pl (strandConj pd R (gr t)) a c *
      (cutReadingB pd R).fibreMor Pl (strandConj pd R (gr t)) a c =
      (cutReadingB pd R).fibreMor Pl (strandConj pd R (gr t)) a c := fun t a c => by
    rw [← GeneratedReading.fibreMor_comp, strandConj_comp, HG.idem]
  have hPbm : (cutFermionFibre pd R Mv).MoveEquivariant Pb := fun a c =>
    (cutReadingB pd R).fibreMor_fermionMoveMat Mv _ a c
  have hσc : Pl.PairLabelSupport (strandConjAt pd R _ cutL_even_eq (gr γ)) σ := by
    rw [strandConjAt_eq_compress]
    exact hσ.conj _ _
  have hz : ∀ kk : J₀ × Bool, kk.1 ≠ σ l → Pa (l, false) kk = 0 := fun kk hk =>
    (cutReadingB pd R).fibreMor_eq_zero_of_pairLabel Pl hσc false kk.2 hk
  have hco' := cut_coisometry pd R (gr γ) (gr γ') (gr (mulIdx γ γ')) k (hco γ γ')
  have hspan : ∀ u : Bool, ∃ c : (Σ kk : J₀ × Bool, (cutFermionFibre pd R Mv).Idx (.letter (cutL .even)) (l, false) kk ×
      (cutFermionFibre pd R Mv).Idx (.letter (cutL .even)) kk (l', u)) → ℂ,
      (fun o => w ⟨u, o⟩) = ∑ x, c x • regProd (cutFermionFibre pd R Mv) (mulF pd) u x.1
        (Pa (l, false) x.1 *ᵥ Pi.single x.2.1 1) (Pb x.1 (l', u) *ᵥ Pi.single x.2.2 1) := by
    intro u
    obtain ⟨c, hc⟩ := fibre_coisometry_span (cutReadingB pd R) Pl (mulCut pd R) (strandConj pd R (gr γ))
      (strandConj pd R (gr γ')) (strandConj pd R (gr (mulIdx γ γ'))) k hco' (l, false) (l', u) (fun o => w ⟨u, o⟩)
    refine ⟨c, ?_⟩
    have hwu : (cutReadingB pd R).fibreMor Pl (strandConj pd R (gr (mulIdx γ γ'))) (l, false) (l', u) *ᵥ
        (fun o => w ⟨u, o⟩) = fun o => w ⟨u, o⟩ := by
      have e := (cutFermionFibre pd R Mv).liftPair_mulVec
        (fun a c => (cutReadingB pd R).fibreMor Pl (strandConj pd R (gr (mulIdx γ γ'))) a c) l l' w u
      exact e.symm.trans
        (congrArg (fun z : (cutFibreF pd R Mv).Idx (.letter (cutL .even)) l l' → ℂ => fun o => z ⟨u, o⟩) hw)
    rw [← hwu, hc]
    refine Finset.sum_congr rfl fun x _ => ?_
    change _ = c x • ((cutReadingB pd R).fibreMor Pl ((cutReadingB pd R).G (mulF pd)) (l, false) (l', u) *ᵥ _)
    rw [G_mulF pd R T Rf]
    rfl
  have h := mem_span_pairProducts (cutFermionFibre pd R Mv) (mulF pd) hPbm (hidem γ) (hidem γ') hz w hspan
  refine Submodule.span_le.mpr ?_ h
  rintro v ⟨ξ, ζ, hξ, hζ, rfl⟩
  exact Submodule.subset_span ⟨⟨ξ, hξ⟩, ⟨ζ, hζ⟩, rfl⟩

variable {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ} [NeZero B] {t₀ : Fin D}
  {x : Blk → Fin B → Fin B → ∀ a : J₀, (cutFibreF pd R Mv).Idx (.letter qStrandL) a a → ℂ}
  (hx0 : ∀ i p q a, cutGradeReader pd R Pl Mv (gr t₀) a a *ᵥ x i p q a = x i p q a)

include HG hco T Rf hx0 in
/-- **The matrix-unit vectors of grade zero at `l` lie in the span of the products of the parts of grades `γ` between
`l` and `σ l` and `γ'` between `σ l` and `l`**, for `γγ' = t₀` and the pair support `σ` of `γ`. -/
theorem cut_unit_mem_span_gradeProducts_left (γ γ' : Fin D) (hγ : mulIdx γ γ' = t₀) {σ : J₀ → J₀}
    (hσ : Pl.PairLabelSupport (gr γ) σ) (l : J₀) (j : Blk) (p q : Fin B) :
    x j p q l ∈ Submodule.span ℂ {v | ∃ (ξ : gradePartF Gr γ l (σ l)) (ζ : gradePartF Gr γ' (σ l) l),
      v = (cutFibreF pd R Mv).vecProd mF ξ.1 ζ.1} :=
  cut_mem_span_gradeProducts pd R Pl Mv HG hco T Rf γ γ' hσ l l (x j p q l) (by rw [hγ]; exact hx0 j p q l)

include HG hco T Rf hx0 in
/-- **The matrix-unit vectors of grade zero at `r = σ l` lie in the span of the products of the parts of grades `γ'`
between `r` and `l` and `γ` between `l` and `r`**, for `γ'γ = t₀` and the pair support `σ'` of `γ'` with
`σ' r = l`. -/
theorem cut_unit_mem_span_gradeProducts_right (γ γ' : Fin D) (hγ : mulIdx γ' γ = t₀) {σ' : J₀ → J₀}
    (hσ' : Pl.PairLabelSupport (gr γ') σ') (l r : J₀) (hr : σ' r = l) (j : Blk) (p q : Fin B) :
    x j p q r ∈ Submodule.span ℂ {v | ∃ (ζ : gradePartF Gr γ' r l) (ξ : gradePartF Gr γ l r),
      v = (cutFibreF pd R Mv).vecProd mF ζ.1 ξ.1} := by
  have h := cut_unit_mem_span_gradeProducts_left pd R Pl Mv HG hco T Rf hx0 γ' γ hγ hσ' r j p q
  rw [hr] at h
  exact h

variable {Gl : Type} [CommGroup Gl] [MulAction Gl J₀] {gtr : Fin D → Gl}
  (hgrS : Pl.PairGradeSupport gr gtr) (htm : ∀ s t, gtr (mulIdx s t) = gtr s * gtr t) (ht₀ : gtr t₀ = 1)
  (hcomm : ∀ g h, mulIdx g h = mulIdx h g)

include HG hco T Rf hx0 hgrS htm ht₀ hcomm in
/-- **The onto conditions of Lemma 17.21 (i) at the fermionic cut, from the pair grade support**: for `γγ' = t₀` and
`r = γ l`, the matrix-unit vectors `x_{j00}` of grade zero at `l` lie in the span of the products of the parts of
grades `γ` between `l` and `r` and `γ'` between `r` and `l`, and those at `r` in the span of the products in the
other order. -/
theorem cut_units_mem_span_gradeProducts (γ γ' : Fin D) (hγ : mulIdx γ γ' = t₀) (l : J₀) :
    (∀ j, x j 0 0 l ∈ Submodule.span ℂ {v | ∃ (ξ : gradePartF Gr γ l (gtr γ • l))
      (ζ : gradePartF Gr γ' (gtr γ • l) l), v = (cutFibreF pd R Mv).vecProd mF ξ.1 ζ.1}) ∧
    (∀ j, x j 0 0 (gtr γ • l) ∈ Submodule.span ℂ {v | ∃ (ζ : gradePartF Gr γ' (gtr γ • l) l)
      (ξ : gradePartF Gr γ l (gtr γ • l)), v = (cutFibreF pd R Mv).vecProd mF ζ.1 ξ.1}) := by
  have hs := (PointedLabels.pairGradeSupport_iff gr gtr).mp hgrS
  have hγ' : mulIdx γ' γ = t₀ := (hcomm γ' γ).trans hγ
  have hinv : gtr γ' * gtr γ = 1 := by rw [← htm, hγ', ht₀]
  refine ⟨fun j => cut_unit_mem_span_gradeProducts_left pd R Pl Mv HG hco T Rf hx0 γ γ' hγ (hs γ) l j 0 0,
    fun j => cut_unit_mem_span_gradeProducts_right pd R Pl Mv HG hco T Rf hx0 γ γ' hγ' (hs γ') l (gtr γ • l) ?_ j 0 0⟩
  rw [smul_smul, hinv, one_smul]

end Cut

end SymPlGH.Paper.Section17
