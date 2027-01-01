module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.FibreUnitImpl
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionUnitsX
public import SymPlGH.Evaluation.Ordinary.Record.Q.QCutLines
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutSwapLaws

/-!
# The line laws of the matrix units at the cut, over the pairs

Lemmas 17.8 and 17.27 and Theorem 17.23,
Lemma 17.8.

At the cut the exchange of the strand past a field line (`strandSwap`) satisfies the laws of an exchange
(`strandSwap_swapLaws`). On the fibre over the pairs a line has one coordinate at each pair `(a, τ a)`, so the exchange
reads at every label as the neutral isomorphism `α_a` of the fibres of `A` (`fibreLinePass`), and `α_a` carries the
units at `τ a` to their conjugates by a homogeneous implementer at `a` (`lineImplF`, `lineImplF_spec`). The line
coordinate at `(a, τ a)` has a parity `p_a` (`lineParF`); an implementer twisted by the signs `(-1)^(π_p p_a)` of the
matrix indices (`UnitImpl.twist`) multiplies the conjugated unit `(i, p, q)` by `(-1)^((π_p + π_q) p_a)`. Every
implementer is homogeneous (`lineImplF_homog`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Evaluation.Parity SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Ordinary CodeLegs
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (statePalette PLetter RoleParity)
open SymPlGH.Algebra.Super (gradingOp sgn)
open PlanarCounting.Statement SymPlGH.GHStatement
open OrderedCoordinateMatrix Matrix
open scoped Matrix Kronecker

universe u v

/-! ## Implementers twisted by signs -/

/-- **An implementer twisted by the signs `(-1)^(π_p e)` of the matrix indices.** -/
def UnitImpl.twist {Blk : Type} {B : ℕ} (I : UnitImpl Blk B) (upar : Blk → Fin B → ZMod 2) (e : ZMod 2) :
    UnitImpl Blk B where
  blk := I.blk
  W i := Matrix.of fun r p => sgn (upar i p * e) * I.W i r p
  Wi i := Matrix.of fun q s => sgn (upar i q * e) * I.Wi i q s
  mul_inv i := by
    rw [show (Matrix.of fun r p => sgn (upar i p * e) * I.W i r p) = I.W i * Matrix.diagonal fun p => sgn (upar i p * e)
      by ext r p; simp [Matrix.mul_diagonal, mul_comm],
      show (Matrix.of fun q s => sgn (upar i q * e) * I.Wi i q s) =
        (Matrix.diagonal fun p => sgn (upar i p * e)) * I.Wi i
      by ext q s; simp [Matrix.diagonal_mul],
      Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
    simp only [SymPlGH.Algebra.Super.sgn_mul_self, Matrix.diagonal_one, Matrix.one_mul, I.mul_inv]
  inv_mul i := by
    rw [show (Matrix.of fun r p => sgn (upar i p * e) * I.W i r p) = I.W i * Matrix.diagonal fun p => sgn (upar i p * e)
      by ext r p; simp [Matrix.mul_diagonal, mul_comm],
      show (Matrix.of fun q s => sgn (upar i q * e) * I.Wi i q s) =
        (Matrix.diagonal fun p => sgn (upar i p * e)) * I.Wi i
      by ext q s; simp [Matrix.diagonal_mul],
      Matrix.mul_assoc, ← Matrix.mul_assoc (I.Wi i), I.inv_mul, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
    simp only [SymPlGH.Algebra.Super.sgn_mul_self, Matrix.diagonal_one]

/-- Conjugation by a twisted implementer is conjugation by the implementer with sign changes. -/
theorem UnitImpl.twist_conj {Blk : Type} {B : ℕ} (I : UnitImpl Blk B) (upar : Blk → Fin B → ZMod 2) (e : ZMod 2)
    {M : Type} [AddCommMonoid M] [Module ℂ M] (f : Blk → Fin B → Fin B → M) (i : Blk) (p q : Fin B) :
    (I.twist upar e).conj f i p q = sgn ((upar i p + upar i q) * e) • I.conj f i p q := by
  simp only [UnitImpl.conj, UnitImpl.twist, Matrix.of_apply, Finset.smul_sum, smul_smul, add_mul,
    SymPlGH.Algebra.Super.sgn_add]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring_nf

/-- Twisting a homogeneous implementer keeps it homogeneous. -/
theorem UnitImpl.twist_homog {Blk : Type} {B : ℕ} (I : UnitImpl Blk B) (upar : Blk → Fin B → ZMod 2) (e : ZMod 2)
    (h : ∀ i r p q s, I.W i r p * I.Wi i q s ≠ 0 → upar (I.blk i) r + upar i p = upar (I.blk i) s + upar i q)
    (i : Blk) (r p q s : Fin B) (hne : (I.twist upar e).W i r p * (I.twist upar e).Wi i q s ≠ 0) :
    upar ((I.twist upar e).blk i) r + upar i p = upar ((I.twist upar e).blk i) s + upar i q := by
  refine h i r p q s fun h0 => hne ?_
  simp only [UnitImpl.twist, Matrix.of_apply]
  linear_combination (sgn (upar i p * e) * sgn (upar i q * e)) * h0

/-- The trivial implementer is homogeneous. -/
theorem UnitImpl.refl_homog' (Blk : Type) (B : ℕ) (upar : Blk → Fin B → ZMod 2) (i : Blk) (r p q s : Fin B)
    (h : (UnitImpl.refl Blk B).W i r p * (UnitImpl.refl Blk B).Wi i q s ≠ 0) :
    upar ((UnitImpl.refl Blk B).blk i) r + upar i p = upar ((UnitImpl.refl Blk B).blk i) s + upar i q := by
  show upar i r + upar i p = upar i s + upar i q
  have two : (2 : ZMod 2) = 0 := rfl
  simp only [UnitImpl.refl, Matrix.one_apply] at h
  by_cases hrp : r = p
  · by_cases hqs : q = s
    · subst hrp hqs
      linear_combination (upar i r - upar i q) * two
    · simp [hqs] at h
  · simp [hrp] at h

/-! ## Operators at the head of a word -/

section Head

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {n : ℕ} (σ : Fin n → L)

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

/-- The shape at a word with empty middle fibres depends only on the first letter's entry. -/
theorem shapeAt_zero_congr (H H' : ∀ x : Fin n, ∀ a b : J₀, Matrix (Φ.Idx (.letter (σ x)) a b)
      (Φ.Idx (.letter (σ x)) a b) ℂ) (w : List (Fin n)) (x : Fin n) (u : List (Fin n)) (hw : w = x :: u)
    (a c : J₀) (h : ∀ b, IsEmpty (Φ.Idx (ofList σ u) b c) ∨ H x a b = H' x a b) :
    shapeAt Φ σ H w 0 a c = shapeAt Φ σ H' w 0 a c := by
  subst hw
  simp only [shapeAt, relKron]
  congr 3
  funext b
  rcases h b with he | he
  · have := he
    exact Subsingleton.elim _ _
  · rw [he]

/-- Scaling the first letter's entry scales the shape at a word. -/
theorem shapeAt_zero_smul (H : ∀ x : Fin n, ∀ a b : J₀, Matrix (Φ.Idx (.letter (σ x)) a b)
      (Φ.Idx (.letter (σ x)) a b) ℂ) (w : List (Fin n)) (x : Fin n) (u : List (Fin n)) (hw : w = x :: u)
    (s : ℂ) (a c : J₀) :
    shapeAt Φ σ (fun z a' b' => s • H z a' b') w 0 a c = s • shapeAt Φ σ H w 0 a c := by
  subst hw
  simp only [shapeAt, relKron, Matrix.smul_kronecker]
  have hb : ∀ K : ∀ b, Matrix (Φ.Idx (.letter (σ x)) a b × Φ.Idx (ofList σ u) b c)
      (Φ.Idx (.letter (σ x)) a b × Φ.Idx (ofList σ u) b c) ℂ,
      (blockDiagonal' fun b => s • K b) = s • blockDiagonal' K := fun K => blockDiagonal'_smul s K
  rw [hb, Matrix.mul_smul, Matrix.smul_mul]

/-- If the first letter's entries are scalars, the shape is that scalar. -/
theorem shapeAt_zero_scalar (H : ∀ x : Fin n, ∀ a b : J₀, Matrix (Φ.Idx (.letter (σ x)) a b)
      (Φ.Idx (.letter (σ x)) a b) ℂ) (w : List (Fin n)) (x : Fin n) (u : List (Fin n)) (hw : w = x :: u)
    (s : ℂ) (a c : J₀) (h : ∀ b, H x a b = s • 1) : shapeAt Φ σ H w 0 a c = s • 1 := by
  subst hw
  simp only [shapeAt, relKron, h, Matrix.smul_kronecker, Matrix.one_kronecker_one]
  have hb : ∀ K : ∀ b, Matrix (Φ.Idx (.letter (σ x)) a b × Φ.Idx (ofList σ u) b c)
      (Φ.Idx (.letter (σ x)) a b × Φ.Idx (ofList σ u) b c) ℂ,
      (blockDiagonal' fun b => s • K b) = s • blockDiagonal' K := fun K => blockDiagonal'_smul s K
  have h1 : (blockDiagonal' fun b => (1 : Matrix (Φ.Idx (.letter (σ x)) a b × Φ.Idx (ofList σ u) b c)
      (Φ.Idx (.letter (σ x)) a b × Φ.Idx (ofList σ u) b c) ℂ)) = 1 := blockDiagonal'_one
  rw [hb, h1, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, (Φ.j_unitary _ _ a c).2]

end Head

/-! ## Units conjugated by implementers -/

section Conj

variable {L : Type} {F : Alphabet L} {Lab : Type} [Fintype Lab] [DecidableEq Lab] (Rg : RegularFibre F Lab)
  {N : Word L}

/-- The matrix of left multiplication is additive over finite sums. -/
theorem leftMulMat_sum {A : Word L} (μ : F.homSpan (.tensor N A) A) {a : Lab} {κ : Type} (S : Finset κ)
    (u : κ → Rg.Idx N a a → ℂ) (b : Lab) :
    Rg.leftMulMat μ (∑ k ∈ S, u k) b = ∑ k ∈ S, Rg.leftMulMat μ (u k) b := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using Rg.leftMulMat_zero μ a b
  | insert k S hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, Rg.leftMulMat_add, ih]

/-- The matrix of right multiplication is additive in the multiplier. -/
theorem rightMulMat_add' {A : Word L} (ν : F.homSpan (.tensor A N) A) {b : Lab} (u u' : Rg.Idx N b b → ℂ)
    (a : Lab) : Rg.rightMulMat ν (u + u') a = Rg.rightMulMat ν u a + Rg.rightMulMat ν u' a := by
  ext i j
  simp only [RegularFibre.rightMulMat, RegularFibre.rightMul, RegularFibre.relTensorVec_add_right', mulVec_add,
    Matrix.of_apply, Matrix.add_apply, Pi.add_apply]

/-- The matrix of right multiplication is homogeneous in the multiplier. -/
theorem rightMulMat_smul' {A : Word L} (ν : F.homSpan (.tensor A N) A) {b : Lab} (c : ℂ) (u : Rg.Idx N b b → ℂ)
    (a : Lab) : Rg.rightMulMat ν (c • u) a = c • Rg.rightMulMat ν u a := by
  ext i j
  simp only [RegularFibre.rightMulMat, RegularFibre.rightMul, RegularFermionFibre.relTensorVec_smul_right,
    mulVec_smul, Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply]

/-- The matrix of right multiplication is additive over finite sums. -/
theorem rightMulMat_sum {A : Word L} (ν : F.homSpan (.tensor A N) A) {b : Lab} {κ : Type} (S : Finset κ)
    (u : κ → Rg.Idx N b b → ℂ) (a : Lab) :
    Rg.rightMulMat ν (∑ k ∈ S, u k) a = ∑ k ∈ S, Rg.rightMulMat ν (u k) a := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have h := rightMulMat_smul' Rg ν (0 : ℂ) (0 : Rg.Idx N b b → ℂ) a
    simpa using h
  | insert k S hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, rightMulMat_add', ih]

/-- Conjugating a family of left multiplication matrices by an implementer is left multiplication
    by the conjugated family. -/
theorem leftMulMat_conj {A : Word L} (μ : F.homSpan (.tensor N A) A) {Blk : Type} {B : ℕ} (I : UnitImpl Blk B)
    {a : Lab} (f : Blk → Fin B → Fin B → Rg.Idx N a a → ℂ) (i : Blk) (p q : Fin B) (b : Lab) :
    I.conj (fun j r s => Rg.leftMulMat μ (f j r s) b) i p q = Rg.leftMulMat μ (I.conj f i p q) b := by
  simp only [UnitImpl.conj, leftMulMat_sum, Rg.leftMulMat_smul]

/-- Conjugating a family of right multiplication matrices by an implementer is right multiplication
    by the conjugated family. -/
theorem rightMulMat_conj {A : Word L} (ν : F.homSpan (.tensor A N) A) {Blk : Type} {B : ℕ} (I : UnitImpl Blk B)
    {b : Lab} (f : Blk → Fin B → Fin B → Rg.Idx N b b → ℂ) (i : Blk) (p q : Fin B) (a : Lab) :
    I.conj (fun j r s => Rg.rightMulMat ν (f j r s) a) i p q = Rg.rightMulMat ν (I.conj f i p q) a := by
  simp only [UnitImpl.conj, rightMulMat_sum, rightMulMat_smul']

end Conj

namespace Ribbon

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
  (R : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))
  [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]

/-! ## The laws of the exchange past a line -/

include R in
/-- **The exchange of the strand past a line at the cut satisfies the laws of an exchange** (Lemma 17.8) for the
product `mulF` and the unit `unitF` of the strand. -/
theorem strandSwap_swapLaws (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ}
    (Rf : PhysRecordField P (physCover T extra)) (ℓ : LineLetter Lf.period) :
    SwapLaws (strandSwap pd ℓ) (mulF pd) (unitF pd) := by
  obtain ⟨n₁, u₁, a₁, a₂⟩ := cutSwapRead_laws pd R ℓ false _ _ _ _ (cutL_eq (.line ℓ.1 ℓ.2)) (cutL_eq .even)
    (cutL_eq (.odd false)) (cutL_eq (.odd true))
  refine swapLaws_of_reading (cutReadingB pd R) _ (mulF pd) (unitF pd) (cutSwapRead pd R ℓ false _ _ _ _
    (cutL_eq (.line ℓ.1 ℓ.2)) (cutL_eq .even) (cutL_eq (.odd false)) (cutL_eq (.odd true))) (mulCut pd R)
    (unitCut pd R) ?_ (G_mulF pd R T Rf) (G_unitF pd R T Rf) n₁ u₁ a₁ a₂
  rw [G_strandSwap pd R T Rf ℓ, cutSwapRead_eq]

variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) (J₀ × Bool)}
  {fo : DaggerKaroubi d.toComplexDagger} {ε : fo ⊗ fo ≅ 𝟙_ (DaggerKaroubi d.toComplexDagger)}
  (Mv : FermionMove Pl fo ε)
  {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}
  (x : Blk → Fin B → Fin B → ∀ a : J₀, (cutFibreF pd R Mv).Idx (.letter qStrandL) a a → ℂ)
  (τ : LineLetter Lf.period → J₀ ≃ J₀)
  (hτ : ∀ (ℓ : LineLetter Lf.period) (b c : J₀),
    Fintype.card ((cutFibreF pd R Mv).Idx (.letter (cutL (.line ℓ.1 ℓ.2))) b c) = if c = τ ℓ b then 1 else 0)
  (upar : Blk → Fin B → ZMod 2)

/-! ## The implementers of the lines -/

/-- The property of an implementer of the line `ℓ` at the label `a`: it carries the units at `τ a`, under the neutral
isomorphism of the line, to their conjugates at `a`, and it is homogeneous. -/
def LineImplSpec (ℓ : LineLetter Lf.period) (a : J₀) (I : UnitImpl Blk B) : Prop :=
  (∀ i p q, (cutFibreF pd R Mv).fibreLinePass (τ ℓ) (hτ ℓ) (strandSwap pd ℓ) a (x i p q (τ ℓ a)) =
    I.conj (fun j r s => x j r s a) i p q) ∧
  ∀ i r p q s, I.W i r p * I.Wi i q s ≠ 0 → upar (I.blk i) r + upar i p = upar (I.blk i) s + upar i q

open Classical in
/-- **The implementer of the line `ℓ` at the label `a`** (Lemma 17.27): one with `LineImplSpec`, the trivial
implementer if there is none. -/
def lineImplF (ℓ : LineLetter Lf.period) (a : J₀) : UnitImpl Blk B :=
  if h : ∃ I, LineImplSpec pd R Mv x τ hτ upar ℓ a I then h.choose else UnitImpl.refl Blk B

/-- The implementer of a line at the fermionic cut is homogeneous for the unit parities. -/
theorem lineImplF_homog (ℓ : LineLetter Lf.period) (a : J₀) (i : Blk) (r p q s : Fin B)
    (h : (lineImplF pd R Mv x τ hτ upar ℓ a).W i r p * (lineImplF pd R Mv x τ hτ upar ℓ a).Wi i q s ≠ 0) :
    upar ((lineImplF pd R Mv x τ hτ upar ℓ a).blk i) r + upar i p =
      upar ((lineImplF pd R Mv x τ hτ upar ℓ a).blk i) s + upar i q := by
  classical
  unfold lineImplF at h ⊢
  split_ifs at h ⊢ with hex
  · exact hex.choose_spec.2 i r p q s h
  · exact UnitImpl.refl_homog' Blk B upar i r p q s h

/-- The parity of the coordinate of the line `ℓ` at `(a, τ a)`. -/
def lineParF (ℓ : LineLetter Lf.period) (a : J₀) : ZMod 2 :=
  (cutFermionFibre pd R Mv).pairPar (.letter (cutL (.line ℓ.1 ℓ.2))) a (τ ℓ a)
    ((cutFibreF pd R Mv).lineCoordIdx (τ ℓ) (hτ ℓ) a)

/-- **The units resolve the neutral part of the fibres**: the charts of the units are injective, with image the fixed
vectors of `Q` at every label. -/
structure NeutralChart (Q : ∀ a : J₀, Matrix ((cutFibreF pd R Mv).Idx (.letter qStrandL) a a)
    ((cutFibreF pd R Mv).Idx (.letter qStrandL) a a) ℂ) : Prop where
  inj : ∀ a, Function.Injective ((cutFibreF pd R Mv).unitChart x a)
  range : ∀ a (v : (cutFibreF pd R Mv).Idx (.letter qStrandL) a a → ℂ),
    Q a *ᵥ v = v ↔ ∃ X, (cutFibreF pd R Mv).unitChart x a X = v

/-- **The exchanges past the lines keep the neutral part of the fibres** in both directions. -/
structure LinePassesNeutral (Q : ∀ a : J₀, Matrix ((cutFibreF pd R Mv).Idx (.letter qStrandL) a a)
    ((cutFibreF pd R Mv).Idx (.letter qStrandL) a a) ℂ) : Prop where
  pass : ∀ ℓ a (y : (cutFibreF pd R Mv).Idx (.letter qStrandL) (τ ℓ a) (τ ℓ a) → ℂ), Q (τ ℓ a) *ᵥ y = y →
    Q a *ᵥ (cutFibreF pd R Mv).fibreLinePass (τ ℓ) (hτ ℓ) (strandSwap pd ℓ) a y =
      (cutFibreF pd R Mv).fibreLinePass (τ ℓ) (hτ ℓ) (strandSwap pd ℓ) a y
  unpass : ∀ ℓ a (y : (cutFibreF pd R Mv).Idx (.letter qStrandL) a a → ℂ), Q a *ᵥ y = y →
    Q (τ ℓ a) *ᵥ (cutFibreF pd R Mv).fibreLineUnpass (τ ℓ) (hτ ℓ) (strandSwap pd ℓ) a y =
      (cutFibreF pd R Mv).fibreLineUnpass (τ ℓ) (hτ ℓ) (strandSwap pd ℓ) a y

variable {x}
  (hx : RegularFibre.VecUnits ((cutFibreF pd R Mv).mulFam (mulF pd)) ((cutFibreF pd R Mv).cupVec (mulF pd) (unitF pd))
    ((cutFibreF pd R Mv).unitVec (unitF pd)) x)
  {Q : ∀ a : J₀, Matrix ((cutFibreF pd R Mv).Idx (.letter qStrandL) a a)
    ((cutFibreF pd R Mv).Idx (.letter qStrandL) a a) ℂ}
  (hC : NeutralChart pd R Mv x Q) (hL : LinePassesNeutral pd R Mv τ hτ Q)
  (hxpar : ∀ i p q a, gradingOp ((cutFermionFibre pd R Mv).pairPar (.letter qStrandL) a a) *ᵥ x i p q a =
    sgn (upar i p + upar i q) • x i p q a)
  (hB : 0 < B)

/-- The neutral isomorphism of a line at the cut as a linear map. -/
def linePassF (ℓ : LineLetter Lf.period) (a : J₀) :
    ((cutFibreF pd R Mv).Idx (.letter qStrandL) (τ ℓ a) (τ ℓ a) → ℂ) →ₗ[ℂ]
      ((cutFibreF pd R Mv).Idx (.letter qStrandL) a a → ℂ) where
  toFun := (cutFibreF pd R Mv).fibreLinePass (τ ℓ) (hτ ℓ) (strandSwap pd ℓ) a
  map_add' y y' := by
    funext j
    simp only [RegularFibre.fibreLinePass, RegularFibre.relTensorVec_add_right', mulVec_add, Pi.add_apply]
  map_smul' c y := by
    funext j
    simp only [RegularFibre.fibreLinePass, RegularFermionFibre.relTensorVec_smul_right, mulVec_smul, Pi.smul_apply,
      RingHom.id_apply]

include hx hC hL hxpar hB in
/-- **The implementer of a line carries the units through the neutral isomorphism** (Lemma 17.27), when the
exchange satisfies its laws. -/
theorem lineImplF_spec (ℓ : LineLetter Lf.period) (hS : SwapLaws (strandSwap pd ℓ) (mulF pd) (unitF pd)) (a : J₀)
    (i : Blk) (p q : Fin B) :
    (cutFibreF pd R Mv).fibreLinePass (τ ℓ) (hτ ℓ) (strandSwap pd ℓ) a (x i p q (τ ℓ a)) =
      (lineImplF pd R Mv x τ hτ upar ℓ a).conj (fun j r s => x j r s a) i p q := by
  classical
  have hst := cut_strandLawsF pd R
  have hex : ∃ I, LineImplSpec pd R Mv x τ hτ upar ℓ a I := by
    refine (cutFibreF pd R Mv).exists_unitImpl_of_injective hx (cutFermionFibre pd R Mv).pairPar upar hB (τ ℓ a) a
      (hC.inj _) (hC.inj a) (linePassF pd R Mv τ hτ ℓ a) (fun y y' h => ?_)
      (fun X => ((hC.range a _).mp (hL.pass ℓ a _ ((hC.range _ _).mpr ⟨X, rfl⟩))).imp fun _ h => h.symm)
      (fun y y' => ?_) ?_
      (fun y => ?_) (fun b i p q => hxpar i p q b) (fun y => ?_)
    · have h2 := congrArg ((cutFibreF pd R Mv).fibreLineUnpass (τ ℓ) (hτ ℓ) (strandSwap pd ℓ) a) h
      simpa only [linePassF, LinearMap.coe_mk, AddHom.coe_mk, RegularFibre.inv_fibreLinePass _ _ _ hS] using h2
    · exact (cutFibreF pd R Mv).fibreLinePass_mul (τ ℓ) (hτ ℓ) hS a y y'
    · exact (cutFibreF pd R Mv).fibreLinePass_unit (τ ℓ) (hτ ℓ) hS a
    · exact (cutFibreF pd R Mv).fibreLinePass_starL (τ ℓ) (hτ ℓ) hS hst.2.1 hst.2.2.1 hst.2.2.2 a y
    · exact (cutFibreF pd R Mv).fibreLinePass_grading (τ ℓ) (hτ ℓ) (cutFermionFibre pd R Mv).pairPar
        (fun f a b => (cutFermionFibre pd R Mv).pair_hparMap f a b) (cutFermionFibre pd R Mv).pair_hparJ a y
  unfold lineImplF
  split_ifs
  exact hex.choose_spec.1 i p q

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
