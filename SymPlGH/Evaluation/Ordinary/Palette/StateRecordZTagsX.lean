module

public import SymPlGH.Evaluation.Ordinary.Palette.StateXComponents
public import SymPlGH.Evaluation.Ordinary.Palette.StateRecordZReadX
public import SymPlGH.Evaluation.Ordinary.Palette.StateRecordZTagsA
public import SymPlGH.Evaluation.Symmetric.OpenedCodePowers

/-!
# The components of the controlled projector of an odd strand in the reading of the record

Theorem 17.23 (on a typed `X` only the total grade reader `E_k = j^* Π_k j` is put, a reader being a single
controlled tensor with columns given by these operators, and the output tags specify the block and
`k`). The range of an odd strand in the reading of the record is the whole strand
(`rangeOutX_inclX`). The controlled projector of an odd strand, normalized by `(c a²)⁻¹ σ̄²`, pins at the point of a
refined tag to the component of the blocks (`compX`) moved into the range of the strand, when the points of the strand
are the blocks divided by `σ` (`recordZReadX_pinned_compX`). Its pins therefore resolve the read projection moved into
the range, are absorbed by it, commute with every map commuting with the total grade readers and the left and right
actions of the blocks, are of the form `g g†`, and are fixed by the two actions of the blocks of their tag
(`recordZReadX_pinned_*`). Its components at the points of the record code letter, the fibres of the pins, resolve the
fibre of the read projection, are absorbed by it, commute with the fibres of such maps, are positive semidefinite, are
fixed by the fibres of the actions of the blocks of their tag (`recordZReadX_codeComp_*`), share one algebraic scale
(`recordZReadX_codeComp_scale`), and have the label support of the tag of the code (`recordZReadX_readerSupport`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.Evaluation.Structural
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)
open SymPlGH.Evaluation.Ordinary.TypedRecord.CodeLegs
open SymPlGH.Evaluation.Frames (FinitePowerRays)
open SymPlGH.Evaluation.Odd.Overlap.ShiftClock (algNum)
open scoped Matrix Kronecker ComplexOrder

universe u v

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} {P : PaletteData L}
  {W : Type} {words : W → List (LineLetter L.period)}

local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q]

open SymPlGH.CompactOpening SymPlGH.IdempotentCompletion CategoryTheory.Idempotents in
attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

variable {d : MonoidalDagger Q} [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]
  (Z : ZChart P words) (R : GeneratedReading (DaggerKaroubi.monoidalDagger d) (statePalette P words))

/-! ## The range of an odd strand in the reading of the record -/

/-- The inclusion of the range of an odd strand into the strand. -/
def rangeInclX (o : Bool) :
    (recordZReading Z R).w (.letter (some (CompiledLetter.odd o))) ⟶ R.w (.letter (some (CompiledLetter.odd o))) :=
  R.rangeIncl (stateZRealization P words Z) (stateZRealization_expands Z) (.letter (some (CompiledLetter.odd o)))

/-- The projection of an odd strand onto its range. -/
def rangeOutX (o : Bool) :
    R.w (.letter (some (CompiledLetter.odd o))) ⟶ (recordZReading Z R).w (.letter (some (CompiledLetter.odd o))) :=
  R.rangeOut (stateZRealization P words Z) (stateZRealization_expands Z) (.letter (some (CompiledLetter.odd o)))

/-- The range of an odd strand is the whole strand. -/
theorem rangeOutX_inclX (o : Bool) : rangeOutX Z R o ≫ rangeInclX Z R o = 𝟙 _ :=
  (R.rangeOut_incl (stateZRealization P words Z) (stateZRealization_expands Z) _).trans
    (projL_eq Z R (CompiledLetter.odd o))

/-- The adjoint of the range inclusion of an odd strand is the outclusion. -/
theorem adjoint_rangeInclX (o : Bool) :
    (DaggerKaroubi.monoidalDagger d).adjoint (rangeInclX Z R o) = rangeOutX Z R o :=
  R.adjoint_rangeIncl (stateZRealization P words Z) (stateZRealization_expands Z) _

/-- **An endomorphism of an odd strand moved into its range** in the reading of the record. -/
def rangeConjX (o : Bool)
    (f : R.w (.letter (some (CompiledLetter.odd o))) ⟶ R.w (.letter (some (CompiledLetter.odd o)))) :
    (recordZReading Z R).w (.letter (some (CompiledLetter.odd o))) ⟶
      (recordZReading Z R).w (.letter (some (CompiledLetter.odd o))) :=
  rangeInclX Z R o ≫ f ≫ rangeOutX Z R o

variable (o : Bool)

/-- Conjugation to the range of an odd strand preserves composition. -/
theorem rangeConjX_comp
    (f g : R.w (.letter (some (CompiledLetter.odd o))) ⟶ R.w (.letter (some (CompiledLetter.odd o)))) :
    rangeConjX Z R o f ≫ rangeConjX Z R o g = rangeConjX Z R o (f ≫ g) := by
  unfold rangeConjX
  simp only [Category.assoc]
  rw [reassoc_of% (rangeOutX_inclX Z R o)]

/-- Conjugation to the range of an odd strand preserves finite sums. -/
theorem rangeConjX_sum {ι' : Type*} (s : Finset ι')
    (f : ι' → (R.w (.letter (some (CompiledLetter.odd o))) ⟶ R.w (.letter (some (CompiledLetter.odd o))))) :
    ∑ i ∈ s, rangeConjX Z R o (f i) = rangeConjX Z R o (∑ i ∈ s, f i) := by
  unfold rangeConjX
  rw [Preadditive.sum_comp, Preadditive.comp_sum]

/-! ## The pins of the controlled projector at the product points -/

variable {D m : ℕ} (O : OpenedPoints (DaggerKaroubi.monoidalDagger d) (R.w (Word.letter (none : PLetter L.period))) D)
  (z : Fin m → (𝟙_ _ ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period))))

/-- The left action read through the enlarged record palette is the left action of the palette. -/
theorem lmulX_eq (o : Bool) (x : 𝟙_ _ ⟶ R.w αA) : lmulX Z R o x = leftActX P words R o x := by
  cases o <;> rfl

/-- The right action read through the split of the enlarged record palette is the right action of the palette. -/
theorem rmulX_eq (o : Bool) (x : 𝟙_ _ ⟶ R.w αA) : rmulX Z R o x = splitActX P words R o x :=
  rfl

/-- **The normalization of the controlled projector of an odd strand**: `(c a²)⁻¹ σ̄²`. -/
abbrev readXNorm (c a σ : ℂ) : ℂ := (c * a ^ 2)⁻¹ * star σ * star σ

/-- **The controlled projector of an odd strand, normalized, pins at the product point of a refined tag to the
component of the blocks moved into the range of the strand**, for points that are the blocks divided by `σ`. -/
theorem recordZReadX_pinned_compX (zr : ∀ i, z i ≫ R.G Z.proj = z i)
    (zo : ∀ i j, z j ≫ (DaggerKaroubi.monoidalDagger d).adjoint (z i) = if i = j then 𝟙 _ else 0)
    (zs : ∑ i, (DaggerKaroubi.monoidalDagger d).adjoint (z i) ≫ z i = R.G Z.proj)
    (hpass : ∀ b, R.PointPasses (z b)
      (R.G (stateLetterCross P words (some CompiledLetter.even) (some (CompiledLetter.odd o)))))
    {σ : ℂ} (hσ : σ ≠ 0) (bs : Fin m → (𝟙_ _ ⟶ R.w αA)) (hbs : ∀ i, bs i = σ • z i) (c a : ℂ)
    (w : Fin (D * (m * m))) :
    (recordZReading Z R).pinned (recordZPoints Z R (productPoints R O z) (productPoints_projK Z R O z zr)
        (productPoints_orth R O z zo) (productPoints_sumK Z R O z zs)) (recordZReadXH P words Z o (readXNorm c a σ)) w =
      rangeConjX Z R o (compX P words R bs O c a o (finProdFinEquiv.symm w).1
        (finProdFinEquiv.symm (finProdFinEquiv.symm w).2).1 (finProdFinEquiv.symm (finProdFinEquiv.symm w).2).2) := by
  have hz : ∀ i, z i = σ⁻¹ • bs i := fun i => by rw [hbs, smul_smul, inv_mul_cancel₀ hσ, one_smul]
  have hpin : ∀ t, pin (DaggerKaroubi.monoidalDagger d) (R.G (stateReadX P words o) ≫
      (R.e (.letter none) (.letter (some (CompiledLetter.odd o)))).hom) (O.pt t) =
        R.pinned O (stateReadX P words o) t := by
    intro t
    unfold pin GeneratedReading.pinned
    simp only [Category.assoc]
  have hσ' : star σ ≠ 0 := star_ne_zero.mpr hσ
  have hscal : readXNorm c a σ * (star σ⁻¹ * star σ⁻¹) = (c * a ^ 2)⁻¹ := by
    rw [star_inv₀]
    field_simp
  rw [recordZReadX_pinned Z R O z o (readXNorm c a σ) zr zo zs hpass w, hpin]
  rw [lmulX_eq, rmulX_eq]
  unfold rangeConjX rangeInclX rangeOutX compX
  congr 2
  rw [hz, hz, leftActX_smul, splitActX_smul, adjoint_smul_eq, adjoint_smul_eq]
  simp only [Linear.comp_smul, Linear.smul_comp, smul_smul, starRingEnd_apply]
  first | (refine congrArg (HMul.hMul _) ?_; rfl) | (refine congrArg (HSMul.hSMul _) ?_; rfl) | (refine congrArg (fun t => t * _) ?_; rfl) | congr 1

/-! ## The pins and the components of the controlled projector -/

variable (zr : ∀ i, z i ≫ R.G Z.proj = z i)
  (zo : ∀ i j, z j ≫ (DaggerKaroubi.monoidalDagger d).adjoint (z i) = if i = j then 𝟙 _ else 0)
  (zs : ∑ i, (DaggerKaroubi.monoidalDagger d).adjoint (z i) ≫ z i = R.G Z.proj)

/-- **The points of the record code letter** at the product points of the opened points of the code and the points
of the strand. -/
abbrev recordZPointsOf :
    OpenedPoints (DaggerKaroubi.monoidalDagger d) ((recordZReading Z R).w (.letter none)) (D * (m * m)) :=
  recordZPoints Z R (productPoints R O z) (productPoints_projK Z R O z zr) (productPoints_orth R O z zo)
    (productPoints_sumK Z R O z zs)

/-- Sums over the refined tags are sums over the tag of the code and the two indices of the strand. -/
theorem sum_refined {X : Type*} [AddCommMonoid X] (f : Fin D → Fin m → Fin m → X) :
    ∑ w : Fin (D * (m * m)), f (finProdFinEquiv.symm w).1 (finProdFinEquiv.symm (finProdFinEquiv.symm w).2).1
      (finProdFinEquiv.symm (finProdFinEquiv.symm w).2).2 = ∑ k, ∑ i, ∑ j, f k i j := by
  rw [Equiv.sum_comp finProdFinEquiv.symm (fun p => f p.1 (finProdFinEquiv.symm p.2).1
    (finProdFinEquiv.symm p.2).2), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Equiv.sum_comp finProdFinEquiv.symm (fun p => f k p.1 p.2), Fintype.sum_prod_type]

include zr zo zs in
/-- **The pins of the normalized controlled projector of an odd strand resolve the read projection** moved into the
range of the strand. -/
theorem recordZReadX_pinned_sum
    (hpass : ∀ b, R.PointPasses (z b)
      (R.G (stateLetterCross P words (some CompiledLetter.even) (some (CompiledLetter.odd o)))))
    {σ : ℂ} (hσ : σ ≠ 0) (bs : Fin m → (𝟙_ _ ⟶ R.w αA)) (hbs : ∀ i, bs i = σ • z i)
    (hbstar : ∀ i, starStateR P words R (bs i) = bs i)
    (hbstarL : ∀ i, starState P words R (bs i) = bs i) (hbsum : ∑ i, bs i = unitReadA P words R)
    (hpassA : PassLiteral P words R O αA (stateCodePassage P words αA)) {c : ℂ} (hc : c ≠ 0)
    {add : Fin D → Fin D → Fin D} (hadd : AddPassLiteral P words R O c add) {a : ℂ} (ha : a ≠ 0)
    {gr : Fin D → (R.w αA ⟶ R.w αA)} (hpin : ∀ g, R.pinned O (stateReadA P words) g = a • gr g)
    (htotal : ∑ g, gr g = 𝟙 _) :
    ∑ w, (recordZReading Z R).pinned (recordZPointsOf Z R O z zr zo zs)
        (recordZReadXH P words Z o (readXNorm c a σ)) w =
      rangeConjX Z R o (pairOpenR P words R o ≫ pairCloseR P words R o) := by
  simp only [recordZReadX_pinned_compX Z R o O z zr zo zs hpass hσ bs hbs c a]
  rw [sum_refined (fun k i j => rangeConjX Z R o (compX P words R bs O c a o k i j))]
  simp only [rangeConjX_sum]
  rw [sum_compX P words R bs O hpassA hc hadd ha hpin htotal hbstarL hbstar hbsum o]

include zr zo zs in
/-- **The read projection moved into the range absorbs the pins on both sides.** -/
theorem recordZReadX_pinned_projR
    (hpass : ∀ b, R.PointPasses (z b)
      (R.G (stateLetterCross P words (some CompiledLetter.even) (some (CompiledLetter.odd o)))))
    {σ : ℂ} (hσ : σ ≠ 0) (bs : Fin m → (𝟙_ _ ⟶ R.w αA)) (hbs : ∀ i, bs i = σ • z i)
    (hbmul : ∀ i j, prodStates P words R (bs i) (bs j) = if i = j then bs i else 0)
    (hbstar : ∀ i, starStateR P words R (bs i) = bs i)
    (hbstarL : ∀ i, starState P words R (bs i) = bs i) (hbsum : ∑ i, bs i = unitReadA P words R)
    (hpassA : PassLiteral P words R O αA (stateCodePassage P words αA)) {c : ℂ} (hc : c ≠ 0)
    {add : Fin D → Fin D → Fin D} (hadd : AddPassLiteral P words R O c add) (a : ℂ) (w : Fin (D * (m * m))) :
    (recordZReading Z R).pinned (recordZPointsOf Z R O z zr zo zs) (recordZReadXH P words Z o (readXNorm c a σ)) w ≫
        rangeConjX Z R o (pairOpenR P words R o ≫ pairCloseR P words R o) =
      (recordZReading Z R).pinned (recordZPointsOf Z R O z zr zo zs) (recordZReadXH P words Z o (readXNorm c a σ)) w ∧
    rangeConjX Z R o (pairOpenR P words R o ≫ pairCloseR P words R o) ≫
        (recordZReading Z R).pinned (recordZPointsOf Z R O z zr zo zs) (recordZReadXH P words Z o (readXNorm c a σ)) w =
      (recordZReading Z R).pinned (recordZPointsOf Z R O z zr zo zs)
        (recordZReadXH P words Z o (readXNorm c a σ)) w := by
  rw [recordZReadX_pinned_compX Z R o O z zr zo zs hpass hσ bs hbs c a, rangeConjX_comp, rangeConjX_comp]
  obtain ⟨h1, h2⟩ := compX_projR P words R bs O hpassA hc hadd hbmul hbstarL hbstar hbsum a o (finProdFinEquiv.symm w).1
    (finProdFinEquiv.symm (finProdFinEquiv.symm w).2).1 (finProdFinEquiv.symm (finProdFinEquiv.symm w).2).2
  exact ⟨by rw [h1], by rw [h2]⟩

include zr zo zs in
/-- **The pins commute with every map commuting with the total grade readers and the right actions of the blocks**,
moved into the range. -/
theorem recordZReadX_pinned_comm
    (hpass : ∀ b, R.PointPasses (z b)
      (R.G (stateLetterCross P words (some CompiledLetter.even) (some (CompiledLetter.odd o)))))
    {σ : ℂ} (hσ : σ ≠ 0) (bs : Fin m → (𝟙_ _ ⟶ R.w αA)) (hbs : ∀ i, bs i = σ • z i)
    (hbstar : ∀ i, starStateR P words R (bs i) = bs i)
    (hbstarL : ∀ i, starState P words R (bs i) = bs i) (c a : ℂ)
    (f : R.w (.letter (some (CompiledLetter.odd o))) ⟶ R.w (.letter (some (CompiledLetter.odd o))))
    (hE : ∀ k, R.pinned O (stateReadX P words o) k ≫ f = f ≫ R.pinned O (stateReadX P words o) k)
    (hzL : ∀ i, leftActX P words R o (bs i) ≫ f = f ≫ leftActX P words R o (bs i))
    (hz : ∀ i, splitActX P words R o (bs i) ≫ f = f ≫ splitActX P words R o (bs i)) (w : Fin (D * (m * m))) :
    (recordZReading Z R).pinned (recordZPointsOf Z R O z zr zo zs) (recordZReadXH P words Z o (readXNorm c a σ)) w ≫
        rangeConjX Z R o f =
      rangeConjX Z R o f ≫
        (recordZReading Z R).pinned (recordZPointsOf Z R O z zr zo zs)
          (recordZReadXH P words Z o (readXNorm c a σ)) w := by
  rw [recordZReadX_pinned_compX Z R o O z zr zo zs hpass hσ bs hbs c a, rangeConjX_comp, rangeConjX_comp,
    compX_comm P words R bs O hbstarL hbstar c a o _ _ _ f (hE _) (hzL _) (hz _)]

/-- **The read projection of the pair moved into the record**: the projections of the two strands onto their ranges,
grouped as the realized pair. -/
def pairRangeOut : R.w αA ⊗ R.w αA ⟶ (recordZReading Z R).w (.tensor αA αA) :=
  (rangeOutA Z R ⊗ₘ rangeOutA Z R) ≫ ((recordZReading Z R).e αA αA).inv

/-- The pair range outclusion followed by its adjoint is the identity. -/
theorem pairRangeOut_adjoint :
    pairRangeOut Z R ≫ (DaggerKaroubi.monoidalDagger d).adjoint (pairRangeOut Z R) = 𝟙 _ := by
  rw [pairRangeOut, (DaggerKaroubi.monoidalDagger d).adjoint_comp, GeneratedReading.adjoint_e_inv,
    adjoint_tensorHom_monoidal, adjoint_rangeOutA, Category.assoc, Iso.inv_hom_id_assoc, tensorHom_comp_tensorHom,
    rangeOutA_inclA, MonoidalCategory.id_tensorHom_id]

include zr zo zs in
/-- **The diagonal pins are positive**: each is `g ≫ g†` for a map `g` into the realized pair of the record, when the
total grade reader commutes with the right actions of the blocks and the pinned grade readers of the strand are
multiples of self-adjoint orthogonal idempotents resolving the identity. -/
theorem recordZReadX_pinned_psd
    (hpass : ∀ b, R.PointPasses (z b)
      (R.G (stateLetterCross P words (some CompiledLetter.even) (some (CompiledLetter.odd o)))))
    {σ : ℂ} (hσ : σ ≠ 0) (bs : Fin m → (𝟙_ _ ⟶ R.w αA)) (hbs : ∀ i, bs i = σ • z i)
    (hbmul : ∀ i j, prodStates P words R (bs i) (bs j) = if i = j then bs i else 0)
    (hbstar : ∀ i, starStateR P words R (bs i) = bs i)
    (hbstarL : ∀ i, starState P words R (bs i) = bs i)
    (hpassA : PassLiteral P words R O αA (stateCodePassage P words αA)) {c : ℂ} (hc : c ≠ 0)
    {add : Fin D → Fin D → Fin D} (hadd : AddPassLiteral P words R O c add) {a : ℂ} (ha : a ≠ 0)
    {gr : Fin D → (R.w αA ⟶ R.w αA)} (hpin : ∀ g, R.pinned O (stateReadA P words) g = a • gr g)
    (hgr : ∀ g g', gr g ≫ gr g' = if g = g' then gr g else 0)
    (hadj : ∀ g, (DaggerKaroubi.monoidalDagger d).adjoint (gr g) = gr g)
    (hL3 : ∀ k i, R.pinned O (stateReadX P words o) k ≫ leftActX P words R o (bs i) =
      leftActX P words R o (bs i) ≫ R.pinned O (stateReadX P words o) k)
    (h3 : ∀ k i, R.pinned O (stateReadX P words o) k ≫ splitActX P words R o (bs i) =
      splitActX P words R o (bs i) ≫ R.pinned O (stateReadX P words o) k) (w : Fin (D * (m * m))) :
    ∃ g : (recordZReading Z R).w (.letter (some (CompiledLetter.odd o))) ⟶ (recordZReading Z R).w (.tensor αA αA),
      (recordZReading Z R).pinned (recordZPointsOf Z R O z zr zo zs) (recordZReadXH P words Z o (readXNorm c a σ)) w =
        g ≫ (DaggerKaroubi.monoidalDagger d).adjoint g := by
  rw [recordZReadX_pinned_compX Z R o O z zr zo zs hpass hσ bs hbs c a]
  refine ⟨rangeInclX Z R o ≫ (leftActX P words R o (bs (finProdFinEquiv.symm (finProdFinEquiv.symm w).2).1) ≫
    splitActX P words R o (bs (finProdFinEquiv.symm (finProdFinEquiv.symm w).2).2) ≫
      pairOpenR P words R o ≫ gradePairs P words R gr add (finProdFinEquiv.symm w).1) ≫ pairRangeOut Z R, ?_⟩
  rw [compX_psd P words R bs O hpassA hc hadd ha hpin hgr hadj hbmul hbstarL hbstar o _ _ _ (hL3 _ _) (h3 _ _)]
  simp only [rangeConjX, (DaggerKaroubi.monoidalDagger d).adjoint_comp, adjoint_rangeInclX, Category.assoc]
  rw [reassoc_of% (pairRangeOut_adjoint Z R)]

/-! ## The components at the opened points -/

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {Lab : Type} [Fintype Lab] [DecidableEq Lab] (Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) Lab)
  {line neutral evenSort : PLetter L.period → Prop}
  {reader : ∀ W : Word (PLetter L.period), Set (Mat (recordZPalette P words Z).dim W W)}
  (PP : PlainPalette ((recordZReading Z R).regularFibre Pl) line neutral evenSort reader)

include zr zo zs in
/-- **The components of the normalized controlled projector of an odd strand resolve the fibre of the read
projection.** -/
theorem recordZReadX_codeComp_sum
    (hpass : ∀ b, R.PointPasses (z b)
      (R.G (stateLetterCross P words (some CompiledLetter.even) (some (CompiledLetter.odd o)))))
    {σ : ℂ} (hσ : σ ≠ 0) (bs : Fin m → (𝟙_ _ ⟶ R.w αA)) (hbs : ∀ i, bs i = σ • z i)
    (hbstar : ∀ i, starStateR P words R (bs i) = bs i)
    (hbstarL : ∀ i, starState P words R (bs i) = bs i) (hbsum : ∑ i, bs i = unitReadA P words R)
    (hpassA : PassLiteral P words R O αA (stateCodePassage P words αA)) {c : ℂ} (hc : c ≠ 0)
    {add : Fin D → Fin D → Fin D} (hadd : AddPassLiteral P words R O c add) {a : ℂ} (ha : a ≠ 0)
    {gr : Fin D → (R.w αA ⟶ R.w αA)} (hpin : ∀ g, R.pinned O (stateReadA P words) g = a • gr g)
    (htotal : ∑ g, gr g = 𝟙 _) (b b' : Lab) :
    ∑ w, codeCompOf ((recordZReading Z R).openedCodeFibre Pl (recordZPointsOf Z R O z zr zo zs) PP)
        (recordZReadXH P words Z o (readXNorm c a σ)) b b' w =
      (recordZReading Z R).fibreMor Pl (rangeConjX Z R o (pairOpenR P words R o ≫ pairCloseR P words R o)) b b' := by
  simp only [GeneratedReading.codeCompOf_openedCodeFibre]
  exact ((recordZReading Z R).fibreMor_sum Pl Finset.univ (fun w => (recordZReading Z R).pinned
      (recordZPointsOf Z R O z zr zo zs) (recordZReadXH P words Z o (readXNorm c a σ)) w) b b').symm.trans
    (congrArg (fun f => (recordZReading Z R).fibreMor Pl f b b')
      (recordZReadX_pinned_sum Z R o O z zr zo zs hpass hσ bs hbs hbstar hbstarL hbsum hpassA hc hadd ha hpin
        htotal))

include zr zo zs in
/-- **The fibre of the read projection absorbs the components on both sides.** -/
theorem recordZReadX_codeComp_projR
    (hpass : ∀ b, R.PointPasses (z b)
      (R.G (stateLetterCross P words (some CompiledLetter.even) (some (CompiledLetter.odd o)))))
    {σ : ℂ} (hσ : σ ≠ 0) (bs : Fin m → (𝟙_ _ ⟶ R.w αA)) (hbs : ∀ i, bs i = σ • z i)
    (hbmul : ∀ i j, prodStates P words R (bs i) (bs j) = if i = j then bs i else 0)
    (hbstar : ∀ i, starStateR P words R (bs i) = bs i)
    (hbstarL : ∀ i, starState P words R (bs i) = bs i) (hbsum : ∑ i, bs i = unitReadA P words R)
    (hpassA : PassLiteral P words R O αA (stateCodePassage P words αA)) {c : ℂ} (hc : c ≠ 0)
    {add : Fin D → Fin D → Fin D} (hadd : AddPassLiteral P words R O c add) (a : ℂ) (w : Fin (D * (m * m)))
    (b b' : Lab)
    (Mp : Matrix (PP.toLabelled.Idx (.letter (some (CompiledLetter.odd o))) b b')
      (PP.toLabelled.Idx (.letter (some (CompiledLetter.odd o))) b b') ℂ)
    (hMp : Mp = (recordZReading Z R).fibreMor Pl
      (rangeConjX Z R o (pairOpenR P words R o ≫ pairCloseR P words R o)) b b') :
    codeCompOf ((recordZReading Z R).openedCodeFibre Pl (recordZPointsOf Z R O z zr zo zs) PP)
        (recordZReadXH P words Z o (readXNorm c a σ)) b b' w * Mp =
      codeCompOf ((recordZReading Z R).openedCodeFibre Pl (recordZPointsOf Z R O z zr zo zs) PP)
        (recordZReadXH P words Z o (readXNorm c a σ)) b b' w ∧
    Mp * codeCompOf ((recordZReading Z R).openedCodeFibre Pl (recordZPointsOf Z R O z zr zo zs) PP)
          (recordZReadXH P words Z o (readXNorm c a σ)) b b' w =
      codeCompOf ((recordZReading Z R).openedCodeFibre Pl (recordZPointsOf Z R O z zr zo zs) PP)
        (recordZReadXH P words Z o (readXNorm c a σ)) b b' w := by
  obtain ⟨h1, h2⟩ := recordZReadX_pinned_projR Z R o O z zr zo zs hpass hσ bs hbs hbmul hbstar hbstarL hbsum hpassA hc
    hadd a w
  rw [hMp, GeneratedReading.codeCompOf_openedCodeFibre]
  exact ⟨((recordZReading Z R).fibreMor_comp Pl _ _ b b').symm.trans
      (congrArg (fun f => (recordZReading Z R).fibreMor Pl f b b') h2),
    ((recordZReading Z R).fibreMor_comp Pl _ _ b b').symm.trans
      (congrArg (fun f => (recordZReading Z R).fibreMor Pl f b b') h1)⟩

include zr zo zs in
/-- **The components are positive semidefinite.** -/
theorem recordZReadX_codeComp_psd
    (hpass : ∀ b, R.PointPasses (z b)
      (R.G (stateLetterCross P words (some CompiledLetter.even) (some (CompiledLetter.odd o)))))
    {σ : ℂ} (hσ : σ ≠ 0) (bs : Fin m → (𝟙_ _ ⟶ R.w αA)) (hbs : ∀ i, bs i = σ • z i)
    (hbmul : ∀ i j, prodStates P words R (bs i) (bs j) = if i = j then bs i else 0)
    (hbstar : ∀ i, starStateR P words R (bs i) = bs i)
    (hbstarL : ∀ i, starState P words R (bs i) = bs i)
    (hpassA : PassLiteral P words R O αA (stateCodePassage P words αA)) {c : ℂ} (hc : c ≠ 0)
    {add : Fin D → Fin D → Fin D} (hadd : AddPassLiteral P words R O c add) {a : ℂ} (ha : a ≠ 0)
    {gr : Fin D → (R.w αA ⟶ R.w αA)} (hpin : ∀ g, R.pinned O (stateReadA P words) g = a • gr g)
    (hgr : ∀ g g', gr g ≫ gr g' = if g = g' then gr g else 0)
    (hadj : ∀ g, (DaggerKaroubi.monoidalDagger d).adjoint (gr g) = gr g)
    (hL3 : ∀ k i, R.pinned O (stateReadX P words o) k ≫ leftActX P words R o (bs i) =
      leftActX P words R o (bs i) ≫ R.pinned O (stateReadX P words o) k)
    (h3 : ∀ k i, R.pinned O (stateReadX P words o) k ≫ splitActX P words R o (bs i) =
      splitActX P words R o (bs i) ≫ R.pinned O (stateReadX P words o) k) (w : Fin (D * (m * m))) (b b' : Lab) :
    (codeCompOf ((recordZReading Z R).openedCodeFibre Pl (recordZPointsOf Z R O z zr zo zs) PP)
      (recordZReadXH P words Z o (readXNorm c a σ)) b b' w).PosSemidef := by
  obtain ⟨g, hg⟩ := recordZReadX_pinned_psd Z R o O z zr zo zs hpass hσ bs hbs hbmul hbstar hbstarL hpassA hc hadd ha
    hpin hgr hadj hL3 h3 w
  rw [GeneratedReading.codeCompOf_openedCodeFibre, hg, GeneratedReading.fibreMor_comp,
    GeneratedReading.fibreMor_adjoint]
  exact Matrix.posSemidef_conjTranspose_mul_self _

include zr zo zs in
/-- **The components of the controlled projector of an odd strand share one algebraic scale**
(Lemma 13.1; Theorem 17.23): when the copy of the record code is literal at the points of the record
code letter and the code block
of the reader has finitely many rays of powers with algebraic entries, there is one algebraic `s ≠ 0` with `R_t
R_t = s R_t` at every point and pair of labels. -/
theorem recordZReadX_codeComp_scale
    (copy : (recordZPalette P words Z).homSpan (.letter none) (.tensor (.letter none) (.letter none)))
    (hcopyLit : ∀ i, (recordZPointsOf Z R O z zr zo zs).pt i ≫ (recordZReading Z R).G copy =
      (λ_ (𝟙_ _)).inv ≫ ((recordZPointsOf Z R O z zr zo zs).pt i ⊗ₘ (recordZPointsOf Z R O z zr zo zs).pt i) ≫
        ((recordZReading Z R).e (.letter none) (.letter none)).inv)
    (hpass : ∀ b, R.PointPasses (z b)
      (R.G (stateLetterCross P words (some CompiledLetter.even) (some (CompiledLetter.odd o)))))
    {σ : ℂ} (hσ : σ ≠ 0) (bs : Fin m → (𝟙_ _ ⟶ R.w αA)) (hbs : ∀ i, bs i = σ • z i)
    (hbmul : ∀ i j, prodStates P words R (bs i) (bs j) = if i = j then bs i else 0)
    (hbstar : ∀ i, starStateR P words R (bs i) = bs i)
    (hbstarL : ∀ i, starState P words R (bs i) = bs i)
    (hpassA : PassLiteral P words R O αA (stateCodePassage P words αA)) {c : ℂ} (hc : c ≠ 0)
    {add : Fin D → Fin D → Fin D} (hadd : AddPassLiteral P words R O c add) {a : ℂ} (ha : a ≠ 0)
    {gr : Fin D → (R.w αA ⟶ R.w αA)} (hpin : ∀ g, R.pinned O (stateReadA P words) g = a • gr g)
    (hgr : ∀ g g', gr g ≫ gr g' = if g = g' then gr g else 0)
    (hadj : ∀ g, (DaggerKaroubi.monoidalDagger d).adjoint (gr g) = gr g)
    (hL3 : ∀ k i, R.pinned O (stateReadX P words o) k ≫ leftActX P words R o (bs i) =
      leftActX P words R o (bs i) ≫ R.pinned O (stateReadX P words o) k)
    (h3 : ∀ k i, R.pinned O (stateReadX P words o) k ≫ splitActX P words R o (bs i) =
      splitActX P words R o (bs i) ≫ R.pinned O (stateReadX P words o) k)
    (hfin : FinitePowerRays (GeneratedReading.codeBlockH copy (recordZReadXH P words Z o (readXNorm c a σ))).1)
    (halg : ∀ i j, (GeneratedReading.codeBlockH copy (recordZReadXH P words Z o (readXNorm c a σ))).1 i j ∈ algNum) :
    ∃ s : ℂ, s ≠ 0 ∧ IsAlgebraic ℚ s ∧ ∀ t b b',
      codeCompOf ((recordZReading Z R).openedCodeFibre Pl (recordZPointsOf Z R O z zr zo zs) PP)
          (recordZReadXH P words Z o (readXNorm c a σ)) b b' t *
        codeCompOf ((recordZReading Z R).openedCodeFibre Pl (recordZPointsOf Z R O z zr zo zs) PP)
          (recordZReadXH P words Z o (readXNorm c a σ)) b b' t =
      s • codeCompOf ((recordZReading Z R).openedCodeFibre Pl (recordZPointsOf Z R O z zr zo zs) PP)
          (recordZReadXH P words Z o (readXNorm c a σ)) b b' t :=
  GeneratedReading.exists_codeComp_scale Pl (recordZReading Z R) (recordZPointsOf Z R O z zr zo zs) copy
    (recordZReadXH P words Z o (readXNorm c a σ)) hcopyLit PP hfin halg
    (fun t b b' => recordZReadX_codeComp_psd Z R o O z zr zo zs Pl PP hpass hσ bs hbs hbmul hbstar hbstarL hpassA hc
      hadd ha hpin hgr hadj hL3 h3 t b b')

include zr zo zs in
/-- **The two centre readers of its tag absorb a pin** (Theorem 17.23): the
right action of the block `j` through the split followed by the left action of the block `i`, moved into the range,
fixes the pin at the refined tag `(k, i, j)` from the right, and the two in the other order from the left. -/
theorem recordZReadX_pinned_absorb
    (hpass : ∀ b, R.PointPasses (z b)
      (R.G (stateLetterCross P words (some CompiledLetter.even) (some (CompiledLetter.odd o)))))
    {σ : ℂ} (hσ : σ ≠ 0) (bs : Fin m → (𝟙_ _ ⟶ R.w αA)) (hbs : ∀ i, bs i = σ • z i)
    (hbmul : ∀ i j, prodStates P words R (bs i) (bs j) = if i = j then bs i else 0)
    (hbstar : ∀ i, starStateR P words R (bs i) = bs i)
    (hbstarL : ∀ i, starState P words R (bs i) = bs i) (c a : ℂ)
    (hL3 : ∀ k i, R.pinned O (stateReadX P words o) k ≫ leftActX P words R o (bs i) =
      leftActX P words R o (bs i) ≫ R.pinned O (stateReadX P words o) k)
    (h3 : ∀ k i, R.pinned O (stateReadX P words o) k ≫ splitActX P words R o (bs i) =
      splitActX P words R o (bs i) ≫ R.pinned O (stateReadX P words o) k) (w : Fin (D * (m * m))) :
    (recordZReading Z R).pinned (recordZPointsOf Z R O z zr zo zs) (recordZReadXH P words Z o (readXNorm c a σ)) w ≫
        rangeConjX Z R o (splitActX P words R o (bs (finProdFinEquiv.symm (finProdFinEquiv.symm w).2).2) ≫
          leftActX P words R o (bs (finProdFinEquiv.symm (finProdFinEquiv.symm w).2).1)) =
      (recordZReading Z R).pinned (recordZPointsOf Z R O z zr zo zs) (recordZReadXH P words Z o (readXNorm c a σ)) w ∧
    rangeConjX Z R o (leftActX P words R o (bs (finProdFinEquiv.symm (finProdFinEquiv.symm w).2).1) ≫
          splitActX P words R o (bs (finProdFinEquiv.symm (finProdFinEquiv.symm w).2).2)) ≫
        (recordZReading Z R).pinned (recordZPointsOf Z R O z zr zo zs) (recordZReadXH P words Z o (readXNorm c a σ)) w =
      (recordZReading Z R).pinned (recordZPointsOf Z R O z zr zo zs)
        (recordZReadXH P words Z o (readXNorm c a σ)) w := by
  rw [recordZReadX_pinned_compX Z R o O z zr zo zs hpass hσ bs hbs c a, rangeConjX_comp, rangeConjX_comp,
    ← leftActX_comm_splitActX P words R o]
  obtain ⟨h1, h2⟩ := compX_absorb P words R bs O hbmul hbstarL hbstar c a o (finProdFinEquiv.symm w).1
    (finProdFinEquiv.symm (finProdFinEquiv.symm w).2).1 (finProdFinEquiv.symm (finProdFinEquiv.symm w).2).2
    (hL3 _ _) (h3 _ _)
  exact ⟨by rw [h2], by rw [h1]⟩

end SymPlGH.Evaluation.Ordinary.Palette
