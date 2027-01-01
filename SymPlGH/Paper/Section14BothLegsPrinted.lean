module

public import SymPlGH.Paper.Section13LabelsPassSideAlgebra
public import SymPlGH.Paper.Section14StepsBothLegs

/-!
# Lemma 14.27 at the printed algebra of a side

The algebra `𝒜` of a side is the label wire of Theorem 13.6 (`IsAlgebraOfSide`), embedded in the matrices of the
colour wire by the isometry `ι = dispBasis (algWire A)`. Its passage through a wire `X` that the colour passes by a
realisable passage `h` is the restriction of `T^X = (h ⊗ 1)(1 ⊗ h)` (Corollary 13.8(a), the paragraph `The passages
of 𝒜_s through the factors'): `restrictedPassage h = (1 ⊗ ι^*) T^X (ι ⊗ 1)`, and `T^X (ι ⊗ 1) = (1 ⊗ ι) P`.

`lemma_14_27_printed` (**Lemma 14.27**): the three properties of `T^X`, and the consequence at the printed algebra:
a map between two wires that the colour passes, commuting with the passages of the colour, commutes with the
passages of `𝒜` through them.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsBothLegsPrinted

open Matrix SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator SymPlGH.Paper.StepsDisplacement
  SymPlGH.Paper.StepsFiveWire SymPlGH.Paper.StepsBothLegs SymPlGH.Paper.StepsDisplacementFrame
  SymPlGH.Paper.StepsTransport SymPlGH.Paper.StepsLabelsPassSide
open scoped Kronecker

/-- **The passage of the algebra through a wire, restricted from `T^X`**: `(1 ⊗ ι^*) T^X (ι ⊗ 1)`, with `ι` the
isometry of the algebra into the matrices. -/
def restrictedPassage {ι X : Type} [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X] {r d : ℕ} [NeZero r]
    (A : SideAlgebra ι r d) (pass : Matrix (X × ι) (ι × X) ℂ) : Matrix (X × Fin r) (Fin r × X) ℂ :=
  ((1 : Matrix X X ℂ) ⊗ₖ (dispBasis (algWire A))ᴴ) * bothLegs pass * (dispBasis (algWire A) ⊗ₖ (1 : Matrix X X ℂ))

/-- If `T^X (ι ⊗ 1) = (1 ⊗ ι) P`, then `P` is the restricted passage. -/
theorem eq_restrictedPassage {ι X : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype X] [DecidableEq X]
    {r d : ℕ} [NeZero r] (A : SideAlgebra ι r d) (pass : Matrix (X × ι) (ι × X) ℂ)
    {P : Matrix (X × Fin r) (Fin r × X) ℂ}
    (hP : bothLegs pass * (dispBasis (algWire A) ⊗ₖ (1 : Matrix X X ℂ)) =
      ((1 : Matrix X X ℂ) ⊗ₖ dispBasis (algWire A)) * P) :
    restrictedPassage A pass = P := by
  rw [restrictedPassage, Matrix.mul_assoc, hP, ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul,
    dispBasis_iso, one_kronecker_one, Matrix.one_mul]

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} (D : FramedProductData P R)
variable {side : Bool} {colour : Fin q ↪ Fin q ⊕ Fin q}
  (c : CheckerboardEncoderControl D.residuePalette side colour D.presentation.field.complexEmbedding)

/-- **Corollary 13.8(a), the passage as a restriction**: at the printed algebra, `T^X (ι ⊗ 1) = (1 ⊗ ι) P` for the
restricted passage `P`, and `P` is unitary. -/
theorem restrictedPassage_spec [Nonempty (Fin q)] {r d : ℕ} [NeZero r] {A : SideAlgebra (Fin q) r d}
    (hA : IsAlgebraOfSide D c A) (entryPeriod : ℕ) (positive : 0 < entryPeriod)
    (periodic : ∀ x y, D.presentation.block x y ^ entryPeriod = 1)
    (conjugation : ∃ conj : P.field.K →+* P.field.K,
      ∀ z, P.field.complexEmbedding (conj z) = star (P.field.complexEmbedding z))
    (finite : FiniteAt D (neutralChannelWord side))
    {X : Type} [Fintype X] [DecidableEq X] [Nonempty X] {b' : ℕ} {u' : Fin b' → Bool}
    {p' : Fin b' → D.residuePalette.PortCurrent}
    {A₀ : NativePacketCut D.residuePalette P.field.complexEmbedding u' p' X}
    (W : LabelPacketPassage A₀ side (controlWire D c).chart) :
    bothLegs W.operator * (dispBasis (algWire A) ⊗ₖ (1 : Matrix X X ℂ)) =
        ((1 : Matrix X X ℂ) ⊗ₖ dispBasis (algWire A)) * restrictedPassage A W.operator ∧
      restrictedPassage A W.operator * (restrictedPassage A W.operator)ᴴ = 1 := by
  obtain ⟨Pm, hP, hu⟩ := algebraOfSide_passes D c hA entryPeriod positive periodic conjugation finite W
  rw [eq_restrictedPassage A W.operator hP]
  exact ⟨hP, hu⟩

/-- **Lemma 14.27 (both legs), at the printed algebra of a side.** (i) `T^X` respects products; (ii) the map of a
string is the composite; (iii) a map commuting with the passages of the colour commutes with `T^X`; and the
consequence: for wires `X`, `X'` that the colour of the side passes by realisable passages `h`, `h'`, the passages
of the algebra `𝒜` through them are the restrictions `P`, `P'` of `T^X`, `T^{X'}` (unitary, with
`T^X (ι ⊗ 1) = (1 ⊗ ι) P`), and every map `f : X → X'` commuting with the passages of the colour satisfies
`P' (1 ⊗ f) = (f ⊗ 1) P`. -/
theorem lemma_14_27_printed [Nonempty (Fin q)] (entryPeriod : ℕ) (positive : 0 < entryPeriod)
    (periodic : ∀ x y, D.presentation.block x y ^ entryPeriod = 1)
    (conjugation : ∃ conj : P.field.K →+* P.field.K,
      ∀ z, P.field.complexEmbedding (conj z) = star (P.field.complexEmbedding z))
    (finite : FiniteAt D (neutralChannelWord side)) :
    -- (i)
    (∀ {K X : Type} [Fintype K] [DecidableEq K] [Fintype X] [DecidableEq X] {pass : Matrix (X × K) (K × X) ℂ},
        CheckerboardBlockProjections pass → ∀ (Z Z' : Matrix K K ℂ) (x' z' : K),
          carry pass (Z * Z') x' z' = ∑ x'' : K, carry pass Z x' x'' * carry pass Z' x'' z') ∧
    -- (ii)
    (∀ {K X X' : Type} [Fintype K] [DecidableEq K] [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']
        (pass : Matrix (X × K) (K × X) ℂ) (pass' : Matrix (X' × K) (K × X') ℂ),
        bothLegs (stringPass pass pass') =
          (((1 : Matrix X X ℂ) ⊗ₖ bothLegs pass') *
                (bothLegs pass ⊗ₖ (1 : Matrix X' X' ℂ)).submatrix (⇑(Equiv.prodAssoc X (K × K) X').symm) id).submatrix
            ⇑(Equiv.prodAssoc X X' (K × K)) ⇑(Equiv.prodAssoc (K × K) X X').symm) ∧
    -- (iii)
    (∀ {K X X' : Type} [Fintype K] [DecidableEq K] [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']
        {pass : Matrix (X × K) (K × X) ℂ} {pass' : Matrix (X' × K) (K × X') ℂ} {f : Matrix X' X ℂ},
        (∀ (x' x : K), passageBlock pass' x' x * f = f * passageBlock pass x' x) →
          bothLegs pass' * ((1 : Matrix (K × K) (K × K) ℂ) ⊗ₖ f) =
            (f ⊗ₖ (1 : Matrix (K × K) (K × K) ℂ)) * bothLegs pass) ∧
    -- the consequence, at the printed algebra
    (∀ {r d : ℕ} [NeZero r] (A : SideAlgebra (Fin q) r d), IsAlgebraOfSide D c A →
      ∀ {X X' : Type} [Fintype X] [DecidableEq X] [Nonempty X] [Fintype X'] [DecidableEq X'] [Nonempty X']
        {b b' : ℕ} {u : Fin b → Bool} {u' : Fin b' → Bool}
        {p : Fin b → D.residuePalette.PortCurrent} {p' : Fin b' → D.residuePalette.PortCurrent}
        {A₀ : NativePacketCut D.residuePalette P.field.complexEmbedding u p X}
        {A₁ : NativePacketCut D.residuePalette P.field.complexEmbedding u' p' X'}
        (W : LabelPacketPassage A₀ side (controlWire D c).chart)
        (W' : LabelPacketPassage A₁ side (controlWire D c).chart),
        (bothLegs W.operator * (dispBasis (algWire A) ⊗ₖ (1 : Matrix X X ℂ)) =
            ((1 : Matrix X X ℂ) ⊗ₖ dispBasis (algWire A)) * restrictedPassage A W.operator ∧
          restrictedPassage A W.operator * (restrictedPassage A W.operator)ᴴ = 1) ∧
        (bothLegs W'.operator * (dispBasis (algWire A) ⊗ₖ (1 : Matrix X' X' ℂ)) =
            ((1 : Matrix X' X' ℂ) ⊗ₖ dispBasis (algWire A)) * restrictedPassage A W'.operator ∧
          restrictedPassage A W'.operator * (restrictedPassage A W'.operator)ᴴ = 1) ∧
        ∀ f : Matrix X' X ℂ, (∀ x' x, passageBlock W'.operator x' x * f = f * passageBlock W.operator x' x) →
          restrictedPassage A W'.operator * ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ f) =
            (f ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ)) * restrictedPassage A W.operator) := by
  refine ⟨carry_mul, bothLegs_string, bothLegs_map, ?_⟩
  intro r d _ A hA X X' _ _ _ _ _ _ b b' u u' p p' A₀ A₁ W W'
  have h := restrictedPassage_spec D c hA entryPeriod positive periodic conjugation finite W
  have h' := restrictedPassage_spec D c hA entryPeriod positive periodic conjugation finite W'
  exact ⟨h, h', fun f hf => labelPassage_map hf (dispBasis_iso _) h.1 h'.1⟩

end SymPlGH.Paper.StepsBothLegsPrinted
