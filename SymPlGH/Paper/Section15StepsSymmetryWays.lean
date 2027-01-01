module

public import SymPlGH.Paper.Section15GradeZeroBothSides
public import SymPlGH.Paper.Section15StepsLiftsSecondWayMapRule

/-!
# Section 15.11, Lemma 15.44(i): two ways of passing one wire

Let a wire be passed by the fine classes in two ways, each in the sense of (7h), with a common nonzero transparent
vector. By the map rule (15.maprule), applied to the identity map of the wire from the wire with its first passage
to the wire with its second, the two passages `c_X`, `c'_X` of an object `X` of grade zero satisfy
`c'_X = c_X (U ⊗ 1)` with a unitary `U` of `X`, and `U = 1` since both passages carry `x ⊗ y` to `y ⊗ x`.

* `passage_twoWays`: for two wires that the fine classes pass in the sense of (7h) (`FinePassedWire`) and a
  realisable map `f` between them carrying a vector transparent in the first way to a nonzero vector transparent in
  the second (for one wire in two ways: `f = 1` and a common transparent vector), the passages of the part of grade
  zero of every string satisfy `c^{(2)}_X (1 ⊗ f) = (f ⊗ 1) c^{(1)}_X` on `X ⊗ 𝒯`.
* `GradeZeroRange.passAtOn`: the passage of an object of grade zero through a wire `T^c` cut by a projection `Q`
  that the fine classes pass (`FinePassesOn`).
* `stringPass_twoWays_onRange`, `GradeZeroRange.passAtOn_twoWays`: **Lemma 15.44(i)** with the lists adjoined: for a
  wire passed by the fine classes in two ways with a common nonzero transparent vector, the two passages of every
  object of grade zero through it agree.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Fine MarkedRectangularOperator
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Wires

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T}
  {d : FineCodeData X CR CL}

/-- **Lemma 15.44(i) for wires that the fine classes pass in the sense of (7h)**: let `W₁`, `W₂` be wires that the
fine classes pass, with nonzero transparent vectors and the Yang–Baxter relation, and `f : 𝒯₁ → 𝒯₂` a realisable map
that carries a vector `y` transparent for the passages of `W₁` to a nonzero vector transparent for those of `W₂` (one
wire passed in two ways: `f` the identity and `y` a common transparent vector). Then the passages of the part of
grade zero `X` of every string satisfy `c^{(2)}_X (1 ⊗ f) = (f ⊗ 1) c^{(1)}_X` on `X ⊗ 𝒯₁`. -/
theorem passage_twoWays (W₁ W₂ : FinePassedWire d) (f : Matrix W₂.Tw W₁.Tw ℂ)
    (hf : f ∈ X.palette.currentCodeMapBank W₁.word W₂.word 0 0 W₁.chart W₂.chart)
    (h₁ : W₁.BothSides d) (h₂ : W₂.BothSides d) (y : W₁.Tw → ℂ)
    (hy₁ : ∀ b, Transparent (W₁.pass b) y) (hy₂ : ∀ b, Transparent (W₂.pass b) (f *ᵥ y)) (hy : f *ᵥ y ≠ 0)
    (L : List FineLetter) (Pz : GradeZeroString d L) :
    stringPass d W₂.pass L * ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ f) *
        (Pz.P ⊗ₖ (1 : Matrix W₁.Tw W₁.Tw ℂ)) =
      (f ⊗ₖ (1 : Matrix (stringWire d L) (stringWire d L) ℂ)) * stringPass d W₁.pass L *
        (Pz.P ⊗ₖ (1 : Matrix W₁.Tw W₁.Tw ℂ)) := by
  have hf0 : f ≠ 0 := fun h0 => hy (by rw [h0, Matrix.zero_mulVec])
  obtain ⟨U, -, -, rule, unit⟩ := mapRule (d := d) W₁ W₂ f h₁ h₂ hf0 hf L Pz
  have hv1 := passesVectorOn_of_transparent Pz.P (stringPass d W₁.pass L) y
    (W₁.stringPass_transparent L fun l _ => hy₁ l.1)
  have hv2 := passesVectorOn_of_transparent Pz.P (stringPass d W₂.pass L) (f *ᵥ y)
    (W₂.stringPass_transparent L fun l _ => hy₂ l.1)
  rw [unit y hv1 hv2 hy] at rule
  exact rule

end Wires

section Shores

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {d : FineCodeData M.X charts.right charts.left}
  {N : ℕ} {sort : Fin N → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort

/-- **The passage of an object of grade zero through a wire `T^c` cut by `Q`** that the fine classes pass by `W`:
those of the letters of its string, compressed to the range. -/
def GradeZeroRange.passAtOn (X : GradeZeroRange M d sort pc FP) {T : List Bool}
    {Q : Matrix (G × strType q T) (G × strType q T) ℂ}
    (W : FinePassesOn (shoreKindCharts M) sort (shoreFineWires M d) pc T Q) :
    Matrix ((G × strType q T) × X.Xo) (X.Xo × (G × strType q T)) ℂ :=
  ((1 : Matrix (G × strType q T) _ ℂ) ⊗ₖ X.inclᴴ) * stringPass d (finePassOfOn W) X.word *
    (X.incl ⊗ₖ (1 : Matrix (G × strType q T) _ ℂ))

/-- **Lemma 15.44(i) on the part of grade zero of a string**, with the lists adjoined: if a wire `T^c`, cut by `Q`,
is passed by the fine classes in two ways `W₁`, `W₂` with a common nonzero transparent vector `y`, the two passages
of the part of grade zero of every string through it agree. -/
theorem stringPass_twoWays_onRange (lxfer : SymPlGH.Evaluation.Odd.Record.LocalToFine D period M.X hl hr)
    {T : List Bool} {Q : Matrix (G × strType q T) (G × strType q T) ℂ}
    (W₁ W₂ : FinePassesOn (shoreKindCharts M) sort (shoreFineWires M d) pc T Q)
    (y : G × strType q T → ℂ) (hyQ : Q *ᵥ y = y) (hy0 : y ≠ 0)
    (hy₁ : ∀ b, Transparent (finePassOfOn W₁ b) y) (hy₂ : ∀ b, Transparent (finePassOfOn W₂ b) y)
    (L : List FineLetter) (Pz : GradeZeroString d L) :
    stringPass d (finePassOfOn W₂) L * (Pz.P ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) =
      stringPass d (finePassOfOn W₁) L * (Pz.P ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) := by
  cases L with
  | nil => rfl
  | cons l L' =>
      have hQQQ : Q * Q * Q = Q := by rw [W₁.Q_idem, W₁.Q_idem]
      have h := string_map_rule_unit lxfer W₁ W₂ Q W₁.Q_real hQQQ (l :: L') Pz y hyQ hy₁
        (by rw [hyQ]; exact hy₂) (by rw [hyQ]; exact hy0)
      have h2 : stringPass d (finePassOfOn W₂) (l :: L') *
          ((1 : Matrix (stringWire d (l :: L')) (stringWire d (l :: L')) ℂ) ⊗ₖ Q) =
          stringPass d (finePassOfOn W₂) (l :: L') :=
        mul_kron_of_blocks_right fun a b => (string_blocks_support (finePassOfOn_onRange W₂) l L' a b).2
      have h1 : (Q ⊗ₖ (1 : Matrix (stringWire d (l :: L')) (stringWire d (l :: L')) ℂ)) *
          stringPass d (finePassOfOn W₁) (l :: L') = stringPass d (finePassOfOn W₁) (l :: L') :=
        kron_mul_of_blocks_left fun a b => (string_blocks_support (finePassOfOn_onRange W₁) l L' a b).1
      rw [h2, h1] at h
      exact h

/-- The range of an object of grade zero lies in the part of grade zero of its string. -/
theorem GradeZeroRange.part_mul_incl (X : GradeZeroRange M d sort pc FP) : X.part.P * X.incl = X.incl := by
  have hP : X.part.P * (X.incl * X.inclᴴ) = X.incl * X.inclᴴ := by
    rcases X.admitted with h | h
    · rw [h, X.part.idem]
    · exact h.1
  calc X.part.P * X.incl = X.part.P * (X.incl * X.inclᴴ * X.incl) := by
        rw [Matrix.mul_assoc X.incl, X.iso, Matrix.mul_one]
    _ = X.incl * X.inclᴴ * X.incl := by rw [← Matrix.mul_assoc, hP]
    _ = X.incl := by rw [Matrix.mul_assoc, X.iso, Matrix.mul_one]

/-- **Lemma 15.44(i)**, with the lists adjoined: if a wire `T^c`, cut by `Q`, is passed by the fine classes in two
ways `W₁`, `W₂` with a common nonzero transparent vector, the two passages of every object of grade zero through it
agree. -/
theorem GradeZeroRange.passAtOn_twoWays (lxfer : SymPlGH.Evaluation.Odd.Record.LocalToFine D period M.X hl hr)
    (X : GradeZeroRange M d sort pc FP) {T : List Bool} {Q : Matrix (G × strType q T) (G × strType q T) ℂ}
    (W₁ W₂ : FinePassesOn (shoreKindCharts M) sort (shoreFineWires M d) pc T Q)
    (y : G × strType q T → ℂ) (hyQ : Q *ᵥ y = y) (hy0 : y ≠ 0)
    (hy₁ : ∀ b, Transparent (finePassOfOn W₁ b) y) (hy₂ : ∀ b, Transparent (finePassOfOn W₂ b) y) :
    X.passAtOn W₂ = X.passAtOn W₁ := by
  have h := stringPass_twoWays_onRange lxfer W₁ W₂ y hyQ hy0 hy₁ hy₂ X.word X.part
  have hI : X.incl ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ) =
      (X.part.P ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) *
        (X.incl ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, X.part_mul_incl, Matrix.one_mul]
  unfold GradeZeroRange.passAtOn
  rw [hI, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ (stringPass d (finePassOfOn W₂) X.word),
    Matrix.mul_assoc _ (stringPass d (finePassOfOn W₁) X.word), h]

end Shores

end SymPlGH.Paper.Section15Steps
