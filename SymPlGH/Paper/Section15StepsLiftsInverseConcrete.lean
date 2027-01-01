module

public import SymPlGH.Paper.Section15StepsAssemblyConcrete
public import SymPlGH.Paper.Section15StepsLiftsInverseProof
public import SymPlGH.Paper.Section15StepsLiftsNaturalRight
public import SymPlGH.Paper.Section15StepsLiftsLetterPaddings
public import SymPlGH.Paper.Section15StepsLiftsRuleProductStrings

/-!
# Section 15.11, Lemmas 15.48 and 15.49: the lifts of maps of strings, of inclusions, and the paddings of a letter

At a place, for the passages `FPc` of Lemma 15.39 with the properties of Lemma 15.43:

* `stringLift_maps`: for any lifts `Ys L` of all strings, every map of `𝔉₁` has exactly one lift, lifting respects
  adjoints and composition (Lemma 15.50, (L2) for strings);
* `GradeZeroRange.cutStringThrough_incl`: the inclusion `ι` of an object of grade zero into its string commutes with
  the passages through every padded string, `c_{W,T⁺} (ι ⊗ 1) = (1 ⊗ ι) c_{X,T⁺}`;
* `isLiftOf_incl_exists`: the inclusion has a lift `ι^♮` from the lift of the object to any lift of its string;
* `placeReadout_letter_paddingsRealised`: the paddings of the lift of one fine letter, read through the realisation
  `ρ = J A` of the readouts at the place, are realisable (Lemma 15.46).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxSize 512

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Maps

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {d : FineCodeData M.X charts.right charts.left}
  {N : ℕ} {sort : Fin (N + 1) → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}

/-- **The lifts of the maps of `𝔉₁` between lifts of strings** (Lemma 15.50, (L2)): at a place, for the passages of
Lemma 15.39 with the properties of Lemma 15.43 and any lifts `Ys L` of the strings, every map of `𝔉₁` has exactly one
lift, the adjoint of a lift is a lift of the adjoint, and the composite of lifts is a lift of the composite. -/
theorem stringLift_maps (hpc : IsPlace M sort pc)
    {FPc : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T}
    (h39 : FinePasses39 M d sort pc FPc)
    (Ys : ∀ L : List FineLetter, LiftedString (M := M) (d := d) (sort := sort) (pc := pc)
      (FP := fun T => FPc (padded T)) L) :
    (∀ L L' f, FineMap M d sort pc (fun T => FPc (padded T)) L L' f → ∃! fl, IsLiftOf (Ys L) (Ys L') f fl) ∧
    (∀ L L' f fl, FineMap M d sort pc (fun T => FPc (padded T)) L L' f → IsLiftOf (Ys L) (Ys L') f fl →
      IsLiftOf (Ys L') (Ys L) fᴴ flᴴ) ∧
    (∀ L L' L'' f g fl gl, FineMap M d sort pc (fun T => FPc (padded T)) L L' f →
      FineMap M d sort pc (fun T => FPc (padded T)) L' L'' g →
      IsLiftOf (Ys L) (Ys L') f fl → IsLiftOf (Ys L') (Ys L'') g gl → IsLiftOf (Ys L) (Ys L'') (g * f) (gl * fl)) := by
  refine ⟨fun L L' f hf => ?_, fun L L' f fl _ h => isLiftOf_adjoint hpc h,
    fun L L' L'' f g fl gl _ _ hf hg => isLiftOf_comp_lift hf hg⟩
  have hex := isLiftOf_liftOfMap hpc (Ys L) (Ys L') f
    (liftHostPass_nat f ((FineMap.stringNatural h39 hf) []))
  exact ⟨_, hex, fun fl' h' => isLiftOf_unique hpc h' hex⟩

variable {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}

/-- **The inclusion of an object of grade zero into its string commutes with the passages**: when the passages of
the string keep the object, `c_{W,T⁺} (ι ⊗ 1) = (1 ⊗ ι) c_{X,T⁺}` on the cut space. -/
theorem GradeZeroRange.cutStringThrough_incl (X : GradeZeroRange M d sort pc FP) (hk : X.KeepsAll) (T : List Bool) :
    cutStringThrough (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) T X.word *
        (X.incl ⊗ₖ (1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))
          (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) ℂ)) =
      ((1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))
          (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) ℂ) ⊗ₖ X.incl) * X.pass T := by
  have hkT := hk T
  unfold GradeZeroRange.pass
  set S := stringThrough M d sort pc FP T X.word
  set Q := returning (shoreKindCharts M) sort pc (padded T)
  have e1 : ((1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))
        (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) ℂ) ⊗ₖ X.incl) *
      ((1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))
        (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) ℂ) ⊗ₖ X.inclᴴ) =
      (1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))
        (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) ℂ) ⊗ₖ (X.incl * X.inclᴴ) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have e2 : (X.incl ⊗ₖ (1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))
        (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) ℂ)) *
      ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ Q) =
      ((1 : Matrix (stringWire d X.word) (stringWire d X.word) ℂ) ⊗ₖ Q) *
        (X.incl ⊗ₖ (1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))
          (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) ℂ)) :=
    kron_one_comm X.incl Q
  have e3 : ((X.incl * X.inclᴴ) ⊗ₖ (1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))
        (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) ℂ)) *
      (X.incl ⊗ₖ (1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))
        (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) ℂ)) =
      X.incl ⊗ₖ (1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))
        (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) ℂ) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_assoc, X.iso, Matrix.mul_one]
  calc S * ((1 : Matrix (stringWire d X.word) (stringWire d X.word) ℂ) ⊗ₖ Q) *
        (X.incl ⊗ₖ (1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))
          (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) ℂ))
      = S * ((1 : Matrix (stringWire d X.word) (stringWire d X.word) ℂ) ⊗ₖ Q) *
          (((X.incl * X.inclᴴ) ⊗ₖ (1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))
            (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) ℂ)) *
          (X.incl ⊗ₖ (1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))
            (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) ℂ))) := by rw [e3]
    _ = ((1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))
          (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) ℂ) ⊗ₖ (X.incl * X.inclᴴ)) *
          (S * ((1 : Matrix (stringWire d X.word) (stringWire d X.word) ℂ) ⊗ₖ Q)) *
          (X.incl ⊗ₖ (1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))
            (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) ℂ)) := by
        rw [hkT, Matrix.mul_assoc (S * _)]
    _ = _ := by
        rw [← e1]
        simp only [Matrix.mul_assoc]
        rw [e2]

/-- **The inclusion of an object of grade zero into its string has a lift** (L2): from the lift of the object to
any lift of its string, `ι^♮` with `φ_W (ι ⊗ 1) = (1 ⊗ ι^♮) φ_X` and `ψ_W (ι^♮ ⊗ 1) = (1 ⊗ ι) ψ_X`. -/
theorem isLiftOf_incl_exists {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
    {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
    (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
    (hpc : IsPlace M sort pc) {X : GradeZeroRange M d sort pc FP} (Y : Lifted X)
    (Yw : LiftedString (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) X.word) :
    ∃ il, IsLiftOf Y Yw X.incl il :=
  ⟨_, isLiftOf_liftOfMap hpc Y Yw X.incl (liftHostPass_nat X.incl
    (GradeZeroRange.cutStringThrough_incl X (GradeZeroRange.keepsAll xfer conj keep X) []))⟩

end Maps

section Paddings

open SymPlGH.Evaluation.Odd.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (d : FineCodeData M.X S.charts.right S.charts.left)
  {N : ℕ} (sort : Fin (N + 1) → Bool)

include xfer roots conj keep in
/-- **Lemma 15.46, the paddings of the lift of one fine letter read through the readouts at the place**:
`ψ (ρ^* ⊗ 1)` and `ν⁻¹ (1 ⊗ ρ) φ` are realisable for `ρ = J_{[l]} A`, `J` the readouts of the strings at the place
and `ν` its scale. -/
theorem placeReadout_letter_paddingsRealised (positive : 0 < q) {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
    (hpc : IsPlace M sort pc)
    {FPc : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T} (b : Bool)
    (Pw : LiftedString (M := M) (d := d) (sort := sort) (pc := pc) (FP := fun T => FPc (padded T)) [(b, false)]) :
    PaddingsRealised M sort (d := d) Pw 1 (realOfString (placeReadout M d sort pc FPc) Pw)
      (placeScale pair [(b, false)]) := by
  have h := letter_paddingsRealised M xfer roots conj keep d sort positive hpc b Pw (fineSize pair b)
    (fineSize_pos (M := M) b)
  rw [placeScale, stringNu_single]
  exact h

end Paddings

end SymPlGH.Paper.Section15Steps
