module

public import SymPlGH.Paper.Section15StepsLiftsOnePlaceMapRule

/-!
# Section 15.11, Lemma 15.58 (c): the map rule for two objects of grade zero at one place

For objects `X`, `Y` of grade zero at the place `p_c`, `Y` lifted with the realisation `ρ_Y = ρ_W ι^♮` read out of
its string `W`, the realised insertion `F_Y = ρ_Y⁺ I_Y : Y → T⁺` is `F_W ι`, and the map rule of
`Section15StepsLiftsOnePlaceMapRule`, compressed by the inclusions, gives

  `c_{X, T⁺} (1 ⊗ F_Y) = (F_Y ⊗ 1) c_{X,Y}`,

`c_{X,Y}` the passage of `X` through `Y` of Lemma 15.44 (Step 9), as a matrix.

* `hostIns_lift`: `I_B f = (1 ⊗ f^♮ ⊗ 1) I_Y` for a lift `f^♮` of `f : Y → B`.
* `hostInsReal_incl`: `F_W ι = F_Y`.
* `cross_mapRule`: the identity above.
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

section Lift

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {N : ℕ} {sort : Fin N → Bool}
  {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ} {Xo Xo' : Type} [Fintype Xo] [DecidableEq Xo]
  [Fintype Xo'] [DecidableEq Xo']
  {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
  {cX' : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo')
    (Xo' × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort
local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]

/-- **The insertion is natural for a lifted map**: `I_{Y'} f = (1 ⊗ f^♮ ⊗ 1) I_Y`. -/
theorem hostIns_lift (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX)
    (Y' : PlaceLift (M := M) (sort := sort) (pc := pc) Xo' cX') (f : Matrix Xo' Xo ℂ) (fl : Matrix Y'.Λ.L Y.Λ.L ℂ)
    (hfl : IsLiftOf Y Y' f fl) :
    hostIns Y' * f = (((1 : Matrix Gm Gm ℂ) ⊗ₖ fl) ⊗ₖ (1 : Matrix Gh Gh ℂ)) * hostIns Y := by
  have key : ∀ (m : Gm) (l : Y'.Λ.L) (y : Xo) (m' : Gm),
      ∑ x, Y'.Λ.φ (m, l) (x, m') * f x y = ∑ l', fl l l' * Y.Λ.φ (m, l') (y, m') := by
    intro m l y m'
    have e := congrFun (congrFun hfl.2.1 (m, l)) (y, m')
    simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, mul_ite,
      ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero] at e
    exact e
  ext ⟨⟨m, l⟩, h⟩ y
  simp only [hostIns, Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_mul,
    Finset.mul_sum]
  have e2 : ∀ a b, ∑ x, Y'.Λ.φ (m, l) (x, a, b) * hostOmega M sort pc ((a, b), h) * f x y =
      ∑ l', fl l l' * (Y.Λ.φ (m, l') (y, a, b) * hostOmega M sort pc ((a, b), h)) := by
    intro a b
    have k := key m l y (a, b)
    calc ∑ x, Y'.Λ.φ (m, l) (x, a, b) * hostOmega M sort pc ((a, b), h) * f x y
        = (∑ x, Y'.Λ.φ (m, l) (x, a, b) * f x y) * hostOmega M sort pc ((a, b), h) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [k, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl fun a _ => (Finset.sum_comm : _)]
  simp only [e2]
  rw [Finset.sum_congr rfl fun a _ => (Finset.sum_comm : _), Finset.sum_comm]

/-- **The realised insertion is natural for a lifted map**: `F_{Y'} f = ρ'⁺ I_{Y'} f = (ρ' f^♮)⁺ I_Y`. -/
theorem hostInsReal_lift (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX)
    (Y' : PlaceLift (M := M) (sort := sort) (pc := pc) Xo' cX') (f : Matrix Xo' Xo ℂ) (fl : Matrix Y'.Λ.L Y.Λ.L ℂ)
    (hfl : IsLiftOf Y Y' f fl) (T : List Bool) (ρ : Matrix (G × strType q T) Y'.Λ.L ℂ) :
    hostInsReal Y' T ρ * f = hostInsReal Y T (ρ * fl) := by
  unfold hostInsReal realPad
  rw [Matrix.mul_assoc, hostIns_lift Y Y' f fl hfl]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc (padConc (shoreKindCharts M) sort T), ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.one_mul]

end Lift

section Objects

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed WordChart SymPlGH.TwoSorted.MarkedRectangularOperator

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
  {N : ℕ} (sort : Fin (N + 1) → Bool)
  {d : FineCodeData M.X S.charts.right S.charts.left}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort
local notation "LC" => KindCharts.listChart (shoreKindCharts M) sort
local notation "Ls" => KindCharts.legString (shoreKindCharts M)

include xfer roots conj keep in
/-- **The map rule at one place for two objects of grade zero** (Lemma 15.58 (c), proof): for the realised insertion
`F_Y = ρ_Y⁺ I_Y` of the lift of `Y`, with `ρ_Y = ρ_W ι^♮`, `c_{X, T⁺} (1 ⊗ F_Y) = (F_Y ⊗ 1) c_{X,Y}`, `c_{X,Y}` the
passage of `X` through `Y` of Lemma 15.44. -/
theorem cross_mapRule (positive : 0 < q) (lxfer : LocalToFine D period M.X hl hr)
    {pc : G → ℂ} (hpc : IsPlace M sort pc)
    {FPc : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T}
    (hSH : Corner.FinePassesSeedHost M d sort pc FPc)
    {J : Readout M d sort} {ν : List FineLetter → ℝ} (hJ : StringReadout FPc J ν)
    {X Y : GradeZeroRange M d sort pc (fun T => FPc (padded T))}
    (hJr : ((((LC).tensor (Ls [false])).tensor ((stringWC M (d := d) Y.word).tensor ((LC).tensor (Ls [true]))))).Realisable
      ((LC).tensor (Ls (realPow (wordLen Y.word)))) (J Y.word))
    (B : LiftedString (M := M) (d := d) (sort := sort) (pc := pc) (FP := fun T => FPc (padded T)) Y.word)
    {u : Matrix B.Λ.L G ℂ} (hu : IsLiftedVector B (fun _ => 1) u)
    (Ps : ∀ b : Bool, LiftedString (M := M) (d := d) (sort := sort) (pc := pc) (FP := fun T => FPc (padded T))
      [(b, false)])
    (hR0 : ∀ b, liftPassage_empty_statement (Ps b))
    (hunitP : ∀ b, LiftPassesUnchanged (Ps b) (realPow (wordLen Y.word)) (realUnitPow M sort pc (wordLen Y.word)))
    (Y₂ : Lifted Y) (il : Matrix B.Λ.L Y₂.Λ.L ℂ) (hil : IsLiftOf Y₂ B Y.incl il)
    (hreal : realOf J Y₂ = realOfString J B * il) :
    X.pass (realPow (wordLen Y.word)) * ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ
        hostInsReal Y₂ (realPow (wordLen Y.word)) (realOf J Y₂)) =
      (hostInsReal Y₂ (realPow (wordLen Y.word)) (realOf J Y₂) ⊗ₖ (1 : Matrix X.Xo X.Xo ℂ)) * X.cross Y := by
  set n := wordLen Y.word
  set F := hostInsReal B (realPow n) (realOfString J B) with hF
  have hFY : hostInsReal Y₂ (realPow n) (realOf J Y₂) = F * Y.incl := by
    rw [hreal, hF, hostInsReal_lift Y₂ B Y.incl il hil]
  have hA := hostInsReal_mapRule M xfer roots conj keep sort positive lxfer hpc hSH hJ hJr B hu Ps hR0 hunitP
    X.word X.part
  have hRF : returning (shoreKindCharts M) sort pc (padded (realPow n)) * F = F := hostInsReal_returning hpc B _ _
  have hPX : X.part.P * X.incl = X.incl := X.part_mul_incl
  have hPY : Y.incl * Y.inclᴴ * Y.incl = Y.incl := by rw [Matrix.mul_assoc, Y.iso, Matrix.mul_one]
  have hee : Y.incl * Y.inclᴴ * (Y.incl * Y.inclᴴ) = Y.incl * Y.inclᴴ := by rw [← Matrix.mul_assoc, hPY]
  have hwp := stringCross_wireProj Y.word X.word Y.part X.part (Y.proj_mem lxfer) hee
  set sP := stringPass d (finePassOf (FPc (padded (realPow n)))) X.word
  set sC := stringCross d X.word Y.word
  -- the left side
  have hL : X.pass (realPow n) * ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ (F * Y.incl)) =
      ((1 : Matrix (G × strType q (padded (realPow n))) _ ℂ) ⊗ₖ X.inclᴴ) *
        (sP * ((1 : Matrix (stringWire d X.word) (stringWire d X.word) ℂ) ⊗ₖ F) *
          (X.part.P ⊗ₖ (1 : Matrix (stringWire d Y.word) (stringWire d Y.word) ℂ))) * (X.incl ⊗ₖ Y.incl) := by
    rw [GradeZeroRange.pass]
    show ((1 : Matrix (G × strType q (padded (realPow n))) _ ℂ) ⊗ₖ X.inclᴴ) * sP *
        (X.incl ⊗ₖ (1 : Matrix (G × strType q (padded (realPow n))) _ ℂ)) *
        ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ returning (shoreKindCharts M) sort pc (padded (realPow n))) *
        ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ (F * Y.incl)) = _
    rw [Matrix.mul_assoc _ ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ returning (shoreKindCharts M) sort pc (padded (realPow n))),
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, ← Matrix.mul_assoc, hRF]
    simp only [Matrix.mul_assoc]
    congr 2
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      Matrix.mul_one, Matrix.one_mul, hPX, Matrix.one_mul]
  -- the right side
  have hR : ((F * Y.incl) ⊗ₖ (1 : Matrix X.Xo X.Xo ℂ)) * X.cross Y =
      (F ⊗ₖ X.inclᴴ) * sC * (X.incl ⊗ₖ Y.incl) := by
    have hsc : sC * (X.incl ⊗ₖ Y.incl) =
        ((Y.incl * Y.inclᴴ) ⊗ₖ (1 : Matrix (stringWire d X.word) (stringWire d X.word) ℂ)) * sC *
          (X.incl ⊗ₖ Y.incl) := by
      have e1 : X.incl ⊗ₖ Y.incl = (X.part.P ⊗ₖ (Y.incl * Y.inclᴴ)) * (X.incl ⊗ₖ Y.incl) := by
        rw [← Matrix.mul_kronecker_mul, hPX, hPY]
      have e2 : ((Y.incl * Y.inclᴴ) ⊗ₖ (1 : Matrix (stringWire d X.word) (stringWire d X.word) ℂ)) *
          ((Y.incl * Y.inclᴴ) ⊗ₖ X.part.P) = (Y.incl * Y.inclᴴ) ⊗ₖ X.part.P := by
        rw [← Matrix.mul_kronecker_mul, hee, Matrix.one_mul]
      have h12 : sC * (X.incl ⊗ₖ Y.incl) = ((Y.incl * Y.inclᴴ) ⊗ₖ X.part.P) * sC * (X.incl ⊗ₖ Y.incl) := by
        rw [← hwp, Matrix.mul_assoc, ← e1]
      calc sC * (X.incl ⊗ₖ Y.incl) = ((Y.incl * Y.inclᴴ) ⊗ₖ X.part.P) * sC * (X.incl ⊗ₖ Y.incl) := h12
        _ = ((Y.incl * Y.inclᴴ) ⊗ₖ (1 : Matrix (stringWire d X.word) (stringWire d X.word) ℂ)) *
            (((Y.incl * Y.inclᴴ) ⊗ₖ X.part.P) * sC * (X.incl ⊗ₖ Y.incl)) := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, e2]
        _ = _ := by rw [← h12, Matrix.mul_assoc]
    unfold GradeZeroRange.cross
    have e3 : ((F * Y.incl) ⊗ₖ (1 : Matrix X.Xo X.Xo ℂ)) * (Y.inclᴴ ⊗ₖ X.inclᴴ) =
        (F ⊗ₖ X.inclᴴ) * ((Y.incl * Y.inclᴴ) ⊗ₖ (1 : Matrix (stringWire d X.word) (stringWire d X.word) ℂ)) := by
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc ((F * Y.incl) ⊗ₖ (1 : Matrix X.Xo X.Xo ℂ)), e3, Matrix.mul_assoc,
      ← Matrix.mul_assoc ((Y.incl * Y.inclᴴ) ⊗ₖ (1 : Matrix (stringWire d X.word) (stringWire d X.word) ℂ)) sC, ← hsc]
  rw [hFY, hL, hA, hR]
  simp only [← Matrix.mul_assoc]
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    Matrix.mul_assoc _ (X.part.P ⊗ₖ (1 : Matrix (stringWire d Y.word) (stringWire d Y.word) ℂ)),
    ← Matrix.mul_kronecker_mul, hPX, Matrix.one_mul]

end Objects

end SymPlGH.Paper.Section15Steps
