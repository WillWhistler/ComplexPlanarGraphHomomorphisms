module

public import SymPlGH.Paper.Section15StepsLiftsLetterUnit
public import SymPlGH.Paper.Section15StepsLiftsEncodingUnit
public import SymPlGH.Paper.Section15StepsLiftsEncodingGen
public import SymPlGH.Paper.Section15StepsLiftsEncodingMoritaGen
public import SymPlGH.Paper.Section15StepsLiftsEncodingUnitGen
public import SymPlGH.Paper.Section15StepsLiftsLawsGen
public import SymPlGH.Paper.Section15StepsLiftsLetterReadoutGen
public import SymPlGH.Paper.Section15StepsLiftsLetterUnitGen
public import SymPlGH.Paper.Section15StepsLiftsPassingGen
public import SymPlGH.Paper.Section15StepsLiftsReadoutGen
public import SymPlGH.Paper.Section15StepsLiftsStringReadoutGen
public import SymPlGH.Paper.Section15StepsLiftsLetterActions
public import SymPlGH.Paper.Section15DualLegPlaceLaws

/-!
# Section 15.11, group D8: the readout of a letter and the two actions (Lemma 15.46), for charts with either leg

The declarations of `Section15StepsLiftsLetterActions` that depend on the charts of the wires, restated for any charts `K`
over the coarse label wires of the shores (the charts of the shore and those with the legs exchanged, Lemma 15.17(a)), whose legs obey the laws at the place (`LegPlaceLaws`). Each name carries the suffix `Gen`.
-/
@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid



section Shores

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  (M : pair.ShoreMatrices C finite charts) (K : KindCharts (FramedCyclicPresentation.localPalette D period) (shoreFamily M) q) (d : FineCodeData M.X charts.right charts.left) (jl : (b : Bool) → Matrix (strType q [true, false]) (fineWire d b) ℂ)
  {N : ℕ} (sort : Fin N → Bool) (pc : CodeFamily.Tup (shoreFamily M) sort → ℂ) (L : LegPlaceLaws K sort pc)

local notation "G" => CodeFamily.Tup (shoreFamily M) sort
local notation "Fs" => shoreFamily M
local notation "Ks" => K

/-- **The readout of a letter carries the left action on `H`**: `J (l_H(η) ⊗ 1) = l(η) J`. -/
theorem letterReadout_adjLeftGen (l : FineLetter) (η : G → ℂ) :
    letterReadoutGen (K := K) (jl := jl) M d sort pc l * (adjLeft (Y := strType q [false]) Fs sort η ⊗ₖ
      (1 : Matrix (fineWire d l.1 × (G × strType q [true])) (fineWire d l.1 × (G × strType q [true])) ℂ)) =
    adjLeft (Y := strType q realString) Fs sort η * letterReadoutGen (K := K) (jl := jl) M d sort pc l := by
  set e := Equiv.prodAssoc (G × strType q [false]) (fineWire d l.1) (G × strType q [true]) with he
  have hk : (adjLeft (Y := strType q [false]) Fs sort η ⊗ₖ
      (1 : Matrix (fineWire d l.1 × (G × strType q [true])) (fineWire d l.1 × (G × strType q [true])) ℂ)) =
      ((adjLeft (Y := strType q [false]) Fs sort η ⊗ₖ (1 : Matrix (fineWire d l.1) (fineWire d l.1) ℂ)) ⊗ₖ
        (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)).submatrix e.symm e.symm := by
    rw [← kron_kron_assoc', Matrix.one_kronecker_one]
  have hm : ∀ {X Y X' Y' : Type} [Fintype X] [Fintype X'] [DecidableEq X] [DecidableEq Y]
      (A : Matrix X X' ℂ) (B : Matrix Y Y' ℂ) [Fintype Y'] [DecidableEq X'] [DecidableEq Y'] [Fintype Y],
      ((1 : Matrix X X ℂ) ⊗ₖ B) * (A ⊗ₖ (1 : Matrix Y' Y' ℂ)) = (A ⊗ₖ (1 : Matrix Y Y ℂ)) * ((1 : Matrix X' X' ℂ) ⊗ₖ B) := by
    intro X Y X' Y' _ _ _ _ A B _ _ _ _
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_one]
  rw [letterReadoutGen, hk, submatrix_mul_submatrix_equiv _ e.symm _ _ rfl]
  have hR : adjLeft (Y := strType q realString) Fs sort η *
      (strConcatTo K sort [false, true, false] [true] realString rfl *
        ((strConcatTo K sort [false] [true, false] [false, true, false] rfl *
            ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ jmathGen (K := K) (jl := jl) M d sort pc l)) ⊗ₖ
          (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ))).submatrix id e.symm =
      (adjLeft (Y := strType q realString) Fs sort η *
      (strConcatTo K sort [false, true, false] [true] realString rfl *
        ((strConcatTo K sort [false] [true, false] [false, true, false] rfl *
            ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ jmathGen (K := K) (jl := jl) M d sort pc l)) ⊗ₖ
          (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)))).submatrix id e.symm :=
    mul_submatrix_id _ _ _
  rw [hR]
  congr 1
  rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_assoc, hm,
    ← Matrix.mul_assoc, strConcatTo_adjLeft, Matrix.mul_assoc,
    show (adjLeft (Y := strType q [false, true, false]) Fs sort η *
        (strConcatTo K sort [false] [true, false] [false, true, false] rfl *
          ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ jmathGen (K := K) (jl := jl) M d sort pc l))) ⊗ₖ
        (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) =
      (adjLeft (Y := strType q [false, true, false]) Fs sort η ⊗ₖ
        (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) *
      ((strConcatTo K sort [false] [true, false] [false, true, false] rfl *
          ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ jmathGen (K := K) (jl := jl) M d sort pc l)) ⊗ₖ
        (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one],
    ← Matrix.mul_assoc, strConcatTo_adjLeft, Matrix.mul_assoc]

/-- **The readout of a letter carries the right action on `M`**: `J (1 ⊗ 1 ⊗ r_M(η)) = r(η) J`. -/
theorem letterReadout_adjRightGen (l : FineLetter) (η : G → ℂ) :
    letterReadoutGen (K := K) (jl := jl) M d sort pc l * ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ
      ((1 : Matrix (fineWire d l.1) (fineWire d l.1) ℂ) ⊗ₖ adjRight Fs sort ((Ks).strCarrier [true]) η)) =
    adjRight Fs sort ((Ks).strCarrier realString) η * letterReadoutGen (K := K) (jl := jl) M d sort pc l := by
  set e := Equiv.prodAssoc (G × strType q [false]) (fineWire d l.1) (G × strType q [true]) with he
  have hk : ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ
      ((1 : Matrix (fineWire d l.1) (fineWire d l.1) ℂ) ⊗ₖ adjRight Fs sort ((Ks).strCarrier [true]) η)) =
      ((1 : Matrix ((G × strType q [false]) × fineWire d l.1) ((G × strType q [false]) × fineWire d l.1) ℂ) ⊗ₖ
        adjRight Fs sort ((Ks).strCarrier [true]) η).submatrix e.symm e.symm := by
    rw [kron_kron_assoc', Matrix.one_kronecker_one]
  rw [letterReadoutGen, hk, submatrix_mul_submatrix_equiv _ e.symm _ _ rfl]
  rw [mul_submatrix_id]
  congr 1
  rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
    show (strConcatTo K sort [false] [true, false] [false, true, false] rfl *
          ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ jmathGen (K := K) (jl := jl) M d sort pc l)) ⊗ₖ
        adjRight Fs sort ((Ks).strCarrier [true]) η =
      ((1 : Matrix (G × strType q [false, true, false]) (G × strType q [false, true, false]) ℂ) ⊗ₖ
        adjRight Fs sort ((Ks).strCarrier [true]) η) *
      ((strConcatTo K sort [false] [true, false] [false, true, false] rfl *
          ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ jmathGen (K := K) (jl := jl) M d sort pc l)) ⊗ₖ
        (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul],
    ← Matrix.mul_assoc, strConcatTo_adjRight, Matrix.mul_assoc]

/-- **The relabelled readout carries the left action on `H`.** -/
theorem letterReadoutAt_adjLeftGen {Xo : Type} [Fintype Xo] [DecidableEq Xo] (l : FineLetter) (e : Xo ≃ fineWire d l.1)
    (η : G → ℂ) :
    letterReadoutAtGen (K := K) (jl := jl) M d sort pc l e * (adjLeft (Y := strType q [false]) Fs sort η ⊗ₖ
      (1 : Matrix (Xo × (G × strType q [true])) (Xo × (G × strType q [true])) ℂ)) =
    adjLeft (Y := strType q realString) Fs sort η * letterReadoutAtGen (K := K) (jl := jl) M d sort pc l e := by
  rw [letterReadoutAtGen, submatrix_mul_submatrix_equiv _ (letterIdx M d sort l e)
      (adjLeft (Y := strType q [false]) Fs sort η ⊗ₖ
        (1 : Matrix (fineWire d l.1 × (G × strType q [true])) (fineWire d l.1 × (G × strType q [true])) ℂ)) _ (by
      ext ⟨h, x, m⟩ ⟨h', x', m'⟩
      simp [letterIdx, Matrix.one_apply, e.injective.eq_iff]),
    letterReadout_adjLeftGen (K := K) (jl := jl), mul_submatrix_id]

/-- **The relabelled readout carries the right action on `M`.** -/
theorem letterReadoutAt_adjRightGen {Xo : Type} [Fintype Xo] [DecidableEq Xo] (l : FineLetter) (e : Xo ≃ fineWire d l.1)
    (η : G → ℂ) :
    letterReadoutAtGen (K := K) (jl := jl) M d sort pc l e * ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ
      ((1 : Matrix Xo Xo ℂ) ⊗ₖ adjRight Fs sort ((Ks).strCarrier [true]) η)) =
    adjRight Fs sort ((Ks).strCarrier realString) η * letterReadoutAtGen (K := K) (jl := jl) M d sort pc l e := by
  rw [letterReadoutAtGen, submatrix_mul_submatrix_equiv _ (letterIdx M d sort l e)
      ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ
        ((1 : Matrix (fineWire d l.1) (fineWire d l.1) ℂ) ⊗ₖ adjRight Fs sort ((Ks).strCarrier [true]) η)) _ (by
      ext ⟨h, x, m⟩ ⟨h', x', m'⟩
      simp [letterIdx, Matrix.one_apply, e.injective.eq_iff]),
    letterReadout_adjRightGen (K := K) (jl := jl), mul_submatrix_id]

variable {M sort pc}

/-- **The encoding `B = (ψ ⊗ 1)(1 ⊗ Ω)` carries the left action of the lift to that on `H`.** -/
theorem liftEncodingR_adjLeftGen {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (Y : PlaceLiftGen (K := K) (M := M) (sort := sort) (pc := pc) Xo cX) (η : G → ℂ) :
    liftEncodingRGen (K := K) Y * Y.Λ.bim.l η =
      (adjLeft (Y := strType q [false]) Fs sort η ⊗ₖ
        (1 : Matrix (Xo × (G × strType q [true])) (Xo × (G × strType q [true])) ℂ)) * liftEncodingRGen (K := K) Y := by
  have hψ : Y.Λ.ψ * (Y.Λ.bim.l η ⊗ₖ (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) =
      (adjLeft (Y := strType q [false]) Fs sort η ⊗ₖ (1 : Matrix Xo Xo ℂ)) * Y.Λ.ψ := Y.Λ.ψ_left η
  have hR : ∀ (a : (G × strType q [false]) × (Xo × (G × strType q [true]))) (x : Y.Λ.L),
      liftEncodingRGen (K := K) Y a x = (Y.Λ.ψ * capSliceRGen (K := K) (M := M) (pc := pc) (L := Y.Λ.L) a.2.2) (a.1, a.2.1) x := by
    rintro ⟨h, ξ, m⟩ x
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [liftEncodingRGen, capSliceRGen, Matrix.of_apply, mul_ite, ite_mul, one_mul, zero_mul, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have hs : ∀ m : G × strType q [true], capSliceRGen (K := K) (M := M) (pc := pc) (L := Y.Λ.L) m * Y.Λ.bim.l η =
      (Y.Λ.bim.l η ⊗ₖ (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) *
        capSliceRGen (K := K) (M := M) (pc := pc) (L := Y.Λ.L) m := by
    intro m
    ext ⟨x₁, ⟨g₁, t₁⟩⟩ x
    simp only [capSliceRGen, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Prod.mk.injEq, ite_and, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
    ring
  have key : ∀ m : G × strType q [true], Y.Λ.ψ * capSliceRGen (K := K) (M := M) (pc := pc) (L := Y.Λ.L) m * Y.Λ.bim.l η =
      (adjLeft (Y := strType q [false]) Fs sort η ⊗ₖ (1 : Matrix Xo Xo ℂ)) *
        (Y.Λ.ψ * capSliceRGen (K := K) (M := M) (pc := pc) (L := Y.Λ.L) m) := by
    intro m
    rw [Matrix.mul_assoc, hs, ← Matrix.mul_assoc, hψ, Matrix.mul_assoc]
  ext ⟨h, ξ, m⟩ x
  have k := congrFun (congrFun (key m) (h, ξ)) x
  rw [Matrix.mul_apply, Matrix.mul_apply] at k
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [hR]
  refine k.trans ?_
  simp only [Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq, ite_and, mul_ite,
    mul_one, mul_zero, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero]

variable (M sort pc)

/-- **The realisation `ρ = J A` of the lift of a letter commutes with the left action**, given the Morita
clause (which makes `A = B`). -/
theorem letterReal_adjLeftGen {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (Y : PlaceLiftGen (K := K) (M := M) (sort := sort) (pc := pc) Xo cX) (l : FineLetter) (e : Xo ≃ fineWire d l.1)
    (hP : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc)
    (hPh : (legMs (q := q) sort pc)ᴴ = legMs (q := q) sort pc)
    (hmorita : ∀ l : Y.Λ.L → ℂ,
      (((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ Y.Λ.φ) *
          ((Y.Λ.ψ ⊗ₖ (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)).submatrix
            (Equiv.prodAssoc (G × strType q [false]) Xo (G × strType q [true])).symm
            (Equiv.prodAssoc Y.Λ.L (G × strType q [false]) (G × strType q [true])).symm)) *ᵥ
        (fun p : Y.Λ.L × ((G × strType q [false]) × (G × strType q [true])) =>
          l p.1 * ((legCap K sort pc)ᴴ *ᵥ (shoreFamily M).frameUnit sort) p.2) =
      ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ (Y.Λ.φ * Y.Λ.φᴴ)) *ᵥ
        (fun p : (G × strType q [false]) × ((G × strType q [true]) × Y.Λ.L) =>
          ((legCap K sort pc)ᴴ *ᵥ (shoreFamily M).frameUnit sort) (p.1, p.2.1) * l p.2.2))
    (η : G → ℂ) :
    letterReadoutAtGen (K := K) (jl := jl) M d sort pc l e * liftEncodingGen (K := K) Y * Y.Λ.bim.l η =
      adjLeft (Y := strType q realString) Fs sort η * (letterReadoutAtGen (K := K) (jl := jl) M d sort pc l e * liftEncodingGen (K := K) Y) := by
  rw [← liftEncodingR_eq_liftEncodingGen (K := K) Y hP hPh hmorita, Matrix.mul_assoc, liftEncodingR_adjLeftGen (K := K),
    ← Matrix.mul_assoc, letterReadoutAt_adjLeftGen (K := K) (jl := jl), Matrix.mul_assoc]

/-- **The realisation `ρ = J A` of the lift of a letter commutes with the right action.** -/
theorem letterReal_adjRightGen {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (Y : PlaceLiftGen (K := K) (M := M) (sort := sort) (pc := pc) Xo cX) (l : FineLetter) (e : Xo ≃ fineWire d l.1)
    (hP : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc) (η : G → ℂ) :
    letterReadoutAtGen (K := K) (jl := jl) M d sort pc l e * liftEncodingGen (K := K) Y * Y.Λ.bim.r η =
      adjRight Fs sort ((Ks).strCarrier realString) η * (letterReadoutAtGen (K := K) (jl := jl) M d sort pc l e * liftEncodingGen (K := K) Y) := by
  rw [Matrix.mul_assoc, liftEncoding_adjRightGen (K := K) Y hP, ← Matrix.mul_assoc, letterReadoutAt_adjRightGen (K := K) (jl := jl),
    Matrix.mul_assoc]

include L in
/-- **Lemma 15.46, the realisation of a letter carries the lifted unit to the realised unit**: for the lift
`u` of the vector `𝟙` of the letter, `ρ u = 𝗎_c`. -/
theorem letterReal_unitGen {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (Y : PlaceLiftGen (K := K) (M := M) (sort := sort) (pc := pc) Xo cX) (l : FineLetter) (e : Xo ≃ fineWire d l.1)
    (hjl : ∀ (b : Bool) (w : strType q [true, false]), ∑ φ, jl b w φ = if w.1 = w.2.1 then 1 else 0)
    (hp : (shoreFamily M).frameProd sort pc pc = pc)
    (hc : ∀ η, (shoreFamily M).frameProd sort pc η = (shoreFamily M).frameProd sort η pc)
    (hQh : (legHs K sort pc)ᴴ = legHs K sort pc)
    (hP : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc)
    (hPh : (legMs (q := q) sort pc)ᴴ = legMs (q := q) sort pc)
    (hmorita : ∀ l : Y.Λ.L → ℂ,
      (((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ Y.Λ.φ) *
          ((Y.Λ.ψ ⊗ₖ (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)).submatrix
            (Equiv.prodAssoc (G × strType q [false]) Xo (G × strType q [true])).symm
            (Equiv.prodAssoc Y.Λ.L (G × strType q [false]) (G × strType q [true])).symm)) *ᵥ
        (fun p : Y.Λ.L × ((G × strType q [false]) × (G × strType q [true])) =>
          l p.1 * ((legCap K sort pc)ᴴ *ᵥ (shoreFamily M).frameUnit sort) p.2) =
      ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ (Y.Λ.φ * Y.Λ.φᴴ)) *ᵥ
        (fun p : (G × strType q [false]) × ((G × strType q [true]) × Y.Λ.L) =>
          ((legCap K sort pc)ᴴ *ᵥ (shoreFamily M).frameUnit sort) (p.1, p.2.1) * l p.2.2))
    (u : Matrix Y.Λ.L G ℂ) (hu : IsLiftedVectorGen (K := K) Y (fun _ => 1) u) :
    letterReadoutAtGen (K := K) (jl := jl) M d sort pc l e * liftEncodingGen (K := K) Y * u = realUnit Ks sort pc := by
  refine eq_of_adjLeft_ones sort _ _ (fun η => ?_) (fun η => realUnit_adjLeft Ks sort pc η) ?_
  · rw [Matrix.mul_assoc _ u, (hu.1 η).1, ← Matrix.mul_assoc, letterReal_adjLeftGen (K := K) (jl := jl) M d sort pc Y l e hP hPh hmorita,
      Matrix.mul_assoc]
  · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, liftEncoding_liftedVectorGen (K := K) Y hP hPh _ u hu,
      ← letterReadout_unitGen (K := K) (L := L) (jl := jl) M d sort pc hjl hp hc hQh hPh l, letterReadoutAtGen,
      Matrix.submatrix_mulVec_equiv, Function.comp_id]
    congr 1
    funext a
    simp [letterIdx]

end Shores

end SymPlGH.Paper.Section15Steps
