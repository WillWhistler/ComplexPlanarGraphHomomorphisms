module

public import SymPlGH.Paper.Section15StepsLiftsInverseConcreteFinal
public import SymPlGH.Paper.Section15StepsLiftsHostUnitGenerates

/-!
# Section 15.11, Lemma 15.58 (c): the unit of the host inserted beside a lift

At a place `p_c`, with `ε : M ⊗ H → E` the concatenation onto the host and `e` its unit, the vector
`Ω = ε^* e` of `M ⊗_𝒩 H` and, for a lift `D^♮` of an object `D`, the insertion
`I_D(d) = (φ_D ⊗ 1_H)(d ⊗ Ω) : D → M ⊗_𝒩 D^♮ ⊗_𝒩 H`.

* `hostOmega`, `hostOmega_realisable`: `Ω`, realisable as a state of `M ⊗ H`.
* `hostIns`: `I_D`.
* `hostInsReal`, `hostInsReal_realisable`: for a lift `B` of a string `W` with the realisation `ρ = J_W A_B` read out
  of a realisable readout, `F_W = ρ⁺ I_B : W → T⁺` is realisable.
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

section Defs

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  (M : pair.ShoreMatrices C finite charts) {N : ℕ} (sort : Fin N → Bool)
  (pc : CodeFamily.Tup (shoreFamily M) sort → ℂ)

local notation "G" => CodeFamily.Tup (shoreFamily M) sort
local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]

/-- **The unit of the host read on `M ⊗ H`**: `Ω = ε^* e`, `ε` the concatenation `M ⊗ H → E`. -/
def hostOmega : Gm × Gh → ℂ :=
  (strConcatTo (shoreKindCharts M) sort [true] [false] (padded []) rfl)ᴴ *ᵥ hostUnit M sort pc

variable {M sort pc}

/-- **The insertion of the unit of the host beside a lift**: `I_D(d) = (φ_D ⊗ 1_H)(d ⊗ Ω)`, a map
`D → M ⊗ D^♮ ⊗ H`. -/
def hostIns {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) : Matrix ((Gm × Y.Λ.L) × Gh) Xo ℂ :=
  Matrix.of fun p x => ∑ m : Gm, Y.Λ.φ (p.1.1, p.1.2) (x, m) * hostOmega M sort pc (m, p.2)

/-- **The realised insertion** `F = ρ⁺ I_D : D → T⁺`. -/
def hostInsReal {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) (T : List Bool)
    (ρ : Matrix (G × strType q T) Y.Λ.L ℂ) : Matrix (G × strType q (padded T)) Xo ℂ :=
  realPad M sort T ρ * hostIns Y

/-- The realised insertion factors through `(1 ⊗ ρ) φ ⊗ 1_H` and `1 ⊗ Ω`. -/
theorem hostInsReal_eq {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) (T : List Bool)
    (ρ : Matrix (G × strType q T) Y.Λ.L ℂ) :
    hostInsReal Y T ρ = padConc (shoreKindCharts M) sort T *
      ((((1 : Matrix Gm Gm ℂ) ⊗ₖ ρ) * Y.Λ.φ) ⊗ₖ (1 : Matrix Gh Gh ℂ)) *
      coordRelabel (Equiv.prodAssoc Xo Gm Gh) *
      ((1 : Matrix Xo Xo ℂ) ⊗ₖ Matrix.of fun a (_ : Unit) => hostOmega M sort pc a) *
      coordRelabel (Equiv.prodPUnit Xo) := by
  unfold hostInsReal realPad
  simp only [Matrix.mul_assoc]
  congr 1
  ext ⟨⟨a, t⟩, h⟩ x
  simp only [hostIns, Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    coordRelabel_apply, Fintype.sum_prod_type, Equiv.prodAssoc_apply, Equiv.prodPUnit_apply, Prod.mk.injEq,
    ite_and, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_const_zero, Finset.sum_ite_irrel, Finset.mul_sum, Finset.sum_mul]
  simp only [Fintype.sum_unique, mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]

end Defs

section Charged

open WordChart SymPlGH.Evaluation.Odd.Record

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

local notation "LP" => FramedCyclicPresentation.localPalette D period
local notation "G" => CodeFamily.Tup (shoreFamily M) sort
local notation "K" => shoreKindCharts M
local notation "LC" => KindCharts.listChart (shoreKindCharts M) sort
local notation "Ls" => KindCharts.legString (shoreKindCharts M)

/-- The cup of `V Vᵛ` beside the unit of the list algebra is the cup of the host. -/
theorem cupMap'_unit_col :
    cupMap' (shoreFamily M) (q := q) sort * Matrix.of (fun b (_ : Unit) => (shoreFamily M).frameUnit sort b) =
      Matrix.of fun a (_ : Unit) => hostUnitCup (shoreFamily M) q sort a := by
  ext ⟨g, t⟩ u
  simp only [cupMap', insertVec, Matrix.mul_apply, Matrix.of_apply, CodeFamily.frameUnit, mul_one,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, hostUnitCup, legCupVec]

include xfer roots conj keep in
/-- **The unit of the host, read on `M ⊗ H`, is realisable**: `Ω = ε^* l(p_c) r(p_c) (cup' ⊗ 𝟙)`. -/
theorem hostOmega_realisable (positive : 0 < q) {pc : G → ℂ} (hpc : IsPlace M sort pc) :
    (emptyWord (R := LP)).Realisable (((LC).tensor (Ls [true])).tensor ((LC).tensor (Ls [false])))
      (Matrix.of fun a (_ : Unit) => hostOmega M sort pc a) := by
  have hper : 0 < period := Nat.pos_of_ne_zero (NeZero.ne period)
  have hLC := listChart_wire (M := M) xfer positive sort
  have u := unitRealisable_kinds M xfer roots sort
  have ur := hLC.unitRight C conj keep
  have capA := ((capRealisable (M := M) sort hl hr xfer positive hper conj keep).2).adjoint C conj keep
  have hE := kindList_returning_realisable M xfer roots conj keep sort positive hpc (padded [])
  have εA := (concatsRealisable_kinds M xfer roots conj keep sort positive [true] [false]).adjoint C conj keep
  refine ((((u.comp ur).comp capA).comp hE).comp εA).of_eq ?_
  have e1 : (cap' M sort)ᴴ * ((coordRelabel (Equiv.prodPUnit G) : Matrix (G × strType q []) G ℂ) *
      Matrix.of (fun b (_ : Unit) => (shoreFamily M).frameUnit sort b)) =
      Matrix.of fun a (_ : Unit) => hostUnitCup (shoreFamily M) q sort a := by
    unfold cap'
    rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_conjTranspose]
    exact (capAdj_unit (cupMap' (shoreFamily M) (q := q) sort) _).trans (cupMap'_unit_col M sort)
  rw [show (Matrix.of fun a (_ : Unit) => hostOmega M sort pc a) =
      (strConcatTo (shoreKindCharts M) sort [true] [false] (padded []) rfl)ᴴ *
        (returning (shoreKindCharts M) sort pc (padded []) *
          Matrix.of fun a (_ : Unit) => hostUnitCup (shoreFamily M) q sort a) by
    rw [← vecCol_mulVec, ← vecCol_mulVec]; rfl]
  rw [← e1]
  rfl

include xfer roots conj keep in
/-- **The realised insertion of the unit of the host beside the lift of a string is realisable**: for a lift `B`
of a string `W` and the realisation `ρ = J_W A_B` of a realisable readout `J_W`, `F_W = ρ⁺ I_B : W → T⁺`. -/
theorem hostInsReal_realisable (positive : 0 < q) {pc : G → ℂ} (hpc : IsPlace M sort pc)
    {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}
    {W : List FineLetter} (B : LiftedString (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) W)
    (Jm : Matrix (G × strType q (realPow (wordLen W)))
      ((G × strType q [false]) × (stringWire d W × (G × strType q [true]))) ℂ)
    (hJ : ((((LC).tensor (Ls [false])).tensor ((stringWC M (d := d) W).tensor ((LC).tensor (Ls [true]))))).Realisable
      ((LC).tensor (Ls (realPow (wordLen W)))) Jm) :
    (stringWC M (d := d) W).Realisable ((LC).tensor (Ls (padded (realPow (wordLen W)))))
      (hostInsReal B (realPow (wordLen W)) (Jm * liftEncoding B)) := by
  obtain ⟨hP, hPh, hQ, lam, hlam, hgram, hlamK⟩ := place_leg_facts M sort hpc
  have hX := stringWC_wire M xfer d W
  have hHs := legHs_realisable M xfer roots conj keep sort positive hpc
  have hMs := legMs_realisable M xfer roots conj keep sort positive hpc
  have h0 := cutStringThrough_realisable M xfer roots conj keep d sort positive hpc (FP := FP) [] W
  have hφ := paddingPhi_realisable M xfer conj keep sort (unitRealisable_kinds M xfer roots sort)
    (concatsRealisable_kinds M xfer roots conj keep sort positive) positive hX B (wordLen W) Jm hJ hHs hMs hP
    (liftEncodingR_eq_liftEncoding B hP hPh B.Λ.morita) h0 1 one_ne_zero ⟨1, by simp⟩
  simp only [Complex.ofReal_one, inv_one, one_smul] at hφ
  have hLC := listChart_wire (M := M) xfer positive sort
  have hH := Realisable.one_tensor_one hLC (legString_wire (M := M) C positive [false])
  have hM := Realisable.one_tensor_one hLC (legString_wire (M := M) C positive [true])
  have ur := hX.unitRight C conj keep
  have hΩ := hX.tensor (hostOmega_realisable M xfer roots conj keep sort positive hpc)
  have hA := Realisable.assocL hX hM hH
  have hφH := hφ.tensor hH
  have hC := padConc_realisable M xfer roots conj keep sort positive (realPow (wordLen W))
  refine ((((ur.comp hΩ).comp hA).comp hφH).comp hC).of_eq ?_
  rw [hostInsReal_eq]
  simp only [Matrix.mul_assoc]

end Charged

end SymPlGH.Paper.Section15Steps
