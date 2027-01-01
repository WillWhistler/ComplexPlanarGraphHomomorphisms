module

public import SymPlGH.Paper.Section15StepsLiftsSandwichRealisable
public import SymPlGH.Paper.Section15StepsLiftsHostSandwichGen
public import SymPlGH.Paper.Section15DualLegPlaceLaws

/-!
# Section 15.11, group D8: the host sandwich and the string sandwiches are realisable, for charts with either leg
(Lemma 15.46)

For charts `K` over the coarse label wires of the shores (the charts of the shore and those with the legs
exchanged, Lemma 15.17(a)):

* `capVec_realisableGen`, `liftHostPass_realisableGen`, `padConc_realisable_of_concatsGen`,
  `liftStringPass_realisableGen`, `hostSandwich_realisableGen`, `stringSandwich_realisableGen`: when the legs obey the laws at the place
  (`LegPlaceLaws`), `Ω`, the passages read on the legs and the sandwiches are realisable.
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

section Sorts

open WordChart SymPlGH.Evaluation.Odd.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  (M : pair.ShoreMatrices C finite charts)
  (K : KindCharts (FramedCyclicPresentation.localPalette D period) (shoreFamily M) q)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  {N : ℕ} (sort : Fin (N + 1) → Bool)

local notation "LP" => FramedCyclicPresentation.localPalette D period
local notation "G" => CodeFamily.Tup (shoreFamily M) sort
local notation "LC" => KindCharts.listChart K sort
local notation "Ls" => KindCharts.legString K

include conj keep in
/-- **The vector `Ω = ev^*(𝟙)` of `H ⊗ M` is realisable**, for charts `K` whose legs obey the laws at the place:
`Ω = (r(p_c) ⊗ l(p_c))^* ε_{Vᵛ,V}^* cup(𝟙)`. -/
theorem capVec_realisableGen (pc : G → ℂ) (L : LegPlaceLaws K sort pc) :
    (emptyWord (R := LP)).Realisable (((LC).tensor (Ls [false])).tensor ((LC).tensor (Ls [true])))
      (Matrix.of fun a (_ : Unit) => capVecGen M K sort pc a) := by
  have u := L.unit_realisable
  have ur := L.listChart_one_realisable.unitRight C conj keep
  have capA := L.cap_realisable.1.adjoint C conj keep
  have εA := (L.strConcat_realisable [false] [true]).adjoint C conj keep
  have cut := (L.legHs_realisable.tensor L.legMs_realisable).adjoint C conj keep
  refine ((((u.comp ur).comp capA).comp εA).comp cut).of_eq ?_
  rw [show (Matrix.of fun a (_ : Unit) => capVecGen M K sort pc a) =
      (legCap K sort pc)ᴴ * Matrix.of fun b (_ : Unit) => (shoreFamily M).frameUnit sort b from
    vecCol_mulVec _ _]
  simp only [legCap, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  congr 2
  unfold cap
  rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_conjTranspose]
  exact capAdj_unit _ _

include conj keep in
/-- **The passage of an object through the host, read on `M ⊗ H`, is realisable** when the passage `c_{X,E}`
through the host is: `D_host = (C^* ⊗ 1) c_{X,E} (1 ⊗ C)`. -/
theorem liftHostPass_realisableGen {pc : G → ℂ} (L : LegPlaceLaws K sort pc) {Xo : Type} [Fintype Xo]
    [DecidableEq Xo] {Xc : WordChart LP Xo} (hX : Xc.Realisable Xc 1)
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (h0 : (Xc.tensor ((LC).tensor (Ls (padded [])))).Realisable (((LC).tensor (Ls (padded []))).tensor Xc) (cX [])) :
    (Xc.tensor (((LC).tensor (Ls [true])).tensor ((LC).tensor (Ls [false])))).Realisable
      ((((LC).tensor (Ls [true])).tensor ((LC).tensor (Ls [false]))).tensor Xc)
      (liftHostPassGen (K := K) (M := M) (sort := sort) cX) := by
  have hC := L.strConcat_realisable [true] [false]
  have s1 := hX.tensor hC
  have s3 := (hC.adjoint C conj keep).tensor hX
  exact ((s1.comp h0).comp s3).of_eq (by unfold liftHostPassGen; simp only [Matrix.mul_assoc]; rfl)

/-- **The concatenation `V T Vᵛ` of the padding is realisable**, for charts `K` whose legs obey the laws at the
place. -/
theorem padConc_realisable_of_concatsGen {pc : G → ℂ} (L : LegPlaceLaws K sort pc) (T : List Bool) :
    ((((LC).tensor (Ls [true])).tensor ((LC).tensor (Ls T))).tensor ((LC).tensor (Ls [false]))).Realisable
      ((LC).tensor (Ls (padded T))) (padConc K sort T) := by
  have hH := Realisable.one_tensor_one L.listChart_one_realisable (L.legString_wire [false])
  have h1 := (L.strConcat_realisable [true] T).tensor hH
  have h2 := L.strConcat_realisable (true :: T) [false]
  exact (h1.comp h2).of_eq rfl

include conj keep in
/-- **The passage of an object through a string, read on `M ⊗ U ⊗ H`, is realisable** when the passage
`c_{X,T⁺}` is: `D_T = (C_T^* ⊗ 1) c_{X,T⁺} (1 ⊗ C_T)`. -/
theorem liftStringPass_realisableGen {pc : G → ℂ} (L : LegPlaceLaws K sort pc) {Xo : Type} [Fintype Xo]
    [DecidableEq Xo] {Xc : WordChart LP Xo} (hX : Xc.Realisable Xc 1)
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (T : List Bool)
    (hT : (Xc.tensor ((LC).tensor (Ls (padded T)))).Realisable (((LC).tensor (Ls (padded T))).tensor Xc) (cX T)) :
    (Xc.tensor ((((LC).tensor (Ls [true])).tensor ((LC).tensor (Ls T))).tensor ((LC).tensor (Ls [false])))).Realisable
      (((((LC).tensor (Ls [true])).tensor ((LC).tensor (Ls T))).tensor ((LC).tensor (Ls [false]))).tensor Xc)
      (liftStringPassGen (K := K) (M := M) (sort := sort) cX T) := by
  have hC := padConc_realisable_of_concatsGen M K sort L T
  have s1 := hX.tensor hC
  have s3 := (hC.adjoint C conj keep).tensor hX
  exact ((s1.comp hT).comp s3).of_eq (by unfold liftStringPassGen; simp only [Matrix.mul_assoc])

include conj keep in
/-- **The host sandwich `S_host` is realisable** (60b): a planar composite of `Ω`, `C`, `c_{X,E}` and `Ω^*`, for
charts `K` whose legs obey the laws at the place. -/
theorem hostSandwich_realisableGen {pc : G → ℂ} (L : LegPlaceLaws K sort pc) {Xo : Type} [Fintype Xo]
    [DecidableEq Xo] {Xc : WordChart LP Xo} (hX : Xc.Realisable Xc 1)
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (h0 : (Xc.tensor ((LC).tensor (Ls (padded [])))).Realisable (((LC).tensor (Ls (padded []))).tensor Xc) (cX [])) :
    (((LC).tensor (Ls [false])).tensor (Xc.tensor ((LC).tensor (Ls [true])))).Realisable
      (((LC).tensor (Ls [false])).tensor (Xc.tensor ((LC).tensor (Ls [true]))))
      (hostSandwichGen (K := K) (M := M) (pc := pc) (liftHostPassGen (K := K) (M := M) (sort := sort) cX)) := by
  have hLC := L.listChart_one_realisable
  exact sandwichMap_realisable C conj keep (Realisable.one_tensor_one hLC (L.legString_wire [false]))
    hX (Realisable.one_tensor_one hLC (L.legString_wire [true])) _ _
    (capVec_realisableGen M K conj keep sort pc L)
    (liftHostPass_realisableGen M K conj keep sort L hX h0)

include conj keep in
/-- **The string sandwich `S_T` is realisable** (60b): a planar composite of `Ω`, `C_T`, `c_{X,T⁺}` and `Ω^*`, for
charts `K` whose legs obey the laws at the place. -/
theorem stringSandwich_realisableGen {pc : G → ℂ} (L : LegPlaceLaws K sort pc) {Xo : Type} [Fintype Xo]
    [DecidableEq Xo] {Xc : WordChart LP Xo} (hX : Xc.Realisable Xc 1)
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (T : List Bool)
    (hT : (Xc.tensor ((LC).tensor (Ls (padded T)))).Realisable (((LC).tensor (Ls (padded T))).tensor Xc) (cX T)) :
    ((((LC).tensor (Ls [false])).tensor (Xc.tensor ((LC).tensor (Ls [true])))).tensor ((LC).tensor (Ls T))).Realisable
      (((LC).tensor (Ls T)).tensor (((LC).tensor (Ls [false])).tensor (Xc.tensor ((LC).tensor (Ls [true])))))
      (stringSandwichGen (K := K) (M := M) (pc := pc) (liftStringPassGen (K := K) (M := M) (sort := sort) cX T)) := by
  have hLC := L.listChart_one_realisable
  exact stringSandwichMap_realisable C conj keep
    (Realisable.one_tensor_one hLC (L.legString_wire [false]))
    hX (Realisable.one_tensor_one hLC (L.legString_wire [true]))
    (Realisable.one_tensor_one hLC (L.legString_wire T)) _ _
    (capVec_realisableGen M K conj keep sort pc L)
    (liftStringPass_realisableGen M K conj keep sort L hX T hT)

end Sorts

end SymPlGH.Paper.Section15Steps
