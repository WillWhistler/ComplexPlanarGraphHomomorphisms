module

public import SymPlGH.Paper.Section15PiecesClose
public import SymPlGH.Paper.Section15BundlesPartCFamily

/-!
# Lemma 15.17(a): the labels of the bundles act by projections, with the numbering of the family adjoined

At the family of the coarse label wires and the bundles of Lemma 15.67 (`jointFamily`), with one numbering of the
whole family adjoined (coordinates `Cs` and a resolution `R` of the regular frame), an action of a bundle on a string
of legs that is a dagger action of its code (`PlaceAction`) and natural for the passages of every code of the family
through that string of legs gives orthogonal projections of the labels that add up to `1` and commute with the left
action of `𝒩` and with its right action through the passage of the string (`LabelProjections`).

* `joint_labelProjections`: for every family of bundles;
* `partC_labelProjections`: for the seven-wire family of Lemma 15.67 (`partCFamily`), at the doubled wire `Vᵛ V`.

Paper: Lemma 15.17(a); Lemma 15.67.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Even.Record (PassReaderNatural)
open SymPlGH.Paper.Section15 (LabelProjections labelProjections_of)
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  {pc : (shoreFamily M).Tup bundleSort → ℂ}

/-- **The labels of a bundle act by orthogonal projections commuting with the two actions of `𝒩`** (Lemma 15.17(a)),
for every family of bundles, at every numbering of the joint family: for a dagger action `ρ` of the bundle `j` on the
string of legs `T`, natural for the passages of every code of the family through `T` and through the bundle. -/
theorem joint_labelProjections {hpc : IsPlace M bundleSort pc} (lxfer : LocalToFine D period M.X hl hr)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (W : ι → BundleWithProduct (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) hpc)
    (Cs : (jointFamily lxfer W).Coords) {k : ℕ} (R : Cs.FrameResolution k) (T : List Bool) (j : ι)
    {ρ : Matrix (strType q T) (((jointFamily lxfer W).code (Sum.inr j)).H × strType q T) ℂ}
    (hρ : ((jointFamily lxfer W).code (Sum.inr j)).PlaceAction ρ)
    (nat : ∀ t, PassReaderNatural ((jointLegCarrier lxfer W T).pass t) ((jointFamily lxfer W).T t (Sum.inr j))
      (placeSlice ρ)) :
    LabelProjections R (Sum.inr j) ρ (jointLegCarrier lxfer W T) :=
  labelProjections_of R hρ (jointLegCarrier lxfer W T) nat

/-- **Lemma 15.17(a) at the seven-wire family**: at every numbering of the family of Lemma 15.67 (the coarse label
wires, the label wires of the grades of the two sides, the centre, `J` and `J′`), a dagger action of one of the
bundles on the doubled wire `Vᵛ V`, natural for the passages of every code of the family, acts by orthogonal
projections of its labels that add up to `1` and commute with the two actions of `𝒩`. -/
theorem partC_labelProjections (hpc : IsPlace M bundleSort pc) (lxfer : LocalToFine D period M.X hl hr)
    (Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords) {k : ℕ}
    (R : Cs.FrameResolution k) (j : PartCIndex)
    {ρ : Matrix (strType q [false, true])
      (((jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).code (Sum.inr j)).H ×
        strType q [false, true]) ℂ}
    (hρ : ((jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).code (Sum.inr j)).PlaceAction ρ)
    (nat : ∀ t, PassReaderNatural
      ((jointLegCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) [false, true]).pass t)
      ((jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).T t (Sum.inr j)) (placeSlice ρ)) :
    LabelProjections R (Sum.inr j) ρ
      (jointLegCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) [false, true]) :=
  joint_labelProjections M xfer roots conj keep positive d lxfer _ Cs R [false, true] j hρ nat

/-! ### An action read through a homomorphism of codes -/

section Transfer

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **An action read through a map of codes**: `ρ_h = Σ_λ f(λ, h) ρ'_λ`. -/
def actionThrough {K K' : FrobCode} (f : Matrix K'.H K.H ℂ) (ρ' : Matrix Y (K'.H × Y) ℂ) : Matrix Y (K.H × Y) ℂ :=
  Matrix.of fun y p => ∑ l, f l p.1 * ρ' y (l, p.2)

theorem placeSlice_actionThrough {K K' : FrobCode} (f : Matrix K'.H K.H ℂ) (ρ' : Matrix Y (K'.H × Y) ℂ) (h : K.H) :
    placeSlice (actionThrough f ρ') h = ∑ l, f l h • placeSlice ρ' l := by
  ext y z
  simp only [placeSlice, actionThrough, Matrix.submatrix_apply, Matrix.of_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, id]

/-- The combination `Σ_λ c_λ ρ'_λ` of the slices of an action. -/
def sliceComb {K' : FrobCode} (ρ' : Matrix Y (K'.H × Y) ℂ) (c : K'.H → ℂ) : Matrix Y Y ℂ :=
  ∑ l, c l • placeSlice ρ' l

theorem sliceComb_mul {K' : FrobCode} {ρ' : Matrix Y (K'.H × Y) ℂ} (hρ' : K'.PlaceAction ρ') (c c' : K'.H → ℂ) :
    sliceComb ρ' c * sliceComb ρ' c' = sliceComb ρ' fun g => ∑ a, ∑ b, K'.m g (a, b) * (c a * c' b) := by
  unfold sliceComb
  calc (∑ a, c a • placeSlice ρ' a) * (∑ b, c' b • placeSlice ρ' b)
      = ∑ a, ∑ b, (c a * c' b) • (placeSlice ρ' a * placeSlice ρ' b) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    _ = ∑ a, ∑ b, ∑ g, (K'.m g (a, b) * (c a * c' b)) • placeSlice ρ' g := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [hρ'.mul, Finset.smul_sum]
        exact Finset.sum_congr rfl fun g _ => by rw [smul_smul, mul_comm]
    _ = ∑ g, (∑ a, ∑ b, K'.m g (a, b) * (c a * c' b)) • placeSlice ρ' g := by
        simp only [Finset.sum_smul]
        rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm]
        exact Finset.sum_comm

theorem sum_smul_sliceComb {K' : FrobCode} (ρ' : Matrix Y (K'.H × Y) ℂ) {ι : Type} [Fintype ι] (w : ι → ℂ)
    (c : ι → K'.H → ℂ) :
    ∑ i, w i • sliceComb ρ' (c i) = sliceComb ρ' fun l => ∑ i, w i * c i l := by
  unfold sliceComb
  simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
  exact Finset.sum_comm

theorem sliceComb_congr {K' : FrobCode} (ρ' : Matrix Y (K'.H × Y) ℂ) {c c' : K'.H → ℂ} (h : ∀ l, c l = c' l) :
    sliceComb ρ' c = sliceComb ρ' c' := by
  rw [funext h]

/-- **The star condition from the Frobenius form**: if `ε' m' (f ⊗ 1) = ε m (1 ⊗ f^*)` (`ε = η^*`), then `f` carries
the star of the code to the star, `Σ_λ conj f(λ, h) cup'(λ, c') = Σ_c cup(h, c) f(c', c)`. -/
theorem cup_through_of_frob {K K' : FrobCode} {f : Matrix K'.H K.H ℂ}
    (hfrob : K'.ηᴴ * K'.m * (f ⊗ₖ (1 : Matrix K'.H K'.H ℂ)) = K.ηᴴ * K.m * ((1 : Matrix K.H K.H ℂ) ⊗ₖ fᴴ))
    (h : K.H) (c' : K'.H) : ∑ l, star (f l h) * K'.cup l c' = ∑ c, K.cup h c * f c' c := by
  have L : ∑ l, star (f l h) * K'.cup l c' =
      star ((K'.ηᴴ * K'.m * (f ⊗ₖ (1 : Matrix K'.H K'.H ℂ))) () (h, c')) := by
    simp only [FrobCode.cup, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Matrix.conjTranspose_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      star_sum, star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
    first
      | exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      | (rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
  have hR : (K.ηᴴ * K.m * ((1 : Matrix K.H K.H ℂ) ⊗ₖ fᴴ)) () (h, c') =
      ∑ c, (K.ηᴴ * K.m) () (h, c) * star (f c' c) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single h]
    · simp [Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.conjTranspose_apply]
    · intro a _ ha
      simp [Matrix.kroneckerMap_apply, Matrix.one_apply, ha]
    · simp
  have R : ∑ c, K.cup h c * f c' c =
      star ((K.ηᴴ * K.m * ((1 : Matrix K.H K.H ℂ) ⊗ₖ fᴴ)) () (h, c')) := by
    rw [hR, star_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [star_mul', star_star]
    congr 1
    simp only [FrobCode.cup, Matrix.mul_apply, Matrix.conjTranspose_apply, star_sum, star_mul', star_star]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [L, R, hfrob]

/-- **A dagger action read through a homomorphism of codes is a dagger action**: if `f` carries the product to the
product (`f m = m' (f ⊗ f)`), the unit to the unit and the star of the code to the star (`Σ_λ conj f(λ, h)
cup'(λ, c') = Σ_c cup(h, c) f(c', c)`), then `ρ' ∘ f` is a dagger action of the first code. -/
theorem placeAction_through {K K' : FrobCode} {f : Matrix K'.H K.H ℂ} {ρ' : Matrix Y (K'.H × Y) ℂ}
    (hρ' : K'.PlaceAction ρ') (hm : f * K.m = K'.m * (f ⊗ₖ f)) (hη : f * K.η = K'.η)
    (hcup : ∀ h c', ∑ l, star (f l h) * K'.cup l c' = ∑ c, K.cup h c * f c' c) :
    K.PlaceAction (actionThrough f ρ') where
  mul h h' := by
    have e : ∀ h, placeSlice (actionThrough f ρ') h = sliceComb ρ' fun l => f l h := fun h =>
      placeSlice_actionThrough f ρ' h
    simp only [e]
    rw [sliceComb_mul hρ', sum_smul_sliceComb]
    refine sliceComb_congr ρ' fun l => ?_
    have := congrFun (congrFun hm l) (h, h')
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply] at this
    rw [show ∑ g, K.m g (h, h') * f l g = ∑ g, f l g * K.m g (h, h') from
      Finset.sum_congr rfl fun _ _ => mul_comm _ _, this]
  unit := by
    have e : ∀ h, placeSlice (actionThrough f ρ') h = sliceComb ρ' fun l => f l h := fun h =>
      placeSlice_actionThrough f ρ' h
    simp only [e]
    rw [sum_smul_sliceComb, ← hρ'.unit]
    refine Finset.sum_congr rfl fun l _ => ?_
    congr 1
    have := congrFun (congrFun hη l) ()
    simp only [Matrix.mul_apply] at this
    rw [← this]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  dagger h := by
    have e : ∀ h, placeSlice (actionThrough f ρ') h = sliceComb ρ' fun l => f l h := fun h =>
      placeSlice_actionThrough f ρ' h
    simp only [e]
    have lhs : (sliceComb ρ' fun l => f l h)ᴴ = sliceComb ρ' fun c' => ∑ l, star (f l h) * K'.cup l c' := by
      unfold sliceComb
      simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, hρ'.dagger, Finset.smul_sum, smul_smul,
        Finset.sum_smul]
      exact Finset.sum_comm
    rw [lhs, sum_smul_sliceComb]
    exact sliceComb_congr ρ' fun c' => hcup h c'

/-- **A dagger action read through a homomorphism of codes compatible with the Frobenius forms is a dagger action**:
`f m = m' (f ⊗ f)`, `f η = η'` and `ε' m' (f ⊗ 1) = ε m (1 ⊗ f^*)`. -/
theorem placeAction_through_frob {K K' : FrobCode} {f : Matrix K'.H K.H ℂ} {ρ' : Matrix Y (K'.H × Y) ℂ}
    (hρ' : K'.PlaceAction ρ') (hm : f * K.m = K'.m * (f ⊗ₖ f)) (hη : f * K.η = K'.η)
    (hfrob : K'.ηᴴ * K'.m * (f ⊗ₖ (1 : Matrix K'.H K'.H ℂ)) = K.ηᴴ * K.m * ((1 : Matrix K.H K.H ℂ) ⊗ₖ fᴴ)) :
    K.PlaceAction (actionThrough f ρ') :=
  placeAction_through hρ' hm hη (cup_through_of_frob hfrob)

/-- **Naturality read through a map of codes**: if `f` intertwines the blocks of the two lines, an action natural for
the passages through the second line, read through `f`, is natural for the passages through the first. -/
theorem passReaderNatural_through {U : Type} [Fintype U] {K K' : FrobCode} {f : Matrix K'.H K.H ℂ}
    {ρ' : Matrix Y (K'.H × Y) ℂ} {pass : Matrix (Y × U) (U × Y) ℂ} {line : Matrix (K.H × U) (U × K.H) ℂ}
    {line' : Matrix (K'.H × U) (U × K'.H) ℂ} (nat : PassReaderNatural pass line' (placeSlice ρ'))
    (hf : ∀ b c, passageBlock line' b c * f = f * passageBlock line b c) :
    PassReaderNatural pass line (placeSlice (actionThrough f ρ')) := by
  intro a c x
  simp only [placeSlice_actionThrough]
  have e : ∀ b μ, ∑ l, f l x * passageBlock line' b c μ l = ∑ x', passageBlock line b c x' x * f μ x' := by
    intro b μ
    have := congrFun (congrFun (hf b c) μ) x
    simp only [Matrix.mul_apply] at this
    rw [show ∑ l, f l x * passageBlock line' b c μ l = ∑ l, passageBlock line' b c μ l * f l x from
      Finset.sum_congr rfl fun _ _ => mul_comm _ _, this]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  calc passageBlock pass a c * ∑ l, f l x • placeSlice ρ' l
      = ∑ l, f l x • (passageBlock pass a c * placeSlice ρ' l) := by
        simp only [Matrix.mul_sum, Matrix.mul_smul]
    _ = ∑ l, f l x • ∑ b, ∑ μ, passageBlock line' b c μ l • (placeSlice ρ' μ * passageBlock pass a b) := by
        exact Finset.sum_congr rfl fun l _ => by rw [nat a c l]
    _ = ∑ b, ∑ μ, (∑ l, f l x * passageBlock line' b c μ l) • (placeSlice ρ' μ * passageBlock pass a b) := by
        simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ b, ∑ μ, (∑ x', passageBlock line b c x' x * f μ x') • (placeSlice ρ' μ * passageBlock pass a b) := by
        simp only [e]
    _ = ∑ b, ∑ x', passageBlock line b c x' x • ((∑ μ, f μ x' • placeSlice ρ' μ) * passageBlock pass a b) := by
        simp only [Finset.sum_smul, Matrix.sum_mul, Matrix.smul_mul, Finset.smul_sum, smul_smul]
        exact Finset.sum_congr rfl fun b _ => Finset.sum_comm

end Transfer

end SymPlGH.Paper.Section15Steps
