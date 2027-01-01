module

public import SymPlGH.Paper.Section15SecondWireActString
public import SymPlGH.Paper.Section15SecondWireConjHat
public import SymPlGH.Paper.Section15SecondWireBundleW
public import SymPlGH.Paper.Section15DualLegConjHatHom
public import SymPlGH.Paper.Section15BundlesPaidCharts

/-!
# Lemma 15.68 for `J′ = J̄`: the action of a bundle on `V Vᵛ` through the conjugate hats, between strings of legs

Lemma 15.17(a); Lemma 15.68 with the two legs in the other order; Lemmas 15.43 ((L3)), 15.46, 15.66.

For a bundle `X̲` of the shore, the lift carried past the first letter `V` and cut at the place by the map `W` of rule
(L3) (`ψ′ = psiV`, `bundlePlaceW`), the object acting at the junction through an inclusion `ι` into the string `𝖢 𝖢` by
the conjugate hats (`conjHatAct`), the lists read by `𝟙^*`, is an action `υ′` of the bundle on `V Vᵛ`
(`bundleActConj`). Read on the realisation `ρ` of the bundle it is a map between strings of legs: the string
`T_X V Vᵛ` split over `𝒪` (`secondSplitConcat`), the realisation read back by `ρ^*`, the lift carried past `V` and
read in the string `𝖢 𝖢` (`secondPsiZConj`), and the pairs acting on `V Vᵛ` by the conjugate hats (`conjHatPair`), the
first loop on `V` and the second on `Vᵛ` (`secondActLegsConj`).

* `bundleActConj`: the action of a bundle on `V Vᵛ` through the conjugate hats;
* `secondActLegsConj`, `secondPsiZConj`, `secondActRawConj`;
* `secondWireActionConj_eq_string_raw`: **`υ′(l)(o, i) = Σ_g ((s ν⁻¹ f′) ε (ρ ⊗ 𝟙))((g, o), (l, i))`**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Record
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section ConjLegs

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  (d : FineCodeData M.X S.charts.right S.charts.left)
  {pc : (shoreFamily M).Tup bundleSort → ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) bundleSort

/-- **The conjugate pairs act on `𝒪 ⊗ V Vᵛ`**: the action `conjHatPair` followed by the concatenation. -/
abbrev secondActLegsConj (b : Bool) :
    Matrix (G × strType q [true, false])
      (((G × strType q [true]) × stringWire d (pairWord b)) × (G × strType q [false])) ℂ :=
  strConcat (shoreKindCharts M) bundleSort [true] [false] * conjHatPair M d b

/-- The conjugate coordinates of the doubled wire, acting on the letter `V`, commute with the cut of `M′`. -/
theorem secondLoopVConj_comm_place (hpc : IsPlace M bundleSort pc) (b : Bool) (w : stringWire d (loopWord b)) :
    adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]) pc *
        ((1 : Matrix G G ℂ) ⊗ₖ vM (loopHat d b w)ᴴ) =
      ((1 : Matrix G G ℂ) ⊗ₖ vM (loopHat d b w)ᴴ) *
        adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]) pc := by
  have h := congrArg Matrix.conjTranspose (secondLoopV_comm_place M d hpc b w)
  have hE := ((isPlace_facts hpc).2.1 _ ((shoreKindCharts M).strCarrier [true])).2
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    vM_conjTranspose, hE] at h
  exact h.symm

/-- The selection of a coordinate of `𝖢 𝖢` beside `𝒪 ⊗ V`. -/
def secondSelWT (b : Bool) (w : stringWire d (pairWord b)) :
    Matrix (G × strType q [true]) ((G × strType q [true]) × stringWire d (pairWord b)) ℂ :=
  Matrix.of fun h i => if i.2 = w ∧ i.1 = h then 1 else 0

theorem secondSelWT_kron (b : Bool) (w : stringWire d (pairWord b)) (X : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) :
    secondSelWT M d b w * (X ⊗ₖ (1 : Matrix (stringWire d (pairWord b)) (stringWire d (pairWord b)) ℂ)) =
      X * secondSelWT M d b w := by
  ext h ⟨h', w'⟩
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [secondSelWT, Matrix.of_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, ite_and, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
  simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero]
  by_cases h1 : w' = w
  · subst h1; simp
  · simp [h1, Ne.symm h1]

/-- The action of the first conjugate loop of a coordinate on `𝒪 ⊗ V`. -/
def secondHatFirstConj (b : Bool) (w : stringWire d (pairWord b)) :
    Matrix (G × strType q [true]) ((G × strType q [true]) × stringWire d (pairWord b)) ℂ :=
  Matrix.of fun o i => (if i.2 = w then (1 : ℂ) else 0) * (if o.1 = i.1.1 then (1 : ℂ) else 0) *
    star (loopHat d b (pairSplit d b w).1 i.1.2.1 o.2.1)

theorem secondHatFirstConj_eq (b : Bool) (w : stringWire d (pairWord b)) :
    secondHatFirstConj M d b w = ((1 : Matrix G G ℂ) ⊗ₖ vM (loopHat d b (pairSplit d b w).1)ᴴ) *
      secondSelWT M d b w := by
  ext ⟨g, c⟩ ⟨⟨g₁, c₁⟩, w'⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single g₁ (fun x _ hx => Finset.sum_eq_zero fun y _ => by
    simp [secondSelWT, Ne.symm hx]) (by simp), Finset.sum_eq_single c₁ (fun y _ hy => by simp [secondSelWT, Ne.symm hy])
    (by simp)]
  simp only [secondHatFirstConj, secondSelWT, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, vM,
    Matrix.of_apply, Matrix.one_apply, and_true, true_and]
  by_cases h1 : w' = w <;> by_cases h2 : g = g₁ <;> simp [h1, h2]

/-- **`conjHatPair` is the sum over the coordinates of the actions of the two conjugate loops.** -/
theorem conjHatPair_eq_sum (b : Bool) :
    conjHatPair M d b = ∑ w, secondHatFirstConj M d b w ⊗ₖ
      ((1 : Matrix G G ℂ) ⊗ₖ vdT (loopHat d b (pairSplit d b w).2)ᴴ) := by
  ext ⟨⟨g, c⟩, ⟨g', m⟩⟩ ⟨⟨⟨g₁, c₁⟩, w⟩, ⟨g₂, m₂⟩⟩
  rw [Matrix.sum_apply, Finset.sum_eq_single w (fun w' _ hw => by
    simp [secondHatFirstConj, Matrix.kroneckerMap_apply, Ne.symm hw]) (by simp)]
  simp only [conjHatPair, secondHatFirstConj, Matrix.conjTranspose_apply, Matrix.of_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, vdT, if_true, one_mul]
  by_cases h1 : g = g₁ <;> by_cases h2 : g' = g₂ <;> simp [h1, h2]

/-- **The conjugate loops keep the cut of `M′`.** -/
theorem conjHatPair_cut_left (hpc : IsPlace M bundleSort pc) (b : Bool) :
    (adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]) pc ⊗ₖ
        (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) * conjHatPair M d b =
      conjHatPair M d b * ((adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]) pc ⊗ₖ
        (1 : Matrix (stringWire d (pairWord b)) (stringWire d (pairWord b)) ℂ)) ⊗ₖ
          (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) := by
  rw [conjHatPair_eq_sum, Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, secondHatFirstConj_eq,
    Matrix.mul_assoc, secondSelWT_kron, ← Matrix.mul_assoc, ← Matrix.mul_assoc, secondLoopVConj_comm_place M d hpc]

/-- **The conjugate pairs commute with the cut of the last leg `Vᵛ` at the place.** -/
theorem conjHatPair_legR (b : Bool) :
    conjHatPair M d b * ((1 : Matrix ((G × strType q [true]) × stringWire d (pairWord b))
        ((G × strType q [true]) × stringWire d (pairWord b)) ℂ) ⊗ₖ
        adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort pc) =
      ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ
        adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort pc) * conjHatPair M d b := by
  rw [conjHatPair_eq_sum, Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [adjLeft]
  simp only [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

/-- **The conjugate action reads only the part of the last leg at the place**, for a padding landing in `M′ ⊗ 𝖢 𝖢`. -/
theorem secondActLegsConj_cut (hpc : IsPlace M bundleSort pc) (b : Bool) {Z : Type} [Fintype Z] [DecidableEq Z]
    (Ψ : Matrix ((G × strType q [true]) × stringWire d (pairWord b)) Z ℂ)
    (hΨ : (adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]) pc ⊗ₖ
      (1 : Matrix (stringWire d (pairWord b)) (stringWire d (pairWord b)) ℂ)) * Ψ = Ψ) :
    secondActLegsConj M d b * (Ψ ⊗ₖ (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) =
      secondActLegsConj M d b * (Ψ ⊗ₖ (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) *
        ((1 : Matrix Z Z ℂ) ⊗ₖ adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort pc) := by
  have hbal := strConcat_balance (K := shoreKindCharts M) (sort := bundleSort) [true] [false] pc
  unfold secondActLegsConj
  calc strConcat (shoreKindCharts M) bundleSort [true] [false] * conjHatPair M d b *
        (Ψ ⊗ₖ (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ))
      = strConcat (shoreKindCharts M) bundleSort [true] [false] * conjHatPair M d b *
          (((adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]) pc ⊗ₖ
            (1 : Matrix (stringWire d (pairWord b)) (stringWire d (pairWord b)) ℂ)) ⊗ₖ
              (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) *
            (Ψ ⊗ₖ (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ))) := by
        rw [← mul_kron_one, hΨ]
    _ = strConcat (shoreKindCharts M) bundleSort [true] [false] *
          ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ
            adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort pc) *
          conjHatPair M d b * (Ψ ⊗ₖ (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) := by
        rw [← Matrix.mul_assoc, Matrix.mul_assoc _ (conjHatPair M d b), ← conjHatPair_cut_left M d hpc,
          ← Matrix.mul_assoc, hbal]
    _ = _ := by
        rw [Matrix.mul_assoc _ _ (conjHatPair M d b), ← conjHatPair_legR, Matrix.mul_assoc, Matrix.mul_assoc,
          ← kronOne_comm_oneKron]
        simp only [Matrix.mul_assoc]

/-- **The conjugate pairs acting on `V Vᵛ`, the lists read by `𝟙^*`**: for a map into `(𝒪 ⊗ V) ⊗ 𝖢 𝖢` landing in
`M′ ⊗ 𝖢 𝖢`, beside the unit of `𝒪 ⊗ Vᵛ` at the place,
`Σ_g (υ̌′ (Φ ⊗ l(p_c) 𝟙))(g, o) = Σ_{w, g, c} Φ((g, c), w) ŵ̄₁(c, o₁) ŵ̄₂(o₂, i₂)`. -/
theorem sum_secondActLegsConj_apply (hpc : IsPlace M bundleSort pc) (b : Bool) (c₀ : G) (hc₀ : pc = Pi.single c₀ 1)
    {Z : Type} [Fintype Z] (Φ : Matrix ((G × strType q [true]) × stringWire d (pairWord b)) Z ℂ)
    (hΦ : (adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]) pc ⊗ₖ
      (1 : Matrix (stringWire d (pairWord b)) (stringWire d (pairWord b)) ℂ)) * Φ = Φ) (o₁ o₂ i₂ : Fin q)
    (z : Z) :
    ∑ g : G, (secondActLegsConj M d b * (Φ ⊗ₖ (adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort pc *
        unitIns (F := shoreFamily M) bundleSort (strType q [false])))) (g, (o₁, (o₂, ()))) (z, (i₂, ())) =
      ∑ w, ∑ g : G, ∑ c : Fin q, Φ ((g, (c, ())), w) z *
        (star (loopHat d b (pairSplit d b w).1 c o₁) * star (loopHat d b (pairSplit d b w).2 o₂ i₂)) := by
  unfold secondActLegsConj
  rw [Matrix.mul_assoc, conjHatPair_eq_sum, Matrix.sum_mul, Matrix.mul_sum]
  simp only [← Matrix.mul_kronecker_mul, Matrix.sum_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hX : adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]) pc *
      (secondHatFirstConj M d b w * Φ) = secondHatFirstConj M d b w * Φ := by
    rw [secondHatFirstConj_eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, secondLoopVConj_comm_place M d hpc,
      Matrix.mul_assoc (_ ⊗ₖ _), ← secondSelWT_kron, Matrix.mul_assoc, Matrix.mul_assoc, hΦ]
    simp only [Matrix.mul_assoc]
  have hcomm : adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort pc *
      ((1 : Matrix G G ℂ) ⊗ₖ vdT (loopHat d b (pairSplit d b w).2)ᴴ) =
      ((1 : Matrix G G ℂ) ⊗ₖ vdT (loopHat d b (pairSplit d b w).2)ᴴ) *
        adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort pc := by
    simp only [adjLeft]
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_one]
  have hidem : adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort pc *
      adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort pc =
      adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort pc :=
    ((isPlace_facts hpc).1 (strType q [false])).1
  have hY : adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort pc *
      (((1 : Matrix G G ℂ) ⊗ₖ vdT (loopHat d b (pairSplit d b w).2)ᴴ) *
      (adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort pc *
        unitIns (F := shoreFamily M) bundleSort (strType q [false]))) =
      ((1 : Matrix G G ℂ) ⊗ₖ vdT (loopHat d b (pairSplit d b w).2)ᴴ) *
        (adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort pc *
          unitIns (F := shoreFamily M) bundleSort (strType q [false])) := by
    rw [← Matrix.mul_assoc, hcomm, Matrix.mul_assoc, ← Matrix.mul_assoc (adjLeft _ _ pc), hidem]
  rw [sum_strConcat_legsTF_apply M c₀ hc₀ _ _ hX hY]
  have h1 : ∀ g : G, (secondHatFirstConj M d b w * Φ) (g, (o₁, ())) z =
      ∑ c : Fin q, Φ ((g, (c, ())), w) z * star (loopHat d b (pairSplit d b w).1 c o₁) := by
    intro g
    simp only [Matrix.mul_apply, secondHatFirstConj, Matrix.of_apply, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [Finset.sum_eq_single g (fun x _ hx => Finset.sum_eq_zero fun _ _ => if_neg (Ne.symm hx)) (by simp)]
    simp only [ite_true]
    let e : strType q [true] ≃ Fin q := ⟨fun t => t.1, fun c => (c, ()), fun _ => rfl, fun _ => rfl⟩
    exact Fintype.sum_equiv e _ _ (fun t => by rw [mul_comm]; rfl)
  have h2 : ∑ g : G, (((1 : Matrix G G ℂ) ⊗ₖ vdT (loopHat d b (pairSplit d b w).2)ᴴ) *
      (adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort pc *
        unitIns (F := shoreFamily M) bundleSort (strType q [false]))) (g, (o₂, ())) (i₂, ()) =
      star (loopHat d b (pairSplit d b w).2 o₂ i₂) := by
    subst hc₀
    simp only [Matrix.mul_apply, adjLeft, Matrix.kroneckerMap_apply, listLeft_bundle_apply M, Matrix.one_apply,
      unitIns, vdT, Matrix.conjTranspose_apply, Matrix.of_apply, Fintype.sum_prod_type, Pi.single_apply]
    simp
  rw [h2, Finset.sum_mul]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [h1, Finset.sum_mul]
  exact Finset.sum_congr rfl fun c _ => by ring

end ConjLegs

section Bundle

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
  (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)
  (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
    (d := d) hpc)
  (ι : Matrix (stringWire d (pairWord true)) B.X.Xo ℂ)

local notation "G" => CodeFamily.Tup (shoreFamily M) bundleSort

/-- **The action of a bundle on the wire `V Vᵛ` through the conjugate hats** (Lemma 15.68 for `J′ = J̄`): the lift of
the object carried past the first letter `V` by `R_{X,V}`, cut at the place by the map `W` of rule (L3), the object
acting at the junction through `ι` by the conjugate hats (`conjHatAct`), the lists read by `𝟙^*`, scaled by `s`. -/
def bundleActConj (s : ℂ) : Matrix (strType q [true, false]) (B.L × strType q [true, false]) ℂ :=
  (s • liftPairActV B.base (bundlePlaceW M xfer roots conj keep positive d hpc B)
    (conjHatAct d ι)).submatrix (fun p => (p.1, p.2.1)) (Prod.map id fun p => (p.1, p.2.1))

/-- **The lift carried past `V` and cut at the place, read on the realisation and in the string `𝖢 𝖢`**:
`Ψ′ = (1 ⊗ ι) ψ′ (ρ^* ⊗ 1)`. -/
abbrev secondPsiZConj :
    Matrix ((G × strType q [true]) × stringWire d (pairWord true))
      ((G × strType q (realPow (wordLen B.X.word))) × (G × strType q [true])) ℂ :=
  HMul.hMul (α := Matrix ((G × strType q [true]) × stringWire d (pairWord true))
      ((G × strType q [true]) × B.X.Xo) ℂ)
    (β := Matrix ((G × strType q [true]) × B.X.Xo)
      ((G × strType q (realPow (wordLen B.X.word))) × (G × strType q [true])) ℂ)
    ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ ι)
    (HMul.hMul (α := Matrix ((G × strType q [true]) × B.X.Xo) (B.base.Λ.L × (G × strType q [true])) ℂ)
      (β := Matrix (B.base.Λ.L × (G × strType q [true]))
        ((G × strType q (realPow (wordLen B.X.word))) × (G × strType q [true])) ℂ)
      (psiV B.base (bundlePlaceW M xfer roots conj keep positive d hpc B))
      ((bundleRho M B)ᴴ ⊗ₖ (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)))

/-- **The action of a bundle on `V Vᵛ` through the conjugate hats between strings of legs, before its scale**:
`υ̌′ (Ψ′ ⊗ 1) s′`. -/
abbrev secondActRawConj :
    Matrix (G × strType q [true, false]) (G × strType q (realPow (wordLen B.X.word) ++ [true, false])) ℂ :=
  secondActLegsConj M d true * (secondPsiZConj M xfer roots conj keep positive d hpc B ι ⊗ₖ
      (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) *
    secondSplitConcat M (realPow (wordLen B.X.word))

include lxfer in
theorem bundlePsiV_cut_right :
    psiV B.base (bundlePlaceW M xfer roots conj keep positive d hpc B) *
        ((1 : Matrix B.base.Λ.L B.base.Λ.L ℂ) ⊗ₖ
          adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]) pc) =
      psiV B.base (bundlePlaceW M xfer roots conj keep positive d hpc B) :=
  psiV_cut_right_of (bundlePlaceW_spec M xfer roots conj keep positive d lxfer hpc B).1
    (bundlePlaceW_spec M xfer roots conj keep positive d lxfer hpc B).2.1
    (bundle_ruleL3 M xfer roots conj keep positive d lxfer hpc B).2.2.1 (secondListLeft_place_idem M hpc)

include lxfer in
theorem bundlePsiV_cut_left :
    (adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]) pc ⊗ₖ
        (1 : Matrix B.X.Xo B.X.Xo ℂ)) * psiV B.base (bundlePlaceW M xfer roots conj keep positive d hpc B) =
      psiV B.base (bundlePlaceW M xfer roots conj keep positive d hpc B) :=
  psiV_cut_left_of hpc (bundlePlaceW_spec M xfer roots conj keep positive d lxfer hpc B).1
    (bundlePlaceW_spec M xfer roots conj keep positive d lxfer hpc B).2.1
    (bundlePlaceW_spec M xfer roots conj keep positive d lxfer hpc B).2.2.1

include lxfer in
/-- **`Ψ′` lands in `M′ ⊗ 𝖢 𝖢`.** -/
theorem secondPsiZConj_cut :
    (adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]) pc ⊗ₖ
        (1 : Matrix (stringWire d (pairWord true)) (stringWire d (pairWord true)) ℂ)) *
        secondPsiZConj M xfer roots conj keep positive d hpc B ι = secondPsiZConj M xfer roots conj keep positive d hpc B ι := by
  have h := bundlePsiV_cut_left M xfer roots conj keep positive d lxfer hpc B
  unfold secondPsiZConj
  rw [← Matrix.mul_assoc, kronOne_comm_oneKron, Matrix.mul_assoc, ← Matrix.mul_assoc _ (psiV _ _), h]

/-- `ψ′` read on the free module is `ψ′` at the unit of `𝒪 ⊗ V`. -/
theorem bundleLiftPastV_eq :
    liftPastV B.base (bundlePlaceW M xfer roots conj keep positive d hpc B) =
      psiV B.base (bundlePlaceW M xfer roots conj keep positive d hpc B) *
        ((1 : Matrix B.base.Λ.L B.base.Λ.L ℂ) ⊗ₖ unitIns (F := shoreFamily M) bundleSort (strType q [true])) := by
  have hM := shoreFamily_mixedLiteral (M := M)
  rw [liftPastV_eq, freeR_eq_freeRA hM, freeRA, ← Matrix.mul_assoc, psiV_balance_of]

theorem bundleActConj_apply (s : ℂ) (o₁ o₂ i₁ i₂ : Fin q) (l : B.L) :
    bundleActConj M xfer roots conj keep positive d hpc B ι s (o₁, (o₂, ())) (l, (i₁, (i₂, ()))) =
      s * ∑ g, ∑ c : Fin q, ∑ x, liftPastV B.base (bundlePlaceW M xfer roots conj keep positive d hpc B)
          ((g, (c, ())), x) (l, (i₁, ())) *
          (∑ z, ι z x * conjLoopHat d (pairSplit d true z).1 c o₁ *
            conjLoopHat d (pairSplit d true z).2 o₂ i₂) :=
  rfl

theorem secondPhiConj_apply (p : G × strType q [true]) (w : stringWire d (pairWord true))
    (z : B.base.Λ.L × strType q [true]) :
    ((((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ ι) *
        psiV B.base (bundlePlaceW M xfer roots conj keep positive d hpc B)) *
        ((1 : Matrix B.base.Λ.L B.base.Λ.L ℂ) ⊗ₖ unitIns (F := shoreFamily M) bundleSort (strType q [true])))
        (p, w) z =
      ∑ x, ι w x * liftPastV B.base (bundlePlaceW M xfer roots conj keep positive d hpc B) (p, x) z := by
  rw [Matrix.mul_assoc, ← bundleLiftPastV_eq, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single p (fun p' _ hp => Finset.sum_eq_zero fun _ _ => by
    rw [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hp), zero_mul, zero_mul]) (by simp)]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul]

set_option maxHeartbeats 1600000 in
include lxfer in
/-- **Lemma 15.68 for `J′ = J̄`: the action of a bundle on `V Vᵛ` through the conjugate hats is the action between
strings of legs read on the realisation**: `υ′(l)(o, i) = Σ_g ((s ν⁻¹ f′) ε (ρ ⊗ 𝟙))((g, o), (l, i))`, `f′` the action
`secondActRawConj` on `𝒪 ⊗ T_X V Vᵛ`, `ε` the concatenation of `T_X` and the doubled wire, and `ρ` the realisation of
the bundle. -/
theorem secondWireActionConj_eq_string_raw (s : ℂ) : ∀ o l i,
    bundleActConj M xfer roots conj keep positive d hpc B ι s o (l, i) =
      ∑ g, (((s * ((bundleNu M B : ℝ) : ℂ)⁻¹) • secondActRawConj M xfer roots conj keep positive d hpc B ι) *
        strConcat (shoreKindCharts M) bundleSort (realPow (wordLen B.X.word)) [true, false] *
        (bundleRho M B ⊗ₖ unitIns (F := shoreFamily M) bundleSort (strType q [true, false]))) (g, o) (l, i) := by
  intro o l i
  obtain ⟨o₁, o₂, ⟨⟩⟩ := o
  obtain ⟨i₁, i₂, ⟨⟩⟩ := i
  obtain ⟨c₀, hc₀⟩ := place_eq_single M hpc
  have hR : IsRealisation B.base (wordLen B.X.word) (bundleRho M B) (bundleNu M B) :=
    Corner.placeRealisation_of M xfer roots conj keep positive d bundleSort hpc _
  have hψB := psiV_balance_of B.base (bundlePlaceW M xfer roots conj keep positive d hpc B)
  have hψc := bundlePsiV_cut_right M xfer roots conj keep positive d lxfer hpc B
  have hcut := secondActLegsConj_cut M d hpc true _ (secondPsiZConj_cut M xfer roots conj keep positive d lxfer hpc B ι)
  have key := secondAct_split_unitIns M c₀ hc₀ (realPow (wordLen B.X.word))
    (secondActLegsConj M d true) ι (psiV B.base (bundlePlaceW M xfer roots conj keep positive d hpc B))
    B.base.Λ.bim.r (bundleRho M B) ((bundleNu M B : ℝ) : ℂ)
    hψB hψc (fun η => (realisation_comm hR η).2.2.2) hR.2.1 hcut
  rw [Matrix.smul_mul, Matrix.smul_mul]
  erw [key]
  have hν : ((bundleNu M B : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hR.1.ne'
  have hΦ : (adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]) pc ⊗ₖ
      (1 : Matrix (stringWire d (pairWord true)) (stringWire d (pairWord true)) ℂ)) *
      (((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ ι) *
        psiV B.base (bundlePlaceW M xfer roots conj keep positive d hpc B) *
        ((1 : Matrix B.base.Λ.L B.base.Λ.L ℂ) ⊗ₖ unitIns (F := shoreFamily M) bundleSort (strType q [true]))) =
      ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ ι) *
        psiV B.base (bundlePlaceW M xfer roots conj keep positive d hpc B) *
        ((1 : Matrix B.base.Λ.L B.base.Λ.L ℂ) ⊗ₖ unitIns (F := shoreFamily M) bundleSort (strType q [true])) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, kronOne_comm_oneKron,
      Matrix.mul_assoc _ _ (psiV B.base (bundlePlaceW M xfer roots conj keep positive d hpc B)),
      bundlePsiV_cut_left M xfer roots conj keep positive d lxfer hpc B]
  conv_rhs => arg 2; ext g; rw [Matrix.smul_apply, Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul,
    smul_eq_mul, id_eq, secondLegSplit_apply]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  rw [sum_secondActLegsConj_apply M d hpc true c₀ hc₀ _ hΦ o₁ o₂ i₂ (l, (i₁, ()))]
  conv_rhs => arg 2; arg 2; arg 2; ext w; arg 2; ext g; arg 2; ext c; arg 1; rw [secondPhiConj_apply]
  have hk : ∀ s ν X : ℂ, ν ≠ 0 → (s * ν⁻¹) * (ν * X) = s * X := fun s ν X h => by
    rw [mul_assoc, ← mul_assoc ν⁻¹, inv_mul_cancel₀ h, one_mul]
  rw [hk _ _ _ hν, bundleActConj_apply]
  exact congrArg _ (secondSum_reorder _ _ _ _)

end Bundle

end SymPlGH.Paper.Section15Steps
