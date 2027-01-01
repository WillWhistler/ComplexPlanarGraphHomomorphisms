module

public import SymPlGH.Paper.Section15SecondWirePsi
public import SymPlGH.Paper.Section15DualLegStringSplit
public import SymPlGH.Paper.Section15CentreLiftTraceSides

/-!
# Lemma 15.68 for `J′`: the action of the bundle of `J′` read between strings of legs

Lemma 15.17(a); Lemma 15.68 ((5d)) with the two legs in the other order; Lemmas 15.43(iv), 15.46, (L3).

The action `υ′` of the bundle of `J′` on the doubled wire `V Vᵛ` (`secondWireAction`) is formed as `υ_J` is, with the
lift carried past the first letter `V` and cut at the place (`ψ′ = psiV`), and the pairs acting at the junction by `a′`.
With the lift of `J′` realised by `ρ` into `𝒪 ⊗ T_{J′}` (`ρ^* ρ = ν`), it becomes a map between strings of legs,
`f′ = c^{-1/2} ν⁻¹ υ̂′ (Ψ′ ⊗ 1) s′ : 𝒪 ⊗ T_{J′} V Vᵛ → 𝒪 ⊗ V Vᵛ`: the string is split over `𝒪` (`secondSplitConcat`),
the lift read back by `ρ^*`, carried past `V` by `ψ′` and read in the string of the object (`secondPsiZ`), and the pairs
act on `V Vᵛ` (`secondHatPair`, `secondActLegs`). Read on the realisation it is `υ′`
(`secondWireAction_eq_string`).

* `secondSplitConcat`, `secondHatPair`, `secondActLegs`, `secondPsiZ`, `secondActRaw`, `secondActScale`,
  `secondActString`;
* `secondWireAction_eq_string`: **`υ′(l)(o, i) = Σ_g (f′ ε (ρ ⊗ 𝟙))((g, o), (l, i))`**.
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

section Legs

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  (d : FineCodeData M.X S.charts.right S.charts.left)
  {pc : (shoreFamily M).Tup bundleSort → ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) bundleSort

/-- **The splitting of `𝒪 ⊗ T V Vᵛ`** into `((𝒪 ⊗ T) ⊗_𝒪 (𝒪 ⊗ V)) ⊗_𝒪 (𝒪 ⊗ Vᵛ)`: the adjoints of the
concatenations. -/
def secondSplitConcat (T : List Bool) :
    Matrix (((G × strType q T) × (G × strType q [true])) × (G × strType q [false]))
      (G × strType q (T ++ [true, false])) ℂ :=
  ((strConcat (shoreKindCharts M) bundleSort T [true])ᴴ ⊗ₖ
      (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) *
    (strConcatTo (shoreKindCharts M) bundleSort (T ++ [true]) [false] (T ++ [true, false]) (by simp))ᴴ

/-- **A pair acts on `(𝒪 ⊗ V) ⊗ (𝒪 ⊗ Vᵛ)`** (Lemma 15.68 for `J′`): a coordinate `w₁ ⊗ w₂` of the string of `J′`
acts by `ŵ₁′` on the letter `V` and by `ŵ₂′` on the letter `Vᵛ`, the lists kept. -/
def secondHatPair :
    Matrix ((G × strType q [true]) × (G × strType q [false]))
      (((G × strType q [true]) × stringWire d (pairWord false)) × (G × strType q [false])) ℂ :=
  Matrix.of fun o i => ((if o.1.1 = i.1.1.1 then (1 : ℂ) else 0) * (if o.2.1 = i.2.1 then (1 : ℂ) else 0)) *
    (dualLoopHat d (pairSplit d false i.1.2).1 i.1.1.2.1 o.1.2.1 *
      dualLoopHat d (pairSplit d false i.1.2).2 o.2.2.1 i.2.2.1)

/-- **The pairs act on `𝒪 ⊗ V Vᵛ`**: the action `secondHatPair` followed by the concatenation. -/
def secondActLegs :
    Matrix (G × strType q [true, false])
      (((G × strType q [true]) × stringWire d (pairWord false)) × (G × strType q [false])) ℂ :=
  strConcat (shoreKindCharts M) bundleSort [true] [false] * secondHatPair M d

/-! ### The pairs on `V Vᵛ` and the cut of `M′` -/

/-- The left action of a coordinate of the doubled wire on the letter `V` commutes with the right action of a point of
the lists at a distinguished class. -/
theorem secondLoopV_comm_slot {N : ℕ} (sort : Fin N → Bool) (b : Bool) (w : stringWire d (loopWord b)) (k : Fin N)
    (x : (shoreFamily M).X (sort k))
    (hx : (sort k = false ∧ HEq x S.charts.left.referenceClass) ∨ (sort k = true ∧ HEq x S.charts.right.referenceClass)) :
    ((1 : Matrix (CodeFamily.Tup (shoreFamily M) sort) (CodeFamily.Tup (shoreFamily M) sort) ℂ) ⊗ₖ
        vM (loopHat d b w)) *
        adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]) (listGamma (shoreFamily M) sort k x) =
      adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]) (listGamma (shoreFamily M) sort k x) *
        ((1 : Matrix (CodeFamily.Tup (shoreFamily M) sort) (CodeFamily.Tup (shoreFamily M) sort) ℂ) ⊗ₖ
          vM (loopHat d b w)) := by
  show _ * rightActM _ _ _ = rightActM _ _ _ * _
  rw [SymPlGH.Evaluation.Odd.Codes.FrameChain.rightActM_slotPoint (shoreFamily M) sort
    ((shoreKindCharts M).strCarrier [true]) k x]
  refine one_kron_comm_sum _ _ _ fun x' => ?_
  obtain ⟨hc, hh⟩ := loopHat_comm_L1_refFirst (M := M) (d := d) b w (sort k) x hx x'
  rw [strCarrier_true_block, vM_conjTranspose, hh, vM_mul, vM_mul, hc]

/-- **The coordinates of the doubled wire, acting on the letter `V`, commute with the cut of `M′ = r(p_c)(𝒪 ⊗ V)`.** -/
theorem secondLoopV_comm_place {N : ℕ} {sort : Fin N → Bool} {pc : (shoreFamily M).Tup sort → ℂ}
    (hpc : IsPlace M sort pc) (b : Bool) (w : stringWire d (loopWord b)) :
    adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]) pc *
        ((1 : Matrix (CodeFamily.Tup (shoreFamily M) sort) (CodeFamily.Tup (shoreFamily M) sort) ℂ) ⊗ₖ
          vM (loopHat d b w)) =
      ((1 : Matrix (CodeFamily.Tup (shoreFamily M) sort) (CodeFamily.Tup (shoreFamily M) sort) ℂ) ⊗ₖ
          vM (loopHat d b w)) * adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]) pc := by
  obtain ⟨lnum, rnum, hl, hr, a, b', ha, hb, rfl⟩ := hpc
  rw [place, adjRight_mul]
  have h1 := secondLoopV_comm_slot M d sort b w lnum a (Or.inl ⟨hl, ha⟩)
  have h2 := secondLoopV_comm_slot M d sort b w rnum b' (Or.inr ⟨hr, hb⟩)
  rw [Matrix.mul_assoc, ← h1, ← Matrix.mul_assoc, ← h2, Matrix.mul_assoc]

/-- The action of the first loop of a coordinate on `𝒪 ⊗ V`. -/
def secondHatFirst (w : stringWire d (pairWord false)) :
    Matrix (G × strType q [true]) ((G × strType q [true]) × stringWire d (pairWord false)) ℂ :=
  Matrix.of fun o i => (if i.2 = w then (1 : ℂ) else 0) * (if o.1 = i.1.1 then (1 : ℂ) else 0) *
    dualLoopHat d (pairSplit d false w).1 i.1.2.1 o.2.1

/-- The selection of a coordinate of `W′` beside `𝒪 ⊗ V`. -/
def secondSelW (w : stringWire d (pairWord false)) :
    Matrix (G × strType q [true]) ((G × strType q [true]) × stringWire d (pairWord false)) ℂ :=
  Matrix.of fun h i => if i.2 = w ∧ i.1 = h then 1 else 0

theorem secondHatFirst_eq (w : stringWire d (pairWord false)) :
    secondHatFirst M d w = ((1 : Matrix G G ℂ) ⊗ₖ vM (loopHat d false (pairSplit d false w).1)) *
      secondSelW M d w := by
  ext ⟨g, c⟩ ⟨⟨g₁, c₁⟩, w'⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single g₁ (fun x _ hx => Finset.sum_eq_zero fun y _ => by
    simp [secondSelW, Ne.symm hx]) (by simp), Finset.sum_eq_single c₁ (fun y _ hy => by simp [secondSelW, Ne.symm hy])
    (by simp)]
  simp only [secondHatFirst, secondSelW, dualLoopHat, Matrix.transpose_apply, Matrix.kroneckerMap_apply, vM,
    Matrix.of_apply, Matrix.one_apply, and_true, true_and]
  by_cases h1 : w' = w <;> by_cases h2 : g = g₁ <;> simp [h1, h2]

theorem secondSelW_kron (w : stringWire d (pairWord false)) (X : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) :
    secondSelW M d w * (X ⊗ₖ (1 : Matrix (stringWire d (pairWord false)) (stringWire d (pairWord false)) ℂ)) =
      X * secondSelW M d w := by
  ext h ⟨h', w'⟩
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [secondSelW, Matrix.of_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, ite_and, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
  simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero]
  by_cases h1 : w' = w
  · subst h1; simp
  · simp [h1, Ne.symm h1]

/-- **`secondHatPair` is the sum over the coordinates of the actions of the two loops.** -/
theorem secondHatPair_eq_sum :
    secondHatPair M d = ∑ w, secondHatFirst M d w ⊗ₖ ((1 : Matrix G G ℂ) ⊗ₖ vdT (loopHat d false (pairSplit d false w).2)) := by
  ext ⟨⟨g, c⟩, ⟨g', m⟩⟩ ⟨⟨⟨g₁, c₁⟩, w⟩, ⟨g₂, m₂⟩⟩
  rw [Matrix.sum_apply, Finset.sum_eq_single w (fun w' _ hw => by
    simp [secondHatFirst, Matrix.kroneckerMap_apply, Ne.symm hw]) (by simp)]
  simp only [secondHatPair, secondHatFirst, dualLoopHat, Matrix.transpose_apply, Matrix.of_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, vdT, if_true, one_mul]
  by_cases h1 : g = g₁ <;> by_cases h2 : g' = g₂ <;> simp [h1, h2]

/-- **The concatenation of `V` and `Vᵛ` read by `𝟙^*`**: on the range of the cut of `M′` and at the place on `Vᵛ`,
`Σ_g ε(X ⊗ Y)(g, ·) = (Σ_g X(g, ·)) (Σ_g Y(g, ·))`. -/
theorem sum_strConcat_legsTF_apply (c₀ : G) (hc₀ : pc = Pi.single c₀ 1) {Z Z₂ : Type} [Fintype Z] [Fintype Z₂]
    (X : Matrix (G × strType q [true]) Z ℂ) (Y : Matrix (G × strType q [false]) Z₂ ℂ)
    (hX : adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]) pc * X = X)
    (hY : adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort pc * Y = Y)
    (o₁ o₂ : Fin q) (z : Z) (z₂ : Z₂) :
    ∑ g : G, (strConcat (shoreKindCharts M) bundleSort [true] [false] * (X ⊗ₖ Y)) (g, (o₁, (o₂, ()))) (z, z₂) =
      (∑ g : G, X (g, (o₁, ())) z) * ∑ g : G, Y (g, (o₂, ())) z₂ := by
  subst hc₀
  have hYe : ∀ (g : G) (m : strType q [false]), Y (g, m) z₂ = if g = c₀ then Y (c₀, m) z₂ else 0 := by
    intro g m
    rw [← hY]
    simp only [Matrix.mul_apply, adjLeft, Matrix.kroneckerMap_apply, listLeft_bundle_apply M,
      Matrix.one_apply, Fintype.sum_prod_type, Pi.single_apply]
    by_cases h : g = c₀
    · subst h; simp
    · simp [h]
  have hXe : ∀ p, X p z = (adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true])
      (Pi.single c₀ 1) * X) p z := fun p => (congrFun (congrFun hX p) z).symm
  have e1 : ∀ g : G, (strConcat (shoreKindCharts M) bundleSort [true] [false] * (X ⊗ₖ Y)) (g, (o₁, (o₂, ()))) (z, z₂) =
      X (g, (o₁, ())) z * Y (c₀, (o₂, ())) z₂ := by
    intro g
    have hs : strSplit (F := shoreFamily M) (q := q) bundleSort [true] [false] (g, (o₁, (o₂, ()))) =
        ((g, (o₁, ())), (o₂, ())) := rfl
    have hm : ∑ p, adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]) (Pi.single c₀ 1)
        (g, (o₁, ())) p * X p z = X (g, (o₁, ())) z := (hXe (g, (o₁, ()))).symm
    rw [strConcat_eq_submatrix]
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, id]
    rw [hs]
    simp only [concatSplit, Matrix.of_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply]
    simp only [mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have hY0 : ∀ g' : G, g' ≠ c₀ → Y (g', (o₂, ())) z₂ = 0 := fun g' h => by rw [hYe, if_neg h]
    rw [Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
      Finset.sum_eq_single c₀ (fun g' _ h => by rw [hY0 g' h, mul_zero, mul_zero]) (by simp)]
    rw [← hm, Finset.sum_mul, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  simp only [e1, ← Finset.sum_mul]
  congr 1
  rw [Finset.sum_eq_single c₀ (fun g _ hg => by rw [hYe, if_neg hg]) (by simp)]

/-- **The pairs acting on `V Vᵛ`, the lists read by `𝟙^*`**: for a map into `(𝒪 ⊗ V) ⊗ W′` landing in `M′ ⊗ W′`,
beside the unit of `𝒪 ⊗ Vᵛ` at the place,
`Σ_g (υ̂′ (Φ ⊗ l(p_c) 𝟙))(g, o) = Σ_{w, g, c} Φ((g, c), w) ŵ₁′(c, o₁) ŵ₂′(o₂, i₂)`. -/
theorem sum_secondActLegs_apply (hpc : IsPlace M bundleSort pc) (c₀ : G) (hc₀ : pc = Pi.single c₀ 1)
    {Z : Type} [Fintype Z] (Φ : Matrix ((G × strType q [true]) × stringWire d (pairWord false)) Z ℂ)
    (hΦ : (adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]) pc ⊗ₖ
      (1 : Matrix (stringWire d (pairWord false)) (stringWire d (pairWord false)) ℂ)) * Φ = Φ) (o₁ o₂ i₂ : Fin q)
    (z : Z) :
    ∑ g : G, (secondActLegs M d * (Φ ⊗ₖ (adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort pc *
        unitIns (F := shoreFamily M) bundleSort (strType q [false])))) (g, (o₁, (o₂, ()))) (z, (i₂, ())) =
      ∑ w, ∑ g : G, ∑ c : Fin q, Φ ((g, (c, ())), w) z *
        (dualLoopHat d (pairSplit d false w).1 c o₁ * dualLoopHat d (pairSplit d false w).2 o₂ i₂) := by
  unfold secondActLegs
  rw [Matrix.mul_assoc, secondHatPair_eq_sum, Matrix.sum_mul, Matrix.mul_sum]
  simp only [← Matrix.mul_kronecker_mul, Matrix.sum_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hX : adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]) pc *
      (secondHatFirst M d w * Φ) = secondHatFirst M d w * Φ := by
    rw [secondHatFirst_eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, secondLoopV_comm_place M d hpc,
      Matrix.mul_assoc (_ ⊗ₖ _), ← secondSelW_kron, Matrix.mul_assoc, Matrix.mul_assoc, hΦ]
    simp only [Matrix.mul_assoc]
  have hcomm : adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort pc *
      ((1 : Matrix G G ℂ) ⊗ₖ vdT (loopHat d false (pairSplit d false w).2)) =
      ((1 : Matrix G G ℂ) ⊗ₖ vdT (loopHat d false (pairSplit d false w).2)) *
        adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort pc := by
    simp only [adjLeft]
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_one]
  have hidem : adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort pc *
      adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort pc =
      adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort pc :=
    ((isPlace_facts hpc).1 (strType q [false])).1
  have hY : adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort pc *
      (((1 : Matrix G G ℂ) ⊗ₖ vdT (loopHat d false (pairSplit d false w).2)) *
      (adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort pc *
        unitIns (F := shoreFamily M) bundleSort (strType q [false]))) =
      ((1 : Matrix G G ℂ) ⊗ₖ vdT (loopHat d false (pairSplit d false w).2)) *
        (adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort pc *
          unitIns (F := shoreFamily M) bundleSort (strType q [false])) := by
    rw [← Matrix.mul_assoc, hcomm, Matrix.mul_assoc, ← Matrix.mul_assoc (adjLeft _ _ pc), hidem]
  rw [sum_strConcat_legsTF_apply M c₀ hc₀ _ _ hX hY]
  have h1 : ∀ g : G, (secondHatFirst M d w * Φ) (g, (o₁, ())) z =
      ∑ c : Fin q, Φ ((g, (c, ())), w) z * dualLoopHat d (pairSplit d false w).1 c o₁ := by
    intro g
    simp only [Matrix.mul_apply, secondHatFirst, Matrix.of_apply, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [Finset.sum_eq_single g (fun x _ hx => Finset.sum_eq_zero fun _ _ => if_neg (Ne.symm hx)) (by simp)]
    simp only [ite_true]
    let e : strType q [true] ≃ Fin q := ⟨fun t => t.1, fun c => (c, ()), fun _ => rfl, fun _ => rfl⟩
    exact Fintype.sum_equiv e _ _ (fun t => by rw [mul_comm]; rfl)
  have h2 : ∑ g : G, (((1 : Matrix G G ℂ) ⊗ₖ vdT (loopHat d false (pairSplit d false w).2)) *
      (adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort pc *
        unitIns (F := shoreFamily M) bundleSort (strType q [false]))) (g, (o₂, ())) (i₂, ()) =
      dualLoopHat d (pairSplit d false w).2 o₂ i₂ := by
    subst hc₀
    simp only [Matrix.mul_apply, adjLeft, Matrix.kroneckerMap_apply, listLeft_bundle_apply M, Matrix.one_apply,
      unitIns, vdT, dualLoopHat, Matrix.transpose_apply, Matrix.of_apply, Fintype.sum_prod_type, Pi.single_apply]
    simp
  rw [h2, Finset.sum_mul]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [h1, Finset.sum_mul]
  exact Finset.sum_congr rfl fun c _ => by ring

theorem secondLegSplit_apply {Z : Type} (z : Z) (a b : Fin q) :
    legSplitTF (q := q) Z (z, (a, (b, ()))) = ((z, (a, ())), (b, ())) := rfl

/-- **The action between strings read on a realisation at the units** (proof of Lemma 15.68 for `J′`): for
`Ψ′ = (1 ⊗ ι) ψ′ (ρ^* ⊗ 1)` with `ψ′` absorbing the product over `𝒪` and reading only `M′`, `ρ` intertwining the
right actions with `ρ^* ρ = ν`, and an action `A` reading only the part of the last leg at the place,
`A (Ψ′ ⊗ 1) s′ ε (ρ ⊗ 𝟙) = ν A ((1 ⊗ ι) ψ′ (1 ⊗ 𝟙) ⊗ l(p_c) 𝟙)`, the doubled wire split into its two letters. -/
theorem secondAct_split_unitIns (c₀ : G) (hc₀ : pc = Pi.single c₀ 1) (T : List Bool) {Wt L Zo Ao : Type}
    [Fintype Wt] [DecidableEq Wt] [Fintype L] [DecidableEq L] [Fintype Zo] [DecidableEq Zo] [Fintype Ao]
    (A : Matrix Ao (((G × strType q [true]) × Wt) × (G × strType q [false])) ℂ)
    (incl : Matrix Wt Zo ℂ) (ψ : Matrix ((G × strType q [true]) × Zo) (L × (G × strType q [true])) ℂ)
    (r : (G → ℂ) → Matrix L L ℂ) (ρ : Matrix (G × strType q T) L ℂ) (ν : ℂ)
    (hψB : ψ * balanceWith bundleSort r (adjLeft (Y := strType q [true]) (shoreFamily M) bundleSort) = ψ)
    (hψc : ψ * ((1 : Matrix L L ℂ) ⊗ₖ
      adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]) pc) = ψ)
    (hρr : ∀ η, ρᴴ * adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier T) η = r η * ρᴴ)
    (hρρ : ρᴴ * ρ = ν • 1)
    (hcut : A * ((((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ incl) *
          (ψ * (ρᴴ ⊗ₖ (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)))) ⊗ₖ
          (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) =
      A * ((((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ incl) *
          (ψ * (ρᴴ ⊗ₖ (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)))) ⊗ₖ
          (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) *
        ((1 : Matrix ((G × strType q T) × (G × strType q [true])) ((G × strType q T) × (G × strType q [true])) ℂ) ⊗ₖ
          adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort pc)) :
    A * ((((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ incl) *
          (ψ * (ρᴴ ⊗ₖ (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)))) ⊗ₖ
          (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) * secondSplitConcat M T *
        strConcat (shoreKindCharts M) bundleSort T [true, false] *
        (ρ ⊗ₖ unitIns (F := shoreFamily M) bundleSort (strType q [true, false])) =
      (ν • (A * ((((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ incl) * ψ *
          ((1 : Matrix L L ℂ) ⊗ₖ unitIns (F := shoreFamily M) bundleSort (strType q [true]))) ⊗ₖ
        (adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort pc *
          unitIns (F := shoreFamily M) bundleSort (strType q [false]))))).submatrix
        id (legSplitTF L) := by
  rw [Matrix.mul_assoc _ (strConcat _ _ _ _), strConcat_unitIns_splitTF, mul_submatrix_id_right]
  refine congrArg (fun X : Matrix Ao ((L × strType q [true]) × strType q [false]) ℂ => X.submatrix id (legSplitTF L)) ?_
  rw [hcut]
  subst hc₀
  unfold secondSplitConcat
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (strConcatTo _ _ _ _ _ _)ᴴ, strConcatTo_adjoint_mul,
    ← Matrix.mul_assoc ((1 : Matrix ((G × strType q T) × (G × strType q [true])) _ ℂ) ⊗ₖ _),
    ← kronOne_comm_oneKron, Matrix.mul_assoc, ← Matrix.mul_assoc ((1 : Matrix (G × strType q (T ++ [true])) _ ℂ) ⊗ₖ _),
    point_balance_unitInsF, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    ← Matrix.mul_assoc (strConcat _ _ _ _)ᴴ, strConcat_adjoint_adjRight, Matrix.mul_assoc,
    ← Matrix.mul_assoc (strConcat _ _ _ _)ᴴ, strConcat_adjoint_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have hbk : (ρᴴ ⊗ₖ (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) *
      balanceWith bundleSort (adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier T))
        (adjLeft (Y := strType q [true]) (shoreFamily M) bundleSort) =
      balanceWith bundleSort r (adjLeft (Y := strType q [true]) (shoreFamily M) bundleSort) *
        (ρᴴ ⊗ₖ (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) :=
    (balance_kron_intertwine bundleSort r _ _ _ ρᴴ 1 hρr (fun η => by rw [Matrix.one_mul, Matrix.mul_one])).symm
  have inner : ψ * ((ρᴴ ⊗ₖ (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) *
      (((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ
          adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]) (Pi.single c₀ 1)) *
        (balanceWith bundleSort (adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier T))
          (adjLeft (Y := strType q [true]) (shoreFamily M) bundleSort) *
          (ρ ⊗ₖ unitIns (F := shoreFamily M) bundleSort (strType q [true]))))) =
      ν • (ψ * ((1 : Matrix L L ℂ) ⊗ₖ unitIns (F := shoreFamily M) bundleSort (strType q [true]))) := by
    rw [← Matrix.mul_assoc (ρᴴ ⊗ₖ _), kronOne_comm_oneKron, Matrix.mul_assoc, ← Matrix.mul_assoc ψ]
    erw [hψc]
    rw [← Matrix.mul_assoc (ρᴴ ⊗ₖ _), hbk, Matrix.mul_assoc, ← Matrix.mul_assoc ψ, hψB,
      ← Matrix.mul_kronecker_mul, hρρ, Matrix.one_mul, Matrix.smul_kronecker, Matrix.mul_smul]
  rw [Matrix.mul_assoc (_ ⊗ₖ incl), Matrix.mul_assoc ψ, inner, Matrix.mul_smul, Matrix.smul_kronecker,
    Matrix.mul_smul]

/-- **The loops keep the cut of `M′`.** -/
theorem secondHatPair_cut_left (hpc : IsPlace M bundleSort pc) :
    (adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]) pc ⊗ₖ
        (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) * secondHatPair M d =
      secondHatPair M d * ((adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]) pc ⊗ₖ
        (1 : Matrix (stringWire d (pairWord false)) (stringWire d (pairWord false)) ℂ)) ⊗ₖ
          (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) := by
  rw [secondHatPair_eq_sum, Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, secondHatFirst_eq,
    Matrix.mul_assoc, secondSelW_kron, ← Matrix.mul_assoc, ← Matrix.mul_assoc, secondLoopV_comm_place M d hpc]

/-- **The pairs commute with the cut of the last leg `Vᵛ` at the place.** -/
theorem secondHatPair_legR :
    secondHatPair M d * ((1 : Matrix ((G × strType q [true]) × stringWire d (pairWord false))
        ((G × strType q [true]) × stringWire d (pairWord false)) ℂ) ⊗ₖ
        adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort pc) =
      ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ
        adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort pc) * secondHatPair M d := by
  rw [secondHatPair_eq_sum, Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [adjLeft]
  simp only [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

/-- **The action reads only the part of the last leg at the place**: `f′ = f′ (1 ⊗ l(p_c))`, for a padding landing
in `M′ ⊗ W′`. -/
theorem secondActLegs_cut (hpc : IsPlace M bundleSort pc) {Z : Type} [Fintype Z] [DecidableEq Z]
    (Ψ : Matrix ((G × strType q [true]) × stringWire d (pairWord false)) Z ℂ)
    (hΨ : (adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]) pc ⊗ₖ
      (1 : Matrix (stringWire d (pairWord false)) (stringWire d (pairWord false)) ℂ)) * Ψ = Ψ) :
    secondActLegs M d * (Ψ ⊗ₖ (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) =
      secondActLegs M d * (Ψ ⊗ₖ (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) *
        ((1 : Matrix Z Z ℂ) ⊗ₖ adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort pc) := by
  have hbal := strConcat_balance (K := shoreKindCharts M) (sort := bundleSort) [true] [false] pc
  unfold secondActLegs
  calc strConcat (shoreKindCharts M) bundleSort [true] [false] * secondHatPair M d *
        (Ψ ⊗ₖ (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ))
      = strConcat (shoreKindCharts M) bundleSort [true] [false] * secondHatPair M d *
          (((adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]) pc ⊗ₖ
            (1 : Matrix (stringWire d (pairWord false)) (stringWire d (pairWord false)) ℂ)) ⊗ₖ
              (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) *
            (Ψ ⊗ₖ (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ))) := by
        rw [← mul_kron_one, hΨ]
    _ = strConcat (shoreKindCharts M) bundleSort [true] [false] *
          ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ
            adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort pc) *
          secondHatPair M d * (Ψ ⊗ₖ (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) := by
        rw [← Matrix.mul_assoc, Matrix.mul_assoc _ (secondHatPair M d), ← secondHatPair_cut_left M d hpc,
          ← Matrix.mul_assoc, hbal]
    _ = _ := by
        rw [Matrix.mul_assoc _ _ (secondHatPair M d), ← secondHatPair_legR, Matrix.mul_assoc, Matrix.mul_assoc,
          ← kronOne_comm_oneKron]
        simp only [Matrix.mul_assoc]

/-- A list at a place is idempotent. -/
theorem secondListLeft_place_idem (hpc : IsPlace M bundleSort pc) :
    listLeft (shoreFamily M) bundleSort pc * listLeft (shoreFamily M) bundleSort pc =
      listLeft (shoreFamily M) bundleSort pc := by
  obtain ⟨c₀, hc₀⟩ := place_eq_single M hpc
  subst hc₀
  ext z x
  simp only [Matrix.mul_apply, listLeft_bundle_apply M, Pi.single_apply]
  rw [Finset.sum_eq_single z (fun y _ hy => by simp [hy]) (by simp)]
  by_cases h : x = z
  · subst h; by_cases h' : x = c₀ <;> simp [h']
  · simp [h]

end Legs

/-- A reordering of the sums of the read of the action. -/
theorem secondSum_reorder {Gt Z X : Type} [Fintype Gt] [Fintype Z] [Fintype X] {q : ℕ}
    (f : Gt → Fin q → X → ℂ) (ι : Z → X → ℂ) (A : Z → Fin q → ℂ) (B : Z → ℂ) :
    ∑ g, ∑ c, ∑ x, f g c x * (∑ z, ι z x * A z c * B z) =
      ∑ z, ∑ g, ∑ c, (∑ x, ι z x * f g c x) * (A z c * B z) := by
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => by ring

section LiftCut

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period}
  {finite : C.HasFiniteRawType} [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]
  {M : pair.ShoreMatrices C finite S.charts} {pc : CodeFamily.Tup (shoreFamily M) bundleSort → ℂ}
  {Xo : Type} [Fintype Xo] [DecidableEq Xo]
  {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) bundleSort × strType q (padded T)) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) bundleSort × strType q (padded T))) ℂ}

/-- `ψ′` absorbs the product over `𝒪`. -/
theorem psiV_balance_of (Y : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo cX)
    (W : Matrix Y.Λ.L (CodeFamily.Tup (shoreFamily M) bundleSort × Xo) ℂ) :
    psiV Y W * balanceWith bundleSort Y.Λ.bim.r (adjLeft (Y := strType q [true]) (shoreFamily M) bundleSort) =
      psiV Y W := by
  have hR := Y.isPass [true]
  have k := fixed_of_partialIsometry (Y.R [true]) (by
    rw [hR.1]
    exact balanceWith_idem Y.Λ.bim.isRightActionOf (isLeftActionOf_adjLeft (sort := bundleSort)))
  unfold psiV
  rw [Matrix.mul_assoc, ← hR.1, ← Matrix.mul_assoc (Y.R [true]), k]

/-- `ψ′` reads only `M′`, when the right and left actions of the place on the lift agree. -/
theorem psiV_cut_right_of {Y : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo cX}
    {W : Matrix Y.Λ.L (CodeFamily.Tup (shoreFamily M) bundleSort × Xo) ℂ}
    (hW1 : Wᴴ * W = listLeft (shoreFamily M) bundleSort pc ⊗ₖ (1 : Matrix Xo Xo ℂ))
    (hW2 : W * Wᴴ = Y.Λ.bim.l pc) (hlr : Y.Λ.bim.l pc = Y.Λ.bim.r pc)
    (hidem : listLeft (shoreFamily M) bundleSort pc * listLeft (shoreFamily M) bundleSort pc =
      listLeft (shoreFamily M) bundleSort pc) :
    psiV Y W * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ
      adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]) pc) = psiV Y W := by
  have hi : (Wᴴ * W) * (Wᴴ * W) = Wᴴ * W := by
    rw [hW1, ← Matrix.mul_kronecker_mul, hidem, Matrix.one_mul]
  have hWWW : W * Wᴴ * W = W := fixed_of_partialIsometry W hi
  have hW' : Wᴴ * (W * Wᴴ) = Wᴴ := by
    have e := congrArg Matrix.conjTranspose hWWW
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at e
    simpa only [Matrix.mul_assoc] using e
  have hc : (placeCutV Y W)ᴴ * Y.Λ.bim.r pc = (placeCutV Y W)ᴴ := by
    rw [← hlr, ← hW2, placeCutV, Matrix.conjTranspose_mul, Matrix.mul_assoc, hW']
  unfold psiV
  rw [Matrix.mul_assoc, (Y.isPass [true]).2.2.2.1 pc, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, hc]

/-- `ψ′` lands in `M′ ⊗ X`. -/
theorem psiV_cut_left_of (hpc : IsPlace M bundleSort pc) {Y : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo cX}
    {W : Matrix Y.Λ.L (CodeFamily.Tup (shoreFamily M) bundleSort × Xo) ℂ}
    (hW1 : Wᴴ * W = listLeft (shoreFamily M) bundleSort pc ⊗ₖ (1 : Matrix Xo Xo ℂ))
    (hW2 : W * Wᴴ = Y.Λ.bim.l pc)
    (hW3 : ∀ η, W * (listLeft (shoreFamily M) bundleSort η ⊗ₖ (1 : Matrix Xo Xo ℂ)) = Y.Λ.bim.l η * W) :
    (adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]) pc ⊗ₖ (1 : Matrix Xo Xo ℂ)) *
      psiV Y W = psiV Y W := by
  have hg := psiV_mul_adj hpc hW1 hW2 hW3
  have hE := ((isPlace_facts hpc).2.1 _ ((shoreKindCharts M).strCarrier [true])).1
  have hi : ((psiV Y W)ᴴᴴ * (psiV Y W)ᴴ) * ((psiV Y W)ᴴᴴ * (psiV Y W)ᴴ) = (psiV Y W)ᴴᴴ * (psiV Y W)ᴴ := by
    rw [Matrix.conjTranspose_conjTranspose, hg, ← Matrix.mul_kronecker_mul, hE, Matrix.one_mul]
  have k := fixed_of_partialIsometry (psiV Y W)ᴴ hi
  have e := congrArg Matrix.conjTranspose k
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at e
  rw [← hg]; simpa only [Matrix.mul_assoc] using e

end LiftCut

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

local notation "G" => CodeFamily.Tup (shoreFamily M) bundleSort

set_option quotPrecheck false in
set_option hygiene false in
local notation "BJ" => pairLoopsBundle M xfer roots conj keep positive d hpc false

set_option quotPrecheck false in
set_option hygiene false in
local notation "TJ" => pairRealStr M xfer roots conj keep positive d hpc false

/-- **The lift of `J′` carried past `V` and cut at the place, read on the realisation and in the string**:
`Ψ′ = (1 ⊗ ι) ψ′ (ρ^* ⊗ 1)`, a map `(𝒪 ⊗ T_{J′}) ⊗ (𝒪 ⊗ V) → (𝒪 ⊗ V) ⊗ W′`. -/
abbrev secondPsiZ :
    Matrix ((G × strType q [true]) × stringWire d (pairWord false)) ((G × strType q TJ) × (G × strType q [true])) ℂ :=
  HMul.hMul (α := Matrix ((G × strType q [true]) × stringWire d (pairWord false))
      ((G × strType q [true]) × (BJ).X.Xo) ℂ)
    (β := Matrix ((G × strType q [true]) × (BJ).X.Xo) ((G × strType q TJ) × (G × strType q [true])) ℂ)
    ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ (BJ).X.incl)
    (HMul.hMul (α := Matrix ((G × strType q [true]) × (BJ).X.Xo) ((BJ).base.Λ.L × (G × strType q [true])) ℂ)
      (β := Matrix ((BJ).base.Λ.L × (G × strType q [true])) ((G × strType q TJ) × (G × strType q [true])) ℂ)
      (psiV (BJ).base (secondWireW M xfer roots conj keep positive d hpc))
      ((pairReal M xfer roots conj keep positive d hpc false)ᴴ ⊗ₖ
        (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)))

/-- **The action of the bundle of `J′` between strings of legs, before its scale**: `υ̂′ (Ψ′ ⊗ 1) s′`. -/
abbrev secondActRaw : Matrix (G × strType q [true, false]) (G × strType q (TJ ++ [true, false])) ℂ :=
  secondActLegs M d * (secondPsiZ M xfer roots conj keep positive d hpc ⊗ₖ
      (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) *
    secondSplitConcat M TJ

/-- The scale `c^{1/2} ν` of the action of the bundle of `J′`. -/
abbrev secondActScale : ℂ :=
  (((Real.sqrt (pairLoopsScale M xfer roots conj keep positive d hpc false) : ℝ) : ℂ)) *
    ((placeScale pair (BJ).X.word : ℝ) : ℂ)

/-- **The action of the bundle of `J′` between strings of legs** (Lemma 15.68 for `J′`): `f′` on `𝒪 ⊗ T_{J′} V Vᵛ`,
the string split over `𝒪`, the realisation read back by `ρ^*`, the lift carried past `V` by `ψ′` and read in the
string of the object, the pairs acting on `V Vᵛ` by `a′`, scaled by `c^{-1/2} ν⁻¹`. -/
def secondActString : Matrix (G × strType q [true, false]) (G × strType q (TJ ++ [true, false])) ℂ :=
  (secondActScale M xfer roots conj keep positive d hpc)⁻¹ • secondActRaw M xfer roots conj keep positive d hpc

/-! ### The lift of `J′` past `V`, at the place -/

include lxfer in
theorem secondW_gram :
    (secondWireW M xfer roots conj keep positive d hpc)ᴴ * secondWireW M xfer roots conj keep positive d hpc =
        listLeft (shoreFamily M) bundleSort pc ⊗ₖ (1 : Matrix (BJ).X.Xo (BJ).X.Xo ℂ) :=
  (secondWireW_spec M xfer roots conj keep positive d lxfer hpc).1

include lxfer in
theorem secondW_range :
    secondWireW M xfer roots conj keep positive d hpc * (secondWireW M xfer roots conj keep positive d hpc)ᴴ =
        (BJ).base.Λ.bim.l pc :=
  (secondWireW_spec M xfer roots conj keep positive d lxfer hpc).2.1

include lxfer in
theorem secondW_left (η : (shoreFamily M).Tup bundleSort → ℂ) :
    secondWireW M xfer roots conj keep positive d hpc *
        (listLeft (shoreFamily M) bundleSort η ⊗ₖ (1 : Matrix (BJ).X.Xo (BJ).X.Xo ℂ)) =
      (BJ).base.Λ.bim.l η * secondWireW M xfer roots conj keep positive d hpc :=
  (secondWireW_spec M xfer roots conj keep positive d lxfer hpc).2.2.1 η

include lxfer in
theorem secondW_lr : (BJ).base.Λ.bim.l pc = (BJ).base.Λ.bim.r pc :=
  (secondWire_ruleL3 M xfer roots conj keep positive d lxfer hpc).2.2.1

/-- **`ψ′` absorbs the product over `𝒪`**: `ψ′ B = ψ′`, `B` the projection onto `X^♮ ⊗_𝒪 (𝒪 ⊗ V)`. -/
theorem secondPsiV_balance :
    psiV (BJ).base (secondWireW M xfer roots conj keep positive d hpc) *
        balanceWith bundleSort (BJ).base.Λ.bim.r (adjLeft (Y := strType q [true]) (shoreFamily M) bundleSort) =
      psiV (BJ).base (secondWireW M xfer roots conj keep positive d hpc) :=
  psiV_balance_of _ _

include lxfer in
/-- **`ψ′` reads only `M′ = r(p_c)(𝒪 ⊗ V)`**: `ψ′ (1 ⊗ r(p_c)) = ψ′`, the right action of the place on the lift being
its left action (rule (L3)), which the insertion at the place absorbs. -/
theorem secondPsiV_cut_right :
    psiV (BJ).base (secondWireW M xfer roots conj keep positive d hpc) *
        ((1 : Matrix (BJ).base.Λ.L (BJ).base.Λ.L ℂ) ⊗ₖ
          adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]) pc) =
      psiV (BJ).base (secondWireW M xfer roots conj keep positive d hpc) :=
  psiV_cut_right_of (secondW_gram M xfer roots conj keep positive d lxfer hpc)
    (secondW_range M xfer roots conj keep positive d lxfer hpc) (secondW_lr M xfer roots conj keep positive d lxfer hpc)
    (secondListLeft_place_idem M hpc)

include lxfer in
/-- **`ψ′` lands in `M′ ⊗ X`**: `(r(p_c) ⊗ 1) ψ′ = ψ′`. -/
theorem secondPsiV_cut_left :
    (adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]) pc ⊗ₖ
        (1 : Matrix (BJ).X.Xo (BJ).X.Xo ℂ)) * psiV (BJ).base (secondWireW M xfer roots conj keep positive d hpc) =
      psiV (BJ).base (secondWireW M xfer roots conj keep positive d hpc) :=
  psiV_cut_left_of hpc (secondW_gram M xfer roots conj keep positive d lxfer hpc)
    (secondW_range M xfer roots conj keep positive d lxfer hpc) (secondW_left M xfer roots conj keep positive d lxfer hpc)

include lxfer in
/-- **`Ψ′` lands in `M′ ⊗ W′`.** -/
theorem secondPsiZ_cut :
    (adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]) pc ⊗ₖ
        (1 : Matrix (stringWire d (pairWord false)) (stringWire d (pairWord false)) ℂ)) *
        secondPsiZ M xfer roots conj keep positive d hpc = secondPsiZ M xfer roots conj keep positive d hpc := by
  have h := secondPsiV_cut_left M xfer roots conj keep positive d lxfer hpc
  show _ * (((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ (BJ).X.incl) *
    (psiV (BJ).base (secondWireW M xfer roots conj keep positive d hpc) * _)) = _
  rw [← Matrix.mul_assoc, kronOne_comm_oneKron, Matrix.mul_assoc, ← Matrix.mul_assoc _ (psiV _ _), h]

/-- **`ψ′` read on the free module is `ψ′` at the unit of `𝒪 ⊗ V`**: `liftPastV = ψ′ (1 ⊗ 𝟙)`. -/
theorem secondLiftPastV_eq :
    liftPastV (BJ).base (secondWireW M xfer roots conj keep positive d hpc) =
      psiV (BJ).base (secondWireW M xfer roots conj keep positive d hpc) *
        ((1 : Matrix (BJ).base.Λ.L (BJ).base.Λ.L ℂ) ⊗ₖ unitIns (F := shoreFamily M) bundleSort (strType q [true])) := by
  have hM := shoreFamily_mixedLiteral (M := M)
  rw [liftPastV_eq, freeR_eq_freeRA hM, freeRA, ← Matrix.mul_assoc,
    secondPsiV_balance M xfer roots conj keep positive d hpc]


/-- `ψ′` at the unit of `𝒪 ⊗ V`, read in the string of the object: `Φ′ = (1 ⊗ ι) ψ′ (1 ⊗ 𝟙)`. -/
abbrev secondPhi :
    Matrix ((G × strType q [true]) × stringWire d (pairWord false)) ((BJ).base.Λ.L × strType q [true]) ℂ :=
  HMul.hMul (α := Matrix ((G × strType q [true]) × stringWire d (pairWord false))
      ((G × strType q [true]) × (BJ).X.Xo) ℂ)
    (β := Matrix ((G × strType q [true]) × (BJ).X.Xo) ((BJ).base.Λ.L × strType q [true]) ℂ)
    ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ (BJ).X.incl)
    (HMul.hMul (α := Matrix ((G × strType q [true]) × (BJ).X.Xo) ((BJ).base.Λ.L × (G × strType q [true])) ℂ)
      (β := Matrix ((BJ).base.Λ.L × (G × strType q [true])) ((BJ).base.Λ.L × strType q [true]) ℂ)
      (psiV (BJ).base (secondWireW M xfer roots conj keep positive d hpc))
      ((1 : Matrix (BJ).base.Λ.L (BJ).base.Λ.L ℂ) ⊗ₖ unitIns (F := shoreFamily M) bundleSort (strType q [true])))

include lxfer in
theorem secondPhi_cut :
    (adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]) pc ⊗ₖ
      (1 : Matrix (stringWire d (pairWord false)) (stringWire d (pairWord false)) ℂ)) *
      secondPhi M xfer roots conj keep positive d hpc = secondPhi M xfer roots conj keep positive d hpc := by
  have hψl := secondPsiV_cut_left M xfer roots conj keep positive d lxfer hpc
  show _ * (((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ (BJ).X.incl) *
    (psiV (BJ).base (secondWireW M xfer roots conj keep positive d hpc) * _)) = _
  rw [← Matrix.mul_assoc, kronOne_comm_oneKron, Matrix.mul_assoc, ← Matrix.mul_assoc _ (psiV _ _), hψl]

theorem secondPhi_eq :
    secondPhi M xfer roots conj keep positive d hpc =
      HMul.hMul (α := Matrix ((G × strType q [true]) × stringWire d (pairWord false))
          ((G × strType q [true]) × (BJ).X.Xo) ℂ)
        (β := Matrix ((G × strType q [true]) × (BJ).X.Xo) ((BJ).base.Λ.L × strType q [true]) ℂ)
        ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ (BJ).X.incl)
        (liftPastV (BJ).base (secondWireW M xfer roots conj keep positive d hpc)) := by
  unfold secondPhi
  rw [secondLiftPastV_eq]

theorem secondPhi_apply (p : G × strType q [true]) (w : stringWire d (pairWord false))
    (z : (BJ).base.Λ.L × strType q [true]) :
    secondPhi M xfer roots conj keep positive d hpc (p, w) z =
      ∑ x, (BJ).X.incl w x * liftPastV (BJ).base (secondWireW M xfer roots conj keep positive d hpc) (p, x) z := by
  rw [secondPhi_eq, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single p (fun p' _ hp => Finset.sum_eq_zero fun _ _ => by
    rw [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hp), zero_mul, zero_mul]) (by simp)]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul]

theorem secondPhiL_apply (p : G × strType q [true]) (w : stringWire d (BJ).X.word)
    (z : (BJ).base.Λ.L × strType q [true]) :
    ((((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ (BJ).X.incl) *
        psiV (BJ).base (secondWireW M xfer roots conj keep positive d hpc)) *
        ((1 : Matrix (BJ).base.Λ.L (BJ).base.Λ.L ℂ) ⊗ₖ unitIns (F := shoreFamily M) bundleSort (strType q [true])))
        (p, w) z =
      ∑ x, (BJ).X.incl w x * liftPastV (BJ).base (secondWireW M xfer roots conj keep positive d hpc) (p, x) z := by
  rw [Matrix.mul_assoc, ← secondLiftPastV_eq, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single p (fun p' _ hp => Finset.sum_eq_zero fun _ _ => by
    rw [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hp), zero_mul, zero_mul]) (by simp)]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul]

theorem secondWireAction_apply (o₁ o₂ i₁ i₂ : Fin q) (l : (BJ).L) :
    secondWireAction M xfer roots conj keep positive d hpc (o₁, (o₂, ())) (l, (i₁, (i₂, ()))) =
      (((Real.sqrt (pairLoopsScale M xfer roots conj keep positive d hpc false) : ℝ) : ℂ))⁻¹ *
        ∑ g, ∑ c : Fin q, ∑ x, liftPastV (BJ).base (secondWireW M xfer roots conj keep positive d hpc)
          ((g, (c, ())), x) (l, (i₁, ())) *
          (∑ z, (BJ).X.incl z x * dualLoopHat d (pairSplit d false z).1 c o₁ *
            dualLoopHat d (pairSplit d false z).2 o₂ i₂) :=
  rfl

set_option maxHeartbeats 1600000 in
include lxfer in
/-- **Lemma 15.68 for `J′`: the action `υ′` of the bundle of `J′` is the action between strings of legs read on the
realisation**: `υ′(l)(o, i) = Σ_g (f′ ε (ρ ⊗ 𝟙))((g, o), (l, i))`, `f′` the action `secondActString` on
`𝒪 ⊗ T_{J′} V Vᵛ`, `ε` the concatenation of `T_{J′}` and the doubled wire, and `ρ` the realisation of the bundle. -/
theorem secondWireAction_eq_string (o i : strType q [true, false]) (l : (BJ).L) :
    secondWireAction M xfer roots conj keep positive d hpc o (l, i) =
      ∑ g, (secondActString M xfer roots conj keep positive d hpc *
        strConcat (shoreKindCharts M) bundleSort (realPow (wordLen (BJ).X.word)) [true, false] *
        (bundleReal M xfer roots conj keep positive d hpc (BJ).X (BJ).i (BJ).hi (BJ).hii ⊗ₖ
          unitIns (F := shoreFamily M) bundleSort (strType q [true, false]))) (g, o) (l, i) := by
  obtain ⟨o₁, o₂, ⟨⟩⟩ := o
  obtain ⟨i₁, i₂, ⟨⟩⟩ := i
  obtain ⟨c₀, hc₀⟩ := place_eq_single M hpc
  have hR := pairReal_isRealisation M xfer roots conj keep positive d hpc false
  have hψB := secondPsiV_balance M xfer roots conj keep positive d hpc
  have hψc := secondPsiV_cut_right M xfer roots conj keep positive d lxfer hpc
  have hcut := secondActLegs_cut M d hpc _ (secondPsiZ_cut M xfer roots conj keep positive d lxfer hpc)
  have key := secondAct_split_unitIns M c₀ hc₀ (pairRealStr M xfer roots conj keep positive d hpc false)
    (secondActLegs M d) (BJ).X.incl (psiV (BJ).base (secondWireW M xfer roots conj keep positive d hpc))
    (BJ).base.Λ.bim.r (pairReal M xfer roots conj keep positive d hpc false)
    ((placeScale pair (BJ).X.word : ℝ) : ℂ)
    hψB hψc (fun η => (realisation_comm hR η).2.2.2) hR.2.1 hcut
  unfold secondActString
  rw [Matrix.smul_mul, Matrix.smul_mul]
  erw [key]
  have hΦ := secondPhi_cut M xfer roots conj keep positive d lxfer hpc
  have hν : ((placeScale pair (BJ).X.word : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast hR.1.ne'
  conv_rhs => arg 2; ext g; rw [Matrix.smul_apply, Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul,
    smul_eq_mul, id_eq, secondLegSplit_apply]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  rw [sum_secondActLegs_apply M d hpc c₀ hc₀ _ ?_ o₁ o₂ i₂ (l, (i₁, ()))]
  rotate_left
  · rw [Matrix.mul_assoc]; exact hΦ
  conv_rhs => arg 2; arg 2; arg 2; ext w; arg 2; ext g; arg 2; ext c; arg 1; rw [secondPhiL_apply]
  have hk : ∀ s ν X : ℂ, ν ≠ 0 → (s * ν)⁻¹ * (ν * X) = s⁻¹ * X := fun s ν X h => by
    rw [mul_inv, mul_assoc, ← mul_assoc ν⁻¹, inv_mul_cancel₀ h, one_mul]
  rw [hk _ _ _ hν, secondWireAction_apply]
  exact congrArg _ (secondSum_reorder _ _ _ _)

/-- The scale of the action of the bundle of `J′` is not zero. -/
theorem secondActScale_ne : secondActScale M xfer roots conj keep positive d hpc ≠ 0 :=
  mul_ne_zero (pairLoopsScale_sqrt_ne M xfer roots conj keep positive d hpc false)
    (Complex.ofReal_ne_zero.mpr (pairReal_isRealisation M xfer roots conj keep positive d hpc false).1.ne')

theorem secondActScale_inv_ne : (secondActScale M xfer roots conj keep positive d hpc)⁻¹ ≠ 0 :=
  inv_ne_zero (secondActScale_ne M xfer roots conj keep positive d hpc)

include lxfer in
/-- **Lemma 15.68 for `J′`, the string form with the scale apart**: `υ′(l)(o, i) = Σ_g ((s • F₀) ε (ρ ⊗ 𝟙))((g, o),
(l, i))` with `F₀ = secondActRaw` and `s = (c^{1/2} ν)⁻¹`. -/
theorem secondWireAction_eq_string_raw : ∀ o l i,
    secondWireAction M xfer roots conj keep positive d hpc o (l, i) =
      ∑ g, (((secondActScale M xfer roots conj keep positive d hpc)⁻¹ •
          secondActRaw M xfer roots conj keep positive d hpc) *
        strConcat (shoreKindCharts M) bundleSort (pairRealStr M xfer roots conj keep positive d hpc false) [true, false] *
        (pairReal M xfer roots conj keep positive d hpc false ⊗ₖ
          unitIns (F := shoreFamily M) bundleSort (strType q [true, false]))) (g, o) (l, i) :=
  fun o l i => secondWireAction_eq_string M xfer roots conj keep positive d lxfer hpc o i l

end Bundle

end SymPlGH.Paper.Section15Steps
