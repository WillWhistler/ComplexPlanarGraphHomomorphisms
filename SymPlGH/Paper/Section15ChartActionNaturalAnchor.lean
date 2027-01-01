module

public import SymPlGH.Paper.Section15ChartActionNaturalString

/-!
# Lemma 15.71: the action of the lift of `𝖠₀` at the realised units, and the anchor rule

Lemmas 15.68, 15.71 ((5d)), Lemmas 15.46, 15.57, (L2), (L5).

The action `f` of the lift of `𝖠₀` between strings of legs (`chartActString`) carries the product `𝗎 ⊗_𝒪 c` of the
realised units with the cup `c = r(p_c) cup` of `Vᵛ V` cut at the place to a nonzero multiple of `c`
(`chartActString_unitAnchor`): the realisation carries the lifted vector `u` of `ι^* 𝟙` to a positive multiple of `𝗎`
cut by its range, the lift carried past `Vᵛ` reads `u ⊗ 1` as the unit vector of `𝖢 𝖢` beside the cut of `H` (the
range of `ι` contains `𝟙`, the part of grade zero of each letter fixing `𝟙`), and the unit vector acts as the identity.
Renumbered to the second numbers, `f` and its adjoint are carried by the lift of every bundle at the first numbers
(`chartActStringSecond_anchorRule`, the anchor rule (L5)).

The computation at the unit (`chartAnchor_act_unitAnchor`) is that for the bundles of `J` and `J′`, stated for any lift
carried past `Vᵛ` with a lifted vector of `ι^* 𝟙`.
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
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section AnchorCore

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

local notation "G" => CodeFamily.Tup (shoreFamily M) bundleSort

/-- The insertion of the unit vector of `W` beside `𝒪 ⊗ Vᵛ`. -/
abbrev chartAnchorOnesW (b : Bool) : Matrix ((G × strType q [false]) × stringWire d (pairWord b)) (G × strType q [false]) ℂ :=
  Matrix.of fun p h => if p.1 = h then (1 : ℂ) else 0

/-- **The unit vector of `W` acts on `Vᵛ V` as the identity**: `Σ_w ŵ₁ ⊗ ŵ₂ = 1`. -/
theorem chartAnchor_hatPair_onesW (b : Bool) :
    hatPair M d b * (chartAnchorOnesW M d b ⊗ₖ (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) = 1 := by
  have hs : ∀ (r c : Fin q), ∑ w, loopHat d b w r c = if r = c then 1 else 0 := fun r c => by
    rw [← Matrix.sum_apply, sum_loopHat, Matrix.one_apply]
  have hw : ∀ (c o o' m : Fin q), ∑ w : stringWire d (pairWord b),
      loopHat d b (pairSplit d b w).1 c o * loopHat d b (pairSplit d b w).2 o' m =
        (if c = o then 1 else 0) * (if o' = m then 1 else 0) := by
    intro c o o' m
    rw [pairWord_sum d b]
    simp only [Equiv.apply_symm_apply, ← Finset.sum_mul, ← Finset.mul_sum, hs]
  ext ⟨⟨g, c, ⟨⟩⟩, ⟨g', m, ⟨⟩⟩⟩ ⟨⟨g₁, c₁, ⟨⟩⟩, ⟨g₂, m₂, ⟨⟩⟩⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [hatPair, chartAnchorOnesW, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one,
    mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_eq_single ((g₁, (c₁, ())) : G × strType q [false]) (fun x _ hx => Finset.sum_eq_zero fun _ _ => if_neg hx) (by simp)]
  simp only [ite_true]
  by_cases h1 : g' = g₂
  · subst h1
    by_cases h2 : g = g₁
    · subst h2
      simp only [ite_true]
      rw [hw]
      by_cases h3 : c₁ = c
      · subst h3
        by_cases h4 : m = m₂
        · subst h4; simp
        · simp only [h4, ite_false, mul_zero]
          first
            | exact fun h => h4 (Prod.mk.inj h).1
            | (rw [if_neg]; exact fun h => h4 (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).1)
      · simp only [h3, ite_false, zero_mul]
        first
          | exact fun h => h3 (Prod.mk.inj h).1.symm
          | (rw [if_neg]; exact fun h => h3 (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).1).2).1.symm)
    · simp [h2]
  · simp [h1]

/-- At a point of `𝒪`, the product over `𝒪` with `𝒪 ⊗ V` cut at the point: `B (X ⊗ l(e_c) Y) = r(e_c) X ⊗ l(e_c) Y`. -/
theorem chartAnchor_balance_point_right {A Z Z₂ : Type} [Fintype A] [DecidableEq A] [Fintype Z] [Fintype Z₂]
    (r : (G → ℂ) → Matrix A A ℂ) (c₀ : G) (η : G → ℂ) (hη : η = Pi.single c₀ 1) (X : Matrix A Z ℂ)
    (Y : Matrix (G × strType q [true]) Z₂ ℂ) :
    balanceWith bundleSort r (adjLeft (Y := strType q [true]) (shoreFamily M) bundleSort) *
        (X ⊗ₖ (adjLeft (Y := strType q [true]) (shoreFamily M) bundleSort η * Y)) =
      (r η * X) ⊗ₖ (adjLeft (Y := strType q [true]) (shoreFamily M) bundleSort η * Y) := by
  subst hη
  have hM := shoreFamily_mixedLiteral (M := M)
  have hl := isLeftActionOf_adjLeft (F := shoreFamily M) (sort := bundleSort) (Y := strType q [true])
  rw [balanceWith_bundle hM, Matrix.sum_mul, Finset.sum_eq_single c₀]
  · rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_assoc, leftAct_single_mul hM hl c₀ c₀, if_pos rfl]
  · intro g _ hg
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_assoc, leftAct_single_mul hM hl g c₀, if_neg hg, Matrix.zero_mul,
      Matrix.kronecker_zero]
  · simp

/-- **The cup of `Vᵛ V` cut at the place**, `r(p_c) cup : 𝒪 → 𝒪 ⊗ Vᵛ V`. -/
abbrev chartAnchorPlaceCutCup : Matrix (G × strType q [false, true]) G ℂ :=
  (junctionAction (shoreKindCharts M) bundleSort [false] [true] pc :
    Matrix (G × strType q [false, true]) (G × strType q [false, true]) ℂ) * cupMap (shoreFamily M) bundleSort

/-- **The cup of `Vᵛ V` cut at the place**, entrywise: `(r(p_c) cup)((g, x, m), η) = Q_H((g, x), (η, m))`. -/
theorem chartAnchor_junctionCup_apply (g η : G) (x m : Fin q) :
    (chartAnchorPlaceCutCup M (pc := pc)) (g, (x, (m, ()))) η =
      legHs (shoreKindCharts M) bundleSort pc (g, (x, ())) (η, (m, ())) := by
  unfold chartAnchorPlaceCutCup
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single η (fun g' _ hg => Finset.sum_eq_zero fun t _ => by
    simp [cupMap, insertVec, hg]) (by simp)]
  have hs : ∀ t : strType q [false, true], strSplit (F := shoreFamily M) (q := q) bundleSort [false] [true] (η, t) =
      ((η, (t.1, ())), (t.2.1, ())) := fun t => rfl
  have hs0 : strSplit (F := shoreFamily M) (q := q) bundleSort [false] [true] (g, (x, (m, ()))) =
      ((g, (x, ())), (m, ())) := rfl
  simp only [junctionAction, Matrix.submatrix_apply, hs, hs0, cupMap, insertVec, legCupVec, Matrix.of_apply,
    Matrix.kroneckerMap_apply, ite_true]
  let e : Fin q × Fin q ≃ strType q ([false] ++ [true]) :=
    ⟨fun a => (a.1, (a.2, ())), fun t => (t.1, t.2.1), fun _ => rfl, fun _ => rfl⟩
  rw [← e.sum_comp, Fintype.sum_prod_type]
  have hp : ∀ a b : Fin q, (((a, ()) : strType q [true]) = (b, ())) = (a = b) := fun a b =>
    propext ⟨fun h => congrArg (fun t : strType q [true] => t.1) h, fun h => h ▸ rfl⟩
  simp only [e, Equiv.coe_fn_mk, Matrix.one_apply, hp, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, one_mul]
  simp

/-- The concatenation of `Vᵛ` and `V` beside the cut of `V` at the place is that beside the cut of `H`:
`ε (X ⊗ l(p_c) Y) = ε (r(p_c) X ⊗ Y)`. -/
theorem chartAnchor_strConcat_legMs {Z Z₂ : Type} [Fintype Z] [Fintype Z₂] (X : Matrix (G × strType q [false]) Z ℂ)
    (Y : Matrix (G × strType q [true]) Z₂ ℂ) :
    strConcat (shoreKindCharts M) bundleSort [false] [true] * (X ⊗ₖ (legMs (q := q) bundleSort pc * Y)) =
      strConcat (shoreKindCharts M) bundleSort [false] [true] * ((legHs (shoreKindCharts M) bundleSort pc * X) ⊗ₖ Y) := by
  have e1 : X ⊗ₖ (legMs (q := q) bundleSort pc * Y) =
      ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ legMs (q := q) bundleSort pc) * (X ⊗ₖ Y) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have e2 : (legHs (shoreKindCharts M) bundleSort pc * X) ⊗ₖ Y =
      (legHs (shoreKindCharts M) bundleSort pc ⊗ₖ (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) *
        (X ⊗ₖ Y) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [e1, e2, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  exact congrArg (· * (X ⊗ₖ Y)) (strConcat_balance (K := shoreKindCharts M) (sort := bundleSort) [false] [true] pc)

theorem chartAnchor_sum_strType_letter (b : Bool) (f : strType q [b] → ℂ) : ∑ t, f t = ∑ a : Fin q, f (a, ()) :=
  Fintype.sum_equiv (⟨fun t => t.1, fun a => (a, ()), fun _ => rfl, fun _ => rfl⟩ : strType q [b] ≃ Fin q) _ _
    (fun _ => rfl)

theorem chartAnchor_strType_one_eq (b : Bool) (a a' : Fin q) : (((a, ()) : strType q [b]) = (a', ())) = (a = a') :=
  propext ⟨fun h => congrArg (fun t : strType q [b] => t.1) h, fun h => h ▸ rfl⟩

/-- The insertion of the unit of `𝒪` beside a string. -/
local notation "uIns" T => unitIns (F := shoreFamily M) bundleSort (strType q T)

/-- The cup vector of `Vᵛ V`, read on `Vᵛ ⊗ V`. -/
abbrev chartAnchorAnchorCupCol : Matrix (strType q [false] × strType q [true]) Unit ℂ :=
  Matrix.of fun r _ => if r.1.1 = r.2.1 then (1 : ℂ) else 0

/-- The cup of `Vᵛ V` beside `𝒪`, read on `(𝒪 ⊗ Vᵛ) ⊗ V`. -/
abbrev chartAnchorAnchorCupRead : Matrix ((G × strType q [false]) × strType q [true]) G ℂ :=
  Matrix.of fun r η => if r.1.1 = η ∧ r.1.2.1 = r.2.1 then (1 : ℂ) else 0

/-- **The cut cup at the unit of `𝒪`** is the concatenation of `𝟙 ⊗ ēₓ` and `p_c ⊗ eₓ`. -/
theorem chartAnchor_cutCup_ones :
    (Matrix.of fun c (_ : Unit) => (chartAnchorPlaceCutCup M (pc := pc) *ᵥ (shoreFamily M).frameUnit bundleSort) c) =
      strConcat (shoreKindCharts M) bundleSort [false] [true] *
        ((uIns [false]) ⊗ₖ (legMs (q := q) bundleSort pc * (uIns [true]))) * chartAnchorAnchorCupCol (q := q) := by
  rw [chartAnchor_strConcat_legMs M, strConcat_mul_kron_unitIns]
  ext ⟨g, x, m, ⟨⟩⟩ ⟨⟩
  simp only [Matrix.of_apply, Matrix.mulVec, dotProduct, CodeFamily.frameUnit, mul_one, chartAnchor_junctionCup_apply]
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.of_apply, chartAnchor_sum_strType_letter, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.sum_eq_single m (fun a _ ha => if_neg (fun h => ha (congrArg (fun t : strType q [true] => t.1) h).symm))
    (by simp)]
  split_ifs with h
  · simp only [Matrix.mul_apply, Fintype.sum_prod_type, unitIns, Matrix.of_apply, mul_ite, mul_one, mul_zero]
    refine Finset.sum_congr rfl fun g' _ => ?_
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rfl
  · exact absurd rfl h

/-- **The concatenation of `H` cut at the place and the unit of `V` at the place, read on the cup**, is the cut
cup. -/
theorem chartAnchor_cutCup_read (hpc : IsPlace M bundleSort pc) :
    strConcat (shoreKindCharts M) bundleSort [false] [true] *
        (legHs (shoreKindCharts M) bundleSort pc ⊗ₖ (legMs (q := q) bundleSort pc * (uIns [true]))) *
        chartAnchorAnchorCupRead (M := M) (q := q) = chartAnchorPlaceCutCup M (pc := pc) := by
  have hQ := (isPlace_legs hpc).2.1
  rw [chartAnchor_strConcat_legMs M, hQ, strConcat_mul_kron_unitIns]
  ext ⟨g, x, m, ⟨⟩⟩ η
  rw [chartAnchor_junctionCup_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.of_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Fintype.sum_prod_type]
  simp only [ite_and, mul_ite, mul_one, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  refine (Fintype.sum_eq_single ((m, ()) : strType q [false]) (fun t ht => by
    obtain ⟨a, ⟨⟩⟩ := t
    exact if_neg (fun (h : a = m) => ht (h ▸ rfl)))).trans ?_
  exact if_pos rfl

theorem chartAnchor_submatrix_equiv_mul_left {A B B' E : Type} [Fintype B] [Fintype B'] (N : Matrix A B ℂ) (e : B' ≃ B)
    (W : Matrix B' E ℂ) : N.submatrix id e * W = N * W.submatrix e.symm id := by
  ext a c
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id]
  exact Fintype.sum_equiv e _ _ (fun x => by rw [Equiv.symm_apply_apply])

/-- The product over `𝒪` of a map and the cut cup, reassociated. -/
theorem chartAnchor_kron_cupCol_reassoc (T : List Bool) (U : Matrix (G × strType q T) G ℂ) :
    ((U ⊗ₖ (((uIns [false]) ⊗ₖ (legMs (q := q) bundleSort pc * (uIns [true]))) * chartAnchorAnchorCupCol (q := q))) *
        (Matrix.of fun (p : G × Unit) (η : G) => if p.1 = η then (1 : ℂ) else 0)).submatrix
        (Equiv.prodAssoc (G × strType q T) (G × strType q [false]) (G × strType q [true])).symm.symm id =
      ((U ⊗ₖ (uIns [false])) ⊗ₖ (legMs (q := q) bundleSort pc * (uIns [true]))) * chartAnchorAnchorCupRead (M := M) (q := q) := by
  ext ⟨⟨a, h⟩, m⟩ η
  simp only [Matrix.submatrix_apply, id, Equiv.symm_symm, Equiv.prodAssoc_apply, Matrix.mul_apply,
    Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Matrix.of_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, ite_and, Fintype.sum_unique]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.mul_sum, mul_ite, mul_zero, mul_assoc]

/-- **The product over `𝒪` of a map with the cut cup**, `g ⊗_𝒪 r(p_c) cup`, is the concatenation onto `T Vᵛ V` of
`ε_{T,Vᵛ} (g ⊗ 𝟙)` and the unit of `V` at the place, read on the cup. -/
theorem chartAnchor_concatMaps_cutCup (T : List Bool) (U : Matrix (G × strType q T) G ℂ) :
    concatMaps (M := M) (sort := bundleSort) U (chartAnchorPlaceCutCup M (pc := pc)) =
      strConcatTo (shoreKindCharts M) bundleSort (T ++ [false]) [true] (T ++ [false, true]) (by simp) *
        ((strConcat (shoreKindCharts M) bundleSort T [false] * (U ⊗ₖ (uIns [false]))) ⊗ₖ
          (legMs (q := q) bundleSort pc * (uIns [true]))) * chartAnchorAnchorCupRead (M := M) (q := q) := by
  rw [concatMaps_eq, chartAnchor_cutCup_ones]
  have h1 : U ⊗ₖ (strConcat (shoreKindCharts M) bundleSort [false] [true] *
        ((uIns [false]) ⊗ₖ (legMs (q := q) bundleSort pc * (uIns [true]))) * chartAnchorAnchorCupCol (q := q)) =
      ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ strConcat (shoreKindCharts M) bundleSort [false] [true]) *
        (U ⊗ₖ (((uIns [false]) ⊗ₖ (legMs (q := q) bundleSort pc * (uIns [true]))) * chartAnchorAnchorCupCol (q := q))) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_assoc]
  have hA := strConcatTo_assoc' (M := M) (sort := bundleSort) T [false] [true] [false, true] (T ++ [false])
    (T ++ [false, true]) rfl rfl rfl (by simp)
  rw [h1, Matrix.mul_assoc _ _ (Matrix.of fun (p : G × Unit) (η : G) => if p.1 = η then (1 : ℂ) else 0),
    ← Matrix.mul_assoc (strConcat (shoreKindCharts M) bundleSort T [false, true])]
  erw [hA]
  rw [chartAnchor_submatrix_equiv_mul_left, chartAnchor_kron_cupCol_reassoc]
  simp only [Matrix.mul_assoc]
  congr 1
  rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

/-- **The lifts of vectors are linear**: if `u` lifts `v`, then `t u` lifts `t v`. -/
theorem chartAnchor_isLiftedVector_smul {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (Y : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo cX) {v : Xo → ℂ} {u : Matrix Y.Λ.L G ℂ}
    (hu : IsLiftedVector Y v u) (t : ℂ) : IsLiftedVector Y (t • v) (t • u) := by
  obtain ⟨hm, hp, hq⟩ := hu
  refine ⟨fun η => ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [Matrix.smul_mul, (hm η).1, Matrix.mul_smul]
  · rw [Matrix.smul_mul, (hm η).2, Matrix.mul_smul]
  · have e : (Matrix.of fun (p : Xo × (G × strType q [true])) (m : G × strType q [true]) =>
        (t • v) p.1 * if p.2 = m then (1 : ℂ) else 0) =
        t • Matrix.of fun (p : Xo × (G × strType q [true])) (m : G × strType q [true]) =>
          v p.1 * if p.2 = m then (1 : ℂ) else 0 := by
      ext p m
      simp [mul_assoc]
    rw [e, Matrix.mul_smul, hp, Matrix.kronecker_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul]
  · have e : (Matrix.of fun (p : (G × strType q [false]) × Xo) (h : G × strType q [false]) =>
        (if p.1 = h then (1 : ℂ) else 0) * (t • v) p.2) =
        t • Matrix.of fun (p : (G × strType q [false]) × Xo) (h : G × strType q [false]) =>
          (if p.1 = h then (1 : ℂ) else 0) * v p.2 := by
      ext p h
      simp only [Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [e, Matrix.smul_kronecker, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, hq, Matrix.smul_mul]

/-- **The inclusion of the object reads the vector `ι^* 𝟙` beside `𝒪 ⊗ Vᵛ` as the unit vector of `W`**, when the range of
`ι` contains `𝟙`. -/
theorem chartAnchor_incl_vecIns {b : Bool} {Xo : Type} [Fintype Xo] [DecidableEq Xo] (ι : Matrix (stringWire d (pairWord b)) Xo ℂ)
    (hfix : (ι * ιᴴ) *ᵥ (fun _ => (1 : ℂ)) = fun _ => 1) :
    ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ ι) *
        (Matrix.of fun (p : (G × strType q [false]) × Xo) (h : G × strType q [false]) =>
          (if p.1 = h then (1 : ℂ) else 0) * (ιᴴ *ᵥ fun _ => (1 : ℂ)) p.2) = chartAnchorOnesW M d b := by
  ext ⟨h, w⟩ h'
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_ite, mul_zero]
  have hv : ∑ x, ι w x * (ιᴴ *ᵥ fun _ => (1 : ℂ)) x = 1 := by
    have k := congrFun hfix w
    rw [← Matrix.mulVec_mulVec] at k
    exact k
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hv]

/-- **The action between strings of legs at the realised units** (proof of Lemma 15.68): for `Ψ = (1 ⊗ ι) ψ (ρ^* ⊗ 1)`
with `ψ` absorbing the product over `𝒪` and cut by `H`, `ρ` intertwining the right actions, `ρ^* U = t u` and
`ψ (u ⊗ 𝟙) = (1 ⊗ ι^* 𝟙) Q_H`, the range of `ι` containing `𝟙`, the action carries
`ε_{T Vᵛ, V} (ε_{T, Vᵛ} (U ⊗ 𝟙) ⊗ l(p_c) 𝟙)` to `t ε_{Vᵛ, V} (Q_H ⊗ l(p_c) 𝟙)`. -/
theorem chartAnchor_act_unitAnchor (b : Bool) (c₀ : G) (hc₀ : pc = Pi.single c₀ 1) (T : List Bool) {L Xo : Type}
    [Fintype L] [DecidableEq L] [Fintype Xo] [DecidableEq Xo]
    (incl : Matrix (stringWire d (pairWord b)) Xo ℂ) (ψ : Matrix ((G × strType q [false]) × Xo) (L × (G × strType q [false])) ℂ)
    (r : (G → ℂ) → Matrix L L ℂ) (ρ : Matrix (G × strType q T) L ℂ) (U : Matrix (G × strType q T) G ℂ)
    (u : Matrix L G ℂ) (t : ℂ)
    (hψB : ψ * balanceWith bundleSort r (adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort) = ψ)
    (hψc : ψ * ((1 : Matrix L L ℂ) ⊗ₖ legHs (shoreKindCharts M) bundleSort pc) = ψ)
    (hρr : ∀ η, ρᴴ * adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier T) η = r η * ρᴴ)
    (hρU : ρᴴ * U = t • u)
    (hψu : ψ * (u ⊗ₖ (uIns [false])) =
      (Matrix.of fun (p : (G × strType q [false]) × Xo) (h : G × strType q [false]) =>
        (if p.1 = h then (1 : ℂ) else 0) * (inclᴴ *ᵥ fun _ => (1 : ℂ)) p.2) * legHs (shoreKindCharts M) bundleSort pc)
    (hfix : (incl * inclᴴ) *ᵥ (fun _ => (1 : ℂ)) = fun _ => 1) :
    pairActLegs M d b * ((((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ incl) *
          (ψ * (ρᴴ ⊗ₖ (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)))) ⊗ₖ
          (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) * splitConcat M T *
        strConcatTo (shoreKindCharts M) bundleSort (T ++ [false]) [true] (T ++ [false, true]) (by simp) *
        ((strConcat (shoreKindCharts M) bundleSort T [false] * (U ⊗ₖ (uIns [false]))) ⊗ₖ
          (legMs (q := q) bundleSort pc * (uIns [true]))) =
      t • (strConcat (shoreKindCharts M) bundleSort [false] [true] *
        (legHs (shoreKindCharts M) bundleSort pc ⊗ₖ (legMs (q := q) bundleSort pc * (uIns [true])))) := by
  have hεε := strConcatTo_adjoint_mul (M := M) (sort := bundleSort) (T ++ [false]) [true] (T ++ [false, true])
    (by simp)
  have hbal := chartAnchor_balance_point_right M (adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier (T ++ [false])))
    c₀ pc hc₀ (strConcat (shoreKindCharts M) bundleSort T [false] * (U ⊗ₖ (uIns [false]))) (uIns [true])
  have hadj := strConcat_adjoint_adjRight (M := M) (sort := bundleSort) T [false] pc
  have hε1 := strConcat_adjoint_mul (K := shoreKindCharts M) (sort := bundleSort) T [false]
  have hbk : (ρᴴ ⊗ₖ (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) *
      balanceWith bundleSort (adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier T))
        (adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort) =
      balanceWith bundleSort r (adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort) *
        (ρᴴ ⊗ₖ (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) :=
    (balance_kron_intertwine bundleSort r _ _ _ ρᴴ 1 hρr (fun η => by rw [Matrix.one_mul, Matrix.mul_one])).symm
  have inner : ψ * ((ρᴴ ⊗ₖ (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) *
      (((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ legHs (shoreKindCharts M) bundleSort pc) *
        (balanceWith bundleSort (adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier T))
          (adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort) * (U ⊗ₖ (uIns [false]))))) =
      t • (ψ * (u ⊗ₖ (uIns [false]))) := by
    rw [← Matrix.mul_assoc (ρᴴ ⊗ₖ _), kronOne_comm_oneKron, Matrix.mul_assoc, ← Matrix.mul_assoc ψ, hψc,
      ← Matrix.mul_assoc (ρᴴ ⊗ₖ _), hbk, Matrix.mul_assoc, ← Matrix.mul_assoc ψ, hψB, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, hρU, Matrix.smul_kronecker, Matrix.mul_smul]
  have hA : pairActLegs M d b * ((chartAnchorOnesW M d b * legHs (shoreKindCharts M) bundleSort pc) ⊗ₖ
      (legMs (q := q) bundleSort pc * (uIns [true]))) =
      strConcat (shoreKindCharts M) bundleSort [false] [true] *
        (legHs (shoreKindCharts M) bundleSort pc ⊗ₖ (legMs (q := q) bundleSort pc * (uIns [true]))) := by
    have e : (chartAnchorOnesW M d b * legHs (shoreKindCharts M) bundleSort pc) ⊗ₖ (legMs (q := q) bundleSort pc * (uIns [true])) =
        (chartAnchorOnesW M d b ⊗ₖ (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) *
          (legHs (shoreKindCharts M) bundleSort pc ⊗ₖ (legMs (q := q) bundleSort pc * (uIns [true]))) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
    rw [e, pairActLegs, Matrix.mul_assoc, ← Matrix.mul_assoc (hatPair M d b), chartAnchor_hatPair_onesW, Matrix.one_mul]
  unfold splitConcat
  calc _ = pairActLegs M d b * ((((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ incl) *
          (ψ * (ρᴴ ⊗ₖ (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)))) ⊗ₖ
          (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) *
        (((strConcat (shoreKindCharts M) bundleSort T [false])ᴴ ⊗ₖ
          (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) *
        (((strConcatTo (shoreKindCharts M) bundleSort (T ++ [false]) [true] (T ++ [false, true]) (by simp))ᴴ *
          strConcatTo (shoreKindCharts M) bundleSort (T ++ [false]) [true] (T ++ [false, true]) (by simp)) *
        ((strConcat (shoreKindCharts M) bundleSort T [false] * (U ⊗ₖ (uIns [false]))) ⊗ₖ
          (legMs (q := q) bundleSort pc * (uIns [true]))))) := by simp only [Matrix.mul_assoc]
    _ = pairActLegs M d b * ((((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ incl) *
          (ψ * ((ρᴴ ⊗ₖ (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) *
            ((strConcat (shoreKindCharts M) bundleSort T [false])ᴴ *
              (adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier (T ++ [false])) pc *
                (strConcat (shoreKindCharts M) bundleSort T [false] * (U ⊗ₖ (uIns [false])))))))) ⊗ₖ
          (legMs (q := q) bundleSort pc * (uIns [true]))) := by
        rw [hεε, hbal, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
          Matrix.one_mul]
        simp only [Matrix.mul_assoc]
    _ = pairActLegs M d b * ((t • (chartAnchorOnesW M d b * legHs (shoreKindCharts M) bundleSort pc)) ⊗ₖ
          (legMs (q := q) bundleSort pc * (uIns [true]))) := by
        rw [← Matrix.mul_assoc (strConcat (shoreKindCharts M) bundleSort T [false])ᴴ, hadj, Matrix.mul_assoc,
          ← Matrix.mul_assoc (strConcat (shoreKindCharts M) bundleSort T [false])ᴴ, hε1, inner, hψu, Matrix.mul_smul,
          ← Matrix.mul_assoc, chartAnchor_incl_vecIns M d incl hfix]
    _ = _ := by rw [Matrix.smul_kronecker, Matrix.mul_smul, hA]



end AnchorCore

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


local notation "G" => CodeFamily.Tup (shoreFamily M) bundleSort
local notation "G₄" => CodeFamily.Tup (shoreFamily M) bundleSort4

set_option quotPrecheck false in
set_option hygiene false in
local notation "ZA" => zeroAlgPairBundle M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "AA" => gradeZeroAlgBundle M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "LA" => ([(true, false), (false, false)] : List FineLetter)

/-- **The range of a juxtaposition of two isometries onto the part of grade zero contains `𝟙`.** -/
theorem gradeZeroPair_incl_fix {Xo : Type} [Fintype Xo] [DecidableEq Xo] (A : Matrix (stringWire d LA) Xo ℂ)
    (hA : A * Aᴴ = gradeZeroProj d LA) :
    (((A ⊗ₖ A).submatrix (stringAppendEquiv d LA LA) id) * ((A ⊗ₖ A).submatrix (stringAppendEquiv d LA LA) id)ᴴ) *ᵥ
      (fun _ => (1 : ℂ)) = fun _ => 1 := by
  rw [juxt_incl_proj, hA]
  funext w
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, mul_one]
  rw [Fintype.sum_equiv (stringAppendEquiv d LA LA) _
    (fun p => gradeZeroProj d LA (stringAppendEquiv d LA LA w).1 p.1 *
      gradeZeroProj d LA (stringAppendEquiv d LA LA w).2 p.2) (fun _ => rfl), Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, gradeZeroProj_row_sum, mul_one]

/-- **The range of the inclusion of `𝖠₀` contains `𝟙`**: the part of grade zero of each letter fixes `𝟙`. -/
theorem chartIncl_fix (hpc : IsPlace M bundleSort pc) :
    (chartIncl M xfer roots conj keep positive d hpc * (chartIncl M xfer roots conj keep positive d hpc)ᴴ) *ᵥ
      (fun _ => (1 : ℂ)) = fun _ => 1 :=
  gradeZeroPair_incl_fix M d (AA).X.incl
    (SymPlGH.Decision.Spaces.Pair.isoMat_spec (gradeZeroProj_herm d _) (gradeZeroProj_idem d _)).2

set_option quotPrecheck false in
set_option hygiene false in
local notation "ρA" => chartReal M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "νA" => placeScale pair (ZA).X.word
set_option quotPrecheck false in
set_option hygiene false in
local notation "TA" => chartRealStr M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "UA" => realUnitPow M bundleSort pc (wordLen (ZA).X.word)

set_option maxHeartbeats 1600000 in
/-- **Lemma 15.71, the unit at the anchor: the action of the lift of `𝖠₀` between strings of legs, before its scale,
carries the product `𝗎 ⊗_𝒪 r(p_c) cup` of the realised units with the cut cup to a nonzero multiple of the cut cup.** -/
theorem chartActRaw_unitAnchor (hpc : IsPlace M bundleSort pc) :
    ∃ κ : ℂ, κ ≠ 0 ∧ chartActRaw M xfer roots conj keep positive d hpc *
      concatMaps (M := M) (sort := bundleSort) UA (chartAnchorPlaceCutCup M (pc := pc)) =
        κ • chartAnchorPlaceCutCup M (pc := pc) := by
  have hM := shoreFamily_mixedLiteral (M := M)
  obtain ⟨c₀, hc₀⟩ := place_eq_single M hpc
  have hR := chartReal_isRealisation M xfer roots conj keep positive d hpc
  have hRp := Corner.stringPass_capConcat M (transfer_finitePowerRays M xfer roots conj keep positive 0 0)
  have hCp := Corner.colCut_capConcat_place M xfer roots conj keep positive
  have hUR := (Corner.bundle_strings M xfer roots conj keep positive d hRp hCp hpc (ZA).base).1
  obtain ⟨u, hu'⟩ : ∃ u : Matrix (ZA).L G ℂ, IsLiftedVector (ZA).base ((ZA).X.inclᴴ *ᵥ fun _ => (1 : ℂ)) u :=
    liftedObject_unit_exists xfer conj keep hpc
      (Corner.finePasses39_bothSides M xfer roots conj keep positive d
        (Corner.pair_hR M xfer roots conj keep positive) (Corner.pair_hC M xfer roots conj keep positive) bundleSort hpc)
      (X := (ZA).X) (ZA).base
  obtain ⟨a, ha, hρu⟩ := hUR.2 u hu'
  change ρA * u = (a : ℂ) • ((((νA : ℂ)⁻¹) • (ρA * ρAᴴ)) * UA) at hρu
  have hρρ : ρAᴴ * ρA = (νA : ℂ) • 1 := hR.2.1
  have hν0 : (νA : ℂ) ≠ 0 := by exact_mod_cast hR.1.ne'
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hρU : ρAᴴ * UA = ((νA : ℂ) / a) • u := by
    have e1 := congrArg (fun Z => ρAᴴ * Z) hρu
    simp only [← Matrix.mul_assoc, hρρ, Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul] at e1
    simp only [smul_smul, inv_mul_cancel₀ hν0, mul_one] at e1
    change (νA : ℂ) • u = (a : ℂ) • (ρAᴴ * UA) at e1
    calc ρAᴴ * UA = (a : ℂ)⁻¹ • ((a : ℂ) • (ρAᴴ * UA)) := by rw [smul_smul, inv_mul_cancel₀ ha0, one_smul]
      _ = (a : ℂ)⁻¹ • ((νA : ℂ) • u) := by rw [← e1]
      _ = _ := by rw [smul_smul, div_eq_mul_inv, mul_comm]
  have hfix := chartIncl_fix M xfer roots conj keep positive d hpc
  have hlp : liftPastDual (ZA).base = (ZA).base.Λ.ψ *
      ((1 : Matrix (ZA).base.Λ.L (ZA).base.Λ.L ℂ) ⊗ₖ unitIns (F := shoreFamily M) bundleSort (strType q [false])) := by
    unfold liftPastDual
    rw [freeR_eq_freeRA hM, freeRA, ← Matrix.mul_assoc, psi_balance hpc (ZA).base]
  have hψu := liftPastDual_liftedVector hpc (ZA).base hu'
  rw [hlp, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one] at hψu
  obtain ⟨-, hQi, -⟩ := isPlace_legs hpc
  have hQh := ((isPlace_facts hpc).2.1 _ ((shoreKindCharts M).strCarrier [false])).2
  have core := chartAnchor_act_unitAnchor M d true c₀ hc₀ TA (chartIncl M xfer roots conj keep positive d hpc)
    (ZA).base.Λ.ψ (ZA).base.Λ.bim.r ρA UA u ((νA : ℂ) / a)
    (psi_balance hpc (ZA).base) ((ZA).base.Λ.psi_cut_right hQh hQi) (fun η => (realisation_comm hR η).2.2.2) hρU hψu hfix
  refine ⟨(νA : ℂ) / a, div_ne_zero hν0 ha0, ?_⟩
  rw [chartAnchor_concatMaps_cutCup, ← chartAnchor_cutCup_read M hpc, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  erw [core]
  rw [Matrix.smul_mul]


theorem chartActStringSecond_anchorRule_of (hpc : IsPlace M bundleSort pc)
    (lxfer : LocalToFine D period M.X hl hr)
    (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc)
    (hre : (shoreKindCharts M).Realisable bundleSort (chartRealStr M xfer roots conj keep positive d hpc ++ [false, true])
      [false, true] (chartActRaw M xfer roots conj keep positive d hpc))
    (κ : ℂ) (hκ : κ ≠ 0)
    (hF0 : chartActRaw M xfer roots conj keep positive d hpc *
        concatMaps (M := M) (sort := bundleSort) (T₂ := [false, true])
          (realUnitPow M bundleSort pc (wordLen (zeroAlgPairBundle M xfer roots conj keep positive d hpc).X.word))
          (junctionAction (shoreKindCharts M) bundleSort [false] [true] pc * cupMap (shoreFamily M) bundleSort) =
        κ • (junctionAction (shoreKindCharts M) bundleSort [false] [true] pc * cupMap (shoreFamily M) bundleSort)) :
    anchorRule (BundleData.first M xfer roots conj keep positive d B)
        (chartRealStr M xfer roots conj keep positive d hpc ++ [false, true]) [false, true]
        (chartActStringSecond M xfer roots conj keep positive d hpc) ∧
      anchorRule (BundleData.first M xfer roots conj keep positive d B) [false, true]
        (chartRealStr M xfer roots conj keep positive d hpc ++ [false, true])
        (chartActStringSecond M xfer roots conj keep positive d hpc)ᴴ := by
  have hM := shoreFamily_mixedLiteral (M := M)
  have hcR := CodeFamily.Carrier.Hom.smul (chartActScale M xfer roots conj keep positive d hpc)
    (chartActString_hom M xfer roots conj keep positive d hpc)
  rw [← chartActRaw_eq_smul] at hcR
  have hact : ActsCommute M bundleSort (chartRealStr M xfer roots conj keep positive d hpc ++ [false, true]) [false, true]
      (chartActRaw M xfer roots conj keep positive d hpc) :=
    chartActRaw_actsCommute M xfer roots conj keep positive d hpc
  have hact₂ := pairHat_actsCommute hM hact hcR
  have hre₂ := pairHat_realisable xfer positive hre
  have hP₂ := pairPlace₂ M hpc
  have hP₁ := pairPlace₁ M hpc
  have hcen := (isPlace_facts hP₂).2.2
  have hRCP := realisableCentralProjection_place M xfer roots conj keep positive hP₂
  set k := wordLen (zeroAlgPairBundle M xfer roots conj keep positive d hpc).X.word with hk
  set p₂ := pairBraid M *ᵥ (shoreFamily M).appendedConst bundleSort bundleSort pc with hp₂
  have hgl₁ : ∀ η, realUnitPow M bundleSort4 p₂ k * listLeft (shoreFamily M) bundleSort4 η =
      adjLeft (shoreFamily M) bundleSort4 η * realUnitPow M bundleSort4 p₂ k := realUnitPow_listLeft _ k
  have hgr₁ : ∀ η, realUnitPow M bundleSort4 p₂ k * listRight (shoreFamily M) bundleSort4 η =
      adjRight (shoreFamily M) bundleSort4 ((shoreKindCharts M).strCarrier (realPow k)) η *
        realUnitPow M bundleSort4 p₂ k := realUnitPow_listRight _ hcen k
  have hgl₂ : ∀ η, secondCup M (pc := pc) * listLeft (shoreFamily M) bundleSort4 η =
      adjLeft (shoreFamily M) bundleSort4 η * secondCup M (pc := pc) := by
    intro η
    rw [secondCup, Matrix.mul_assoc, cupMap, insertVec_adjLeft, ← Matrix.mul_assoc, junctionAction_adjLeft_comm,
      Matrix.mul_assoc]
  have hgr₂ : ∀ η, secondCup M (pc := pc) * listRight (shoreFamily M) bundleSort4 η =
      adjRight (shoreFamily M) bundleSort4 ((shoreKindCharts M).strCarrier [false, true]) η * secondCup M (pc := pc) := by
    intro η
    rw [secondCup, Matrix.mul_assoc, cupMap_listRight, ← Matrix.mul_assoc]
    erw [junctionAction_adjRight_comm [false] [true] _ hcen η]
    rw [Matrix.mul_assoc]
    rfl
  have hgl : ∀ η, secondAnchor M (pc := pc) k * listLeft (shoreFamily M) bundleSort4 η =
      adjLeft (shoreFamily M) bundleSort4 η * secondAnchor M (pc := pc) k :=
    fun η => concatMaps_listLeft _ _ hgl₁ η
  have hgr : ∀ η, secondAnchor M (pc := pc) k * listRight (shoreFamily M) bundleSort4 η =
      adjRight (shoreFamily M) bundleSort4 ((shoreKindCharts M).strCarrier (realPow k ++ [false, true])) η *
        secondAnchor M (pc := pc) k :=
    fun η => concatMaps_listRight _ _ hgr₁ hgl₂ hgr₂ η
  have hPC := Corner.bothSides_placesCups M lxfer xfer roots conj keep positive d hP₁
    (BundleData.first M xfer roots conj keep positive d B)
  have hcupP : LiftPassesUnchanged (BundleData.first M xfer roots conj keep positive d B) [false, true]
      (secondCup M (pc := pc)) :=
    passes_of_relRule _ (hPC.2.1 _ hRCP [false] [true]) hPC.2.2.1
  have hR0 := liftPassage_empty_of_place hP₁ (BundleData.first M xfer roots conj keep positive d B)
  have hL1 := rule_L1_shore xfer conj keep hP₁
    (Corner.finePasses39_bothSides M xfer roots conj keep positive d
      (Corner.pair_hR M xfer roots conj keep positive) (Corner.pair_hC M xfer roots conj keep positive) bundleSort4 hP₁)
    (BundleData.first M xfer roots conj keep positive d B)
  have hU := realUnitPow_passed_holds M xfer roots conj keep positive d lxfer
    (Corner.pair_hR M xfer roots conj keep positive) (Corner.pair_hC M xfer roots conj keep positive) hP₂ hP₁
    (BundleData.first M xfer roots conj keep positive d B) k
  have hp1 := passes_concat _ hL1 hR0 _ _ hgl₁ hgr₁ hgl₂ hU hcupP
  have hval : pairHat bundleSort (chartActRaw M xfer roots conj keep positive d hpc) * secondAnchor M (pc := pc) k =
      κ • secondCup M (pc := pc) := by
    refine eq_of_adjLeft_ones (F := shoreFamily M) (sort := bundleSort4) _ _ (fun η => ?_) (fun η => ?_) ?_
    · rw [Matrix.mul_assoc, hgl, ← Matrix.mul_assoc, (hact₂ η).1, Matrix.mul_assoc]
    · rw [Matrix.smul_mul, hgl₂, Matrix.mul_smul]
    · show _ *ᵥ (fun _ => (1 : ℂ)) = _ *ᵥ (fun _ => (1 : ℂ))
      rw [← Matrix.mulVec_mulVec, secondUnits_ones, Matrix.mulVec_mulVec, pairHat_secondIns, ← Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec (fun _ => (1 : ℂ)) (chartActRaw M xfer roots conj keep positive d hpc), hF0, Matrix.smul_mulVec, Matrix.mulVec_smul,
        ← secondCup_ones, Matrix.smul_mulVec]
  have hne : secondCup M (pc := pc) ≠ 0 := by
    intro h0
    apply cutCup_ones_ne M hpc
    funext ⟨g, y⟩
    have e := congrArg (fun v => v ((shoreFamily M).tupJoin bundleSort bundleSort g g, y))
      (congrArg (· *ᵥ (fun _ => (1 : ℂ))) h0)
    simp only [Matrix.zero_mulVec, Pi.zero_apply] at e
    rw [secondCup_ones, secondIns_mulVec_apply, (shoreFamily M).tupSplit_tupJoin] at e
    exact e
  have hp2 : LiftPassesUnchanged (BundleData.first M xfer roots conj keep positive d B) [false, true]
      (pairHat bundleSort (chartActRaw M xfer roots conj keep positive d hpc) * secondAnchor M (pc := pc) k) := by
    rw [hval]; exact passes_smul _ hcupP κ
  have hne₂ : pairHat bundleSort (chartActRaw M xfer roots conj keep positive d hpc) * secondAnchor M (pc := pc) k ≠ 0 := by
    rw [hval]; exact smul_ne_zero hκ hne
  have L5 := Corner.bothSides_rule_L5 M lxfer xfer roots conj keep positive d hP₁
    (BundleData.first M xfer roots conj keep positive d B) _ [false, true]
    (pairHat bundleSort (chartActRaw M xfer roots conj keep positive d hpc)) (secondAnchor M (pc := pc) k)
    hre₂ hact₂ hgl hgr hne₂ hp1 hp2
  have hS : chartActStringSecond M xfer roots conj keep positive d hpc =
      (chartActScale M xfer roots conj keep positive d hpc)⁻¹ •
        pairHat bundleSort (chartActRaw M xfer roots conj keep positive d hpc) := by
    rw [chartActStringSecond_eq_pairHat M xfer roots conj keep positive d hpc, chartActString, pairHat_const_smul]
  rw [hS, Matrix.conjTranspose_smul]
  exact ⟨anchorRule_smul _ L5.1 _, anchorRule_smul _ L5.2 _⟩

/-- **Lemma 15.71, the lift of every bundle at the first numbers carries the action of `𝖠₀` read at the second
numbers**, and its adjoint: the anchor rule (L5) at the place of the first numbers, anchored at the realised units of
the place at the second numbers beside the cup of the leg cut by that place. -/
theorem chartActStringSecond_anchorRule (hpc : IsPlace M bundleSort pc)
    (lxfer : LocalToFine D period M.X hl hr)
    (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc) :
    anchorRule (BundleData.first M xfer roots conj keep positive d B)
        (chartRealStr M xfer roots conj keep positive d hpc ++ [false, true]) [false, true]
        (chartActStringSecond M xfer roots conj keep positive d hpc) ∧
      anchorRule (BundleData.first M xfer roots conj keep positive d B)
        [false, true] (chartRealStr M xfer roots conj keep positive d hpc ++ [false, true])
        (chartActStringSecond M xfer roots conj keep positive d hpc)ᴴ := by
  obtain ⟨κ, hκ, h⟩ := chartActRaw_unitAnchor M xfer roots conj keep positive d hpc
  exact chartActStringSecond_anchorRule_of M xfer roots conj keep positive d hpc lxfer B
    (chartActRaw_realisable M xfer roots conj keep positive d hpc) κ hκ h


end SymPlGH.Paper.Section15Steps
