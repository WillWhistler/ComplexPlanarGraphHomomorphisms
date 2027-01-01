module

public import SymPlGH.Paper.Section15BundlesLabelsActStringRead

/-!
# Lemma 15.68: the action of the bundles of `J` and `J′` at the realised units

Lemma 15.68 ((5d), the unit acts as the identity), Lemmas 15.46, 15.57, (L2).

The action `f` of the bundle of `J` or `J′` between strings of legs (`pairActString`) carries the product
`𝗎 ⊗_𝒪 c` of the realised units `𝗎 = 𝗎_c ⊗_𝒪 ⋯ ⊗_𝒪 𝗎_c` with the cup `c = r(p_c) cup` of `Vᵛ V` cut at the place to a
nonzero multiple of `c` (`pairActString_unitAnchor`): the realisation carries the lifted unit `u` to a positive
multiple of `𝗎` cut by its range, so `ρ^* 𝗎 = (ν / a) u`; the lift carried past `Vᵛ` reads `u ⊗ 1` as the unit
vector beside the cut of `H`, and the unit of the pairs acts as the identity.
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
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces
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

local notation "G" => CodeFamily.Tup (shoreFamily M) bundleSort

/-- The insertion of the unit vector of `W` beside `𝒪 ⊗ Vᵛ`. -/
abbrev onesW (b : Bool) : Matrix ((G × strType q [false]) × stringWire d (pairWord b)) (G × strType q [false]) ℂ :=
  Matrix.of fun p h => if p.1 = h then (1 : ℂ) else 0

/-- **The unit vector of `W` acts on `Vᵛ V` as the identity**: `Σ_w ŵ₁ ⊗ ŵ₂ = 1`. -/
theorem hatPair_onesW (b : Bool) :
    hatPair M d b * (onesW M d b ⊗ₖ (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) = 1 := by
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
  simp only [hatPair, onesW, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one,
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
theorem balance_point_right {A Z Z₂ : Type} [Fintype A] [DecidableEq A] [Fintype Z] [Fintype Z₂]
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
abbrev placeCutCup : Matrix (G × strType q [false, true]) G ℂ :=
  (junctionAction (shoreKindCharts M) bundleSort [false] [true] pc :
    Matrix (G × strType q [false, true]) (G × strType q [false, true]) ℂ) * cupMap (shoreFamily M) bundleSort

/-- **The cup of `Vᵛ V` cut at the place**, entrywise: `(r(p_c) cup)((g, x, m), η) = Q_H((g, x), (η, m))`. -/
theorem junctionCup_apply (g η : G) (x m : Fin q) :
    (placeCutCup M (pc := pc)) (g, (x, (m, ()))) η =
      legHs (shoreKindCharts M) bundleSort pc (g, (x, ())) (η, (m, ())) := by
  unfold placeCutCup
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
theorem strConcat_legMs {Z Z₂ : Type} [Fintype Z] [Fintype Z₂] (X : Matrix (G × strType q [false]) Z ℂ)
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

theorem sum_strType_letter (b : Bool) (f : strType q [b] → ℂ) : ∑ t, f t = ∑ a : Fin q, f (a, ()) :=
  Fintype.sum_equiv (⟨fun t => t.1, fun a => (a, ()), fun _ => rfl, fun _ => rfl⟩ : strType q [b] ≃ Fin q) _ _
    (fun _ => rfl)

theorem strType_one_eq (b : Bool) (a a' : Fin q) : (((a, ()) : strType q [b]) = (a', ())) = (a = a') :=
  propext ⟨fun h => congrArg (fun t : strType q [b] => t.1) h, fun h => h ▸ rfl⟩

/-- The insertion of the unit of `𝒪` beside a string. -/
local notation "uIns" T => unitIns (F := shoreFamily M) bundleSort (strType q T)

/-- The cup vector of `Vᵛ V`, read on `Vᵛ ⊗ V`. -/
abbrev anchorCupCol : Matrix (strType q [false] × strType q [true]) Unit ℂ :=
  Matrix.of fun r _ => if r.1.1 = r.2.1 then (1 : ℂ) else 0

/-- The cup of `Vᵛ V` beside `𝒪`, read on `(𝒪 ⊗ Vᵛ) ⊗ V`. -/
abbrev anchorCupRead : Matrix ((G × strType q [false]) × strType q [true]) G ℂ :=
  Matrix.of fun r η => if r.1.1 = η ∧ r.1.2.1 = r.2.1 then (1 : ℂ) else 0

/-- **The cut cup at the unit of `𝒪`** is the concatenation of `𝟙 ⊗ ēₓ` and `p_c ⊗ eₓ`. -/
theorem cutCup_ones :
    (Matrix.of fun c (_ : Unit) => (placeCutCup M (pc := pc) *ᵥ (shoreFamily M).frameUnit bundleSort) c) =
      strConcat (shoreKindCharts M) bundleSort [false] [true] *
        ((uIns [false]) ⊗ₖ (legMs (q := q) bundleSort pc * (uIns [true]))) * anchorCupCol (q := q) := by
  rw [strConcat_legMs M, strConcat_mul_kron_unitIns]
  ext ⟨g, x, m, ⟨⟩⟩ ⟨⟩
  simp only [Matrix.of_apply, Matrix.mulVec, dotProduct, CodeFamily.frameUnit, mul_one, junctionCup_apply]
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.of_apply, sum_strType_letter, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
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
theorem cutCup_read (hpc : IsPlace M bundleSort pc) :
    strConcat (shoreKindCharts M) bundleSort [false] [true] *
        (legHs (shoreKindCharts M) bundleSort pc ⊗ₖ (legMs (q := q) bundleSort pc * (uIns [true]))) *
        anchorCupRead (M := M) (q := q) = placeCutCup M (pc := pc) := by
  have hQ := (isPlace_legs hpc).2.1
  rw [strConcat_legMs M, hQ, strConcat_mul_kron_unitIns]
  ext ⟨g, x, m, ⟨⟩⟩ η
  rw [junctionCup_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.of_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Fintype.sum_prod_type]
  simp only [ite_and, mul_ite, mul_one, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  refine (Fintype.sum_eq_single ((m, ()) : strType q [false]) (fun t ht => by
    obtain ⟨a, ⟨⟩⟩ := t
    exact if_neg (fun (h : a = m) => ht (h ▸ rfl)))).trans ?_
  exact if_pos rfl

theorem submatrix_equiv_mul_left {A B B' E : Type} [Fintype B] [Fintype B'] (N : Matrix A B ℂ) (e : B' ≃ B)
    (W : Matrix B' E ℂ) : N.submatrix id e * W = N * W.submatrix e.symm id := by
  ext a c
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id]
  exact Fintype.sum_equiv e _ _ (fun x => by rw [Equiv.symm_apply_apply])

/-- The product over `𝒪` of a map and the cut cup, reassociated. -/
theorem kron_cupCol_reassoc (T : List Bool) (U : Matrix (G × strType q T) G ℂ) :
    ((U ⊗ₖ (((uIns [false]) ⊗ₖ (legMs (q := q) bundleSort pc * (uIns [true]))) * anchorCupCol (q := q))) *
        (Matrix.of fun (p : G × Unit) (η : G) => if p.1 = η then (1 : ℂ) else 0)).submatrix
        (Equiv.prodAssoc (G × strType q T) (G × strType q [false]) (G × strType q [true])).symm.symm id =
      ((U ⊗ₖ (uIns [false])) ⊗ₖ (legMs (q := q) bundleSort pc * (uIns [true]))) * anchorCupRead (M := M) (q := q) := by
  ext ⟨⟨a, h⟩, m⟩ η
  simp only [Matrix.submatrix_apply, id, Equiv.symm_symm, Equiv.prodAssoc_apply, Matrix.mul_apply,
    Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Matrix.of_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, ite_and, Fintype.sum_unique]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.mul_sum, mul_ite, mul_zero, mul_assoc]

/-- **The product over `𝒪` of a map with the cut cup**, `g ⊗_𝒪 r(p_c) cup`, is the concatenation onto `T Vᵛ V` of
`ε_{T,Vᵛ} (g ⊗ 𝟙)` and the unit of `V` at the place, read on the cup. -/
theorem concatMaps_cutCup (T : List Bool) (U : Matrix (G × strType q T) G ℂ) :
    concatMaps (M := M) (sort := bundleSort) U (placeCutCup M (pc := pc)) =
      strConcatTo (shoreKindCharts M) bundleSort (T ++ [false]) [true] (T ++ [false, true]) (by simp) *
        ((strConcat (shoreKindCharts M) bundleSort T [false] * (U ⊗ₖ (uIns [false]))) ⊗ₖ
          (legMs (q := q) bundleSort pc * (uIns [true]))) * anchorCupRead (M := M) (q := q) := by
  rw [concatMaps_eq, cutCup_ones]
  have h1 : U ⊗ₖ (strConcat (shoreKindCharts M) bundleSort [false] [true] *
        ((uIns [false]) ⊗ₖ (legMs (q := q) bundleSort pc * (uIns [true]))) * anchorCupCol (q := q)) =
      ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ strConcat (shoreKindCharts M) bundleSort [false] [true]) *
        (U ⊗ₖ (((uIns [false]) ⊗ₖ (legMs (q := q) bundleSort pc * (uIns [true]))) * anchorCupCol (q := q))) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_assoc]
  have hA := strConcatTo_assoc' (M := M) (sort := bundleSort) T [false] [true] [false, true] (T ++ [false])
    (T ++ [false, true]) rfl rfl rfl (by simp)
  rw [h1, Matrix.mul_assoc _ _ (Matrix.of fun (p : G × Unit) (η : G) => if p.1 = η then (1 : ℂ) else 0),
    ← Matrix.mul_assoc (strConcat (shoreKindCharts M) bundleSort T [false, true])]
  erw [hA]
  rw [submatrix_equiv_mul_left, kron_cupCol_reassoc]
  simp only [Matrix.mul_assoc]
  congr 1
  rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

/-- **The lifts of vectors are linear**: if `u` lifts `v`, then `t u` lifts `t v`. -/
theorem isLiftedVector_smul {Xo : Type} [Fintype Xo] [DecidableEq Xo]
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
theorem incl_vecIns {b : Bool} {Xo : Type} [Fintype Xo] [DecidableEq Xo] (ι : Matrix (stringWire d (pairWord b)) Xo ℂ)
    (hfix : (ι * ιᴴ) *ᵥ (fun _ => (1 : ℂ)) = fun _ => 1) :
    ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ ι) *
        (Matrix.of fun (p : (G × strType q [false]) × Xo) (h : G × strType q [false]) =>
          (if p.1 = h then (1 : ℂ) else 0) * (ιᴴ *ᵥ fun _ => (1 : ℂ)) p.2) = onesW M d b := by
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
theorem act_unitAnchor (b : Bool) (c₀ : G) (hc₀ : pc = Pi.single c₀ 1) (T : List Bool) {L Xo : Type}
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
  have hbal := balance_point_right M (adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier (T ++ [false])))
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
  have hA : pairActLegs M d b * ((onesW M d b * legHs (shoreKindCharts M) bundleSort pc) ⊗ₖ
      (legMs (q := q) bundleSort pc * (uIns [true]))) =
      strConcat (shoreKindCharts M) bundleSort [false] [true] *
        (legHs (shoreKindCharts M) bundleSort pc ⊗ₖ (legMs (q := q) bundleSort pc * (uIns [true]))) := by
    have e : (onesW M d b * legHs (shoreKindCharts M) bundleSort pc) ⊗ₖ (legMs (q := q) bundleSort pc * (uIns [true])) =
        (onesW M d b ⊗ₖ (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) *
          (legHs (shoreKindCharts M) bundleSort pc ⊗ₖ (legMs (q := q) bundleSort pc * (uIns [true]))) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
    rw [e, pairActLegs, Matrix.mul_assoc, ← Matrix.mul_assoc (hatPair M d b), hatPair_onesW, Matrix.one_mul]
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
    _ = pairActLegs M d b * ((t • (onesW M d b * legHs (shoreKindCharts M) bundleSort pc)) ⊗ₖ
          (legMs (q := q) bundleSort pc * (uIns [true]))) := by
        rw [← Matrix.mul_assoc (strConcat (shoreKindCharts M) bundleSort T [false])ᴴ, hadj, Matrix.mul_assoc,
          ← Matrix.mul_assoc (strConcat (shoreKindCharts M) bundleSort T [false])ᴴ, hε1, inner, hψu, Matrix.mul_smul,
          ← Matrix.mul_assoc, incl_vecIns M d incl hfix]
    _ = _ := by rw [Matrix.smul_kronecker, Matrix.mul_smul, hA]

set_option quotPrecheck false in
set_option hygiene false in
local notation "ρJ" => pairReal M xfer roots conj keep positive d hpc b
set_option quotPrecheck false in
set_option hygiene false in
local notation "νJ" => placeScale pair (pairLoopsBundle M xfer roots conj keep positive d hpc b).X.word
set_option quotPrecheck false in
set_option hygiene false in
local notation "TJ" => pairRealStr M xfer roots conj keep positive d hpc b
set_option quotPrecheck false in
set_option hygiene false in
local notation "QH" => legHs (shoreKindCharts M) bundleSort pc
set_option quotPrecheck false in
set_option hygiene false in
local notation "UJ" => realUnitPow M bundleSort pc (wordLen (pairLoopsBundle M xfer roots conj keep positive d hpc b).X.word)

/-- **Lemma 15.68, the unit at the anchor: the action of the bundle of `J` (`b = true`) or `J′` (`b = false`)
between strings of legs carries the product `𝗎 ⊗_𝒪 r(p_c) cup` of the realised units with the cut cup to a nonzero
multiple of the cut cup.** -/
theorem pairActString_unitAnchor (hpc : IsPlace M bundleSort pc) (b : Bool) :
    ∃ κ : ℂ, κ ≠ 0 ∧ pairActString M xfer roots conj keep positive d hpc b *
      concatMaps (M := M) (sort := bundleSort)
        (realUnitPow M bundleSort pc (wordLen (pairLoopsBundle M xfer roots conj keep positive d hpc b).X.word))
        (placeCutCup M (pc := pc)) = κ • placeCutCup M (pc := pc) := by
  have hM := shoreFamily_mixedLiteral (M := M)
  obtain ⟨c₀, hc₀⟩ := place_eq_single M hpc
  set B := pairLoopsBundle M xfer roots conj keep positive d hpc b with hB
  set W := pairLoopsWithProduct M xfer roots conj keep positive d hpc b with hW
  set s : ℂ := (((Real.sqrt (pairLoopsScale M xfer roots conj keep positive d hpc b) : ℝ) : ℂ)) with hs
  have hs0 : s ≠ 0 := pairLoopsScale_sqrt_ne M xfer roots conj keep positive d hpc b
  have hR := pairReal_isRealisation M xfer roots conj keep positive d hpc b
  have hRp := Corner.stringPass_capConcat M (transfer_finitePowerRays M xfer roots conj keep positive 0 0)
  have hCp := Corner.colCut_capConcat_place M xfer roots conj keep positive
  have hUR := (Corner.bundle_strings M xfer roots conj keep positive d hRp hCp hpc B.base).1
  have hU0 := (unitBundle_liftedUnit_exists M xfer roots conj keep positive d hpc).choose_spec
  have hv := liftedVector_of_lift W.hfl hU0
  have hvx : ∀ x, (W.u *ᵥ ((unitBundle M xfer roots conj keep positive d hpc).X.inclᴴ *ᵥ fun _ => (1 : ℂ))) x =
      s * pairsUnit₀ d b B.X.incl x () := fun x => by
    show ((s • pairsUnit₀ d b B.X.incl) *ᵥ ((1 : Matrix (stringWire d []) (stringWire d []) ℂ)ᴴ *ᵥ
      fun _ => (1 : ℂ))) x = _
    have h1 : (1 : Matrix (stringWire d []) (stringWire d []) ℂ) default PUnit.unit = 1 := Matrix.one_apply_eq _
    simp [Matrix.mulVec, dotProduct, pairsUnit₀, h1]
  have hv' : IsLiftedVector B.base (B.X.inclᴴ *ᵥ fun _ => (1 : ℂ))
      (s⁻¹ • (W.fl * (unitBundle_liftedUnit_exists M xfer roots conj keep positive d hpc).choose)) := by
    have h2 := isLiftedVector_smul M B.base hv s⁻¹
    have e : s⁻¹ • (W.u *ᵥ ((unitBundle M xfer roots conj keep positive d hpc).X.inclᴴ *ᵥ fun _ => (1 : ℂ))) =
        B.X.inclᴴ *ᵥ fun _ => (1 : ℂ) := by
      funext x
      rw [Pi.smul_apply, hvx x, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hs0, one_mul]
      simp only [pairsUnit₀, Matrix.mul_apply, Matrix.mulVec, dotProduct, pairOnes, Matrix.of_apply, mul_one,
        Matrix.conjTranspose_apply]
      exact Fintype.sum_equiv (Equiv.refl _) _ _ (fun _ => rfl)
    rwa [e] at h2
  obtain ⟨u, hu'⟩ : ∃ u : Matrix (pairLoopsBundle M xfer roots conj keep positive d hpc b).L G ℂ, IsLiftedVector B.base (B.X.inclᴴ *ᵥ fun _ => (1 : ℂ)) u := ⟨_, hv'⟩
  obtain ⟨a, ha, hρu⟩ := hUR.2 u hu'
  change ρJ * u = (a : ℂ) • ((((νJ : ℂ)⁻¹) • (ρJ * ρJᴴ)) * UJ) at hρu
  have hρρ : ρJᴴ * ρJ = (νJ : ℂ) • 1 := hR.2.1
  have hν0 : (νJ : ℂ) ≠ 0 := by exact_mod_cast hR.1.ne'
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hρU : ρJᴴ * UJ = ((νJ : ℂ) / a) • u := by
    have e1 := congrArg (fun Z => ρJᴴ * Z) hρu
    simp only [← Matrix.mul_assoc, hρρ, Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul] at e1
    simp only [smul_smul, inv_mul_cancel₀ hν0, mul_one] at e1
    change (νJ : ℂ) • u = (a : ℂ) • (ρJᴴ * UJ) at e1
    calc ρJᴴ * UJ = (a : ℂ)⁻¹ • ((a : ℂ) • (ρJᴴ * UJ)) := by rw [smul_smul, inv_mul_cancel₀ ha0, one_smul]
      _ = (a : ℂ)⁻¹ • ((νJ : ℂ) • u) := by rw [← e1]
      _ = _ := by rw [smul_smul, div_eq_mul_inv, mul_comm]
  have hfix : (B.X.incl * B.X.inclᴴ) *ᵥ (fun _ => (1 : ℂ)) = fun _ => 1 := by
    rw [pairLoopsRange_range xfer conj keep b]
    exact (pairLoopsProj_spec d b).2.2.2.2
  have hlp : liftPastDual B.base = B.base.Λ.ψ *
      ((1 : Matrix B.base.Λ.L B.base.Λ.L ℂ) ⊗ₖ (uIns [false])) := by
    unfold liftPastDual
    rw [freeR_eq_freeRA hM, freeRA, ← Matrix.mul_assoc, psi_balance hpc B.base]
  have hψu := liftPastDual_liftedVector hpc B.base hu'
  rw [hlp, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one] at hψu
  obtain ⟨-, hQi, -⟩ := isPlace_legs hpc
  have hQh := ((isPlace_facts hpc).2.1 _ ((shoreKindCharts M).strCarrier [false])).2
  have core := act_unitAnchor M d b c₀ hc₀ TJ B.X.incl B.base.Λ.ψ B.base.Λ.bim.r ρJ UJ u ((νJ : ℂ) / a)
    (psi_balance hpc B.base) (B.base.Λ.psi_cut_right hQh hQi) (fun η => (realisation_comm hR η).2.2.2) hρU hψu hfix
  refine ⟨(s * a)⁻¹, inv_ne_zero (mul_ne_zero hs0 ha0), ?_⟩
  rw [concatMaps_cutCup, ← cutCup_read M hpc]
  unfold pairActString
  rw [Matrix.smul_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  erw [core]
  rw [Matrix.smul_mul, smul_smul]
  congr 1
  field_simp
  exact div_self hs0

end SymPlGH.Paper.Section15Steps
