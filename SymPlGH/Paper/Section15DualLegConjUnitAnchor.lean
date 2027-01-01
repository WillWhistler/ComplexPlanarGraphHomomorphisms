module

public import SymPlGH.Paper.Section15DualLegConjAnchor
public import SymPlGH.Paper.Section15DualLegLiftedUnitV
public import SymPlGH.Paper.Section15BundlesLabelsActStringAnchor
public import SymPlGH.Paper.Section15SecondWireConjStringRealisable

/-!
# Lemma 15.68 for `J′ = J̄`: the action on `V Vᵛ` at the realised units

Lemma 15.68 ((5d), the unit acts as the identity), Lemmas 15.46, 15.57, (L2), (L3).

The action `f′` of a bundle through the conjugate hats between strings of legs (`secondActRawConj`) carries the product
`𝗎 ⊗_𝒪 c` of the realised units with the cup `c = r(p_c) cup′` of `V Vᵛ` cut at the place to a nonzero multiple of `c`
(`secondActRawConj_unitAnchor`): the realisation carries the lifted unit `u` to a positive multiple of `𝗎` cut by its
range, so `ρ^* 𝗎 = (ν / a) u`; the lift carried past `V` reads `u ⊗ 𝟙` as `ι^* 𝟙` beside the cut of `𝒪 ⊗ V`
(`psiV_liftedVector`), and the unit of the pairs acts as the identity through the conjugate hats
(`conjHatPair_onesW`).

* `cutCupTF_ones`, `concatMaps_cutCupTF`, `cutCupTF_read`: the cut cup of `V Vᵛ` and its product with a map over `𝒪`;
* `conjAct_unitAnchor`: the computation at the units, for any padding of the kind of `Ψ′`.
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

section Cup

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {pc : (shoreFamily M).Tup bundleSort → ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) bundleSort

/-- The insertion of the unit of `𝒪` beside a string. -/
local notation "uIns" T => unitIns (F := shoreFamily M) bundleSort (strType q T)

/-- The concatenation of `V` and `Vᵛ` beside the cut of `Vᵛ` at the place is that beside the cut of `V`:
`ε (X ⊗ l(p_c) Y) = ε (r(p_c) X ⊗ Y)`. -/
theorem strConcatTF_adjLeft {Z Z₂ : Type} [Fintype Z] [Fintype Z₂] (X : Matrix (G × strType q [true]) Z ℂ)
    (Y : Matrix (G × strType q [false]) Z₂ ℂ) :
    strConcat (shoreKindCharts M) bundleSort [true] [false] *
        (X ⊗ₖ (adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort pc * Y)) =
      strConcat (shoreKindCharts M) bundleSort [true] [false] *
        ((adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]) pc * X) ⊗ₖ Y) := by
  have e1 : X ⊗ₖ (adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort pc * Y) =
      ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ
        adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort pc) * (X ⊗ₖ Y) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have e2 : (adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]) pc * X) ⊗ₖ Y =
      (adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]) pc ⊗ₖ
        (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) * (X ⊗ₖ Y) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [e1, e2, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  exact congrArg (· * (X ⊗ₖ Y)) (strConcat_balance (K := shoreKindCharts M) (sort := bundleSort) [true] [false] pc)

/-- The cup vector of `V Vᵛ`, read on `V ⊗ Vᵛ`. -/
abbrev anchorCupColTF : Matrix (strType q [true] × strType q [false]) Unit ℂ :=
  Matrix.of fun r _ => if r.1.1 = r.2.1 then (1 : ℂ) else 0

/-- The cup of `V Vᵛ` beside `𝒪`, read on `(𝒪 ⊗ V) ⊗ Vᵛ`. -/
abbrev anchorCupReadTF : Matrix ((G × strType q [true]) × strType q [false]) G ℂ :=
  Matrix.of fun r η => if r.1.1 = η ∧ r.1.2.1 = r.2.1 then (1 : ℂ) else 0

/-- **The cut cup of `V Vᵛ` at the unit of `𝒪`** is the concatenation of `𝟙 ⊗ eₓ` and `p_c ⊗ ēₓ`. -/
theorem cutCupTF_ones :
    (Matrix.of fun c (_ : Unit) => ((junctionAction (shoreKindCharts M) bundleSort [true] [false] pc *
        cupMap' (shoreFamily M) bundleSort) *ᵥ (shoreFamily M).frameUnit bundleSort) c) =
      strConcat (shoreKindCharts M) bundleSort [true] [false] *
        ((uIns [true]) ⊗ₖ (adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort pc * (uIns [false]))) *
        anchorCupColTF (q := q) := by
  rw [strConcatTF_adjLeft M, strConcat_mul_kron_unitIns]
  ext ⟨g, x, m, ⟨⟩⟩ ⟨⟩
  have hu : (shoreFamily M).frameUnit bundleSort = fun _ => (1 : ℂ) := rfl
  simp only [Matrix.of_apply, hu]
  rw [cutCupTF_ones_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.of_apply, sum_strType_letter, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]
  rw [Finset.sum_eq_single m (fun a _ ha => if_neg (fun h => ha (congrArg (fun t : strType q [false] => t.1) h).symm))
    (by simp)]
  split_ifs with h
  · simp only [Matrix.mul_apply, Fintype.sum_prod_type, unitIns, Matrix.of_apply, mul_ite, mul_one, mul_zero]
    refine Finset.sum_congr rfl fun g' _ => ?_
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rfl
  · exact absurd rfl h

/-- **The concatenation of `r(p_c)` on `V` and the unit of `Vᵛ` at the place, read on the cup**, is the cut cup. -/
theorem cutCupTF_read (hpc : IsPlace M bundleSort pc) :
    strConcat (shoreKindCharts M) bundleSort [true] [false] *
        (adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]) pc ⊗ₖ
          (adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort pc * (uIns [false]))) *
        anchorCupReadTF (M := M) (q := q) =
      junctionAction (shoreKindCharts M) bundleSort [true] [false] pc * cupMap' (shoreFamily M) bundleSort := by
  have hQ := ((isPlace_facts hpc).2.1 _ ((shoreKindCharts M).strCarrier [true])).1
  rw [strConcatTF_adjLeft M, hQ, strConcat_mul_kron_unitIns]
  ext ⟨g, x, m, ⟨⟩⟩ η
  have hJ : ((junctionAction (shoreKindCharts M) bundleSort [true] [false] pc * cupMap' (shoreFamily M) bundleSort :
      Matrix (G × strType q [true, false]) G ℂ)) (g, (x, (m, ()))) η =
      adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]) pc (g, (x, ())) (η, (m, ())) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single η (fun g' _ hg => Finset.sum_eq_zero fun t _ => by
      simp [cupMap', insertVec, hg]) (by simp)]
    have hs : ∀ t : strType q [true, false], strSplit (F := shoreFamily M) (q := q) bundleSort [true] [false] (η, t) =
        ((η, (t.1, ())), (t.2.1, ())) := fun t => rfl
    have hs0 : strSplit (F := shoreFamily M) (q := q) bundleSort [true] [false] (g, (x, (m, ()))) =
        ((g, (x, ())), (m, ())) := rfl
    simp only [junctionAction, Matrix.submatrix_apply, hs, hs0, cupMap', insertVec, legCupVec, Matrix.of_apply,
      Matrix.kroneckerMap_apply, ite_true]
    let e : Fin q × Fin q ≃ strType q ([true] ++ [false]) :=
      ⟨fun a => (a.1, (a.2, ())), fun t => (t.1, t.2.1), fun _ => rfl, fun _ => rfl⟩
    rw [← e.sum_comp, Fintype.sum_prod_type]
    have hp : ∀ a b : Fin q, (((a, ()) : strType q [false]) = (b, ())) = (a = b) := fun a b =>
      propext ⟨fun h => congrArg (fun t : strType q [false] => t.1) h, fun h => h ▸ rfl⟩
    simp only [e, Equiv.coe_fn_mk, Matrix.one_apply, hp, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, one_mul]
    simp
  rw [hJ, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.of_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Fintype.sum_prod_type]
  simp only [ite_and, mul_ite, mul_one, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  refine (Fintype.sum_eq_single ((m, ()) : strType q [false]) (fun t ht => by
    obtain ⟨a, ⟨⟩⟩ := t
    exact if_neg (fun (h : a = m) => ht (h ▸ rfl)))).trans ?_
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, unitIns, Matrix.of_apply, mul_ite, mul_one, mul_zero]
  exact if_pos rfl

/-- The product over `𝒪` of a map and the cut cup of `V Vᵛ`, reassociated. -/
theorem kron_cupColTF_reassoc (T : List Bool) (U : Matrix (G × strType q T) G ℂ) :
    ((U ⊗ₖ (((uIns [true]) ⊗ₖ (adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort pc * (uIns [false]))) *
        anchorCupColTF (q := q))) *
        (Matrix.of fun (p : G × Unit) (η : G) => if p.1 = η then (1 : ℂ) else 0)).submatrix
        (Equiv.prodAssoc (G × strType q T) (G × strType q [true]) (G × strType q [false])).symm.symm id =
      ((U ⊗ₖ (uIns [true])) ⊗ₖ (adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort pc * (uIns [false]))) *
        anchorCupReadTF (M := M) (q := q) := by
  ext ⟨⟨a, h⟩, m⟩ η
  simp only [Matrix.submatrix_apply, id, Equiv.symm_symm, Equiv.prodAssoc_apply, Matrix.mul_apply,
    Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Matrix.of_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, ite_and, Fintype.sum_unique]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.mul_sum, mul_ite, mul_zero, mul_assoc]

/-- **The product over `𝒪` of a map with the cut cup of `V Vᵛ`**, `g ⊗_𝒪 r(p_c) cup′`, is the concatenation onto
`T V Vᵛ` of `ε_{T,V} (g ⊗ 𝟙)` and the unit of `Vᵛ` at the place, read on the cup. -/
theorem concatMaps_cutCupTF (T : List Bool) (U : Matrix (G × strType q T) G ℂ) :
    concatMaps (M := M) (sort := bundleSort) U
        (junctionAction (shoreKindCharts M) bundleSort [true] [false] pc * cupMap' (shoreFamily M) bundleSort) =
      strConcatTo (shoreKindCharts M) bundleSort (T ++ [true]) [false] (T ++ [true, false]) (by simp) *
        ((strConcat (shoreKindCharts M) bundleSort T [true] * (U ⊗ₖ (uIns [true]))) ⊗ₖ
          (adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort pc * (uIns [false]))) *
        anchorCupReadTF (M := M) (q := q) := by
  rw [concatMaps_eq]
  erw [cutCupTF_ones M]
  have h1 : U ⊗ₖ (strConcat (shoreKindCharts M) bundleSort [true] [false] *
        ((uIns [true]) ⊗ₖ (adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort pc * (uIns [false]))) *
        anchorCupColTF (q := q)) =
      ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ strConcat (shoreKindCharts M) bundleSort [true] [false]) *
        (U ⊗ₖ (((uIns [true]) ⊗ₖ (adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort pc * (uIns [false]))) *
          anchorCupColTF (q := q))) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_assoc]
  have hA := strConcatTo_assoc' (M := M) (sort := bundleSort) T [true] [false] [true, false] (T ++ [true])
    (T ++ [true, false]) rfl rfl rfl (by simp)
  rw [h1, Matrix.mul_assoc _ _ (Matrix.of fun (p : G × Unit) (η : G) => if p.1 = η then (1 : ℂ) else 0),
    ← Matrix.mul_assoc (strConcat (shoreKindCharts M) bundleSort T [true, false])]
  erw [hA]
  rw [submatrix_equiv_mul_left, kron_cupColTF_reassoc]
  simp only [Matrix.mul_assoc]
  congr 1
  rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

end Cup

section Core

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  (d : FineCodeData M.X S.charts.right S.charts.left)
  {pc : (shoreFamily M).Tup bundleSort → ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) bundleSort

local notation "uIns" T => unitIns (F := shoreFamily M) bundleSort (strType q T)

/-- The insertion of the unit vector of `𝖢 𝖢` beside `𝒪 ⊗ V`. -/
abbrev onesWV (b : Bool) : Matrix ((G × strType q [true]) × stringWire d (pairWord b)) (G × strType q [true]) ℂ :=
  Matrix.of fun p h => if p.1 = h then (1 : ℂ) else 0

/-- **The unit vector of `𝖢 𝖢` acts on `V Vᵛ` as the identity through the conjugate hats**: `Σ_w ŵ̄₁ᵀ ⊗ ŵ̄₂ = 1`. -/
theorem conjHatPair_onesW (b : Bool) :
    conjHatPair M d b * (onesWV M d b ⊗ₖ (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) = 1 := by
  have hs : ∀ (r c : Fin q), ∑ w, star (loopHat d b w r c) = if r = c then 1 else 0 := fun r c => by
    rw [← star_sum, ← Matrix.sum_apply, sum_loopHat, Matrix.one_apply]
    split_ifs <;> simp
  have hw : ∀ (c o o' m : Fin q), ∑ w : stringWire d (pairWord b),
      star (loopHat d b (pairSplit d b w).1 c o) * star (loopHat d b (pairSplit d b w).2 o' m) =
        (if c = o then 1 else 0) * (if o' = m then 1 else 0) := by
    intro c o o' m
    rw [pairWord_sum d b]
    simp only [Equiv.apply_symm_apply, ← Finset.sum_mul, ← Finset.mul_sum, hs]
  ext ⟨⟨g, c, ⟨⟩⟩, ⟨g', m, ⟨⟩⟩⟩ ⟨⟨g₁, c₁, ⟨⟩⟩, ⟨g₂, m₂, ⟨⟩⟩⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [conjHatPair, onesWV, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one,
    mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_eq_single ((g₁, (c₁, ())) : G × strType q [true])
    (fun x _ hx => Finset.sum_eq_zero fun _ _ => if_neg hx) (by simp)]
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
          rw [if_neg]; exact fun h => h4 (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).1
      · simp only [h3, ite_false, zero_mul]
        rw [if_neg]; exact fun h => h3 (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).1).2).1.symm
    · simp [h2]
  · simp [h1]

/-- At a point of `𝒪`, the product over `𝒪` with `𝒪 ⊗ Vᵛ` cut at the point: `B (X ⊗ l(e_c) Y) = r(e_c) X ⊗ l(e_c) Y`. -/
theorem balance_point_rightF {A Z Z₂ : Type} [Fintype A] [DecidableEq A] [Fintype Z] [Fintype Z₂]
    (r : (G → ℂ) → Matrix A A ℂ) (c₀ : G) (η : G → ℂ) (hη : η = Pi.single c₀ 1) (X : Matrix A Z ℂ)
    (Y : Matrix (G × strType q [false]) Z₂ ℂ) :
    balanceWith bundleSort r (adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort) *
        (X ⊗ₖ (adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort η * Y)) =
      (r η * X) ⊗ₖ (adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort η * Y) := by
  subst hη
  have hM := shoreFamily_mixedLiteral (M := M)
  have hl := isLeftActionOf_adjLeft (F := shoreFamily M) (sort := bundleSort) (Y := strType q [false])
  rw [balanceWith_bundle hM, Matrix.sum_mul, Finset.sum_eq_single c₀]
  · rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_assoc, leftAct_single_mul hM hl c₀ c₀, if_pos rfl]
  · intro g _ hg
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_assoc, leftAct_single_mul hM hl g c₀, if_neg hg, Matrix.zero_mul,
      Matrix.kronecker_zero]
  · simp

/-- **The inclusion reads the vector `v` beside `𝒪 ⊗ V` as the unit vector of `𝖢 𝖢`**, when `ι v = 𝟙`. -/
theorem incl_vecInsV {b : Bool} {Xo : Type} [Fintype Xo] [DecidableEq Xo] (ι : Matrix (stringWire d (pairWord b)) Xo ℂ)
    (v : Xo → ℂ) (hιv : ι *ᵥ v = fun _ => 1) :
    ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ ι) *
        (Matrix.of fun (p : (G × strType q [true]) × Xo) (h : G × strType q [true]) =>
          (if p.1 = h then (1 : ℂ) else 0) * v p.2) = onesWV M d b := by
  ext ⟨h, w⟩ h'
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_ite, mul_zero]
  have hv : ∑ x, ι w x * v x = 1 := congrFun hιv w
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hv]

/-- **The action through the conjugate hats between strings of legs at the realised units** (proof of Lemma 15.68 for
`J′`): for `Ψ′ = (1 ⊗ ι) ψ′ (ρ^* ⊗ 1)` with `ψ′` absorbing the product over `𝒪` and reading only `M′`, `ρ` intertwining
the right actions, `ρ^* U = t u`, `ψ′ (u ⊗ 𝟙) = (1 ⊗ v) r(p_c)` and `ι v = 𝟙`, the action carries
`ε_{T V, Vᵛ} (ε_{T, V} (U ⊗ 𝟙) ⊗ l(p_c) 𝟙)` to `t ε_{V, Vᵛ} (r(p_c) ⊗ l(p_c) 𝟙)`. -/
theorem conjAct_unitAnchor (b : Bool) (c₀ : G) (hc₀ : pc = Pi.single c₀ 1) (T : List Bool) {L Xo : Type}
    [Fintype L] [DecidableEq L] [Fintype Xo] [DecidableEq Xo]
    (incl : Matrix (stringWire d (pairWord b)) Xo ℂ)
    (ψ : Matrix ((G × strType q [true]) × Xo) (L × (G × strType q [true])) ℂ)
    (r : (G → ℂ) → Matrix L L ℂ) (ρ : Matrix (G × strType q T) L ℂ) (U : Matrix (G × strType q T) G ℂ)
    (u : Matrix L G ℂ) (t : ℂ) (v : Xo → ℂ)
    (hψB : ψ * balanceWith bundleSort r (adjLeft (Y := strType q [true]) (shoreFamily M) bundleSort) = ψ)
    (hψc : ψ * ((1 : Matrix L L ℂ) ⊗ₖ
      adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]) pc) = ψ)
    (hρr : ∀ η, ρᴴ * adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier T) η = r η * ρᴴ)
    (hρU : ρᴴ * U = t • u)
    (hψu : ψ * (u ⊗ₖ (uIns [true])) =
      (Matrix.of fun (p : (G × strType q [true]) × Xo) (h : G × strType q [true]) =>
        (if p.1 = h then (1 : ℂ) else 0) * v p.2) *
        adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]) pc)
    (hιv : incl *ᵥ v = fun _ => 1) :
    secondActLegsConj M d b * ((((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ incl) *
          (ψ * (ρᴴ ⊗ₖ (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)))) ⊗ₖ
          (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) * secondSplitConcat M T *
        strConcatTo (shoreKindCharts M) bundleSort (T ++ [true]) [false] (T ++ [true, false]) (by simp) *
        ((strConcat (shoreKindCharts M) bundleSort T [true] * (U ⊗ₖ (uIns [true]))) ⊗ₖ
          (adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort pc * (uIns [false]))) =
      t • (strConcat (shoreKindCharts M) bundleSort [true] [false] *
        (adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]) pc ⊗ₖ
          (adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort pc * (uIns [false])))) := by
  have hεε := strConcatTo_adjoint_mul (M := M) (sort := bundleSort) (T ++ [true]) [false] (T ++ [true, false])
    (by simp)
  have hbal := balance_point_rightF M (adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier (T ++ [true])))
    c₀ pc hc₀ (strConcat (shoreKindCharts M) bundleSort T [true] * (U ⊗ₖ (uIns [true]))) (uIns [false])
  have hadj := strConcat_adjoint_adjRight (M := M) (sort := bundleSort) T [true] pc
  have hε1 := strConcat_adjoint_mul (K := shoreKindCharts M) (sort := bundleSort) T [true]
  have hbk : (ρᴴ ⊗ₖ (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) *
      balanceWith bundleSort (adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier T))
        (adjLeft (Y := strType q [true]) (shoreFamily M) bundleSort) =
      balanceWith bundleSort r (adjLeft (Y := strType q [true]) (shoreFamily M) bundleSort) *
        (ρᴴ ⊗ₖ (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) :=
    (balance_kron_intertwine bundleSort r _ _ _ ρᴴ 1 hρr (fun η => by rw [Matrix.one_mul, Matrix.mul_one])).symm
  have inner : ψ * ((ρᴴ ⊗ₖ (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) *
      (((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ
          adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]) pc) *
        (balanceWith bundleSort (adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier T))
          (adjLeft (Y := strType q [true]) (shoreFamily M) bundleSort) * (U ⊗ₖ (uIns [true]))))) =
      t • (ψ * (u ⊗ₖ (uIns [true]))) := by
    rw [← Matrix.mul_assoc (ρᴴ ⊗ₖ _), kronOne_comm_oneKron, Matrix.mul_assoc, ← Matrix.mul_assoc ψ, hψc,
      ← Matrix.mul_assoc (ρᴴ ⊗ₖ _), hbk, Matrix.mul_assoc, ← Matrix.mul_assoc ψ, hψB, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, hρU, Matrix.smul_kronecker, Matrix.mul_smul]
  have hA : secondActLegsConj M d b *
      ((onesWV M d b * adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]) pc) ⊗ₖ
        (adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort pc * (uIns [false]))) =
      strConcat (shoreKindCharts M) bundleSort [true] [false] *
        (adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]) pc ⊗ₖ
          (adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort pc * (uIns [false]))) := by
    have e : (onesWV M d b * adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]) pc) ⊗ₖ
        (adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort pc * (uIns [false])) =
        (onesWV M d b ⊗ₖ (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) *
          (adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]) pc ⊗ₖ
            (adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort pc * (uIns [false]))) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
    rw [e, secondActLegsConj, Matrix.mul_assoc, ← Matrix.mul_assoc (conjHatPair M d b), conjHatPair_onesW,
      Matrix.one_mul]
  unfold secondSplitConcat
  calc _ = secondActLegsConj M d b * ((((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ incl) *
          (ψ * (ρᴴ ⊗ₖ (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)))) ⊗ₖ
          (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) *
        (((strConcat (shoreKindCharts M) bundleSort T [true])ᴴ ⊗ₖ
          (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) *
        (((strConcatTo (shoreKindCharts M) bundleSort (T ++ [true]) [false] (T ++ [true, false]) (by simp))ᴴ *
          strConcatTo (shoreKindCharts M) bundleSort (T ++ [true]) [false] (T ++ [true, false]) (by simp)) *
        ((strConcat (shoreKindCharts M) bundleSort T [true] * (U ⊗ₖ (uIns [true]))) ⊗ₖ
          (adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort pc * (uIns [false]))))) := by
        simp only [Matrix.mul_assoc]
    _ = secondActLegsConj M d b * ((((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ incl) *
          (ψ * ((ρᴴ ⊗ₖ (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) *
            ((strConcat (shoreKindCharts M) bundleSort T [true])ᴴ *
              (adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier (T ++ [true])) pc *
                (strConcat (shoreKindCharts M) bundleSort T [true] * (U ⊗ₖ (uIns [true])))))))) ⊗ₖ
          (adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort pc * (uIns [false]))) := by
        rw [hεε, hbal, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
          Matrix.one_mul]
        simp only [Matrix.mul_assoc]
    _ = secondActLegsConj M d b * ((t • (onesWV M d b *
          adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]) pc)) ⊗ₖ
          (adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort pc * (uIns [false]))) := by
        rw [← Matrix.mul_assoc (strConcat (shoreKindCharts M) bundleSort T [true])ᴴ, hadj,
          Matrix.mul_assoc ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ
            adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]) pc),
          ← Matrix.mul_assoc (strConcat (shoreKindCharts M) bundleSort T [true])ᴴ, hε1, inner, hψu, Matrix.mul_smul,
          ← Matrix.mul_assoc, incl_vecInsV M d incl v hιv]
    _ = _ := by rw [Matrix.smul_kronecker, Matrix.mul_smul, hA]

end Core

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

include lxfer in
/-- **The lift of a bundle carried past `V` and cut at the place, at the lifted unit, on the string `𝒪 ⊗ V`**:
`ψ′ (u ⊗ 𝟙) = (1 ⊗ ι^* 𝟙) r(p_c)`. -/
theorem bundle_psiV_liftedUnit (u : Matrix B.base.Λ.L G ℂ)
    (hu : IsLiftedVector B.base (B.X.inclᴴ *ᵥ fun _ => (1 : ℂ)) u) :
    psiV B.base (bundlePlaceW M xfer roots conj keep positive d hpc B) *
        (u ⊗ₖ unitIns (F := shoreFamily M) bundleSort (strType q [true])) =
      (Matrix.of fun (p : (G × strType q [true]) × B.X.Xo) (m : G × strType q [true]) =>
        (if p.1 = m then (1 : ℂ) else 0) * (B.X.inclᴴ *ᵥ fun _ => (1 : ℂ)) p.2) *
        adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]) pc := by
  have hR := Corner.stringPass_capConcat M (transfer_finitePowerRays M xfer roots conj keep positive 0 0)
  have hC := Corner.colCut_capConcat_place M xfer roots conj keep positive
  have h39 := Corner.finePasses39_bothSides M xfer roots conj keep positive d hR hC bundleSort hpc
  have hpT : LiftedVectorPasses B.base u [true] := liftedVectorPasses_gradeZero xfer conj keep hpc h39 B.base [true] u hu
  have hpF : LiftedVectorPasses B.base u [false] := liftedVectorPasses_gradeZero xfer conj keep hpc h39 B.base [false] u hu
  obtain ⟨hW1, hW2, hW3, hW4⟩ := bundlePlaceW_spec M xfer roots conj keep positive d lxfer hpc B
  exact psiV_liftedVector hpc hW1 hW2 hW3 (bundle_place_lr M xfer roots conj keep positive d hpc lxfer B)
    (returning_false_ne_zero M xfer roots conj keep positive hpc) hu hpT hpF
    (bundlePlaceW_psi M xfer roots conj keep positive d hpc B) (hW4 [false])

include lxfer in
/-- **Lemma 15.68 for `J′ = J̄`, the unit at the anchor**: the action of a bundle through the conjugate hats between
strings of legs carries the product `𝗎 ⊗_𝒪 r(p_c) cup′` of the realised units with the cut cup of `V Vᵛ` to a nonzero
multiple of the cut cup, when the inclusion `ι` carries `ι_X^* 𝟙` to `𝟙`. -/
theorem secondActRawConj_unitAnchor (hιv : ι *ᵥ (B.X.inclᴴ *ᵥ fun _ => (1 : ℂ)) = fun _ => 1) :
    ∃ κ : ℂ, κ ≠ 0 ∧ secondActRawConj M xfer roots conj keep positive d hpc B ι *
        concatMaps (M := M) (sort := bundleSort) (T₂ := [true, false])
          (realUnitPow M bundleSort pc (wordLen B.X.word))
          (junctionAction (shoreKindCharts M) bundleSort [true] [false] pc * cupMap' (shoreFamily M) bundleSort) =
        κ • (junctionAction (shoreKindCharts M) bundleSort [true] [false] pc * cupMap' (shoreFamily M) bundleSort) := by
  obtain ⟨c₀, hc₀⟩ := place_eq_single M hpc
  have hRp := Corner.stringPass_capConcat M (transfer_finitePowerRays M xfer roots conj keep positive 0 0)
  have hCp := Corner.colCut_capConcat_place M xfer roots conj keep positive
  have h39 := Corner.finePasses39_bothSides M xfer roots conj keep positive d hRp hCp bundleSort hpc
  obtain ⟨u, hu⟩ := liftedObject_unit_exists xfer conj keep hpc h39 B.base
  have hUR := (Corner.bundle_strings M xfer roots conj keep positive d hRp hCp hpc B.base).1
  obtain ⟨a, ha, hρu⟩ := hUR.2 u hu
  set U := realUnitPow M bundleSort pc (wordLen B.X.word) with hU
  set ρ : Matrix (G × strType q (realPow (wordLen B.X.word))) B.base.Λ.L ℂ := bundleRho M B with hρdef
  set ν : ℂ := ((bundleNu M B : ℝ) : ℂ) with hνdef
  change ρ * u = (a : ℂ) • ((ν⁻¹ • (ρ * ρᴴ)) * U) at hρu
  have hR : IsRealisation B.base (wordLen B.X.word) ρ (bundleNu M B) :=
    Corner.placeRealisation_of M xfer roots conj keep positive d bundleSort hpc _
  have hρρ : ρᴴ * ρ = ν • 1 := hR.2.1
  have hν0 : ν ≠ 0 := by rw [hνdef]; exact_mod_cast hR.1.ne'
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hρU : ρᴴ * U = (ν / a) • u := by
    have e1 := congrArg (fun Z => ρᴴ * Z) hρu
    simp only [← Matrix.mul_assoc, hρρ, Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul] at e1
    simp only [smul_smul, inv_mul_cancel₀ hν0, mul_one] at e1
    change ν • u = (a : ℂ) • (ρᴴ * U) at e1
    calc ρᴴ * U = (a : ℂ)⁻¹ • ((a : ℂ) • (ρᴴ * U)) := by
          rw [smul_smul, inv_mul_cancel₀ ha0, one_smul]
      _ = (a : ℂ)⁻¹ • (ν • u) := by rw [← e1]
      _ = _ := by rw [smul_smul, div_eq_mul_inv, mul_comm]
  have hψu := bundle_psiV_liftedUnit M xfer roots conj keep positive d lxfer hpc B u hu
  have core := conjAct_unitAnchor M d true c₀ hc₀ (realPow (wordLen B.X.word)) ι
    (psiV B.base (bundlePlaceW M xfer roots conj keep positive d hpc B)) B.base.Λ.bim.r ρ U u
    (ν / a) (B.X.inclᴴ *ᵥ fun _ => (1 : ℂ)) (psiV_balance_of _ _)
    (bundlePsiV_cut_right M xfer roots conj keep positive d lxfer hpc B) (fun η => (realisation_comm hR η).2.2.2)
    hρU hψu hιv
  refine ⟨ν / a, div_ne_zero hν0 ha0, ?_⟩
  erw [concatMaps_cutCupTF M]
  rw [← cutCupTF_read M hpc, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  erw [core]
  rw [Matrix.smul_mul]


include lxfer in
/-- **Lemma 15.68 for `J′ = J̄`, the anchor rule for the action on `V Vᵛ`** ((L5)): for an inclusion `ι` of the object of a
bundle into `𝖢 𝖢` that is natural for the coarse codes, realisable, and carries `ι_X^* 𝟙` to `𝟙`, every multiple of the
action `f′` through the conjugate hats between strings of legs, read at the second numbers, and its adjoint are
carried by the lift of every bundle at the first numbers. -/
theorem secondActConj_anchorRule
    (hι : ∀ c, CommutesPass (objCodePass M xfer roots conj keep positive d B c)
      ((wordCarrier M d (pairWord true)).pass c) ι)
    (hιR : (rangeChart (stringWC M (d := d) B.X.word) B.X.incl B.X.iso).Realisable
      (stringWC M (d := d) (pairWord true)) ι)
    (hιv : ι *ᵥ (B.X.inclᴴ *ᵥ fun _ => (1 : ℂ)) = fun _ => 1)
    (B' : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc) (t : ℂ) :
    anchorRule (BundleData.first M xfer roots conj keep positive d B')
        (realPow (wordLen B.X.word) ++ [true, false]) [true, false]
        (secondNumbersMap bundleSort ((shoreKindCharts M).strCarrier (realPow (wordLen B.X.word) ++ [true, false]))
          ((shoreKindCharts M).strCarrier [true, false])
          (t • secondActRawConj M xfer roots conj keep positive d hpc B ι)) ∧
      anchorRule (BundleData.first M xfer roots conj keep positive d B') [true, false]
        (realPow (wordLen B.X.word) ++ [true, false])
        (secondNumbersMap bundleSort ((shoreKindCharts M).strCarrier (realPow (wordLen B.X.word) ++ [true, false]))
          ((shoreKindCharts M).strCarrier [true, false])
          (t • secondActRawConj M xfer roots conj keep positive d hpc B ι))ᴴ := by
  obtain ⟨κ, hκ, h⟩ := secondActRawConj_unitAnchor M xfer roots conj keep positive d lxfer hpc B ι hιv
  exact secondActConj_anchorRule_of M xfer roots conj keep positive d lxfer hpc B ι hι B'
    (secondActRawConj_realisable M xfer roots conj keep positive d lxfer hpc B ι hιR) κ hκ h t

end Bundle

end SymPlGH.Paper.Section15Steps
