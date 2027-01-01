module

public import SymPlGH.Paper.Section15BundlesLabelsActString
public import SymPlGH.Paper.Section15BundlesLabelsActNaturalFirst

/-!
# Lemma 15.68: the action of the bundles of `J` and `J′` read on the realisation

Lemma 15.68 ((5d)), Lemmas 15.43(iv), 15.46, (L2).

The action `υ_J` of the bundle of `J` or `J′` on the doubled wire is the action between strings of legs read on the
realisation `ρ` of the bundle (`bundlePairAct_eq_raw`). The realisation of the bundle is that of its string after the
lifted inclusion, `ρ = ρ_W ι^♮`; the splitting of `T_J Vᵛ V` and the concatenation leave the products over `𝒪`, which
the realisation and `ψ_W` absorb, `ρ_W^* ρ_W = ν` cancels the scale, `ψ_W (ι^♮ ⊗ 1) = (1 ⊗ ι) ψ`, and at the output
the lists of the last leg sit at the place, where the concatenation of `Vᵛ` and `V` read by `𝟙^*` is the identity on
the range of the cut of `H`.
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

/-- A place of the lists of one label of each side is a point of `𝒪`. -/
theorem place_eq_single (hpc : IsPlace M bundleSort pc) : ∃ c₀ : G, pc = Pi.single c₀ 1 := by
  obtain ⟨lnum, rnum, hl, hr, a, b', ha, hb, rfl⟩ := hpc
  have hl0 : lnum = 0 := by
    fin_cases lnum
    · rfl
    · exact absurd hl (by decide)
  have hr1 : rnum = 1 := by
    fin_cases rnum
    · exact absurd hr (by decide)
    · rfl
  subst hl0 hr1
  have hlt : (0 : Fin 2) < 1 := by decide
  refine ⟨bundleTupOf a b', funext fun z => ?_⟩
  rw [place_apply (F := shoreFamily M) (sort := bundleSort) hlt a b' z, Pi.single_apply]
  by_cases h : z = bundleTupOf a b'
  · subst h; simp [bundleTupOf]
  · have : ¬ (z 0 = a ∧ z 1 = b') := fun ⟨h0, h1⟩ => h (bundleTup_ext z _ h0 h1)
    by_cases h0 : z 0 = a
    · simp [h, h0, show ¬ z 1 = b' from fun h1 => this ⟨h0, h1⟩]
    · simp [h, h0]

/-- The concatenation onto a string equal to the concatenated one. -/
theorem strConcatTo_eq_submatrix' (S S' U : List Bool) (h : S ++ S' = U) :
    strConcatTo (shoreKindCharts M) bundleSort S S' U h =
      (strConcat (shoreKindCharts M) bundleSort S S').submatrix
        (fun p : G × strType q U => (p.1, cast (congrArg (strType q) h.symm) p.2)) id := by
  subst h
  rfl

theorem submatrix_id_mul_left' {A B C E : Type} [Fintype B] (X : Matrix A B ℂ) (Y : Matrix B C ℂ) (f : E → A) :
    X.submatrix f id * Y = (X * Y).submatrix f id := by
  ext a c
  simp [Matrix.mul_apply]

/-- The doubled wire beside a wire, read as the letter `Vᵛ` and then the letter `V`. -/
def legSplit (Z : Type) : Z × strType q [false, true] → (Z × strType q [false]) × strType q [true] :=
  fun p => ((p.1, (p.2.1, ())), (p.2.2.1, ()))

/-- **The units of `T Vᵛ V` are those of `T Vᵛ` and then of `V`**:
`ε_{T, Vᵛ V} (A ⊗ 𝟙) = ε_{T Vᵛ, V} (ε_{T, Vᵛ} (A ⊗ 𝟙) ⊗ 𝟙)`. -/
theorem strConcat_unitIns_split (T : List Bool) {Z : Type} [Fintype Z] (A : Matrix (G × strType q T) Z ℂ) :
    strConcat (shoreKindCharts M) bundleSort T [false, true] *
        (A ⊗ₖ unitIns (F := shoreFamily M) bundleSort (strType q [false, true])) =
      (strConcatTo (shoreKindCharts M) bundleSort (T ++ [false]) [true] (T ++ [false, true]) (by simp) *
        ((strConcat (shoreKindCharts M) bundleSort T [false] *
            (A ⊗ₖ unitIns (F := shoreFamily M) bundleSort (strType q [false]))) ⊗ₖ
          unitIns (F := shoreFamily M) bundleSort (strType q [true]))).submatrix id (legSplit Z) := by
  rw [strConcatTo_eq_submatrix', submatrix_id_mul_left', strConcat_mul_kron_unitIns, strConcat_mul_kron_unitIns,
    strConcat_mul_kron_unitIns]
  ext ⟨g, u⟩ ⟨z, ⟨x, ⟨m, ⟨⟩⟩⟩⟩
  simp only [Matrix.submatrix_apply, id, Matrix.of_apply, legSplit]
  generalize_proofs h1
  set u' := cast h1 u with hu'
  have hsp := strAppendEquiv_assoc (q := q) T [false] [true] (List.append_assoc _ _ _) u'
  have hc : cast (congrArg (strType q) (List.append_assoc T [false] [true])) u' = u := by
    rw [hu', cast_cast, cast_eq]
  rw [hc] at hsp
  have hsp' : strAppendEquiv T [false, true] u = _ := hsp
  rw [hsp']
  generalize strAppendEquiv (T ++ [false]) [true] u' = a
  generalize strAppendEquiv T [false] a.1 = c
  obtain ⟨c1, ⟨x', ⟨⟩⟩⟩ := c
  obtain ⟨a1, ⟨m', ⟨⟩⟩⟩ := a
  have e : (strAppendEquiv (q := q) [false] [true]).symm ((x', ()), (m', ())) = (x', (m', ())) := rfl
  erw [e]
  by_cases hx : x' = x
  · subst hx
    by_cases hm : m' = m
    · subst hm
      simp only [ite_true]
    · have h1 : ¬ ((x', (m', ())) : strType q [false, true]) = (x', (m, ())) :=
        fun h => hm (congrArg (fun p => p.2.1) h)
      have h2 : ¬ ((m', ()) : strType q [true]) = (m, ()) := fun h => hm (congrArg Prod.fst h)
      simp only [h1, h2, ite_false]
  · have h1 : ¬ ((x', (m', ())) : strType q [false, true]) = (x, (m, ())) := fun h => hx (congrArg Prod.fst h)
    have h2 : ¬ ((x', ()) : strType q [false]) = (x, ()) := fun h => hx (congrArg Prod.fst h)
    simp only [h1, h2, ite_false, ite_self]

/-- **At a point of `𝒪`, the product over `𝒪` with `𝒪 ⊗ V` read at the unit**:
`(1 ⊗ l(e_c)) B (X ⊗ 𝟙) = r(e_c) X ⊗ l(e_c) 𝟙`. -/
theorem point_balance_unitIns {A Z : Type} [Fintype A] [DecidableEq A] [Fintype Z] (r : (G → ℂ) → Matrix A A ℂ)
    (c₀ : G) (X : Matrix A Z ℂ) :
    ((1 : Matrix A A ℂ) ⊗ₖ adjLeft (Y := strType q [true]) (shoreFamily M) bundleSort (Pi.single c₀ 1)) *
        balanceWith bundleSort r (adjLeft (Y := strType q [true]) (shoreFamily M) bundleSort) *
        (X ⊗ₖ unitIns (F := shoreFamily M) bundleSort (strType q [true])) =
      (r (Pi.single c₀ 1) * X) ⊗ₖ (adjLeft (Y := strType q [true]) (shoreFamily M) bundleSort (Pi.single c₀ 1) *
        unitIns (F := shoreFamily M) bundleSort (strType q [true])) := by
  have hM := shoreFamily_mixedLiteral (M := M)
  have hl := isLeftActionOf_adjLeft (F := shoreFamily M) (sort := bundleSort) (Y := strType q [true])
  rw [balanceWith_bundle hM, Matrix.mul_sum, Matrix.sum_mul, Finset.sum_eq_single c₀]
  · rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, leftAct_single_mul hM hl c₀ c₀,
      if_pos rfl]
  · intro g _ hg
    rw [← Matrix.mul_kronecker_mul, leftAct_single_mul hM hl c₀ g, if_neg (Ne.symm hg), Matrix.kronecker_zero,
      Matrix.zero_mul]
  · simp

/-- **The action between strings read on a realisation at the units** (proof of Lemma 15.68): for `Ψ = (1 ⊗ ι) ψ (ρ^* ⊗ 1)`
with `ψ` absorbing the product over `𝒪` and cut by `H`, `ρ` intertwining the right actions with `ρ^* ρ = ν`, and an
action `A` reading only the part of the last leg at the place,
`A (Ψ ⊗ 1) s ε (ρ ⊗ 𝟙) = ν A ((1 ⊗ ι) ψ (1 ⊗ 𝟙) ⊗ l(p_c) 𝟙)`, the doubled wire split into its two letters. -/
theorem act_split_unitIns (c₀ : G) (hc₀ : pc = Pi.single c₀ 1) (T : List Bool) {Wt L Zo Ao : Type}
    [Fintype Wt] [DecidableEq Wt] [Fintype L] [DecidableEq L] [Fintype Zo] [DecidableEq Zo] [Fintype Ao]
    (A : Matrix Ao (((G × strType q [false]) × Wt) × (G × strType q [true])) ℂ)
    (incl : Matrix Wt Zo ℂ) (ψ : Matrix ((G × strType q [false]) × Zo) (L × (G × strType q [false])) ℂ)
    (r : (G → ℂ) → Matrix L L ℂ) (ρ : Matrix (G × strType q T) L ℂ) (ν : ℂ)
    (hψB : ψ * balanceWith bundleSort r (adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort) = ψ)
    (hψc : ψ * ((1 : Matrix L L ℂ) ⊗ₖ legHs (shoreKindCharts M) bundleSort pc) = ψ)
    (hρr : ∀ η, ρᴴ * adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier T) η = r η * ρᴴ)
    (hρρ : ρᴴ * ρ = ν • 1)
    (hcut : A * ((((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ incl) *
          (ψ * (ρᴴ ⊗ₖ (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)))) ⊗ₖ
          (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) =
      A * ((((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ incl) *
          (ψ * (ρᴴ ⊗ₖ (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)))) ⊗ₖ
          (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) *
        ((1 : Matrix ((G × strType q T) × (G × strType q [false])) ((G × strType q T) × (G × strType q [false])) ℂ) ⊗ₖ
          legMs (q := q) bundleSort pc)) :
    A * ((((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ incl) *
          (ψ * (ρᴴ ⊗ₖ (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)))) ⊗ₖ
          (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) * splitConcat M T *
        strConcat (shoreKindCharts M) bundleSort T [false, true] *
        (ρ ⊗ₖ unitIns (F := shoreFamily M) bundleSort (strType q [false, true])) =
      (ν • (A * ((((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ incl) * ψ *
          ((1 : Matrix L L ℂ) ⊗ₖ unitIns (F := shoreFamily M) bundleSort (strType q [false]))) ⊗ₖ
        (legMs (q := q) bundleSort pc * unitIns (F := shoreFamily M) bundleSort (strType q [true]))))).submatrix
        id (legSplit L) := by
  rw [Matrix.mul_assoc _ (strConcat _ _ _ _), strConcat_unitIns_split, mul_submatrix_id_right]
  refine congrArg (fun X : Matrix Ao ((L × strType q [false]) × strType q [true]) ℂ => X.submatrix id (legSplit L)) ?_
  rw [hcut]
  subst hc₀
  unfold splitConcat
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (strConcatTo _ _ _ _ _ _)ᴴ, strConcatTo_adjoint_mul,
    ← Matrix.mul_assoc ((1 : Matrix ((G × strType q T) × (G × strType q [false])) _ ℂ) ⊗ₖ _),
    ← kronOne_comm_oneKron, Matrix.mul_assoc, ← Matrix.mul_assoc ((1 : Matrix (G × strType q (T ++ [false])) _ ℂ) ⊗ₖ _),
    point_balance_unitIns, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    ← Matrix.mul_assoc (strConcat _ _ _ _)ᴴ, strConcat_adjoint_adjRight, Matrix.mul_assoc,
    ← Matrix.mul_assoc (strConcat _ _ _ _)ᴴ, strConcat_adjoint_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have hbk : (ρᴴ ⊗ₖ (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) *
      balanceWith bundleSort (adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier T))
        (adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort) =
      balanceWith bundleSort r (adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort) *
        (ρᴴ ⊗ₖ (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) :=
    (balance_kron_intertwine bundleSort r _ _ _ ρᴴ 1 hρr (fun η => by rw [Matrix.one_mul, Matrix.mul_one])).symm
  have inner : ψ * ((ρᴴ ⊗ₖ (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) *
      (((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ
          adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [false]) (Pi.single c₀ 1)) *
        (balanceWith bundleSort (adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier T))
          (adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort) *
          (ρ ⊗ₖ unitIns (F := shoreFamily M) bundleSort (strType q [false]))))) =
      ν • (ψ * ((1 : Matrix L L ℂ) ⊗ₖ unitIns (F := shoreFamily M) bundleSort (strType q [false]))) := by
    rw [← Matrix.mul_assoc (ρᴴ ⊗ₖ _), kronOne_comm_oneKron, Matrix.mul_assoc, ← Matrix.mul_assoc ψ]
    erw [hψc]
    rw [← Matrix.mul_assoc (ρᴴ ⊗ₖ _), hbk, Matrix.mul_assoc, ← Matrix.mul_assoc ψ, hψB,
      ← Matrix.mul_kronecker_mul, hρρ, Matrix.one_mul, Matrix.smul_kronecker, Matrix.mul_smul]
  rw [Matrix.mul_assoc (_ ⊗ₖ incl), Matrix.mul_assoc ψ, inner, Matrix.mul_smul, Matrix.smul_kronecker,
    Matrix.mul_smul]

/-- **The concatenation of `Vᵛ` and `V` read by `𝟙^*`**: on the range of the cut of `H` and at the place on `V`,
`Σ_g ε(X ⊗ Y)(g, ·) = (Σ_g X(g, ·)) (Σ_g Y(g, ·))`. -/
theorem sum_strConcat_legs_apply (c₀ : G) (hc₀ : pc = Pi.single c₀ 1) {Z Z₂ : Type} [Fintype Z] [Fintype Z₂]
    (X : Matrix (G × strType q [false]) Z ℂ) (Y : Matrix (G × strType q [true]) Z₂ ℂ)
    (hX : legHs (shoreKindCharts M) bundleSort pc * X = X) (hY : legMs (q := q) bundleSort pc * Y = Y)
    (o₁ o₂ : Fin q) (z : Z) (z₂ : Z₂) :
    ∑ g : G, (strConcat (shoreKindCharts M) bundleSort [false] [true] * (X ⊗ₖ Y)) (g, (o₁, (o₂, ()))) (z, z₂) =
      (∑ g : G, X (g, (o₁, ())) z) * ∑ g : G, Y (g, (o₂, ())) z₂ := by
  subst hc₀
  have hYe : ∀ (g : G) (m : strType q [true]), Y (g, m) z₂ = if g = c₀ then Y (c₀, m) z₂ else 0 := by
    intro g m
    rw [← hY]
    simp only [Matrix.mul_apply, legMs, adjLeft, Matrix.kroneckerMap_apply, listLeft_bundle_apply M,
      Matrix.one_apply, Fintype.sum_prod_type, Pi.single_apply]
    by_cases h : g = c₀
    · subst h; simp
    · simp [h]
  have hXe : ∀ p, X p z = (adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [false])
      (Pi.single c₀ 1) * X) p z := fun p => (congrFun (congrFun hX p) z).symm
  have e1 : ∀ g : G, (strConcat (shoreKindCharts M) bundleSort [false] [true] * (X ⊗ₖ Y)) (g, (o₁, (o₂, ()))) (z, z₂) =
      X (g, (o₁, ())) z * Y (c₀, (o₂, ())) z₂ := by
    intro g
    have hs : strSplit (F := shoreFamily M) (q := q) bundleSort [false] [true] (g, (o₁, (o₂, ()))) =
        ((g, (o₁, ())), (o₂, ())) := rfl
    have hm : ∑ p, adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [false]) (Pi.single c₀ 1)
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

/-- **The pairs acting on `Vᵛ V`, the lists read by `𝟙^*`**: for a map into `(𝒪 ⊗ Vᵛ) ⊗ W` landing in `H ⊗ W`, beside
the unit of `𝒪 ⊗ V` at the place, `Σ_g (A (Φ ⊗ l(p_c) 𝟙))(g, o) = Σ_{w, g, c} Φ((g, c), w) ŵ₁(c, o₁) ŵ₂(o₂, i₂)`. -/
theorem sum_pairActLegs_apply (hpc : IsPlace M bundleSort pc) (b : Bool) (c₀ : G) (hc₀ : pc = Pi.single c₀ 1)
    {Z : Type} [Fintype Z] (Φ : Matrix ((G × strType q [false]) × stringWire d (pairWord b)) Z ℂ)
    (hΦ : (legHs (shoreKindCharts M) bundleSort pc ⊗ₖ
      (1 : Matrix (stringWire d (pairWord b)) (stringWire d (pairWord b)) ℂ)) * Φ = Φ) (o₁ o₂ i₂ : Fin q) (z : Z) :
    ∑ g : G, (pairActLegs M d b * (Φ ⊗ₖ (legMs (q := q) bundleSort pc *
        unitIns (F := shoreFamily M) bundleSort (strType q [true])))) (g, (o₁, (o₂, ()))) (z, (i₂, ())) =
      ∑ w, ∑ g : G, ∑ c : Fin q, Φ ((g, (c, ())), w) z *
        (loopHat d b (pairSplit d b w).1 c o₁ * loopHat d b (pairSplit d b w).2 o₂ i₂) := by
  unfold pairActLegs
  rw [Matrix.mul_assoc, hatPair_eq_sum, Matrix.sum_mul, Matrix.mul_sum]
  simp only [← Matrix.mul_kronecker_mul, Matrix.sum_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hX : legHs (shoreKindCharts M) bundleSort pc * (hatFirst M d b w * Φ) = hatFirst M d b w * Φ := by
    rw [hatFirst_eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, loopHatH_comm_legHs hpc, Matrix.mul_assoc (loopHatH _ _ _),
      ← selW_kron, Matrix.mul_assoc, Matrix.mul_assoc, hΦ]
    simp only [Matrix.mul_assoc]
  have hcomm : legMs (q := q) bundleSort pc * ((1 : Matrix G G ℂ) ⊗ₖ vM (loopHat d b (pairSplit d b w).2)) =
      ((1 : Matrix G G ℂ) ⊗ₖ vM (loopHat d b (pairSplit d b w).2)) * legMs (q := q) bundleSort pc := by
    simp only [legMs, adjLeft]
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_one]
  have hY : legMs (q := q) bundleSort pc * (((1 : Matrix G G ℂ) ⊗ₖ vM (loopHat d b (pairSplit d b w).2)) *
      (legMs (q := q) bundleSort pc * unitIns (F := shoreFamily M) bundleSort (strType q [true]))) =
      ((1 : Matrix G G ℂ) ⊗ₖ vM (loopHat d b (pairSplit d b w).2)) *
        (legMs (q := q) bundleSort pc * unitIns (F := shoreFamily M) bundleSort (strType q [true])) := by
    rw [← Matrix.mul_assoc, hcomm, Matrix.mul_assoc, ← Matrix.mul_assoc (legMs (q := q) bundleSort pc),
      (isPlace_legs hpc).1]
  rw [sum_strConcat_legs_apply M c₀ hc₀ _ _ hX hY]
  have h1 : ∀ g : G, (hatFirst M d b w * Φ) (g, (o₁, ())) z =
      ∑ c : Fin q, Φ ((g, (c, ())), w) z * loopHat d b (pairSplit d b w).1 c o₁ := by
    intro g
    simp only [Matrix.mul_apply, hatFirst, Matrix.of_apply, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [Finset.sum_eq_single g (fun x _ hx => Finset.sum_eq_zero fun _ _ => if_neg (Ne.symm hx)) (by simp)]
    simp only [ite_true]
    let e : strType q [false] ≃ Fin q := ⟨fun t => t.1, fun c => (c, ()), fun _ => rfl, fun _ => rfl⟩
    exact Fintype.sum_equiv e _ _ (fun t => by rw [mul_comm]; rfl)
  have h2 : ∑ g : G, (((1 : Matrix G G ℂ) ⊗ₖ vM (loopHat d b (pairSplit d b w).2)) *
      (legMs (q := q) bundleSort pc * unitIns (F := shoreFamily M) bundleSort (strType q [true]))) (g, (o₂, ())) (i₂, ()) =
      loopHat d b (pairSplit d b w).2 o₂ i₂ := by
    subst hc₀
    simp only [Matrix.mul_apply, legMs, adjLeft, Matrix.kroneckerMap_apply, listLeft_bundle_apply M, Matrix.one_apply,
      unitIns, vM, Matrix.of_apply, Fintype.sum_prod_type, Pi.single_apply]
    simp
  rw [h2, Finset.sum_mul]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [h1, Finset.sum_mul]
  exact Finset.sum_congr rfl fun c _ => by ring

/-- **Lemma 15.68: the action `υ_J` of the bundle of `J` (`b = true`) or `J′` (`b = false`) is the action between
strings of legs read on the realisation**: `υ_J(l)(o, i) = Σ_g (f ε (ρ ⊗ 𝟙))((g, o), (l, i))`, `f` the action
`pairActString` on `𝒪 ⊗ T_J Vᵛ V`, `ε` the concatenation of `T_J` and the doubled wire, and `ρ` the realisation of the
bundle. -/
theorem bundlePairAct_eq_pairActString (hpc : IsPlace M bundleSort pc) (b : Bool) (o i : Fin q × Fin q)
    (l : (pairLoopsBundle M xfer roots conj keep positive d hpc b).L) :
    bundlePairAct M xfer roots conj keep positive d hpc b o (l, i) =
      ∑ g : G, (pairActString M xfer roots conj keep positive d hpc b *
        strConcat (shoreKindCharts M) bundleSort (pairRealStr M xfer roots conj keep positive d hpc b) [false, true] *
        (pairReal M xfer roots conj keep positive d hpc b ⊗ₖ
          unitIns (F := shoreFamily M) bundleSort (strType q [false, true])))
        (g, doubledLegEquiv q o) (l, doubledLegEquiv q i) := by
  have hM := shoreFamily_mixedLiteral (M := M)
  obtain ⟨c₀, hc₀⟩ := place_eq_single M hpc
  have hR := pairReal_isRealisation M xfer roots conj keep positive d hpc b
  obtain ⟨-, hQi, -⟩ := isPlace_legs hpc
  have hQh := ((isPlace_facts hpc).2.1 _ ((shoreKindCharts M).strCarrier [false])).2
  have hψB := psi_balance hpc (pairLoopsBundle M xfer roots conj keep positive d hpc b).base
  have hψc := (pairLoopsBundle M xfer roots conj keep positive d hpc b).base.Λ.psi_cut_right hQh hQi
  have hψl := (pairLoopsBundle M xfer roots conj keep positive d hpc b).base.Λ.psi_cut_left hQh hQi
  have hcut := pairActLegs_cut M d hpc b _ (pairPsiZ_cut M xfer roots conj keep positive d hpc b)
  have key := act_split_unitIns M c₀ hc₀ (pairRealStr M xfer roots conj keep positive d hpc b) (pairActLegs M d b)
    (pairLoopsBundle M xfer roots conj keep positive d hpc b).X.incl
    (pairLoopsBundle M xfer roots conj keep positive d hpc b).base.Λ.ψ
    (pairLoopsBundle M xfer roots conj keep positive d hpc b).base.Λ.bim.r
    (pairReal M xfer roots conj keep positive d hpc b)
    ((placeScale pair (pairLoopsBundle M xfer roots conj keep positive d hpc b).X.word : ℝ) : ℂ)
    hψB hψc (fun η => (realisation_comm hR η).2.2.2) hR.2.1 hcut
  unfold pairActString
  rw [Matrix.smul_mul, Matrix.smul_mul, key]
  have hΦ : (legHs (shoreKindCharts M) bundleSort pc ⊗ₖ
      (1 : Matrix (stringWire d (pairLoopsBundle M xfer roots conj keep positive d hpc b).X.word)
        (stringWire d (pairLoopsBundle M xfer roots conj keep positive d hpc b).X.word) ℂ)) *
      (((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ (pairLoopsBundle M xfer roots conj keep positive d hpc b).X.incl) * (pairLoopsBundle M xfer roots conj keep positive d hpc b).base.Λ.ψ *
        ((1 : Matrix (pairLoopsBundle M xfer roots conj keep positive d hpc b).base.Λ.L (pairLoopsBundle M xfer roots conj keep positive d hpc b).base.Λ.L ℂ) ⊗ₖ unitIns (F := shoreFamily M) bundleSort (strType q [false]))) =
      ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ (pairLoopsBundle M xfer roots conj keep positive d hpc b).X.incl) * (pairLoopsBundle M xfer roots conj keep positive d hpc b).base.Λ.ψ *
        ((1 : Matrix (pairLoopsBundle M xfer roots conj keep positive d hpc b).base.Λ.L (pairLoopsBundle M xfer roots conj keep positive d hpc b).base.Λ.L ℂ) ⊗ₖ unitIns (F := shoreFamily M) bundleSort (strType q [false])) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, kronOne_comm_oneKron, Matrix.mul_assoc _ _ (pairLoopsBundle M xfer roots conj keep positive d hpc b).base.Λ.ψ, hψl]
  have hlp : liftPastDual (pairLoopsBundle M xfer roots conj keep positive d hpc b).base = (pairLoopsBundle M xfer roots conj keep positive d hpc b).base.Λ.ψ *
      ((1 : Matrix (pairLoopsBundle M xfer roots conj keep positive d hpc b).base.Λ.L (pairLoopsBundle M xfer roots conj keep positive d hpc b).base.Λ.L ℂ) ⊗ₖ unitIns (F := shoreFamily M) bundleSort (strType q [false])) := by
    unfold liftPastDual
    rw [freeR_eq_freeRA hM, freeRA, ← Matrix.mul_assoc, hψB]
  have hent : ∀ (p : G × strType q [false]) (w : stringWire d (pairLoopsBundle M xfer roots conj keep positive d hpc b).X.word)
      (z : (pairLoopsBundle M xfer roots conj keep positive d hpc b).base.Λ.L × strType q [false]),
      (((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ (pairLoopsBundle M xfer roots conj keep positive d hpc b).X.incl) * (pairLoopsBundle M xfer roots conj keep positive d hpc b).base.Λ.ψ *
        ((1 : Matrix (pairLoopsBundle M xfer roots conj keep positive d hpc b).base.Λ.L (pairLoopsBundle M xfer roots conj keep positive d hpc b).base.Λ.L ℂ) ⊗ₖ unitIns (F := shoreFamily M) bundleSort (strType q [false]))) (p, w) z =
      ∑ x, (pairLoopsBundle M xfer roots conj keep positive d hpc b).X.incl w x * liftPastDual (pairLoopsBundle M xfer roots conj keep positive d hpc b).base (p, x) z := by
    intro p w z
    rw [hlp, Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single p (fun p' _ hp => Finset.sum_eq_zero fun _ _ => by
      rw [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hp), zero_mul, zero_mul]) (by simp)]
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul]
  have hν : ((placeScale pair (pairLoopsBundle M xfer roots conj keep positive d hpc b).X.word : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast hR.1.ne'
  simp only [Matrix.smul_apply, Matrix.submatrix_apply, id, smul_eq_mul, legSplit, doubledLegEquiv,
    Equiv.coe_fn_mk]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  erw [sum_pairActLegs_apply M d hpc b c₀ hc₀ _ hΦ o.1 o.2 i.2 (l, (i.1, ()))]
  unfold bundlePairAct
  have hk : ∀ s ν X : ℂ, ν ≠ 0 → (s * ν)⁻¹ * (ν * X) = s⁻¹ * X := fun s ν X h => by
    rw [mul_inv, mul_assoc, ← mul_assoc ν⁻¹, inv_mul_cancel₀ h, one_mul]
  refine Eq.trans ?_ (hk _ _ _ hν).symm
  rw [Matrix.smul_apply, smul_eq_mul]
  refine congrArg (fun X : ℂ => (((Real.sqrt (pairLoopsScale M xfer roots conj keep positive d hpc b) : ℝ) : ℂ))⁻¹ * X) ?_
  simp only [liftPairAct, Matrix.of_apply]
  simp only [hent]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [pairHatAct, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun w _ => by ring

end SymPlGH.Paper.Section15Steps

