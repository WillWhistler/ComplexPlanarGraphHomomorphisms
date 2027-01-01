module

public import SymPlGH.Paper.Section15StepsLiftsContraction
public import SymPlGH.Paper.Section15StepsLiftsFinePasses39HostChart
public import SymPlGH.Paper.Section15StepsBothSidesAssembly
public import SymPlGH.Paper.Section15StepsLegCaps
public import SymPlGH.Paper.Section15StepsStringPassagesProofConcatActions

/-!
# Section 15.11, Lemma 15.42 (8a) for the passages of both sides, from the passages at one number

The contraction at the place commutes with the passages `c_L`, `c_R` of Lemma 15.39 once it commutes with the passages
at one number of the coarse classes of the other side (7g): stripped of the single list coordinate, the contraction is
`B_U cap (B ⊗ B)` on the strings themselves; the concatenation with lists of any sort commutes with the passages
`ρ` and `u`, and the cuts by the place absorb the blocks `B`.

* `commutesPass_succ_theta`: carried across maps `Θ`, a map commuting with successive passages keeps commuting;
* `concatGen_kron_comm`, `capJunction_eq_kron`, `strConcatTo_eq_appendCore`: the concatenation and the cap read on the
  strings;
* `concatGen_one_ins`, `strip_capConcat`: at one number, the contraction stripped of the list coordinate;
* `rowsPass_capConcat`: (8a) for `c_L` from (8a) at one number.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {D X₁ X₂ X₃ Y₁ Y₂ Y₃ : Type} [Fintype D] [DecidableEq D] [Fintype X₁] [DecidableEq X₁]
  [Fintype X₂] [DecidableEq X₂] [Fintype X₃] [DecidableEq X₃] [Fintype Y₁] [DecidableEq Y₁]
  [Fintype Y₂] [DecidableEq Y₂] [Fintype Y₃] [DecidableEq Y₃]

/-- **A map commuting with successive passages, carried across maps `Θ`**: with `Θᵢ^* Θᵢ = Eᵢ`, the passages `cᵢ`
commuting with `Eᵢ` and `E₃ f = f`, the map `Θ₃ f (Θ₁^* ⊗ Θ₂^*)` commutes with the carried passages. -/
theorem commutesPass_succ_theta {c₁ : Matrix (X₁ × D) (D × X₁) ℂ} {c₂ : Matrix (X₂ × D) (D × X₂) ℂ}
    {c₃ : Matrix (X₃ × D) (D × X₃) ℂ} {f : Matrix X₃ (X₁ × X₂) ℂ}
    {Θ₁ : Matrix Y₁ X₁ ℂ} {Θ₂ : Matrix Y₂ X₂ ℂ} {Θ₃ : Matrix Y₃ X₃ ℂ}
    {Q₁ : Matrix Y₁ Y₁ ℂ} {Q₂ : Matrix Y₂ Y₂ ℂ} {Q₃ : Matrix Y₃ Y₃ ℂ}
    {E₁ P₁ : Matrix X₁ X₁ ℂ} {E₂ P₂ : Matrix X₂ X₂ ℂ} {E₃ P₃ : Matrix X₃ X₃ ℂ}
    (d₁ : ThetaData 1 Θ₁ Q₁ E₁ P₁) (d₂ : ThetaData 1 Θ₂ Q₂ E₂ P₂) (d₃ : ThetaData 1 Θ₃ Q₃ E₃ P₃)
    (h₁ : CommutesPass c₁ c₁ E₁) (h₂ : CommutesPass c₂ c₂ E₂) (hf : E₃ * f = f)
    (h : CommutesPass (successiveCarrierPassage c₁ c₂) c₃ f) :
    CommutesPass (successiveCarrierPassage (thetaPass 1 Θ₁ c₁) (thetaPass 1 Θ₂ c₂)) (thetaPass 1 Θ₃ c₃)
      (Θ₃ * f * (Θ₁ᴴ ⊗ₖ Θ₂ᴴ)) := by
  rw [commutesPass_iff_block] at h h₁ h₂ ⊢
  intro a b
  have i₃ : Θ₃ᴴ * Θ₃ = E₃ := by rw [d₃.iso, one_smul]
  have k₁ : ∀ x y, Θ₁ᴴ * (Θ₁ * passageBlock c₁ x y * Θ₁ᴴ) = passageBlock c₁ x y * Θ₁ᴴ := fun x y => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, d₁.iso, one_smul, ← h₁ x y, Matrix.mul_assoc, d₁.E_mul_adj]
  have k₂ : ∀ x y, Θ₂ᴴ * (Θ₂ * passageBlock c₂ x y * Θ₂ᴴ) = passageBlock c₂ x y * Θ₂ᴴ := fun x y => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, d₂.iso, one_smul, ← h₂ x y, Matrix.mul_assoc, d₂.E_mul_adj]
  simp only [passageBlock_successiveCarrierPassage, passageBlock_thetaPass, inv_one, one_smul] at h ⊢
  calc Θ₃ * passageBlock c₃ a b * Θ₃ᴴ * (Θ₃ * f * (Θ₁ᴴ ⊗ₖ Θ₂ᴴ))
      = Θ₃ * (passageBlock c₃ a b * (Θ₃ᴴ * Θ₃) * f) * (Θ₁ᴴ ⊗ₖ Θ₂ᴴ) := by simp only [Matrix.mul_assoc]
    _ = Θ₃ * (f * ∑ h, passageBlock c₁ h b ⊗ₖ passageBlock c₂ a h) * (Θ₁ᴴ ⊗ₖ Θ₂ᴴ) := by
        rw [i₃, Matrix.mul_assoc (passageBlock c₃ a b), hf, h a b]
    _ = Θ₃ * f * (Θ₁ᴴ ⊗ₖ Θ₂ᴴ) * ∑ h, (Θ₁ * passageBlock c₁ h b * Θ₁ᴴ) ⊗ₖ (Θ₂ * passageBlock c₂ a h * Θ₂ᴴ) := by
        simp only [Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Matrix.mul_assoc (Θ₃ * f), ← mul_kronecker_mul, k₁, k₂, mul_kronecker_mul]
        simp only [Matrix.mul_assoc]

end Generic



section Concat

variable {F : CodeFamily Bool} {N : ℕ} (w : Fin N → Bool) {X Y : Type} [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y]

/-- **Maps natural for the passages of the codes move through the concatenation**: for `B` a map of carriers of
`X` to itself and any `C` on `Y`, `ε ((1 ⊗ B) ⊗ (1 ⊗ C)) = (1 ⊗ (B ⊗ C)) ε`. -/
theorem concatGen_kron_comm (Pc : F.Carrier X) (B : Matrix X X ℂ) (hB : Carrier.Hom Pc Pc B) (Cm : Matrix Y Y ℂ) :
    concatGen w Pc (Y := Y) * (((1 : Matrix (F.Tup w) (F.Tup w) ℂ) ⊗ₖ B) ⊗ₖ ((1 : Matrix (F.Tup w) (F.Tup w) ℂ) ⊗ₖ Cm)) =
      ((1 : Matrix (F.Tup w) (F.Tup w) ℂ) ⊗ₖ (B ⊗ₖ Cm)) * concatGen w Pc (Y := Y) := by
  have key : ∀ (η : F.Tup w → ℂ) (g : F.Tup w) (x : X) (n : F.Tup w) (s : X),
      ∑ s₁, adjRight F w Pc η (g, x) (n, s₁) * B s₁ s = ∑ x', B x x' * adjRight F w Pc η (g, x') (n, s) := by
    intro η g x n s
    have h := congrFun (congrFun (adjRight_carrierHom w Pc Pc B hB η) (g, x)) (n, s)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul,
      zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Finset.sum_ite_irrel, Finset.sum_const_zero] at h
    exact h.symm
  rw [concatGen_eq_submatrix]
  ext ⟨g, x, y⟩ ⟨⟨n, s⟩, ⟨n', s'⟩⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.submatrix_apply, id_eq, genSplit, concatSplitGen,
    Equiv.prodAssoc_symm_apply, Matrix.of_apply, kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero]
  have e1 : ∀ x₁, adjRight F w Pc (Pi.single n' 1) (g, x) (n, x₁) * (B x₁ s * Cm y s') =
      (adjRight F w Pc (Pi.single n' 1) (g, x) (n, x₁) * B x₁ s) * Cm y s' := fun _ => by ring
  have e2 : ∀ x₁, B x x₁ * Cm y s' * adjRight F w Pc (Pi.single n' 1) (g, x₁) (n, s) =
      (B x x₁ * adjRight F w Pc (Pi.single n' 1) (g, x₁) (n, s)) * Cm y s' := fun _ => by ring
  simp only [e1, e2, ← Finset.sum_mul, key]

end Concat


section Strings

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  (M : pair.ShoreMatrices C finite charts)
  (K : KindCharts (FramedCyclicPresentation.localPalette D period) (shoreFamily M) q)
  {N : ℕ} (sort : Fin N → Bool)

/-- **The string `U = S S'` read as the pair `(S, S')`.** -/
def appendCore (S S' U : List Bool) (h : S ++ S' = U) : Matrix (strType q U) (strType q S × strType q S') ℂ :=
  Matrix.of fun t p => if strAppendEquiv S S' (Equiv.cast (congrArg (strType q) h.symm) t) = p then 1 else 0

/-- **The cap of the leg on the two letters `Vᵛ V` in the middle of `S Vᵛ V S'`**, on the strings themselves. -/
def capCore (S S' U : List Bool) (h : S ++ S' = U) :
    Matrix (strType q U) (strType q (S ++ (false :: true :: S'))) ℂ :=
  Matrix.of fun a b =>
    let z := strAppendEquiv S S' (Equiv.cast (congrArg (strType q) h.symm) a)
    let y := strAppendEquiv S (false :: true :: S') b
    if z.1 = y.1 ∧ (capLetters S' y.2).1 = (capLetters S' y.2).2.1 ∧ z.2 = (capLetters S' y.2).2.2 then 1 else 0

theorem capJunction_eq_kron (S S' U : List Bool) (h : S ++ S' = U) :
    capJunction M sort S S' U h =
      (1 : Matrix (CodeFamily.Tup (shoreFamily M) sort) (CodeFamily.Tup (shoreFamily M) sort) ℂ) ⊗ₖ capCore S S' U h := by
  ext ⟨g, a⟩ ⟨g', b⟩
  simp only [capJunction, capCore, Matrix.of_apply, kroneckerMap_apply, Matrix.one_apply]
  by_cases hg : g = g'
  · subst hg
    simp only [true_and, if_true, one_mul]
  · simp [hg]

theorem strConcatTo_eq_appendCore (S S' U : List Bool) (h : S ++ S' = U) :
    strConcatTo K sort S S' U h =
      ((1 : Matrix (CodeFamily.Tup (shoreFamily M) sort) (CodeFamily.Tup (shoreFamily M) sort) ℂ) ⊗ₖ
        appendCore S S' U h) * concatGen sort (K.strCarrier S) (Y := strType q S') := by
  ext ⟨g, t⟩ ⟨⟨n, s⟩, ⟨n', s'⟩⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single g]
  · rw [Fintype.sum_eq_single (strAppendEquiv S S' (Equiv.cast (congrArg (strType q) h.symm) t))]
    · simp only [kroneckerMap_apply, Matrix.one_apply, if_true, one_mul, appendCore, Matrix.of_apply, if_true]
      rfl
    · intro p hp
      have hp' : ¬ (strAppendEquiv S S' (Equiv.cast (congrArg (strType q) h.symm) t) = p) := fun e => hp e.symm
      simp only [kroneckerMap_apply, Matrix.one_apply, if_true, one_mul, appendCore, Matrix.of_apply]
      rw [if_neg hp', zero_mul]
  · intro g' _ hg'
    exact Finset.sum_eq_zero fun _ _ => by simp [kroneckerMap_apply, Matrix.one_apply, Ne.symm hg']
  · simp

end Strings


section One

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite S.charts)

namespace Corner

local notation "p1" => placeOne (shoreFamily M) (listR 1) 0 S.charts.right.referenceClass

theorem adjLeft_p1_ins (X : Type) [Fintype X] [DecidableEq X] :
    adjLeft (Y := X) (shoreFamily M) (listR 1) p1 * listPlaceIns M 0 0 X = listPlaceIns M 0 0 X := by
  ext ⟨z, x⟩ x'
  rw [adjLeft, listLeft_pR M 1 0, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [kroneckerMap_apply, Matrix.diagonal_apply, Matrix.one_apply, listPlaceIns, Matrix.of_apply, ite_mul,
    one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [p1_apply M z]
  by_cases h : z = refTup M
  · have h0 := (refTup_iff M z).2 h
    simp [h, h0]
  · simp [h]

theorem adjRight_p1_ins (T : List Bool) :
    adjRight (shoreFamily M) (listR 1) ((shoreKindCharts M).strCarrier T) p1 * listPlaceIns M 0 0 (strType q T) =
      listPlaceIns M 0 0 (strType q T) * refBlock M T := by
  have hR := returning_one M T
  have hJ := listPlaceIns_iso M (strType q T)
  calc adjRight (shoreFamily M) (listR 1) ((shoreKindCharts M).strCarrier T) p1 * listPlaceIns M 0 0 (strType q T)
      = adjRight (shoreFamily M) (listR 1) ((shoreKindCharts M).strCarrier T) p1 *
          (adjLeft (shoreFamily M) (listR 1) p1 * listPlaceIns M 0 0 (strType q T)) := by rw [adjLeft_p1_ins]
    _ = returning (shoreKindCharts M) (listR 1) p1 T * listPlaceIns M 0 0 (strType q T) := by
        rw [← Matrix.mul_assoc, ← adjLeft_adjRight_comm]; rfl
    _ = _ := by rw [hR, Matrix.mul_assoc, hJ, Matrix.mul_one]

/-- **The concatenation at one number**, on the strings: `ε (J ⊗ J) = J (B_R ⊗ 1)`. -/
theorem concatGen_one_ins (T : List Bool) (Y : Type) [Fintype Y] [DecidableEq Y] :
    concatGen (listR 1) ((shoreKindCharts M).strCarrier T) (Y := Y) *
        (listPlaceIns M 0 0 (strType q T) ⊗ₖ listPlaceIns M 0 0 Y) =
      listPlaceIns M 0 0 (strType q T × Y) * (refBlock M T ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  have hA := adjRight_p1_ins M T
  have hs : (Pi.single (refTup M) 1 : ListTup M 1 → ℂ) = p1 := by
    funext z; rw [p1_apply, Pi.single_apply]
  ext ⟨g, x, y⟩ ⟨s, s'⟩
  have e := congrFun (congrFun hA (g, x)) s
  rw [concatGen_eq_submatrix, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Matrix.submatrix_apply, id_eq, genSplit, concatSplitGen,
    Equiv.prodAssoc_symm_apply, Matrix.of_apply, kroneckerMap_apply, listPlaceIns, mul_ite, mul_one, mul_zero,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Matrix.mul_apply, Matrix.one_apply] at e ⊢
  by_cases hy : y = s'
  · subst hy
    have hr : ∀ x₁, ∑ x₂, adjRight (shoreFamily M) (listR 1) ((shoreKindCharts M).strCarrier T) (Pi.single x₂ 1)
        (g, x) (x₁, s) * (p1 x₁ * p1 x₂) =
        adjRight (shoreFamily M) (listR 1) ((shoreKindCharts M).strCarrier T) p1 (g, x) (x₁, s) * p1 x₁ := by
      intro x₁
      rw [Finset.sum_eq_single (refTup M)]
      · rw [hs, p1_apply M (refTup M), if_pos rfl, mul_one]
      · intro x₂ _ hx; rw [p1_apply M x₂, if_neg hx]; simp
      · simp
    simp only [if_true, hr, e]
    rw [Finset.sum_eq_single x]
    · simp
    · intro x₁ _ hx; simp [Ne.symm hx]
    · simp
  · simp [hy]

end Corner

end One


section RowsAssembly

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces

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
  (positive : 0 < q) (d : SymPlGH.Evaluation.Odd.Fine.FineCodeData M.X S.charts.right S.charts.left)
  (hfin : FinitePowerRays (transportedProjection (Corner.transferAmbPass M 1) (Corner.transferRangeProj M 1 0)))

namespace Corner

local notation "p1" => placeOne (shoreFamily M) (listR 1) 0 S.charts.right.referenceClass

theorem kron_one_listPlaceIns {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (Cm : Matrix Y X ℂ) :
    ((1 : Matrix (ListTup M 1) (ListTup M 1) ℂ) ⊗ₖ Cm) * listPlaceIns M 0 0 X = listPlaceIns M 0 0 Y * Cm := by
  ext ⟨z, y⟩ x
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [kroneckerMap_apply, Matrix.one_apply, listPlaceIns, Matrix.of_apply, ite_mul, one_mul, zero_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

/-- **The contraction at one number, stripped of the list coordinate**: `Θ_U ε (Θ^* ⊗ Θ^*) = B_U cap (B ⊗ B)`. -/
theorem strip_capConcat (S₁ S₂ U : List Bool) (h : S₁ ++ S₂ = U) :
    stripTheta M U * capConcatTo M (shoreKindCharts M) (listR 1) p1 S₁ S₂ U h *
        ((stripTheta M (S₁ ++ [false]))ᴴ ⊗ₖ (stripTheta M (true :: S₂))ᴴ) =
      refBlock M U * ((capCore (q := q) S₁ S₂ U h * appendCore (q := q) (S₁ ++ [false]) (true :: S₂)
        (S₁ ++ (false :: true :: S₂)) (append_cap_junction S₁ S₂) :
          Matrix (strType q U) (strType q (S₁ ++ [false]) × strType q (true :: S₂)) ℂ) *
        (refBlock M (S₁ ++ [false]) ⊗ₖ refBlock M (true :: S₂))) := by
  set X := S₁ ++ [false]
  set Y := true :: S₂
  set W := S₁ ++ (false :: true :: S₂)
  have iX := listPlaceIns_iso M (strType q X)
  have iY := listPlaceIns_iso M (strType q Y)
  have iU := listPlaceIns_iso M (strType q U)
  have rX : returning (shoreKindCharts M) (listR 1) p1 X * ((listPlaceIns M 0 0 (strType q X)) * refBlock M X) = (listPlaceIns M 0 0 (strType q X)) * refBlock M X := by
    rw [returning_one, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (listPlaceIns M 0 0 (strType q X))ᴴ, iX, Matrix.one_mul, refBlock_idem]
  have rY : returning (shoreKindCharts M) (listR 1) p1 Y * ((listPlaceIns M 0 0 (strType q Y)) * refBlock M Y) = (listPlaceIns M 0 0 (strType q Y)) * refBlock M Y := by
    rw [returning_one, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (listPlaceIns M 0 0 (strType q Y))ᴴ, iY, Matrix.one_mul, refBlock_idem]
  have rU : (listPlaceIns M 0 0 (strType q U))ᴴ * returning (shoreKindCharts M) (listR 1) p1 U * (listPlaceIns M 0 0 (strType q U)) = refBlock M U := by
    rw [returning_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc, iU, Matrix.one_mul, Matrix.mul_assoc, iU,
      Matrix.mul_one]
  have hc := concatGen_one_ins M X (strType q Y)
  have hcap := kron_one_listPlaceIns M (capCore (q := q) S₁ S₂ U h)
  have happ := kron_one_listPlaceIns M (appendCore (q := q) X Y W (append_cap_junction S₁ S₂))
  have eT : ∀ T : List Bool, (stripTheta M T)ᴴ = listPlaceIns M 0 0 (strType q T) * refBlock M T := fun T => by
    rw [stripTheta, conjTranspose_mul, conjTranspose_conjTranspose, refBlock_herm]
  have hB : (refBlock M X ⊗ₖ (1 : Matrix (strType q Y) (strType q Y) ℂ)) * (refBlock M X ⊗ₖ refBlock M Y) =
      refBlock M X ⊗ₖ refBlock M Y := by
    rw [← mul_kronecker_mul, refBlock_idem, Matrix.one_mul]
  unfold capConcatTo
  rw [capJunction_eq_kron, strConcatTo_eq_appendCore, eT, eT, stripTheta]
  simp only [Matrix.mul_assoc]
  rw [← mul_kronecker_mul, rX, rY, mul_kronecker_mul, ← Matrix.mul_assoc (concatGen _ _), hc, Matrix.mul_assoc,
    ← Matrix.mul_assoc (_ ⊗ₖ appendCore X Y W _), happ, Matrix.mul_assoc,
    ← Matrix.mul_assoc (_ ⊗ₖ capCore S₁ S₂ U h), hcap, Matrix.mul_assoc,
    ← Matrix.mul_assoc (returning _ _ _ U)]
  rw [returning_one M U]
  simp only [Matrix.mul_assoc]
  have kJ : ∀ {Z : Type} (Zm : Matrix (strType q U) Z ℂ),
      (listPlaceIns M 0 0 (strType q U))ᴴ * (listPlaceIns M 0 0 (strType q U) * Zm) = Zm := fun Zm => by
    rw [← Matrix.mul_assoc, iU, Matrix.one_mul]
  rw [kJ, ← Matrix.mul_assoc (refBlock M U), refBlock_idem, hB, kJ]


include xfer roots conj keep positive d hfin in
/-- **(8a) for the passages of the fine classes of rows**, at every place of a list of any sort, from (8a) for the
passages at one number of the coarse classes of columns. -/
theorem rowsPass_capConcat
    (h₁ : CapConcatPasses M (shoreKindCharts M) (listR 1) p1 (stringPass M 1 0))
    {N : ℕ} (sort : Fin N → Bool) {pc : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc) :
    CapConcatPasses M (shoreKindCharts M) sort pc (rowsPass M sort pc) := by
  intro S₁ S₂ U h hS₁ hS₂
  set X := S₁ ++ [false]
  set Y := true :: S₂
  have hon : ∀ T, PassageOnRange (returning (shoreKindCharts M) (listR 1) p1 T) (stringPass M 1 0 T) :=
    fun T => stringPass_onRange M 1 0 hfin Nat.one_pos T
  have hR1 : returning (shoreKindCharts M) (listR 1) p1 U * capConcatTo M (shoreKindCharts M) (listR 1) p1 S₁ S₂ U h =
      capConcatTo M (shoreKindCharts M) (listR 1) p1 S₁ S₂ U h := by
    unfold capConcatTo
    simp only [← Matrix.mul_assoc]
    rw [(stripTheta_data M U).E_idem]
  have hk := (passesHostMap_iff_commutesPass _ _ _ _).1 (h₁ S₁ S₂ U h hS₁ hS₂)
  have hs := commutesPass_succ_theta (stripTheta_data M X) (stripTheta_data M Y) (stripTheta_data M U)
    (hon X).commutesPass_proj (hon Y).commutesPass_proj hR1 hk
  rw [strip_capConcat] at hs
  set fs := refBlock M U * ((capCore (q := q) S₁ S₂ U h * appendCore (q := q) X Y (S₁ ++ (false :: true :: S₂))
    (append_cap_junction S₁ S₂) : Matrix (strType q U) (strType q X × strType q Y) ℂ) *
    (refBlock M X ⊗ₖ refBlock M Y)) with hfs
  have hc := concatGen_commutes sort M.DL ((shoreKindCharts M).strCarrier X) (stripPass M X)
    (stripPass_hom M xfer roots conj keep positive hfin d X) (stripPass M Y)
  have h0 := hc.passComp ((CommutesPass.passOne (cX := listRhoPass (shoreFamily M) sort M.DL)).passKron hs)
  have hRX := rowListPass_returning M xfer roots conj keep positive d hfin sort hpc X
  have hRY := rowListPass_returning M xfer roots conj keep positive d hfin sort hpc Y
  have hRU := rowListPass_returning M xfer roots conj keep positive d hfin sort hpc U
  have h0' := ((hRX.passKron hRY).passComp h0).passComp hRU
  have hf0 : returning (shoreKindCharts M) sort pc U * (returning (shoreKindCharts M) sort pc U *
      ((((1 : Matrix ((shoreFamily M).Tup sort) ((shoreFamily M).Tup sort) ℂ) ⊗ₖ fs) *
        concatGen sort ((shoreKindCharts M).strCarrier X) (Y := strType q Y)) *
        (returning (shoreKindCharts M) sort pc X ⊗ₖ returning (shoreKindCharts M) sort pc Y))) =
      returning (shoreKindCharts M) sort pc U *
      ((((1 : Matrix ((shoreFamily M).Tup sort) ((shoreFamily M).Tup sort) ℂ) ⊗ₖ fs) *
        concatGen sort ((shoreKindCharts M).strCarrier X) (Y := strType q Y)) *
        (returning (shoreKindCharts M) sort pc X ⊗ₖ returning (shoreKindCharts M) sort pc Y)) := by
    rw [← Matrix.mul_assoc, returning_idem' M hpc U]
  have hr := commutesPass_succ_theta (rowsTheta_data M sort hpc X) (rowsTheta_data M sort hpc Y)
    (rowsTheta_data M sort hpc U) hRX hRY hf0 h0'
  rw [passesHostMap_iff_commutesPass]
  have hBX : Carrier.Hom ((shoreKindCharts M).strCarrier X) ((shoreKindCharts M).strCarrier X) (refBlock M X) :=
    fun s a b => refBlock_comm M X s a b
  have hKC := concatGen_kron_comm sort ((shoreKindCharts M).strCarrier X) (refBlock M X) hBX (refBlock M Y)
  have lX : ((1 : Matrix ((shoreFamily M).Tup sort) ((shoreFamily M).Tup sort) ℂ) ⊗ₖ refBlock M X) *
      returning (shoreKindCharts M) sort pc X = returning (shoreKindCharts M) sort pc X := by
    have e := congrArg conjTranspose (returning_refBlock M hpc X)
    rwa [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, refBlock_herm, returning_herm M hpc] at e
  have lY : ((1 : Matrix ((shoreFamily M).Tup sort) ((shoreFamily M).Tup sort) ℂ) ⊗ₖ refBlock M Y) *
      returning (shoreKindCharts M) sort pc Y = returning (shoreKindCharts M) sort pc Y := by
    have e := congrArg conjTranspose (returning_refBlock M hpc Y)
    rwa [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, refBlock_herm, returning_herm M hpc] at e
  have e : capConcatTo M (shoreKindCharts M) sort pc S₁ S₂ U h =
      returning (shoreKindCharts M) sort pc U * (returning (shoreKindCharts M) sort pc U *
        ((((1 : Matrix ((shoreFamily M).Tup sort) ((shoreFamily M).Tup sort) ℂ) ⊗ₖ fs) *
          concatGen sort ((shoreKindCharts M).strCarrier X) (Y := strType q Y)) *
          (returning (shoreKindCharts M) sort pc X ⊗ₖ returning (shoreKindCharts M) sort pc Y))) *
        ((returning (shoreKindCharts M) sort pc X)ᴴ ⊗ₖ (returning (shoreKindCharts M) sort pc Y)ᴴ) := by
    rw [returning_herm M hpc X, returning_herm M hpc Y, ← Matrix.mul_assoc, returning_idem' M hpc U]
    simp only [Matrix.mul_assoc]
    rw [← mul_kronecker_mul, returning_idem' M hpc X, returning_idem' M hpc Y, hfs, ← oneKron_mul_oneKron,
      ← oneKron_mul_oneKron]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (_ ⊗ₖ (refBlock M X ⊗ₖ refBlock M Y)), ← hKC, Matrix.mul_assoc, ← mul_kronecker_mul,
      lX, lY, ← Matrix.mul_assoc (returning _ _ _ U), returning_refBlock M hpc U]
    unfold capConcatTo
    rw [capJunction_eq_kron, strConcatTo_eq_appendCore, ← oneKron_mul_oneKron]
    simp only [Matrix.mul_assoc]
    rfl
  rw [e]
  exact hr

end Corner

end RowsAssembly

end SymPlGH.Paper.Section15Steps
