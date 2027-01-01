module

public import SymPlGH.Evaluation.Odd.Structure.AlgebraChartR
public import SymPlGH.Evaluation.Odd.Structure.AlgebraSuppL
public import SymPlGH.Evaluation.Odd.Structure.ShorePairData

@[expose] public section

attribute [local simp] Function.swap

/-!
# The full support of the sources of the moves for `N' = F(A_R)`, and the algebra `B` of the charts
(Theorem 44.3, Lemma 15.16)

Theorem 44.3 (for the vertical full support one uses a chart: for any COPY
carrier with natural isometry `J : A → P ⊗ Q` and action `a` satisfying `(a ⊗ 1)(1 ⊗ J) = J Δ^*` up to associators,
the opened chart intertwines the left regular action; the right multiplications by the `q_j`), Lemma 15.16
(the mirror statement for `N_R := F(A_R)`).

* `OuterOpening.copyAlg`: the opened COPY algebra of a COPY carrier of any code family, on the object of the opened
  carrier, with its product (`copyAlg_mul`); `ShoreMatrices.copyAlg` at the outer family;
* `ShorePair.NalgR`, `ShorePair.LeftPosFull`, `ShorePair.RightPosCentral`: `N' = F(A_R)` at the two shores of a
  support pair over a code family, the fullness of the left positions and the centrality of the right positions in
  `N'` (Section 44);
* the inclusion argument of `AlgebraSuppL` for any COPY carrier `A`, a natural map `J : A → P ⊗ Q` and a natural left
  action `act : A ⊗ P → P` with `(act ⊗ 1) a (1 ⊗ J) = J Δ^*` (`gMul_incl`, `gMul_inclMid`);
* `chart_contract`, `ShoreMatrices.actW_hom`, `actD_hom`: the chart `(U ⊗ Ū) Δ : A_R → V ⊗ Vᵛ` contracted against
  `V` with the cap is the action `U Δ^* (1 ⊗ U^*)` of `A_R` on `V`, natural for both outer codes (and `Ū Δ^* (1 ⊗ Ū^*)`
  on `Vᵛ` from `(Ū ⊗ U) Δ`); `act_assoc_chart`: this action satisfies the identity above for the chart;
* `ShoreMatrices.chartW_hom_of`, `chartD_hom_of`: the charts are `q⁻¹ (H ⊗ H̄) Δ` and `q⁻¹ (H̄ ⊗ H) Δ`, natural from
  natural maps `R₁ → V` by `H`, `R_v → Vᵛ` by `H̄` and the copies `A_R → R₁ ⊗ R_v`, `A_R → R_v ⊗ R₁`;
* `ShoreMatrices.algRπW_supp`, `algRπD_supp`: **the full support of the sources for `N'`** on `W Wᵛ` and `Wᵛ W`, from
  the fullness of the left positions in `N'` (`LeftPosFull`, Lemma 15.16 for `N'`) and the centrality of the right
  positions in `N'` (`RightPosCentral`, Lemma 15.16 for `N'`);
* `ShoreMatrices.chartAlgebraR`: **the complete `AlgebraPre` of `N'`** (own positions `z^R`, opposite `z^L`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces.Pair SymPlGH.TwoSorted
open scoped Kronecker

section ActMatrices

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- The associator matrix intertwines the two bracketings of a threefold Kronecker product. -/
theorem assocMat_kron (A B C : Matrix Y Y ℂ) :
    Carrier.assocMat Y Y Y * (A ⊗ₖ (B ⊗ₖ C)) = ((A ⊗ₖ B) ⊗ₖ C) * Carrier.assocMat Y Y Y := by
  ext ⟨⟨a, b⟩, c⟩ ⟨a', ⟨b', c'⟩⟩
  rw [Carrier.assocMat_mul_apply, Carrier.mul_assocMat_apply]
  simp only [kroneckerMap_apply]
  ring

/-- **The action `A Δ^* (1 ⊗ A^*)` intertwines the product with the chart `(A ⊗ B) Δ`**:
`(act ⊗ 1) a (1 ⊗ (A ⊗ B) Δ) = (A ⊗ B) Δ Δ^*` for `A^* A = 1`. -/
theorem act_assoc_chart (A B : Matrix Y Y ℂ) (hA : Aᴴ * A = 1) :
    ((A * (coordinateCopy (C := Y))ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ Aᴴ)) ⊗ₖ (1 : Matrix Y Y ℂ)) *
        (Carrier.assocMat Y Y Y * ((1 : Matrix Y Y ℂ) ⊗ₖ ((A ⊗ₖ B) * coordinateCopy (C := Y)))) =
      (A ⊗ₖ B) * coordinateCopy (C := Y) * (coordinateCopy (C := Y))ᴴ := by
  have e1 : (1 : Matrix Y Y ℂ) ⊗ₖ ((A ⊗ₖ B) * coordinateCopy (C := Y)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ (A ⊗ₖ B)) * ((1 : Matrix Y Y ℂ) ⊗ₖ coordinateCopy (C := Y)) := by
    rw [← mul_kronecker_mul, Matrix.one_mul]
  have e2 : (A * (coordinateCopy (C := Y))ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ Aᴴ)) ⊗ₖ (1 : Matrix Y Y ℂ) *
      (((1 : Matrix Y Y ℂ) ⊗ₖ A) ⊗ₖ B) = (A ⊗ₖ B) * ((coordinateCopy (C := Y))ᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) := by
    rw [← mul_kronecker_mul, Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, hA, one_kronecker_one,
      Matrix.mul_one, Matrix.one_mul, ← mul_kronecker_mul, Matrix.mul_one]
  rw [e1, ← Matrix.mul_assoc (Carrier.assocMat Y Y Y), assocMat_kron, Matrix.mul_assoc _ (Carrier.assocMat Y Y Y),
    ← Matrix.mul_assoc, e2, Matrix.mul_assoc, copy_assoc_copy, Matrix.mul_assoc]

/-- The generic product identity in the coordinates of the openings. -/
theorem one_kron_act_identity {R : Type} [Fintype R] [DecidableEq R] (act : Matrix Y (Y × Y) ℂ)
    (J : Matrix (Y × Y) Y ℂ)
    (hid : (act ⊗ₖ (1 : Matrix Y Y ℂ)) * (Carrier.assocMat Y Y Y * ((1 : Matrix Y Y ℂ) ⊗ₖ J)) =
      J * (coordinateCopy (C := Y))ᴴ) :
    ((1 : Matrix R R ℂ) ⊗ₖ J) * ((1 : Matrix R R ℂ) ⊗ₖ (coordinateCopy (C := Y))ᴴ) =
      ((1 : Matrix R R ℂ) ⊗ₖ (act ⊗ₖ (1 : Matrix Y Y ℂ))) * ((1 : Matrix R R ℂ) ⊗ₖ Carrier.assocMat Y Y Y) *
        ((1 : Matrix R R ℂ) ⊗ₖ ((1 : Matrix Y Y ℂ) ⊗ₖ J)) := by
  simp only [← mul_kronecker_mul, Matrix.one_mul]
  rw [Matrix.mul_assoc, hid]

/-- The entry of the right unitor matrix times `K` at `(x, v)` is `K (x, ()) v`. -/
theorem rightUnitorMat_mul_apply {V : Type} [Fintype V] (K : Matrix (Y × Unit) V ℂ) (x : Y) (v : V) :
    (Carrier.rightUnitorMat Y * K) x v = K (x, ()) v := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (x, ())]
  · simp [Carrier.rightUnitorMat]
  · rintro ⟨y, u⟩ _ h
    have hy : y ≠ x := fun e => h (by rw [e])
    simp [Carrier.rightUnitorMat, hy]
  · simp

/-- Entry formula for `(1 ⊗ C) K` as a sum. -/
theorem one_kron_mul_entry {U W' V : Type} [Fintype U] [Fintype W'] [Fintype V] (C : Matrix U W' ℂ)
    (K : Matrix (Y × W') V ℂ) (y : Y) (u : U) (v : V) :
    (((1 : Matrix Y Y ℂ) ⊗ₖ C) * K) (y, u) v = ∑ w, C u w * K (y, w) v := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single y]
  · simp [kroneckerMap_apply]
  · intro y' _ hy
    simp [kroneckerMap_apply, Ne.symm hy]
  · simp

/-- The entry of the all-ones row times the adjoint COPY at `(d, e)` is `1` when `d = e`, and `0`
    otherwise. -/
theorem onesRow_copyAdj_apply (d e : Y) :
    (Carrier.onesRow Y * (coordinateCopy (C := Y))ᴴ) () (d, e) = if d = e then 1 else 0 := by
  rw [Matrix.mul_apply]
  by_cases h : d = e
  · subst h
    rw [Finset.sum_eq_single d, copy_adj_apply, ite_eq_left rfl, ite_eq_left rfl]
    · simp [Carrier.onesRow]
    · intro z _ hz
      rw [copy_adj_apply, ite_eq_right (fun e' => hz (congrArg Prod.fst e').symm), mul_zero]
    · simp
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun z _ => ?_
    rw [copy_adj_apply, ite_eq_right, mul_zero]
    intro e'
    exact h ((congrArg Prod.fst e').trans (congrArg Prod.snd e').symm)

/-- **Contracting the second leg of `J` against an incoming letter**: `ρ (1 ⊗ ⟨Ω|) a^{-1} (J ⊗ 1)` has the entries
`J (x, b) a`. -/
theorem chartContract_apply {Z : Type} [Fintype Z] [DecidableEq Z] (J : Matrix (Y × Y) Z ℂ) (x : Y) (a : Z)
    (b : Y) :
    (Carrier.rightUnitorMat Y * ((1 : Matrix Y Y ℂ) ⊗ₖ (Carrier.onesRow Y * (coordinateCopy (C := Y))ᴴ)) *
      (Carrier.assocMat Y Y Y)ᴴ * (J ⊗ₖ (1 : Matrix Y Y ℂ))) x (a, b) = J (x, b) a := by
  simp only [Matrix.mul_assoc]
  rw [rightUnitorMat_mul_apply, one_kron_mul_entry, Fintype.sum_prod_type]
  simp only [assocMat_adj_mul_apply, onesRow_copyAdj_apply, kroneckerMap_apply, Matrix.one_apply, ite_mul,
    one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **The action carried by a chart**: contracting the second leg of `(A ⊗ B) Δ` against an incoming letter gives
`A Δ^* (1 ⊗ Bᵀ)`. -/
theorem chart_contract (A B : Matrix Y Y ℂ) :
    Carrier.rightUnitorMat Y * ((1 : Matrix Y Y ℂ) ⊗ₖ (Carrier.onesRow Y * (coordinateCopy (C := Y))ᴴ)) *
      (Carrier.assocMat Y Y Y)ᴴ * (((A ⊗ₖ B) * coordinateCopy (C := Y)) ⊗ₖ (1 : Matrix Y Y ℂ)) =
    A * (coordinateCopy (C := Y))ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ Bᵀ) := by
  ext x ⟨a, b⟩
  rw [chartContract_apply, kron_mul_copy_apply]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, copy_adj_apply, Prod.mk.injEq, kroneckerMap_apply,
    Matrix.one_apply, transpose_apply, ite_and, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.sum_eq_single a (fun x1 _ h => by simp [h]) (by simp)]
  simp

/-- The transpose of the entrywise conjugate is the adjoint. -/
theorem map_star_transpose_eq (U : Matrix Y Y ℂ) : (U.map star)ᵀ = Uᴴ := by
  ext a b
  simp [conjTranspose_apply]

/-- `F(J) F(1)` on the unit carries the ones to the cup when `J = (U ⊗ Ū) Δ`. -/
theorem one_kron_chart_ones {R : Type} [Fintype R] [DecidableEq R] (U : Matrix Y Y ℂ) (hU' : U * Uᴴ = 1) :
    ((1 : Matrix R R ℂ) ⊗ₖ ((U ⊗ₖ U.map star) * coordinateCopy (C := Y))) * ((1 : Matrix R R ℂ) ⊗ₖ onesCol Y) =
      (1 : Matrix R R ℂ) ⊗ₖ (coordinateCopy (C := Y) * (Carrier.onesRow Y)ᴴ) := by
  rw [← mul_kronecker_mul, Matrix.one_mul, onesCol_eq_onesRow_adj, kron_star_copy_ones U hU']

/-- `F(J) F(1)` on the unit carries the ones to the adjoint cap when `J = (Ū ⊗ U) Δ`. -/
theorem one_kron_chart_ones' {R : Type} [Fintype R] [DecidableEq R] (U : Matrix Y Y ℂ) (hU' : U * Uᴴ = 1) :
    ((1 : Matrix R R ℂ) ⊗ₖ ((U.map star ⊗ₖ U) * coordinateCopy (C := Y))) * ((1 : Matrix R R ℂ) ⊗ₖ onesCol Y) =
      (1 : Matrix R R ℂ) ⊗ₖ (Carrier.onesRow Y * (coordinateCopy (C := Y))ᴴ)ᴴ := by
  rw [← mul_kronecker_mul, Matrix.one_mul, onesCol_eq_onesRow_adj, star_kron_copy_ones U hU', copy_cap_adj]

end ActMatrices

namespace OuterOpening

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} (O : OuterOpening F) {r : ℕ}
  {V : Matrix (Fin O.k) (Fin r) ℂ} (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg) {q : ℕ}
  {A0 : F.Carrier (Fin q)} (hM : ∀ t, CarrierMagic (A0.pass t)) (hU : ∀ t, CarrierRowUnit (A0.pass t))
  (pA : CPass O.res V A0)

/-- **The opened COPY algebra `F(A)`** of a COPY carrier of a code family, on the object of the opened carrier. -/
abbrev copyAlg : FrobeniusAlgebra (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)) :=
  { BalObj.toBimFrobenius (openedFrobeniusAlgebra (fun _ : Unit => carrierLetterData O.res A0 hV hp hM hU pA) ())
    with obj := (carrierData O.res A0 hV hp pA).letter }

/-- The product of the copy algebra is the tensor comparison followed by the carrier map of the
    coordinate merge. -/
theorem copyAlg_mul : (O.copyAlg hV hp hM hU pA).mul =
    (carrierTensorIso O.res A0 A0 hV hp pA pA (passesCarrier_tensor O.res hV hp _ _ pA pA)).hom ≫
      carrierHom O.res hV hp (Carrier.hom_copy_of_carrierMagic A0 hM)
        (passesCarrier_tensor O.res hV hp _ _ pA pA) pA :=
  letterMul_eq O.res A0 coordinateCopy_specialDaggerFrobenius hV hp
    (Carrier.hom_copy_of_carrierMagic A0 hM) (hom_onesCol A0 hU) pA (passesCarrier_tensor O.res hV hp _ _ pA pA)

end OuterOpening

/-! ### `N' = F(A_R)` at the two shores of a support pair -/

namespace ShorePair

variable {σ' : Type} [Fintype σ'] [DecidableEq σ'] {F : CodeFamily σ'} {e : Bool → σ'} {pt : ∀ b, F.X (e b)}
  {q : ℕ} (P : ShorePair F e pt q) (O : OuterOpening F) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg) (pA : CPass O.res V P.L.A)

/-- **`N' = F(A_R)`** with the COPY product, on the object `F(A_R)`: the host factor of the left shore, the neutral
carrier of the mirror shore. -/
abbrev NalgR : FrobeniusAlgebra (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)) :=
  O.copyAlg hV hp P.L.A_magic P.L.A_rowUnit pA

/-- **Every left position is full in `N'`** (Lemma 15.16): `h m^* (r(z^L_x) ⊗ 1) m = 1`. -/
def LeftPosFull : Prop := ∀ x : Fin (F.slotCount O.sort (e false)), ∃ h : ℂ,
  h • (Chains.BimCat.adj (P.NalgR O hV hp pA).mul ≫
    (unitRight (P.leftPosS O hV x) (P.NalgR O hV hp pA).obj ▷ (P.NalgR O hV hp pA).obj) ≫
    (P.NalgR O hV hp pA).mul) = 𝟙 (P.NalgR O hV hp pA).obj

/-- **Every right position commutes with `N'`** (Lemma 15.16). -/
def RightPosCentral : Prop := ∀ o : Fin (F.slotCount O.sort (e true)),
  UnitCommutes (P.rightPosS O hV o) (P.NalgR O hV hp pA).obj

end ShorePair

namespace OddSupportPair.ShoreMatrices

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite charts)
  (O : OuterOpening (outerCodeFamily _ _ M.hL M.hR)) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)

/-! ### The opened COPY algebra of a COPY carrier -/

section CopyAlg

variable {A0 : M.outerFamily.Carrier (Fin q)} (hM : ∀ t, CarrierMagic (A0.pass t))
  (hU : ∀ t, CarrierRowUnit (A0.pass t)) (pA : CPass O.res V A0)

/-- **The opened COPY algebra `F(A)`** of a COPY carrier, on the object of the opened carrier. -/
abbrev copyAlg : FrobeniusAlgebra (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)) :=
  O.copyAlg hV hp hM hU pA

/-- The product of the copy algebra is the tensor comparison followed by the carrier map of the
    coordinate merge. -/
theorem copyAlg_mul : (M.copyAlg O hV hp hM hU pA).mul =
    (carrierTensorIso O.res A0 A0 hV hp pA pA (passesCarrier_tensor O.res hV hp _ _ pA pA)).hom ≫
      carrierHom O.res hV hp (Carrier.hom_copy_of_carrierMagic A0 hM)
        (passesCarrier_tensor O.res hV hp _ _ pA pA) pA :=
  O.copyAlg_mul hV hp hM hU pA

end CopyAlg

/-! ### The inclusion argument for a COPY carrier -/

section GInclusion

variable {A0 Pc Qc : M.outerFamily.Carrier (Fin q)} (hM : ∀ t, CarrierMagic (A0.pass t))
  (hU : ∀ t, CarrierRowUnit (A0.pass t)) (pA : CPass O.res V A0) (pP : CPass O.res V Pc) (pQ : CPass O.res V Qc)
  {actM : Matrix (Fin q) (Fin q × Fin q) ℂ} {jM : Matrix (Fin q × Fin q) (Fin q) ℂ}
  (hact : Carrier.Hom (A0.tensor Pc) Pc actM) (hj : Carrier.Hom A0 (Pc.tensor Qc) jM)

/-- The opening `F(J) : F(A) → F(P ⊗ Q)`. -/
abbrev gJ : (carrierData O.res A0 hV hp pA).letter ⟶
    (carrierData O.res (Pc.tensor Qc) hV hp (passesCarrier_tensor O.res hV hp _ _ pP pQ)).letter :=
  carrierHom O.res hV hp hj pA (passesCarrier_tensor O.res hV hp _ _ pP pQ)

/-- `ι = Φ⁻¹ F(J) : F(A) → F(P) ⊗ F(Q)`. -/
abbrev gIncl : (carrierData O.res A0 hV hp pA).letter ⟶
    (carrierData O.res Pc hV hp pP).letter ⊗ (carrierData O.res Qc hV hp pQ).letter :=
  M.gJ O hV hp pA pP pQ hj ≫
    (carrierTensorIso O.res Pc Qc hV hp pP pQ (passesCarrier_tensor O.res hV hp _ _ pP pQ)).inv

/-- The left action `Φ F(act)` of `F(A)` on `F(P)`. -/
abbrev gLamP : (carrierData O.res A0 hV hp pA).letter ⊗ (carrierData O.res Pc hV hp pP).letter ⟶
    (carrierData O.res Pc hV hp pP).letter :=
  (carrierTensorIso O.res A0 Pc hV hp pA pP (passesCarrier_tensor O.res hV hp _ _ pA pP)).hom ≫
    carrierHom O.res hV hp hact (passesCarrier_tensor O.res hV hp _ _ pA pP) pP

/-- The left action of `F(A)` on `F(P) ⊗ F(Q)` through the first factor. -/
abbrev gLamPQ : (carrierData O.res A0 hV hp pA).letter ⊗
      ((carrierData O.res Pc hV hp pP).letter ⊗ (carrierData O.res Qc hV hp pQ).letter) ⟶
    (carrierData O.res Pc hV hp pP).letter ⊗ (carrierData O.res Qc hV hp pQ).letter :=
  (α_ _ _ _).inv ≫ (M.gLamP O hV hp pA pP hact ▷ (carrierData O.res Qc hV hp pQ).letter)

/-- The adjoint of the chart map `gJ` is the carrier map of the adjoint of `j`. -/
theorem adj_gJ : Chains.BimCat.adj (M.gJ O hV hp pA pP pQ hj) =
    carrierHom O.res hV hp hj.adjoint (passesCarrier_tensor O.res hV hp _ _ pP pQ) pA :=
  adj_carrierHom O.res hV hp _ _ _

/-- The chart map `gJ` is an isometry when `j` is. -/
theorem gJ_iso (hjiso : jMᴴ * jM = 1) :
    M.gJ O hV hp pA pP pQ hj ≫ Chains.BimCat.adj (M.gJ O hV hp pA pP pQ hj) = 𝟙 _ := by
  rw [M.adj_gJ O hV hp pA pP pQ hj, carrierHom_comp]
  exact (carrierHom_congr _ _ _ _ (Carrier.Hom.id A0) hjiso _ _).trans (carrierHom_id O.res hV hp A0 pA)

/-- The chart map `gJ` is fixed by the range projection of `j`. -/
theorem gJ_proj (hjiso : jMᴴ * jM = 1) : M.gJ O hV hp pA pP pQ hj ≫
    carrierHom O.res hV hp (hj.adjoint.comp hj) (passesCarrier_tensor O.res hV hp _ _ pP pQ)
      (passesCarrier_tensor O.res hV hp _ _ pP pQ) = M.gJ O hV hp pA pP pQ hj := by
  rw [carrierHom_comp]
  refine carrierHom_congr _ _ _ _ _ ?_ _ _
  rw [Matrix.mul_assoc, hjiso, Matrix.mul_one]

/-- The chart map `gJ` has final projection the carrier map of `jᴴ j`. -/
theorem adj_gJ_gJ : Chains.BimCat.adj (M.gJ O hV hp pA pP pQ hj) ≫ M.gJ O hV hp pA pP pQ hj =
    carrierHom O.res hV hp (hj.adjoint.comp hj) (passesCarrier_tensor O.res hV hp _ _ pP pQ)
      (passesCarrier_tensor O.res hV hp _ _ pP pQ) := by
  rw [M.adj_gJ O hV hp pA pP pQ hj, carrierHom_comp]

/-- The adjoint of the inclusion `gIncl` is the tensor comparison followed by the adjoint of `gJ`. -/
theorem adj_gIncl : Chains.BimCat.adj (M.gIncl O hV hp pA pP pQ hj) =
    (carrierTensorIso O.res Pc Qc hV hp pP pQ (passesCarrier_tensor O.res hV hp _ _ pP pQ)).hom ≫
      Chains.BimCat.adj (M.gJ O hV hp pA pP pQ hj) := by
  unfold gIncl
  rw [Chains.BimCat.adj_comp', adj_tensorIso_inv]

/-- The inclusion `gIncl` is an isometry when `j` is. -/
theorem gIncl_iso (hjiso : jMᴴ * jM = 1) :
    M.gIncl O hV hp pA pP pQ hj ≫ Chains.BimCat.adj (M.gIncl O hV hp pA pP pQ hj) = 𝟙 _ := by
  rw [M.adj_gIncl O hV hp pA pP pQ hj]
  unfold gIncl
  rw [Category.assoc, Iso.inv_hom_id_assoc, M.gJ_iso O hV hp pA pP pQ hj hjiso]

/-- **`F(J)` intertwines the product of `F(A)` with its left action on `F(P) ⊗ F(Q)`.** -/
theorem gMul_incl
    (hid : (actM ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) *
        (Carrier.assocMat (Fin q) (Fin q) (Fin q) * ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ jM)) =
      jM * (coordinateCopy (C := Fin q))ᴴ) :
    (M.copyAlg O hV hp hM hU pA).mul ≫ M.gIncl O hV hp pA pP pQ hj =
      ((carrierData O.res A0 hV hp pA).letter ◁ M.gIncl O hV hp pA pP pQ hj) ≫ M.gLamPQ O hV hp pA pP pQ hact := by
  rw [← cancel_mono (carrierTensorIso O.res Pc Qc hV hp pP pQ (passesCarrier_tensor O.res hV hp _ _ pP pQ)).hom,
    M.copyAlg_mul O hV hp hM hU pA]
  unfold gIncl gLamPQ gLamP gJ
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, MonoidalCategory.whiskerLeft_comp,
    MonoidalCategory.comp_whiskerRight]
  have hA := carrierTensorIso_assoc' O.res hV hp A0 Pc Qc pA pP pQ (passesCarrier_tensor O.res hV hp _ _ pA pP)
    (passesCarrier_tensor O.res hV hp _ _ pP pQ)
    (passesCarrier_tensor O.res hV hp _ _ (passesCarrier_tensor O.res hV hp _ _ pA pP) pQ)
    (passesCarrier_tensor O.res hV hp _ _ pA (passesCarrier_tensor O.res hV hp _ _ pP pQ))
  rw [nat_left Qc hact (passesCarrier_tensor O.res hV hp _ _ pA pP) pP pQ
      (passesCarrier_tensor O.res hV hp _ _ (passesCarrier_tensor O.res hV hp _ _ pA pP) pQ)
      (passesCarrier_tensor O.res hV hp _ _ pP pQ), ← reassoc_of% hA]
  simp only [Iso.inv_hom_id_assoc, MonoidalCategory.whiskerLeft_inv_hom_assoc]
  have hR := nat_right (R := O.res) (hV := hV) (hp := hp) A0 hj pA pA (passesCarrier_tensor O.res hV hp _ _ pP pQ)
    (passesCarrier_tensor O.res hV hp _ _ pA pA)
    (passesCarrier_tensor O.res hV hp _ _ pA (passesCarrier_tensor O.res hV hp _ _ pP pQ))
  rw [reassoc_of% hR]
  congr 1
  apply Chains.BimCat.mat_injective
  simp only [Chains.BimCat.mat_comp, mat_carrierHom]
  exact one_kron_act_identity actM jM hid

variable (z : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ 𝟙_ (BimCat (cornerRefFrobenius hV)))

/-- The left action `gλ_PQ` commutes with the middle reading `mid_PQ`. -/
theorem gLamPQ_mid : M.gLamPQ O hV hp pA pP pQ hact ≫ M.midPQ O hV hp pP pQ z =
    ((carrierData O.res A0 hV hp pA).letter ◁ M.midPQ O hV hp pP pQ z) ≫ M.gLamPQ O hV hp pA pP pQ hact := by
  unfold gLamPQ midPQ
  exact lam_whisker_mid (M.gLamP O hV hp pA pP hact) z

/-- The compression `ι^* m(z) ι` of a middle cut to `F(A)`. -/
abbrev gInclMid : (carrierData O.res A0 hV hp pA).letter ⟶ (carrierData O.res A0 hV hp pA).letter :=
  M.gIncl O hV hp pA pP pQ hj ≫ M.midPQ O hV hp pP pQ z ≫ Chains.BimCat.adj (M.gIncl O hV hp pA pP pQ hj)

variable (hcomm : ((carrierTensorIso O.res Pc Qc hV hp pP pQ (passesCarrier_tensor O.res hV hp _ _ pP pQ)).inv ≫
      M.midPQ O hV hp pP pQ z ≫
      (carrierTensorIso O.res Pc Qc hV hp pP pQ (passesCarrier_tensor O.res hV hp _ _ pP pQ)).hom) ≫
    carrierHom O.res hV hp (hj.adjoint.comp hj) (passesCarrier_tensor O.res hV hp _ _ pP pQ)
      (passesCarrier_tensor O.res hV hp _ _ pP pQ) =
    carrierHom O.res hV hp (hj.adjoint.comp hj) (passesCarrier_tensor O.res hV hp _ _ pP pQ)
      (passesCarrier_tensor O.res hV hp _ _ pP pQ) ≫
    ((carrierTensorIso O.res Pc Qc hV hp pP pQ (passesCarrier_tensor O.res hV hp _ _ pP pQ)).inv ≫
      M.midPQ O hV hp pP pQ z ≫
      (carrierTensorIso O.res Pc Qc hV hp pP pQ (passesCarrier_tensor O.res hV hp _ _ pP pQ)).hom))

include hcomm in
/-- The middle reading is kept by the range projection of `gIncl`. -/
theorem gIncl_mid_keep (hjiso : jMᴴ * jM = 1) : M.gIncl O hV hp pA pP pQ hj ≫ M.midPQ O hV hp pP pQ z ≫
      Chains.BimCat.adj (M.gIncl O hV hp pA pP pQ hj) ≫ M.gIncl O hV hp pA pP pQ hj =
    M.gIncl O hV hp pA pP pQ hj ≫ M.midPQ O hV hp pP pQ z := by
  rw [M.adj_gIncl O hV hp pA pP pQ hj]
  unfold gIncl
  simp only [Category.assoc]
  rw [← Category.assoc (Chains.BimCat.adj (M.gJ O hV hp pA pP pQ hj)) (M.gJ O hV hp pA pP pQ hj),
    M.adj_gJ_gJ O hV hp pA pP pQ hj]
  have h := congrArg (fun f => M.gJ O hV hp pA pP pQ hj ≫ f ≫
    (carrierTensorIso O.res Pc Qc hV hp pP pQ (passesCarrier_tensor O.res hV hp _ _ pP pQ)).inv) hcomm
  simp only [Category.assoc] at h
  rw [h, ← Category.assoc (M.gJ O hV hp pA pP pQ hj), M.gJ_proj O hV hp pA pP pQ hj hjiso]
  simp only [Iso.hom_inv_id, Category.comp_id]

include hact hcomm in
/-- **The compression of a middle cut keeping the image of `F(A)` is a right multiplication of `F(A)`.** -/
theorem gMul_inclMid (hjiso : jMᴴ * jM = 1)
    (hid : (actM ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) *
        (Carrier.assocMat (Fin q) (Fin q) (Fin q) * ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ jM)) =
      jM * (coordinateCopy (C := Fin q))ᴴ) :
    (M.copyAlg O hV hp hM hU pA).mul ≫ M.gInclMid O hV hp pA pP pQ hj z =
      ((carrierData O.res A0 hV hp pA).letter ◁ M.gInclMid O hV hp pA pP pQ hj z) ≫
        (M.copyAlg O hV hp hM hU pA).mul :=
  comp_rmul_of_incl (M.copyAlg O hV hp hM hU pA).mul (M.gIncl O hV hp pA pP pQ hj)
    (Chains.BimCat.adj (M.gIncl O hV hp pA pP pQ hj)) (M.gLamPQ O hV hp pA pP pQ hact) (M.midPQ O hV hp pP pQ z)
    (M.gMul_incl O hV hp hM hU pA pP pQ hact hj hid) (M.gLamPQ_mid O hV hp pA pP pQ hact z)
    (M.gIncl_mid_keep O hV hp pA pP pQ hj z hcomm hjiso) (M.gIncl_iso O hV hp pA pP pQ hj hjiso)

/-- The middle reading compressed by `gIncl` is `gJ`, followed by the middle map `midPQ` conjugated
    by the tensor comparison, followed by the adjoint of `gJ`. -/
theorem gInclMid_eq : M.gInclMid O hV hp pA pP pQ hj z = M.gJ O hV hp pA pP pQ hj ≫
      ((carrierTensorIso O.res Pc Qc hV hp pP pQ (passesCarrier_tensor O.res hV hp _ _ pP pQ)).inv ≫
        M.midPQ O hV hp pP pQ z ≫
        (carrierTensorIso O.res Pc Qc hV hp pP pQ (passesCarrier_tensor O.res hV hp _ _ pP pQ)).hom) ≫
      Chains.BimCat.adj (M.gJ O hV hp pA pP pQ hj) := by
  unfold gInclMid
  rw [M.adj_gIncl O hV hp pA pP pQ hj]
  simp only [Category.assoc]

end GInclusion

/-! ### The actions of `A_R` on `V` and `Vᵛ` through the sources -/

section Actions

variable (hjW : Carrier.Hom M.AR (M.L1.tensor M.Lv) ((srcU D ⊗ₖ (srcU D).map star) * coordinateCopy (C := Fin q)))
  (hjD : Carrier.Hom M.AR (M.Lv.tensor M.L1) (((srcU D).map star ⊗ₖ srcU D) * coordinateCopy (C := Fin q)))

include hjW in
/-- **The action `U Δ^* (1 ⊗ U^*)` of `A_R` on `V` is natural for both outer codes**: the chart `(U ⊗ Ū) Δ`
contracted against `V` with the cap. -/
theorem actW_hom : Carrier.Hom (M.AR.tensor M.L1) M.L1
    (srcU D * (coordinateCopy (C := Fin q))ᴴ * ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ (srcU D)ᴴ)) := by
  have h := (hjW.kron (Carrier.Hom.id M.L1)).comp ((Carrier.Hom.assoc M.L1 M.Lv M.L1).adjoint.comp
    (((Carrier.Hom.id M.L1).kron M.cap_hom).comp (Carrier.hom_rightUnitor M.L1)))
  rwa [chart_contract, map_star_transpose_eq] at h

include hjD in
/-- **The action `Ū Δ^* (1 ⊗ Ū^*)` of `A_R` on `Vᵛ` is natural for both outer codes**: the chart `(Ū ⊗ U) Δ`
contracted against `Vᵛ` with the adjoint cup. -/
theorem actD_hom : Carrier.Hom (M.AR.tensor M.Lv) M.Lv
    ((srcU D).map star * (coordinateCopy (C := Fin q))ᴴ *
      ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ ((srcU D).map star)ᴴ)) := by
  have h := (hjD.kron (Carrier.Hom.id M.Lv)).comp ((Carrier.Hom.assoc M.Lv M.L1 M.Lv).adjoint.comp
    (((Carrier.Hom.id M.Lv).kron M.cup_hom.adjoint).comp (Carrier.hom_rightUnitor M.Lv)))
  rw [conjTranspose_mul, conjTranspose_conjTranspose, chart_contract] at h
  rwa [map_star_conjTranspose_eq]

/-- `U ⊗ Ū = q⁻¹ (H ⊗ H̄)` for the normalized source `U = q^(-1/2) H`. -/
theorem srcU_kron_eq : srcU D ⊗ₖ (srcU D).map star =
    ((q : ℂ)⁻¹) • (core D.presentation ⊗ₖ (core D.presentation).map star) := by
  ext ⟨a, b⟩ ⟨c, e⟩
  simp only [srcU, MaskedDoubleHadamardForm.normalizedSource, kroneckerMap_apply, Matrix.map_apply,
    Matrix.smul_apply, smul_eq_mul, star_mul', hadamardClassScale_adjoint]
  rw [show (q : ℂ)⁻¹ = hadamardClassScale (Fin q) * hadamardClassScale (Fin q) by
    rw [hadamardClassScale_mul_self, Fintype.card_fin]]
  ring

/-- `Ū ⊗ U = q⁻¹ (H̄ ⊗ H)` for the normalized source `U = q^(-1/2) H`. -/
theorem srcUbar_kron_eq : (srcU D).map star ⊗ₖ srcU D =
    ((q : ℂ)⁻¹) • ((core D.presentation).map star ⊗ₖ core D.presentation) := by
  ext ⟨a, b⟩ ⟨c, e⟩
  simp only [srcU, MaskedDoubleHadamardForm.normalizedSource, kroneckerMap_apply, Matrix.map_apply,
    Matrix.smul_apply, smul_eq_mul, star_mul', hadamardClassScale_adjoint]
  rw [show (q : ℂ)⁻¹ = hadamardClassScale (Fin q) * hadamardClassScale (Fin q) by
    rw [hadamardClassScale_mul_self, Fintype.card_fin]]
  ring

/-- **The chart `(U ⊗ Ū) Δ : A_R → V ⊗ Vᵛ` is natural** given natural maps `R₁ → V` by `H`, `R_v → Vᵛ` by `H̄` and the
copy `A_R → R₁ ⊗ R_v`: it is `q⁻¹ (H ⊗ H̄) Δ`. -/
theorem chartW_hom_of {R1 Rv : M.outerFamily.Carrier (Fin q)}
    (h1 : Carrier.Hom R1 M.L1 (core D.presentation)) (hv : Carrier.Hom Rv M.Lv ((core D.presentation).map star))
    (hc : Carrier.Hom M.AR (R1.tensor Rv) (coordinateCopy (C := Fin q))) :
    Carrier.Hom M.AR (M.L1.tensor M.Lv) ((srcU D ⊗ₖ (srcU D).map star) * coordinateCopy (C := Fin q)) := by
  rw [srcU_kron_eq, Matrix.smul_mul]
  exact (hc.comp (h1.kron hv)).smul _

/-- **The chart `(Ū ⊗ U) Δ : A_R → Vᵛ ⊗ V` is natural** given natural maps `R_v → Vᵛ` by `H̄`, `R₁ → V` by `H` and the
copy `A_R → R_v ⊗ R₁`. -/
theorem chartD_hom_of {R1 Rv : M.outerFamily.Carrier (Fin q)}
    (h1 : Carrier.Hom R1 M.L1 (core D.presentation)) (hv : Carrier.Hom Rv M.Lv ((core D.presentation).map star))
    (hc : Carrier.Hom M.AR (Rv.tensor R1) (coordinateCopy (C := Fin q))) :
    Carrier.Hom M.AR (M.Lv.tensor M.L1) (((srcU D).map star ⊗ₖ srcU D) * coordinateCopy (C := Fin q)) := by
  rw [srcUbar_kron_eq, Matrix.smul_mul]
  exact (hc.comp (hv.kron h1)).smul _

end Actions

/-! ### The full support of the sources on `W Wᵛ` and `Wᵛ W` -/

section SuppR

variable (pAR : CPass O.res V M.AR) (pL1 : CPass O.res V M.L1) (pLv : CPass O.res V M.Lv)
  (hjW : Carrier.Hom M.AR (M.L1.tensor M.Lv) ((srcU D ⊗ₖ (srcU D).map star) * coordinateCopy (C := Fin q)))
  (hjD : Carrier.Hom M.AR (M.Lv.tensor M.L1) (((srcU D).map star ⊗ₖ srcU D) * coordinateCopy (C := Fin q)))

/-- **`N' = F(A_R)`** with the COPY product, on the object `F(A_R)`. -/
abbrev NalgR : FrobeniusAlgebra (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)) :=
  M.copyAlg O hV hp M.AR_magic M.AR_rowUnit pAR

/-- **Every left position is full in `N'`** (Lemma 15.16): `h m^* (r(z^L_x) ⊗ 1) m = 1`. -/
def LeftPosFull : Prop := ∀ x : Fin (M.outerFamily.slotCount O.sort false), ∃ h : ℂ,
  h • (Chains.BimCat.adj (M.NalgR O hV hp pAR).mul ≫
    (unitRight (M.leftPosS O hV x) (M.NalgR O hV hp pAR).obj ▷ (M.NalgR O hV hp pAR).obj) ≫
    (M.NalgR O hV hp pAR).mul) = 𝟙 (M.NalgR O hV hp pAR).obj

/-- **Every right position commutes with `N'`** (Lemma 15.16). -/
def RightPosCentral : Prop := ∀ o : Fin (M.outerFamily.slotCount O.sort true),
  UnitCommutes (M.rightPosS O hV o) (M.NalgR O hV hp pAR).obj

/-- The right positions are idempotent. -/
theorem rightPosS_idem (j : Fin (M.outerFamily.slotCount O.sort true)) :
    M.rightPosS O hV j ≫ M.rightPosS O hV j = M.rightPosS O hV j := by
  rw [M.rightPosS_comp O hV j j]
  simp

/-- A projection under `z^R_o z^L_x'` lies under `z^R_o`. -/
theorem comp_rightPosS_of_le (o : Fin (M.outerFamily.slotCount O.sort true))
    (x' : Fin (M.outerFamily.slotCount O.sort false)) (p : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ 𝟙_ _)
    (hle : p ≫ (M.rightPosS O hV o ≫ M.leftPosS O hV x') = p) : p ≫ M.rightPosS O hV o = p := by
  calc p ≫ M.rightPosS O hV o = (p ≫ (M.rightPosS O hV o ≫ M.leftPosS O hV x')) ≫ M.rightPosS O hV o := by
        rw [hle]
    _ = p ≫ (M.rightPosS O hV o ≫ M.rightPosS O hV o) ≫ M.leftPosS O hV x' := by
        rw [Category.assoc, Category.assoc, ← M.rightPosS_comp_leftPosS O hV x' o, Category.assoc]
    _ = p := by rw [M.rightPosS_idem O hV o, hle]

/-- The unit of `N'` reads as the cup of `V` through the chart `(U ⊗ Ū) Δ`. -/
theorem unitR_gJ_W :
    ((unitCarrierIso O.res hV hp (passesCarrier_unitC O.res hV hp)).hom ≫
        carrierHom O.res hV hp (hom_onesCol M.AR M.AR_rowUnit) (passesCarrier_unitC O.res hV hp) pAR) ≫
      M.gJ O hV hp pAR pL1 pLv hjW = (M.objW O hV hp pL1).dualCoev ≫ M.endL O hV hp pL1 pLv := by
  rw [M.dualCoev_endL O hV hp pL1 pLv, Category.assoc]
  congr 1
  apply Chains.BimCat.mat_injective
  simp only [Chains.BimCat.mat_comp, mat_carrierHom]
  exact one_kron_chart_ones _ M.srcU_unitary.2

/-- The unit of `N'` reads as the adjoint cap of `V` through the chart `(Ū ⊗ U) Δ`. -/
theorem unitR_gJ_D :
    ((unitCarrierIso O.res hV hp (passesCarrier_unitC O.res hV hp)).hom ≫
        carrierHom O.res hV hp (hom_onesCol M.AR M.AR_rowUnit) (passesCarrier_unitC O.res hV hp) pAR) ≫
      M.gJ O hV hp pAR pLv pL1 hjD =
        Chains.BimCat.adj (M.objW O hV hp pL1).dualEv ≫ M.endR O hV hp pL1 pLv := by
  rw [M.adjDualEv_endR O hV hp pL1 pLv, Category.assoc]
  congr 1
  apply Chains.BimCat.mat_injective
  simp only [Chains.BimCat.mat_comp, mat_carrierHom]
  exact one_kron_chart_ones' _ M.srcU_unitary.2

/-- **The full support of the sources of `N'` on `W Wᵛ`** (Theorem 44.3, with `i` and `j` exchanged): for a
nonzero projection `p` under `z^R_o z^L_x'`, `l(z^R_o z^L_x) π m(z^R_i) r(p) ≠ 0`. -/
theorem algRπW_supp (full_r : M.LeftPosFull O hV hp pAR) (centR : M.RightPosCentral O hV hp pAR)
    (o : Fin (M.outerFamily.slotCount O.sort true)) (x x' : Fin (M.outerFamily.slotCount O.sort false))
    (i : Fin (M.outerFamily.slotCount O.sort true))
    (p : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ 𝟙_ (BimCat (cornerRefFrobenius hV))) (hpp : p ≫ p = p)
    (hps : Chains.BimCat.adj p = p) (hp0 : p ≠ 0) (hle : p ≫ (M.rightPosS O hV o ≫ M.leftPosS O hV x') = p) :
    unitLeft (M.rightPosS O hV o ≫ M.leftPosS O hV x)
        (M.objW O hV hp pL1 ⊗ Chains.BimCat.dualObj (M.objW O hV hp pL1)) ≫
      M.algRπW O hV hp pL1 pLv hjW ≫
      (unitRight (M.rightPosS O hV i) (M.objW O hV hp pL1) ▷ Chains.BimCat.dualObj (M.objW O hV hp pL1)) ≫
      unitRight p (M.objW O hV hp pL1 ⊗ Chains.BimCat.dualObj (M.objW O hV hp pL1)) ≠ 0 := by
  intro h0
  obtain ⟨hc, hfull⟩ := full_r x
  have hpl := M.comp_rightPosS_of_le O hV o x' p hle
  have hproj : Chains.BimCat.adj (M.gJ O hV hp pAR pL1 pLv hjW) ≫ M.gJ O hV hp pAR pL1 pLv hjW =
      M.projBW O hV hp pL1 pLv hjW :=
    M.adj_gJ_gJ O hV hp pAR pL1 pLv hjW
  have hN := conj_comp_eq_zero (M.endL O hV hp pL1 pLv) (Chains.BimCat.adj (M.endL O hV hp pL1 pLv))
    (M.gJ O hV hp pAR pL1 pLv hjW) (Chains.BimCat.adj (M.gJ O hV hp pAR pL1 pLv hjW))
    _ _ (unitLeft (M.rightPosS O hV o ≫ M.leftPosS O hV x) (carrierData O.res M.AR hV hp pAR).letter)
    _ _ (unitRight p (carrierData O.res M.AR hV hp pAR).letter) _
    (M.midLv O hV hp pL1 pLv (M.rightPosS O hV i))
    (M.endL_coiso O hV hp pL1 pLv) (M.gJ_iso O hV hp pAR pL1 pLv hjW M.chartW_isometry)
    (unitLeft_natural _ _) (unitLeft_natural _ _) (unitRight_natural _ _) (unitRight_natural _ _)
    (Chains.BimCat.adj_comp_of_comm _ (M.endL_iso O hV hp pL1 pLv) (M.endL_coiso O hV hp pL1 pLv)
      (endIsoL_mid ..)) (by rw [hproj]; exact h0)
  have hG := rmul_eq_zero_of_full (M.NalgR O hV hp pAR)
    (M.gInclMid O hV hp pAR pL1 pLv hjW (M.rightPosS O hV i))
    (M.gMul_inclMid O hV hp M.AR_magic M.AR_rowUnit pAR pL1 pLv (M.actW_hom hjW) hjW (M.rightPosS O hV i)
      (M.midLv_projBW O hV hp pL1 pLv hjW i) M.chartW_isometry (act_assoc_chart _ _ M.srcU_unitary.1))
    (M.leftPosS O hV x) (M.rightPosS O hV o) p hc hfull (centR o) hpl
    (by rw [M.gInclMid_eq O hV hp pAR pL1 pLv hjW]; exact hN)
  rw [M.gInclMid_eq O hV hp pAR pL1 pLv hjW] at hG
  have hc' := coev_cut_eq_zero (M.endL O hV hp pL1 pLv) (Chains.BimCat.adj (M.endL O hV hp pL1 pLv))
    (M.gJ O hV hp pAR pL1 pLv hjW) (Chains.BimCat.adj (M.gJ O hV hp pAR pL1 pLv hjW))
    _ (M.objW O hV hp pL1).dualCoev _ (M.midLv O hV hp pL1 pLv (M.rightPosS O hV i)) _ _ _
    (M.endL_iso O hV hp pL1 pLv) (M.unitR_gJ_W O hV hp pAR pL1 pLv hjW) (endIsoL_mid ..)
    (unitRight_natural _ _) (unitRight_natural _ _)
    (by
      have h := M.midLv_projBW O hV hp pL1 pLv hjW i
      rw [← hproj] at h
      simpa only [Category.assoc] using h)
    (by rw [hproj, ← Category.assoc, M.dualCoev_endL O hV hp pL1 pLv, Category.assoc,
      M.cup_projBW O hV hp pL1 pLv hjW])
    hG
  have hz := unitLeft_comp_unitRight_eq_zero_of_coev (M.objW O hV hp pL1).dualCoev (M.objW O hV hp pL1).dualEv
    (M.objW O hV hp pL1).dual_snake (M.rightPosS O hV i) p hc'
  have hzx : unitLeft p (M.objW O hV hp pL1) ≫
      unitRight (M.leftPosS O hV x ≫ M.rightPosS O hV i) (M.objW O hV hp pL1) = 0 := by
    rw [← M.rightPosS_comp_leftPosS O hV x i, ← unitRight_comp', ← Category.assoc, hz, Limits.zero_comp]
  rw [show M.leftPosS O hV x ≫ M.rightPosS O hV i = BimCat.centralUnit (M.cellPos O hV (x, i))
      (M.cellPos_central O hV (x, i)) from M.leftPosS_comp_rightPosS O hV (x, i)] at hzx
  exact BimCat.leftSupport_of_trace (M.objW O hV hp pL1) (M.cellPos O hV (x, i)) (M.cellPos_central O hV (x, i)) _
    M.cellScale_ne (fun k => M.trace_wire_cell_right O hV hp pL1 _ _ (M.outerFamily.sort_slotAt false x)
      (M.outerFamily.sort_slotAt true i) k) p hpp hps hp0 hzx

/-- **The full support of the sources of `N'` on `Wᵛ W`** (Theorem 44.3, with `i` and `j` exchanged): for a
nonzero projection `p` under `z^R_o z^L_x'`, `l(z^R_o z^L_x) π m(z^R_i) r(p) ≠ 0`. -/
theorem algRπD_supp (full_r : M.LeftPosFull O hV hp pAR) (centR : M.RightPosCentral O hV hp pAR)
    (o : Fin (M.outerFamily.slotCount O.sort true)) (x x' : Fin (M.outerFamily.slotCount O.sort false))
    (i : Fin (M.outerFamily.slotCount O.sort true))
    (p : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ 𝟙_ (BimCat (cornerRefFrobenius hV))) (hpp : p ≫ p = p)
    (hps : Chains.BimCat.adj p = p) (hp0 : p ≠ 0) (hle : p ≫ (M.rightPosS O hV o ≫ M.leftPosS O hV x') = p) :
    unitLeft (M.rightPosS O hV o ≫ M.leftPosS O hV x)
        (Chains.BimCat.dualObj (M.objW O hV hp pL1) ⊗ M.objW O hV hp pL1) ≫
      M.algRπD O hV hp pL1 pLv hjD ≫
      (unitRight (M.rightPosS O hV i) (Chains.BimCat.dualObj (M.objW O hV hp pL1)) ▷ M.objW O hV hp pL1) ≫
      unitRight p (Chains.BimCat.dualObj (M.objW O hV hp pL1) ⊗ M.objW O hV hp pL1) ≠ 0 := by
  intro h0
  obtain ⟨hc, hfull⟩ := full_r x
  have hpl := M.comp_rightPosS_of_le O hV o x' p hle
  have hproj : Chains.BimCat.adj (M.gJ O hV hp pAR pLv pL1 hjD) ≫ M.gJ O hV hp pAR pLv pL1 hjD =
      M.projBD O hV hp pL1 pLv hjD :=
    M.adj_gJ_gJ O hV hp pAR pLv pL1 hjD
  have hN := conj_comp_eq_zero (M.endR O hV hp pL1 pLv) (Chains.BimCat.adj (M.endR O hV hp pL1 pLv))
    (M.gJ O hV hp pAR pLv pL1 hjD) (Chains.BimCat.adj (M.gJ O hV hp pAR pLv pL1 hjD))
    _ _ (unitLeft (M.rightPosS O hV o ≫ M.leftPosS O hV x) (carrierData O.res M.AR hV hp pAR).letter)
    _ _ (unitRight p (carrierData O.res M.AR hV hp pAR).letter) _
    (M.midvL O hV hp pL1 pLv (M.rightPosS O hV i))
    (M.endR_coiso O hV hp pL1 pLv) (M.gJ_iso O hV hp pAR pLv pL1 hjD M.chartD_isometry)
    (unitLeft_natural _ _) (unitLeft_natural _ _) (unitRight_natural _ _) (unitRight_natural _ _)
    (Chains.BimCat.adj_comp_of_comm _ (M.endR_iso O hV hp pL1 pLv) (M.endR_coiso O hV hp pL1 pLv)
      (endIsoR_mid ..)) (by rw [hproj]; exact h0)
  have hG := rmul_eq_zero_of_full (M.NalgR O hV hp pAR)
    (M.gInclMid O hV hp pAR pLv pL1 hjD (M.rightPosS O hV i))
    (M.gMul_inclMid O hV hp M.AR_magic M.AR_rowUnit pAR pLv pL1 (M.actD_hom hjD) hjD (M.rightPosS O hV i)
      (M.midvL_projBD O hV hp pL1 pLv hjD i) M.chartD_isometry (act_assoc_chart _ _ M.srcUbar_unitary.1))
    (M.leftPosS O hV x) (M.rightPosS O hV o) p hc hfull (centR o) hpl
    (by rw [M.gInclMid_eq O hV hp pAR pLv pL1 hjD]; exact hN)
  rw [M.gInclMid_eq O hV hp pAR pLv pL1 hjD] at hG
  have hc' := coev_cut_eq_zero (M.endR O hV hp pL1 pLv) (Chains.BimCat.adj (M.endR O hV hp pL1 pLv))
    (M.gJ O hV hp pAR pLv pL1 hjD) (Chains.BimCat.adj (M.gJ O hV hp pAR pLv pL1 hjD))
    _ (Chains.BimCat.adj (M.objW O hV hp pL1).dualEv) _ (M.midvL O hV hp pL1 pLv (M.rightPosS O hV i)) _ _ _
    (M.endR_iso O hV hp pL1 pLv) (M.unitR_gJ_D O hV hp pAR pL1 pLv hjD) (endIsoR_mid ..)
    (unitRight_natural _ _) (unitRight_natural _ _)
    (by
      have h := M.midvL_projBD O hV hp pL1 pLv hjD i
      rw [← hproj] at h
      simpa only [Category.assoc] using h)
    (by rw [hproj, ← Category.assoc, M.adjDualEv_endR O hV hp pL1 pLv, Category.assoc,
      M.capAdj_projBD O hV hp pL1 pLv hjD])
    hG
  have hz := unitLeft_comp_unitRight_eq_zero_of_coev (Chains.BimCat.adj (M.objW O hV hp pL1).dualEv)
    (Chains.BimCat.adj (M.objW O hV hp pL1).dualCoev) (M.objW O hV hp pL1).dual_snake_cupD
    (M.rightPosS O hV i) p hc'
  have hzx : unitLeft p (Chains.BimCat.dualObj (M.objW O hV hp pL1)) ≫
      unitRight (M.leftPosS O hV x ≫ M.rightPosS O hV i) (Chains.BimCat.dualObj (M.objW O hV hp pL1)) = 0 := by
    rw [← M.rightPosS_comp_leftPosS O hV x i, ← unitRight_comp', ← Category.assoc, hz, Limits.zero_comp]
  rw [show M.leftPosS O hV x ≫ M.rightPosS O hV i = BimCat.centralUnit (M.cellPos O hV (x, i))
      (M.cellPos_central O hV (x, i)) from M.leftPosS_comp_rightPosS O hV (x, i)] at hzx
  exact BimCat.leftSupport_dual_of_trace (M.objW O hV hp pL1) (M.cellPos O hV (x, i))
    (M.cellPos_central O hV (x, i)) _ M.cellScale_ne
    (fun k => M.trace_wire_cell O hV hp pL1 _ _ (M.outerFamily.sort_slotAt false x)
      (M.outerFamily.sort_slotAt true i) k) p hpp hps hp0 hzx

end SuppR

/-! ### The algebra `N' = F(A_R)` of the charts -/

include M in
/-- The scalar `|S_L| / q` is positive. -/
theorem leftScale_pos : (0 : ℝ) < (pair.leftSupport.card : ℝ) / q := by
  have hT : 0 < pair.leftSupport.card := Finset.card_pos.mpr ⟨_, charts.left.anchor.2⟩
  have hq : 0 < q := charts.left.anchor.val.pos
  positivity

/-- The real scalar `|S_L| / q` cast to the complex numbers. -/
theorem leftScale_cast : (((pair.leftSupport.card : ℝ) / q : ℝ) : ℂ) =
    (pair.leftSupport.card : ℂ) * (q : ℂ)⁻¹ := by
  push_cast
  rw [div_eq_mul_inv]

variable (pL1 : CPass O.res V M.L1) (pLv : CPass O.res V M.Lv)
  (hjW : Carrier.Hom M.AR (M.L1.tensor M.Lv) ((srcU D ⊗ₖ (srcU D).map star) * coordinateCopy (C := Fin q)))
  (hjD : Carrier.Hom M.AR (M.Lv.tensor M.L1) (((srcU D).map star ⊗ₖ srcU D) * coordinateCopy (C := Fin q)))

/-- The projection `π_W` of `N'` fixes the coevaluation of `W`. -/
theorem algRπW_coev' : Chains.BimCat.adj (Chains.BimCat.adj (M.objW O hV hp pL1).dualCoev) ≫
    M.algRπW O hV hp pL1 pLv hjW = Chains.BimCat.adj (Chains.BimCat.adj (M.objW O hV hp pL1).dualCoev) := by
  rw [Chains.BimCat.adj_adj_bim]
  exact M.algRπW_coev O hV hp pL1 pLv hjW

/-- The map `θ` of `N'` sends the coevaluation of `W` to its evaluation. -/
theorem algRθ_coev' : Chains.BimCat.adj (Chains.BimCat.adj (M.objW O hV hp pL1).dualCoev) ≫
    M.algRθ O hV hp pL1 pLv hjW hjD = Chains.BimCat.adj (M.objW O hV hp pL1).dualEv := by
  rw [Chains.BimCat.adj_adj_bim]
  exact M.algRθ_coev O hV hp pL1 pLv hjW hjD

/-- Compressing a left position by `π_W` gives `|S_L| / q` times `π_W`. -/
theorem algRπW_exp' (l : Fin (M.outerFamily.slotCount O.sort false)) :
    M.algRπW O hV hp pL1 pLv hjW ≫
        (unitRight (M.leftPosS O hV l) (M.objW O hV hp pL1) ▷ Chains.BimCat.dualObj (M.objW O hV hp pL1)) ≫
        M.algRπW O hV hp pL1 pLv hjW =
      ((((pair.leftSupport.card : ℝ) / q : ℝ) : ℂ)) • M.algRπW O hV hp pL1 pLv hjW := by
  rw [leftScale_cast (pair := pair)]
  exact M.algRπW_exp O hV hp pL1 pLv hjW l

/-- Compressing a left position by `π_D` gives `|S_L| / q` times `π_D`. -/
theorem algRπD_exp' (l : Fin (M.outerFamily.slotCount O.sort false)) :
    M.algRπD O hV hp pL1 pLv hjD ≫
        (unitRight (M.leftPosS O hV l) (Chains.BimCat.dualObj (M.objW O hV hp pL1)) ▷ M.objW O hV hp pL1) ≫
        M.algRπD O hV hp pL1 pLv hjD =
      ((((pair.leftSupport.card : ℝ) / q : ℝ) : ℂ)) • M.algRπD O hV hp pL1 pLv hjD := by
  rw [leftScale_cast (pair := pair)]
  exact M.algRπD_exp O hV hp pL1 pLv hjD l

open EndAlgebra.FrobeniusProbe in
/-- **The algebra `N' = F(A_R)` of the charts on the wire `W = F(V)`** (Theorem 44.3, with `i` and `j`
exchanged): the projections `π` of `W Wᵛ` and `Wᵛ W` onto the image of `N'`, the change `θ`, with the right
multiplications by the
right positions, the expectation `|T| / q` of the left positions (Lemma 15.16) and the full support of the sources,
from the fullness of the left positions and the centrality of the right positions in `N'`. -/
def chartAlgebraR (pAR : CPass O.res V M.AR) (seed : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ M.objW O hV hp pL1)
    (hs : seed ≫ BimCat.bimMonoidalDagger.adjoint seed = 𝟙 (𝟙_ (BimCat (cornerRefFrobenius hV))))
    (full_r : M.LeftPosFull O hV hp pAR) (centR : M.RightPosCentral O hV hp pAR) :
    (BimCat.wireDataOf (M.objW O hV hp pL1) seed hs).AlgebraPre (M.rightPosS O hV) (M.leftPosS O hV) where
  π b := match b with
    | false => M.algRπW O hV hp pL1 pLv hjW
    | true => M.algRπD O hV hp pL1 pLv hjD
  π_idem b := by
    cases b
    · exact M.algRπW_idem O hV hp pL1 pLv hjW
    · exact M.algRπD_idem O hV hp pL1 pLv hjD
  π_sa b := by
    cases b
    · exact M.algRπW_adj O hV hp pL1 pLv hjW
    · exact M.algRπD_adj O hV hp pL1 pLv hjD
  π_coev b := by
    cases b
    · exact M.algRπW_coev' O hV hp pL1 pLv hjW
    · exact M.algRπD_coev O hV hp pL1 pLv hjD
  π_mid b j := by
    cases b
    · exact M.algRπW_mid O hV hp pL1 pLv hjW j
    · exact M.algRπD_mid O hV hp pL1 pLv hjD j
  π_exp b l := by
    cases b
    · exact ⟨(pair.leftSupport.card : ℝ) / q, M.leftScale_pos, M.algRπW_exp' O hV hp pL1 pLv hjW l⟩
    · exact ⟨(pair.leftSupport.card : ℝ) / q, M.leftScale_pos, M.algRπD_exp' O hV hp pL1 pLv hjD l⟩
  θ := M.algRθ O hV hp pL1 pLv hjW hjD
  θ_left := M.algRθ_left O hV hp pL1 pLv hjW hjD
  θ_right := M.algRθ_right O hV hp pL1 pLv hjW hjD
  θ_coev := ⟨1, one_ne_zero, (M.algRθ_coev' O hV hp pL1 pLv hjW hjD).trans (one_smul ℂ _).symm⟩
  supp b o x x' i p hpp hps hp0 hle := by
    cases b
    · exact M.algRπW_supp O hV hp pAR pL1 pLv hjW full_r centR o x x' i p hpp hps hp0 hle
    · exact M.algRπD_supp O hV hp pAR pL1 pLv hjD full_r centR o x x' i p hpp hps hp0 hle

end OddSupportPair.ShoreMatrices

end SymPlGH.Evaluation.Odd
