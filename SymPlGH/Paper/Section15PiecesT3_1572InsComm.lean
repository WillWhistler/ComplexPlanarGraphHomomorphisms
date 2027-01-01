module

public import SymPlGH.Paper.Section15PiecesT3_1572InsProduct

/-!
# Lemma 15.76 ((T3) insertion) at the family of Lemma 15.67(a): the word of `T₂` passes the placed projection

For a string `T₁ T_I T₂` of pieces and an operator `E` of `T_I` passed by the word of `T₂` ((15.arcpass), in the form
of the hypothesis `hE`):

* `PWs_unitGap`: the blocks of the passage of the word of `T_I T₂` through `T₁`, with the unit on `T_I`, are those of
  the word of `T₂`;
* `unitHeadOp_comm_placeBetween`: the uncut action of a coordinate `d` of `T₂`, with the unit on `T₁ T_I`, commutes with
  `1_{T₁} ⊗ E ⊗ 1_{T₂}`.

Paper: Lemma 15.76, the proof, (15.arcpass).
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

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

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
  (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc) (hper : 2 < period)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "zw" => zeroWord M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "LL" => liftL M xfer roots conj keep positive d hpc


variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "cP" => R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "SC" => stringChartCore M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "LC" => letterChart M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "WL" => wordL M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "UC" => stringChartU M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "V₀" => doubledCarrier M xfer roots conj keep positive d lxfer hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "B₀" => chartSlices M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Sl" => stringSlices M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "PBw" => passBlockDW M xfer roots conj keep positive d hpc


set_option quotPrecheck false in
set_option hygiene false in
local notation "Tn" => fun (n : ℕ) => strType q (doubledWord n)

set_option quotPrecheck false in
set_option hygiene false in
local notation "σw" => wsplit M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "W3" => wsplit3 M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "SP" => stringNumPass M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Su" => stringUnitVec M xfer roots conj keep positive d hpc u

set_option quotPrecheck false in
set_option hygiene false in
local notation "PW" => PWs M xfer roots conj keep positive d hpc

variable {u : (Z₀).L → ℂ}
  (hu : ∀ (y y'' : strType q [false, true]) (l'' : (Z₀).L),
    ∑ l, u l * bundlePassB M xfer roots conj keep positive d (Z₀) [false, true] (y, l'') (l, y'') =
      if y = y'' then u l'' else 0)

variable (hB : ∑ l, u l • B₀ l = 1)

omit [NeZero period] [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] in
theorem smul_submatrix_eq {m n m' n' : Type} (c : ℂ) (X : Matrix m n ℂ) (r : m' → m) (s : n' → n) :
    c • X.submatrix r s = (c • X).submatrix r s := rfl

include hu in
/-- **The unit on `T_I` passes the doubled wires of `T₁`**: the blocks of the passage of the word of `T_I T₂` through
the string `T₁`, weighted by the unit on the letters of `T_I`, are those of the word of `T₂`. -/
theorem PWs_unitGap {ι : Type} (TI T₂ : List ι) : ∀ (T₁ : List ι) (dd : WL (zw T₂.length))
    (W'' : WL (zw (TI ++ T₂).length)),
    ∑ c, Su TI.length c • PW (TI ++ T₂) T₁ ((σw TI T₂).symm (c, dd)) W'' =
      Su TI.length (σw TI T₂ W'').1 • PW T₂ T₁ dd (σw TI T₂ W'').2
  | [], dd, W'' => by
    obtain ⟨⟨c₀, d₀⟩, rfl⟩ := (σw TI T₂).symm.surjective W''
    simp only [Equiv.apply_symm_apply]
    change ∑ c, Su TI.length c • (if (σw TI T₂).symm (c, dd) = (σw TI T₂).symm (c₀, d₀) then
      (1 : Matrix ((Tn) 0) ((Tn) 0) ℂ) else 0) = Su TI.length c₀ • (if dd = d₀ then 1 else 0)
    simp only [Equiv.apply_eq_iff_eq, Prod.mk.injEq, smul_ite, smul_zero]
    rw [Finset.sum_eq_single c₀]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  | y :: T₁, dd, W'' => by
    have ih := PWs_unitGap TI T₂ T₁
    change ∑ c, Su TI.length c • (∑ w', PBw (zw (TI ++ T₂).length) ((σw TI T₂).symm (c, dd)) w' ⊗ₖ
        PW (TI ++ T₂) T₁ w' W'').submatrix (dwCons (q := q) T₁.length) (dwCons (q := q) T₁.length) =
      Su TI.length (σw TI T₂ W'').1 • (∑ h', PBw (zw T₂.length) dd h' ⊗ₖ PW T₂ T₁ h' (σw TI T₂ W'').2).submatrix
        (dwCons (q := q) T₁.length) (dwCons (q := q) T₁.length)
    simp only [← gap_submatrix_smul_sum]
    rw [smul_submatrix_eq]
    refine congrArg (fun X : Matrix (strType q [false, true] × (Tn) T₁.length) (strType q [false, true] × (Tn) T₁.length) ℂ =>
      X.submatrix (dwCons (q := q) T₁.length) (dwCons (q := q) T₁.length)) ?_
    have e1 : ∀ c, Su TI.length c • ∑ w', PBw (zw (TI ++ T₂).length) ((σw TI T₂).symm (c, dd)) w' ⊗ₖ
        PW (TI ++ T₂) T₁ w' W'' = ∑ c', ∑ h', (Su TI.length c • (PBw (zw TI.length) c c' * PBw (zw T₂.length) dd h')) ⊗ₖ
          PW (TI ++ T₂) T₁ ((σw TI T₂).symm (c', h')) W'' := by
      intro c
      rw [← (σw TI T₂).symm.sum_comp, Fintype.sum_prod_type, Finset.smul_sum]
      refine Finset.sum_congr rfl fun c' _ => ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun h' _ => ?_
      rw [passBlockDW_wsplit, Matrix.smul_kronecker]
    simp only [e1]
    rw [Finset.sum_comm]
    have e2 : ∀ c', ∑ c, ∑ h', (Su TI.length c • (PBw (zw TI.length) c c' * PBw (zw T₂.length) dd h')) ⊗ₖ
        PW (TI ++ T₂) T₁ ((σw TI T₂).symm (c', h')) W'' =
        ∑ h', PBw (zw T₂.length) dd h' ⊗ₖ (Su TI.length c' • PW (TI ++ T₂) T₁ ((σw TI T₂).symm (c', h')) W'') := by
      intro c'
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h' _ => ?_
      rw [← gap_finsum_kron]
      have : ∑ c, Su TI.length c • (PBw (zw TI.length) c c' * PBw (zw T₂.length) dd h') =
          Su TI.length c' • PBw (zw T₂.length) dd h' := by
        simp only [← Matrix.smul_mul, ← Finset.sum_mul]
        rw [passBlockDW_unitWord M xfer roots conj keep positive d hpc hu, Matrix.smul_mul, Matrix.one_mul]
      rw [this, Matrix.smul_kronecker, Matrix.kronecker_smul]
    simp only [e2]
    rw [Finset.sum_comm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun h' _ => ?_
    rw [← gap_kron_finsum, ih, Matrix.kronecker_smul]


include hu hB in
/-- The slices of a word of `P T'` with the unit on the letters of `P`. -/
theorem slices_unitPrefix {ι : Type} (P T' : List ι) (W' : WL (zw T'.length)) :
    ∑ a, Su P.length a • Sl (P ++ T').length ((σw P T').symm (a, W')) =
      slI M xfer roots conj keep positive d hpc T' P W' := by
  rw [← stringSlices_gapI M xfer roots conj keep positive d hpc hu hB T' P W', ← (σw P T').symm.sum_comp,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  have e : ∀ W'' : WL (zw T'.length),
      (if gapDropI M xfer roots conj keep positive d hpc T' P ((σw P T').symm (a, W'')) = W' then
        gapWeightI M xfer roots conj keep positive d hpc u T' P ((σw P T').symm (a, W'')) else 0) •
        Sl (P ++ T').length ((σw P T').symm (a, W'')) =
      if W'' = W' then Su P.length a • Sl (P ++ T').length ((σw P T').symm (a, W'')) else 0 := by
    intro W''
    rw [gapDropI_wsplit, gapWeightI_wsplit]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun W'' _ => e W'', Finset.sum_ite_eq']
  simp

include hu in
/-- **The operators placed after `T₁`, the coordinate of `T_I T₂` weighted by the unit on `T_I`**, are those of the
coordinate of `T₂`. -/
theorem afterWord_unitGap {ι : Type} (TI T₂ T₁ : List ι) {T T' : Type} [Fintype T] [DecidableEq T] [Fintype T']
    [DecidableEq T'] (dd : WL (zw T₂.length)) (K : WL (zw (TI ++ T₂).length) → Matrix (Fin k × T') (Fin k × T) ℂ) :
    ∑ c, Su TI.length c • afterWord (numPassString (cP) T₁) (PW (TI ++ T₂) T₁) ((σw TI T₂).symm (c, dd)) K =
      afterWord (numPassString (cP) T₁) (PW T₂ T₁) dd
        (fun h'' => ∑ c'', Su TI.length c'' • K ((σw TI T₂).symm (c'', h''))) := by
  have hmid : ∑ c, Su TI.length c • ∑ w', PW (TI ++ T₂) T₁ ((σw TI T₂).symm (c, dd)) w' ⊗ₖ K w' =
      ∑ h'', PW T₂ T₁ dd h'' ⊗ₖ ∑ c'', Su TI.length c'' • K ((σw TI T₂).symm (c'', h'')) := by
    simp only [Finset.smul_sum, ← Matrix.smul_kronecker]
    rw [Finset.sum_comm]
    have e1 : ∀ w', ∑ c, (Su TI.length c • PW (TI ++ T₂) T₁ ((σw TI T₂).symm (c, dd)) w') ⊗ₖ K w' =
        (Su TI.length (σw TI T₂ w').1 • PW T₂ T₁ dd (σw TI T₂ w').2) ⊗ₖ K w' := by
      intro w'
      rw [← gap_finsum_kron, PWs_unitGap M xfer roots conj keep positive d hpc hu]
    rw [Finset.sum_congr rfl fun w' _ => e1 w', ← (σw TI T₂).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun h'' _ => ?_
    simp only [Equiv.apply_symm_apply, Matrix.smul_kronecker, ← Matrix.kronecker_smul]
    rw [gap_kron_finsum]
  unfold afterWord
  calc ∑ c, Su TI.length c • (((numPassString (cP) T₁)ᴴ ⊗ₖ (1 : Matrix T' T' ℂ)) *
        (∑ w', PW (TI ++ T₂) T₁ ((σw TI T₂).symm (c, dd)) w' ⊗ₖ K w').submatrix (Equiv.prodAssoc _ _ _)
          (Equiv.prodAssoc _ _ _) * (numPassString (cP) T₁ ⊗ₖ (1 : Matrix T T ℂ)))
      = ∑ c, ((numPassString (cP) T₁)ᴴ ⊗ₖ (1 : Matrix T' T' ℂ)) *
        (Su TI.length c • (∑ w', PW (TI ++ T₂) T₁ ((σw TI T₂).symm (c, dd)) w' ⊗ₖ K w').submatrix
          (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _)) * (numPassString (cP) T₁ ⊗ₖ (1 : Matrix T T ℂ)) :=
        Finset.sum_congr rfl fun c _ => by rw [Matrix.mul_smul, Matrix.smul_mul]
    _ = _ := by
        beta_reduce
        rw [← Matrix.sum_mul, ← Matrix.mul_sum, ← gap_submatrix_smul_sum, hmid]

include hu hB in
/-- The uncut action of a coordinate `d` of `T₂` with the unit on `T₁ T_I`, as operators placed after `T₁`. -/
theorem unitHeadOp_eq_afterWord {ι : Type} (T₁ TI T₂ : List ι) (dd : WL (zw T₂.length)) :
    unitHeadOp M xfer roots conj keep positive d lxfer hpc R u T₁ TI T₂ dd =
      (∑ c, Su TI.length c • afterWord (numPassString (cP) T₁) (PW (TI ++ T₂) T₁) ((σw TI T₂).symm (c, dd))
        (fun W => UC (TI ++ T₂).length (unitVecW M xfer roots conj keep positive d lxfer hpc R _ W))).submatrix
        (numSplit T₁ (TI ++ T₂)) (numSplit T₁ (TI ++ T₂)) := by
  have hs : unitHeadSlice M xfer roots conj keep positive d hpc u T₁ TI T₂ dd =
      ∑ c, Su TI.length c • slI M xfer roots conj keep positive d hpc (TI ++ T₂) T₁ ((σw TI T₂).symm (c, dd)) := by
    unfold unitHeadSlice
    simp only [← slices_unitPrefix M xfer roots conj keep positive d hpc hu hB, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => ?_
    rw [mul_comm]
    rfl
  unfold unitHeadOp
  rw [hs, map_sum, gap_submatrix_smul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_smul, passedSlice_slI]

include hu hB in
/-- **The uncut action of a coordinate `d` of `T₂`, with the unit on `T₁ T_I`, commutes with `1_{T₁} ⊗ E ⊗ 1_{T₂}`**
when the word of `T₂` passes `E` ((15.arcpass)). -/
theorem unitHeadOp_comm_placeBetween {ι : Type} (T₁ TI T₂ : List ι)
    (E : Matrix (Fin k × (Tn) TI.length) (Fin k × (Tn) TI.length) ℂ)
    (hE : ∀ h, afterWord (numPassString (cP) TI) (PW T₂ TI) h
        (fun h'' => UC T₂.length (unitVecW M xfer roots conj keep positive d lxfer hpc R _ h'')) *
        (E ⊗ₖ (1 : Matrix ((Tn) T₂.length) ((Tn) T₂.length) ℂ)) =
      (E ⊗ₖ (1 : Matrix ((Tn) T₂.length) ((Tn) T₂.length) ℂ)) *
        afterWord (numPassString (cP) TI) (PW T₂ TI) h
          (fun h'' => UC T₂.length (unitVecW M xfer roots conj keep positive d lxfer hpc R _ h'')))
    (dd : WL (zw T₂.length)) :
    unitHeadOp M xfer roots conj keep positive d lxfer hpc R u T₁ TI T₂ dd * placeBetween (cP) T₁ TI TI T₂ E =
      placeBetween (cP) T₁ TI TI T₂ E * unitHeadOp M xfer roots conj keep positive d lxfer hpc R u T₁ TI T₂ dd := by
  have hc := R.carrierPass_unitary (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
  obtain ⟨_, hA'⟩ := numPassString_unitary hc T₁
  have hG : ∀ h'', (∑ c'', Su TI.length c'' • UC (TI ++ T₂).length
      (unitVecW M xfer roots conj keep positive d lxfer hpc R _ ((σw TI T₂).symm (c'', h'')))) * (E ⊗ₖ (1 : Matrix ((Tn) T₂.length) ((Tn) T₂.length) ℂ)).submatrix (numSplit TI T₂) (numSplit TI T₂) =
      (E ⊗ₖ (1 : Matrix ((Tn) T₂.length) ((Tn) T₂.length) ℂ)).submatrix (numSplit TI T₂) (numSplit TI T₂) *
        ∑ c'', Su TI.length c'' • UC (TI ++ T₂).length
        (unitVecW M xfer roots conj keep positive d lxfer hpc R _ ((σw TI T₂).symm (c'', h''))) := by
    intro h''
    have e : ∑ c'', Su TI.length c'' • UC (TI ++ T₂).length
        (unitVecW M xfer roots conj keep positive d lxfer hpc R _ ((σw TI T₂).symm (c'', h''))) =
        (afterWord (numPassString (cP) TI) (PW T₂ TI) h''
          (fun h'' => UC T₂.length (unitVecW M xfer roots conj keep positive d lxfer hpc R _ h''))).submatrix
          (numSplit TI T₂) (numSplit TI T₂) := by
      conv_lhs => simp only [stringChartU_unitVecW, ← map_smul, ← map_sum]
      rw [slices_unitPrefix M xfer roots conj keep positive d hpc hu hB, passedSlice_slI]
    rw [e, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, hE]
  rw [unitHeadOp_eq_afterWord M xfer roots conj keep positive d lxfer hpc R hu hB, placeBetween_eq_passOver,
    Matrix.submatrix_mul_equiv _ _ _ (numSplit T₁ (TI ++ T₂)) _,
    Matrix.submatrix_mul_equiv _ _ _ (numSplit T₁ (TI ++ T₂)) _]
  refine congrArg (fun X => Matrix.submatrix X (numSplit T₁ (TI ++ T₂)) (numSplit T₁ (TI ++ T₂))) ?_
  rw [Matrix.sum_mul, Matrix.mul_sum]
  simp only [Matrix.smul_mul, Matrix.mul_smul, afterWord_mul_passOver hA', passOver_mul_afterWord hA']
  rw [afterWord_unitGap M xfer roots conj keep positive d lxfer hpc R hu, afterWord_unitGap M xfer roots conj keep
    positive d lxfer hpc R hu]
  congr 1
  funext h''
  have h1 := hG h''
  rw [Matrix.sum_mul, Matrix.mul_sum] at h1
  simp only [Matrix.smul_mul, Matrix.mul_smul] at h1
  exact h1

end SymPlGH.Paper.Section15Steps
