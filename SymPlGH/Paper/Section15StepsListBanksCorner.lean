module

public import SymPlGH.Paper.Section15StepsListBanksTransfer
public import SymPlGH.Paper.Section15StepsListBanksRange
public import SymPlGH.Paper.Section15StepsStringsTransferIota

@[expose] public section

attribute [local simp] Function.swap

/-!
# Section 15.11, Lemma 15.36 (7e): the wire `𝒱 = p𝒩 ⊗ Ȳ ⊗ Z ⊗ Y` and the projection `Q_ι` are realisable

At the local palette, the wire `𝒱` is read through the isometry `Ξ = 1 ⊗ Ū_m ⊗ G_L ⊗ U_m` into the string
`Vᵛ V Vᵛ V` with lists: its chart is `ambChart * Ξ` (`vChart`).

* `bank_dropEmptyOutputRight`, `bank_passageBlock`: an entry `B(a, b)` of a member passage at two point states is a
  member;
* `cornerZ_mem`, `cornerZT_mem`, `hostGG_mem`: `Z₀ = U_m U_m^*` on `V`, `Z₀ᵀ` on `Vᵛ`, `G_L G_L^*` on `V Vᵛ`;
* `ambEmbed_isometry`, `ambProj_mem`: `Ξ` is an isometry and `Ξ Ξ^*` is a member;
* `ambEmbed_mem`, `ambEmbedAdj_mem`: `Ξ` and `Ξ^*` are members between `𝒱` and the string;
* `transferIotaV_mem`, `transferRangeProj_mem`: `ι` read in `𝒱` and **`Q_ι = n_R² ι ι^*` are realisable**.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Structure SymPlGH.TwoSorted
  SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces Word
open SymPlGH.Record.Direct (emptyChart)
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-! ### Entries of a member passage -/

section Entries

variable {q : ℕ} {Pr : Presentation q q} {Pal : ResiduePalette Pr}
  {a b : ℕ} {I J : Type} [Fintype I] [Fintype J]
  {u : Fin a → Bool} {v : Fin b → Bool} {p : Fin a → Pal.PortCurrent} {p' : Fin b → Pal.PortCurrent}
  {A : Matrix (Fin a → Fin q ⊕ Fin q) I ℂ} {B : Matrix (Fin b → Fin q ⊕ Fin q) J ℂ}

/-- **An empty output at the end can be dropped.** -/
theorem bank_dropEmptyOutputRight (e : Fin 0 → Bool) (pe : Fin 0 → Pal.PortCurrent) {M : Matrix (J × Unit) I ℂ}
    (h : M ∈ Pal.currentCodeMapBank u (Fin.append v e) p (Fin.append p' pe) A
      (orderedProductChart B (emptyChart q))) :
    M.submatrix (Equiv.prodPUnit J).symm id ∈ Pal.currentCodeMapBank u v p p' A B := by
  refine Pal.currentCodeMapBank_recastCuts h rfl (Nat.add_zero b).symm rfl ?_ rfl ?_
    (Equiv.refl I) (Equiv.prodPUnit J).symm rfl ?_
  · rw [← Fine.append_emptyRight e v]
    funext i
    simp only [Function.comp_apply, Fin.cast_cast]
    rfl
  · rw [← Fine.append_emptyRight pe p']
    funext i
    simp only [Function.comp_apply, Fin.cast_cast]
    rfl
  · rw [← Fine.chart_emptyRight B, Matrix.submatrix_submatrix]
    ext pins i
    simp only [Matrix.submatrix_apply, Function.comp_apply, Equiv.prodPUnit_apply, Equiv.prodPUnit_symm_apply]
    congr 1

variable {n m : ℕ} {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {uc : Fin n → Bool} {pc : Fin n → Pal.PortCurrent} {Cc : Matrix (Fin n → Fin q ⊕ Fin q) X ℂ}
  {x : Fin m → Bool} {w : Fin m → Pal.PortCurrent} {H : Matrix (Fin m → Fin q ⊕ Fin q) Y ℂ}

/-- **An entry of a member passage at two member point states is a member**:
`B(a, b) = (1 ⊗ e_a^*) P (e_b ⊗ 1)`. -/
theorem bank_passageBlock (adj : Pal.AdjointClosed) (isoC : Ccᴴ * Cc = 1) (isoH : Hᴴ * H = 1)
    (e₀ : Fin 0 → Bool) (pe₀ : Fin 0 → Pal.PortCurrent) {Pm : Matrix (Y × X) (X × Y) ℂ}
    (hP : Pm ∈ Pal.currentCodeMapBank (Fin.append uc x) (Fin.append x uc) (Fin.append pc w) (Fin.append w pc)
      (orderedProductChart Cc H) (orderedProductChart H Cc))
    (wireH : (1 : Matrix Y Y ℂ) ∈ Pal.currentCodeMapBank x x w w H H) (o i : X)
    (ho : (Matrix.of fun d (_ : Unit) => if d = o then (1 : ℂ) else 0) ∈ Pal.currentCodeMapBank e₀ uc pe₀ pc
      (emptyChart q) Cc)
    (hi : (Matrix.of fun d (_ : Unit) => if d = i then (1 : ℂ) else 0) ∈ Pal.currentCodeMapBank e₀ uc pe₀ pc
      (emptyChart q) Cc) :
    passageBlock Pm o i ∈ Pal.currentCodeMapBank x x w w H H := by
  have enter := Pal.currentCodeMapBank_parallel hi wireH
  have leave := Pal.currentCodeMapBank_parallel wireH (adj ho)
  have one := Pal.currentCodeMapBank_series (by convert orderedProductChart_isometry _ _ isoC isoH) enter hP
  have two := Pal.currentCodeMapBank_series (by convert orderedProductChart_isometry _ _ isoH isoC) one leave
  have three := bank_dropEmptyOutputRight e₀ pe₀ (Record.bank_emptyInputLeft_drop e₀ pe₀ two)
  refine Set.mem_of_eq_of_mem ?_ three
  ext y y'
  simp only [passageBlock, Matrix.submatrix_apply, id, Equiv.prodPUnit_symm_apply, Equiv.punitProd_symm_apply,
    Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply,
    Matrix.conjTranspose_apply, apply_ite star, star_one, star_zero, mul_ite, ite_mul, mul_one, one_mul, mul_zero,
    zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end Entries

/-! ### The projection onto `𝒱` in the string `Vᵛ V Vᵛ V` -/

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

local notation "LP" => FramedCyclicPresentation.localPalette D period
local notation "OF" => outerCodeFamily _ _ M.hL M.hR
local notation "sL" n => shores (leftWord D period n)
local notation "cL" n => currents (leftWord D period n)

include conj keep in
theorem local_adjointClosed (Cy : FramedCyclicPresentation D period) : (LP).AdjointClosed :=
  fun h => local_adjoint Cy conj keep h

include xfer roots conj keep in
/-- **The corner `Z₀ = U_m U_m^*` of `V` is a member**: the entry of the passage of `C_R` through `V` at
`(csup, csup)`. -/
theorem cornerZ_mem (positive : 0 < q) :
    Corner.cornerZ S.charts ∈ (LP).currentCodeMapBank (sL 1) (sL 1) (cL 1) (cL 1) (legChart D period 1)
      (legChart D period 1) := by
  rw [← (Corner.cornerProj_block M).1]
  exact bank_passageBlock (local_adjointClosed conj keep C) (outerCodeChart_iso S.charts true) (leg_iso D period 1)
    _ _ (legL1_pass_mem M xfer) (leg_wire C positive 1) _ _ (outerCode_pointRight xfer S.charts C finite roots)
    (outerCode_pointRight xfer S.charts C finite roots)

include xfer roots conj keep in
/-- **The corner `Z₀ᵀ` of `Vᵛ` is a member.** -/
theorem cornerZT_mem (positive : 0 < q) :
    (Corner.cornerZ S.charts)ᵀ ∈ (LP).currentCodeMapBank (sL (period - 1)) (sL (period - 1)) (cL (period - 1))
      (cL (period - 1)) (legChart D period (period - 1)) (legChart D period (period - 1)) := by
  rw [← (Corner.cornerProj_block_dual M).1]
  exact bank_passageBlock (local_adjointClosed conj keep C) (outerCodeChart_iso S.charts true)
    (leg_iso D period (period - 1)) _ _ (legLv_pass_mem M xfer) (leg_wire C positive (period - 1)) _ _
    (outerCode_pointRight xfer S.charts C finite roots) (outerCode_pointRight xfer S.charts C finite roots)

include xfer roots conj keep in
/-- **The projection `G_L G_L^*` onto the host in `V Vᵛ` is a member.** -/
theorem hostGG_mem (positive : 0 < q) :
    Corner.hostG (charts := S.charts) * (Corner.hostG (charts := S.charts))ᴴ ∈ (LP).currentCodeMapBank
      (Fin.append (sL 1) (sL (period - 1))) (Fin.append (sL 1) (sL (period - 1)))
      (Fin.append (cL 1) (cL (period - 1))) (Fin.append (cL 1) (cL (period - 1)))
      (orderedProductChart (legChart D period 1) (legChart D period (period - 1)))
      (orderedProductChart (legChart D period 1) (legChart D period (period - 1))) := by
  have G := leftChart_mem M xfer positive roots
  have iso := orderedProductChart_isometry
    (wordPinChart (leftHostAL M).word * fineIncidence S.charts.right) (wordPinChart (rightWord0 D period))
    (by rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (wordPinChart _)ᴴ, wordPinChart_iso,
      Matrix.one_mul, fineIncidence_isometry]) (wordPinChart_iso _)
  exact (LP).currentCodeMapBank_series (by convert iso) (local_adjoint C conj keep G) G

/-- **`Ξ` as a Kronecker product**: `1 ⊗ Ū_m ⊗ (G_L ⊗ U_m)`, the last two regrouped. -/
theorem ambEmbed_eq_kronecker (k : ℕ) :
    Corner.ambEmbed M k = (1 : Matrix ((OF).Tup (listR k)) ((OF).Tup (listR k)) ℂ) ⊗ₖ
      (S.charts.right.maskedSource.map star ⊗ₖ
        ((Corner.hostZChart S.charts ⊗ₖ S.charts.right.maskedSource).submatrix
          (Equiv.prodAssoc (Fin q) (Fin q) (Fin q)).symm id)) := by
  ext a v
  simp only [Corner.ambEmbed, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.map_apply,
    Matrix.submatrix_apply, id, Equiv.prodAssoc_symm_apply, mul_assoc]

/-- **`Ξ` is an isometry.** -/
theorem ambEmbed_isometry (k : ℕ) : (Corner.ambEmbed M k)ᴴ * Corner.ambEmbed M k = 1 := by
  have hU : S.charts.right.maskedSourceᴴ * S.charts.right.maskedSource = 1 :=
    S.charts.right.maskedSource_isometry M.hadamard
  have hUb : (S.charts.right.maskedSource.map star)ᴴ * S.charts.right.maskedSource.map star = 1 :=
    conjugateChart_isometry _ hU
  have hG : (Corner.hostZChart S.charts)ᴴ * Corner.hostZChart S.charts = 1 := M.chart_iso
  have hK : ((Corner.hostZChart S.charts ⊗ₖ S.charts.right.maskedSource).submatrix
      (Equiv.prodAssoc (Fin q) (Fin q) (Fin q)).symm id)ᴴ *
      (Corner.hostZChart S.charts ⊗ₖ S.charts.right.maskedSource).submatrix
        (Equiv.prodAssoc (Fin q) (Fin q) (Fin q)).symm id = 1 := by
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv _ _ _ _ _, Matrix.submatrix_id_id,
      Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hG, hU, Matrix.one_kronecker_one]
  rw [ambEmbed_eq_kronecker, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hUb, hK, Matrix.conjTranspose_one, Matrix.one_mul,
    Matrix.one_kronecker_one, Matrix.one_kronecker_one]

include xfer roots conj keep in
/-- **The projection `Ξ Ξ^* = 1 ⊗ Z₀ᵀ ⊗ G_L G_L^* ⊗ Z₀` onto `𝒱` is a member** on the string `Vᵛ V Vᵛ V`. -/
theorem ambProj_mem (positive : 0 < q) (N : ℕ) :
    Corner.ambEmbed M (N + 1) * (Corner.ambEmbed M (N + 1))ᴴ ∈
      (LP).currentCodeMapBank (ambShores D period N) (ambShores D period N) (ambCurrents D period N)
        (ambCurrents D period N) (ambChart M N) (ambChart M N) := by
  have gz := (LP).currentCodeMapBank_parallel (hostGG_mem M xfer roots conj keep positive)
    (cornerZ_mem M xfer roots conj keep positive)
  have gz' := (LP).currentCodeMapBank_assocOutputRight ((LP).currentCodeMapBank_assocInputRight gz)
  have zgz := (LP).currentCodeMapBank_parallel (cornerZT_mem M xfer roots conj keep positive) gz'
  have T := (LP).currentCodeMapBank_parallel (list_wire M xfer N) zgz
  rw [Corner.ambEmbed_mul_conjTranspose]
  refine Set.mem_of_eq_of_mem ?_ T
  ext a b
  simp only [Matrix.kroneckerMap_apply, Corner.regroupKron, Matrix.of_apply, Matrix.submatrix_apply, id,
    Equiv.prodAssoc_symm_apply]

/-- **The chart of `𝒱 = p𝒩 ⊗ Ȳ ⊗ Z ⊗ Y`**: the string `Vᵛ V Vᵛ V` with lists read through `Ξ`. -/
abbrev vChart (N : ℕ) := ambChart M N * Corner.ambEmbed M (N + 1)

theorem v_iso (N : ℕ) : (vChart M N)ᴴ * vChart M N = 1 := by
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (ambChart M N)ᴴ, amb_iso, Matrix.one_mul,
    ambEmbed_isometry]

include xfer roots conj keep in
/-- **`Ξ : 𝒱 → Vᵛ V Vᵛ V` is a member.** -/
theorem ambEmbed_mem (positive : 0 < q) (N : ℕ) :
    Corner.ambEmbed M (N + 1) ∈ (LP).currentCodeMapBank (ambShores D period N) (ambShores D period N)
      (ambCurrents D period N) (ambCurrents D period N) (vChart M N) (ambChart M N) := by
  have h := ((LP).currentCodeMapBank_rechart (ambChart M N) (ambChart M N) (Corner.ambEmbed M (N + 1)) 1
    (Corner.ambEmbed M (N + 1))).mpr (by rw [Matrix.one_mul]; exact ambProj_mem M xfer roots conj keep positive N)
  rwa [Matrix.mul_one] at h

include xfer roots conj keep in
/-- **`Ξ^* : Vᵛ V Vᵛ V → 𝒱` is a member.** -/
theorem ambEmbedAdj_mem (positive : 0 < q) (N : ℕ) :
    (Corner.ambEmbed M (N + 1))ᴴ ∈ (LP).currentCodeMapBank (ambShores D period N) (ambShores D period N)
      (ambCurrents D period N) (ambCurrents D period N) (ambChart M N) (vChart M N) :=
  local_adjoint C conj keep (ambEmbed_mem M xfer roots conj keep positive N)

include xfer roots conj keep in
/-- **`ι` read in `𝒱`, `Ξ^* ι l(p) r(p)`, is a member** from `𝒩 ⊗ A ⊗ A` to `𝒱`. -/
theorem transferIotaV_mem (positive : 0 < q) (N : ℕ) (r : Fin (N + 1)) :
    Corner.transferIotaV M (N + 1) r ∈
      (LP).currentCodeMapBank (transShores D period N) (ambShores D period N) (transCurrents D period N)
        (ambCurrents D period N) (transChart M N) (vChart M N) :=
  (LP).currentCodeMapBank_series (B := ambChart M N) (by convert amb_iso M N)
    (transferIotaJ_mem M xfer roots conj keep positive N r) (ambEmbedAdj_mem M xfer roots conj keep positive N)

include xfer roots conj keep in
/-- **`Q_ι = n_R² ι ι^*` is a member** on `𝒱` (Lemma 15.36). -/
theorem transferRangeProj_mem (positive : 0 < q) (N : ℕ) (r : Fin (N + 1)) :
    Corner.transferRangeProj M (N + 1) r ∈
      (LP).currentCodeMapBank (ambShores D period N) (ambShores D period N) (ambCurrents D period N)
        (ambCurrents D period N) (vChart M N) (vChart M N) := by
  have i := transferIotaV_mem M xfer roots conj keep positive N r
  have ii := (LP).currentCodeMapBank_series (B := transChart M N) (by convert trans_iso M N)
    (local_adjoint C conj keep i) i
  have hS : pair.rightSupport.card ≠ 0 := (card_rightSupport_pos xfer).ne'
  have scaled := ratio_smul_mem_bank ii (n := q ^ 2) (d := pair.rightSupport.card ^ 2)
    (pow_ne_zero 2 positive.ne') (pow_ne_zero 2 hS)
  unfold Corner.transferRangeProj
  convert scaled using 2
  push_cast
  field_simp

end SymPlGH.Paper.Section15Steps
