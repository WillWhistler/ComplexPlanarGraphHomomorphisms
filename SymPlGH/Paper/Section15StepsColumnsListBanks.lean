module

public import SymPlGH.Paper.Section15StepsListBanksPass
public import SymPlGH.Paper.Section15StepsColumnsTransferIota

@[expose] public section

attribute [local simp] Function.swap

/-!
# Section 15.11, Lemma 15.36 (7e) on the other side: the list maps of the mirror leg are realisable

The constructions of (7a)–(7e) on the column side are made with lists of the coarse classes of rows adjoined, the list
algebra `𝒩 = F.Tup (listL k)` of the outer code family. Here they are placed on the local palette: the list wire on
the concatenated code words of the left outer code at its class chart (`listWordC`, `listChartC`), the legs
`V_(R,-1) = R1`, `V_(R,1) = Rv` and `A' = R_0` on one right pin each at the currents of their grades (`rightWord`).

* `list_wireC`, `list_mul_memC`, `list_point_memC`, `list_right_memC`, `list_leftMul_memC`: the identity, the product
  of `𝒩`, the place projection `p = γ_𝔩(e_{rsup})` as a state and the two multiplications by `p` are members;
* `list_framePassage_memC`, `list_adjRight_memC`: the passage of the list wire through a wire, and the right action
  `r(p)` on `𝒩 ⊗ Y`, when the passage of the left outer code through `Y` is a member;
* `junction1_memC`, `junction3_memC`, `deltaPair_memC`, `transferIota_memC`: the cuts `r₁(p)`, `r₃(p)`, the copies
  `1 ⊗ δ ⊗ δ` and **`ι = r₁(p) r₃(p) (1 ⊗ δ ⊗ δ)`** on the string `V_(R,1) V_(R,-1) V_(R,1) V_(R,-1)`;
* `cornerZR_mem`, `cornerZRT_mem`, `hostGGR_mem`: `Z'` on `V_(R,-1)`, `Z'ᵀ` on `V_(R,1)`, `G' G'^*` on
  `V_(R,-1) V_(R,1)`;
* `ambEmbed_memC`, `transferIotaV_memC`, `transferRangeProj_memC`: the isometry `Ξ'` of `𝒱' = p𝒩 ⊗ Ȳ' ⊗ Z' ⊗ Y'`
  into the string, `ι` read in `𝒱'` and **the projection `Q_ι = n_L² ι ι^*` are realisable**.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Structure SymPlGH.TwoSorted
  SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces Word
open SymPlGH.Record.Direct (frameCableWord frameCableChart emptyChart frameCableChart_isometry frameCableChart_wire
  currentCodeMapBank_frameMul currentCodeMapBank_frameCable unitColumn)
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

local notation "LP" => FramedCyclicPresentation.localPalette D period
local notation "OF" => outerCodeFamily _ _ M.hL M.hR
local notation "sR" n => shores (rightWord D period n)
local notation "cR" n => currents (rightWord D period n)

/-! ### The list wire of the coarse classes of rows -/

variable (D period) in
/-- **The word of the list wire** of `N + 1` numbers of the left kind: the concatenated words of the left outer
code. -/
abbrev listWordC (N : ℕ) : Word (Letter (FramedCyclicPresentation.localPalette D period)) :=
  frameCableWord fun i : Fin (N + 1) => outerCodeWord D period (listL (N + 1) i)

/-- **The chart of the list wire of the left kind**: the ordered product of the class charts of the left outer
code. -/
abbrev listChartC (N : ℕ) :
    Matrix (Fin (len (listWordC D period N)) → Fin q ⊕ Fin q) ((OF).Tup (listL (N + 1))) ℂ :=
  frameCableChart (fun i : Fin (N + 1) => outerCodeWord D period (listL (N + 1) i))
    (fun i => outerCodeChart S.charts (listL (N + 1) i))

theorem list_isoC (N : ℕ) : (listChartC M N)ᴴ * listChartC M N = 1 := by
  convert frameCableChart_isometry (fun i : Fin (N + 1) => outerCodeWord D period (listL (N + 1) i))
    (fun i => outerCodeChart S.charts (listL (N + 1) i)) fun i => outerCodeChart_iso S.charts (listL (N + 1) i)
    using 1 <;> rfl

include xfer in
/-- **The identity of the list wire of the left kind is a member.** -/
theorem list_wireC (N : ℕ) :
    (1 : Matrix ((OF).Tup (listL (N + 1))) ((OF).Tup (listL (N + 1))) ℂ) ∈
      (LP).currentCodeMapBank (shores (listWordC D period N)) (shores (listWordC D period N))
        (currents (listWordC D period N)) (currents (listWordC D period N)) (listChartC M N) (listChartC M N) :=
  frameCableChart_wire _ _ fun _ => outerCode_wire xfer S.charts _

include xfer roots in
/-- **The product of the list algebra of the left kind is a member.** -/
theorem list_mul_memC (N : ℕ) :
    (OF).frameMul (listL (N + 1)) ∈ (LP).currentCodeMapBank
      (Fin.append (shores (listWordC D period N)) (shores (listWordC D period N))) (shores (listWordC D period N))
      (Fin.append (currents (listWordC D period N)) (currents (listWordC D period N)))
      (currents (listWordC D period N))
      (orderedProductChart (listChartC M N) (listChartC M N)) (listChartC M N) :=
  currentCodeMapBank_frameMul (OF) (outerCodeWord D period) (outerCodeChart S.charts)
    (outerCodeChart_iso S.charts) (outerCode_wire xfer S.charts) (outerCode_mul xfer S.charts roots)
    (outerCode_cross xfer S.charts M.hL M.hR) (listL (N + 1))

include xfer roots in
/-- **The place projection `p = γ_𝔩(e_{rsup})` is a member** as a state of the list wire of the left kind: the
copied point of the left outer code at the number `𝔩` and its unit at the other numbers. -/
theorem list_point_memC (N : ℕ) (r : Fin (N + 1)) :
    (Matrix.of fun z (_ : Unit) => placeOne (OF) (listL (N + 1)) r S.charts.left.referenceClass z) ∈
      (LP).currentCodeMapBank (shores (.empty : Word (Letter LP))) (shores (listWordC D period N))
        (currents (.empty : Word (Letter LP))) (currents (listWordC D period N)) (emptyChart q)
        (listChartC M N) := by
  let c : ∀ _ : Fin (N + 1), Matrix (Fin (Fintype.card (Fin q) / pair.leftSupport.card)) Unit ℂ := fun i =>
    if i = r then Matrix.of fun d _ => if d = S.charts.left.referenceClass then (1 : ℂ) else 0
    else unitColumn _
  have mem : ∀ i, c i ∈ (LP).currentCodeMapBank (shores (.empty : Word (Letter LP)))
      (shores (outerCodeWord D period (listL (N + 1) i))) (currents (.empty : Word (Letter LP)))
      (currents (outerCodeWord D period (listL (N + 1) i))) (emptyChart q)
      (outerCodeChart S.charts (listL (N + 1) i)) := by
    intro i
    by_cases h : i = r
    · simp only [c, h, ite_true]
      exact outerCode_pointLeft xfer S.charts C finite roots
    · simp only [c, h, ite_false]
      exact outerCode_unit xfer S.charts roots false
  have h := bank_frameState _ _ c mem
  refine Set.mem_of_eq_of_mem ?_ h
  ext z u
  show placeOne (OF) (listL (N + 1)) r S.charts.left.referenceClass z = ∏ i, c i (z i) ()
  rw [Finset.prod_eq_single r (fun i _ hi => by simp only [c, hi, ite_false]; rfl) (by simp)]
  simp only [c, ite_true, placeOne, listGamma, SymPlGH.Evaluation.Odd.Codes.slotPoint]
  rfl

include xfer roots in
/-- **The right multiplication by a state of the list wire of the left kind is a member.** -/
theorem list_rightMul_memC (N : ℕ) (η : (OF).Tup (listL (N + 1)) → ℂ)
    (hη : (Matrix.of fun z (_ : Unit) => η z) ∈ (LP).currentCodeMapBank (shores (.empty : Word (Letter LP)))
      (shores (listWordC D period N)) (currents (.empty : Word (Letter LP))) (currents (listWordC D period N))
      (emptyChart q) (listChartC M N)) :
    listRight (OF) (listL (N + 1)) η ∈
      (LP).currentCodeMapBank (shores (listWordC D period N)) (shores (listWordC D period N))
        (currents (listWordC D period N)) (currents (listWordC D period N)) (listChartC M N) (listChartC M N) := by
  have side := (LP).currentCodeMapBank_parallel (list_wireC M xfer N) hη
  have prod := (LP).currentCodeMapBank_series (B := orderedProductChart (listChartC M N) (listChartC M N))
    (by convert orderedProductChart_isometry _ _ (list_isoC M N) (list_isoC M N)) side (list_mul_memC M xfer roots N)
  have dropped := bank_dropEmptyRight _ _ prod
  refine Set.mem_of_eq_of_mem ?_ dropped
  ext k' k
  rw [Matrix.submatrix_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [id, Equiv.prodPUnit_symm_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply, ite_mul,
    one_mul, zero_mul, mul_ite, mul_zero]
  rw [Fintype.sum_eq_single k (fun x hx => by simp [hx])]
  simp only [ite_true]
  rfl

include xfer roots in
/-- **The right multiplication by the place projection of the left kind is a member.** -/
theorem list_right_memC (N : ℕ) (r : Fin (N + 1)) :
    listRight (OF) (listL (N + 1)) (placeOne (OF) (listL (N + 1)) r S.charts.left.referenceClass) ∈
      (LP).currentCodeMapBank (shores (listWordC D period N)) (shores (listWordC D period N))
        (currents (listWordC D period N)) (currents (listWordC D period N)) (listChartC M N) (listChartC M N) :=
  list_rightMul_memC M xfer roots N _ (list_point_memC M xfer roots N r)

include xfer roots in
/-- **The left multiplication by a state of the list wire of the left kind is a member.** -/
theorem list_leftMul_memC (N : ℕ) (η : (OF).Tup (listL (N + 1)) → ℂ)
    (hη : (Matrix.of fun z (_ : Unit) => η z) ∈ (LP).currentCodeMapBank (shores (.empty : Word (Letter LP)))
      (shores (listWordC D period N)) (currents (.empty : Word (Letter LP))) (currents (listWordC D period N))
      (emptyChart q) (listChartC M N)) :
    listLeft (OF) (listL (N + 1)) η ∈
      (LP).currentCodeMapBank (shores (listWordC D period N)) (shores (listWordC D period N))
        (currents (listWordC D period N)) (currents (listWordC D period N)) (listChartC M N) (listChartC M N) := by
  have side := (LP).currentCodeMapBank_parallel hη (list_wireC M xfer N)
  have prod := (LP).currentCodeMapBank_series (B := orderedProductChart (listChartC M N) (listChartC M N))
    (by convert orderedProductChart_isometry _ _ (list_isoC M N) (list_isoC M N)) side (list_mul_memC M xfer roots N)
  have dropped := bank_emptyInputLeft_drop _ _ prod
  refine Set.mem_of_eq_of_mem ?_ dropped
  ext k' k
  rw [Matrix.submatrix_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [id, Equiv.punitProd_symm_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply,
    mul_ite, mul_one, mul_zero]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rfl

include xfer in
/-- **The passage of the list wire of the left kind through a wire is a member** when the passage of the left
outer code through it is a member. -/
theorem list_framePassage_memC (N : ℕ) {Y : Type} [Fintype Y] [DecidableEq Y] (Pc : (OF).Carrier Y) {m : ℕ}
    {x : Fin m → Bool} {w : Fin m → (LP).PortCurrent} {H : Matrix (Fin m → Fin q ⊕ Fin q) Y ℂ}
    (hIso : Hᴴ * H = 1) (wireH : (1 : Matrix Y Y ℂ) ∈ (LP).currentCodeMapBank x x w w H H)
    (pass : Pc.pass false ∈ (LP).currentCodeMapBank (Fin.append (shores (outerCodeWord D period false)) x)
      (Fin.append x (shores (outerCodeWord D period false))) (Fin.append (currents (outerCodeWord D period false)) w)
      (Fin.append w (currents (outerCodeWord D period false))) (orderedProductChart (outerCodeChart S.charts false) H)
      (orderedProductChart H (outerCodeChart S.charts false))) :
    (OF).framePassage Pc (listL (N + 1)) ∈ (LP).currentCodeMapBank (Fin.append (shores (listWordC D period N)) x)
      (Fin.append x (shores (listWordC D period N))) (Fin.append (currents (listWordC D period N)) w)
      (Fin.append w (currents (listWordC D period N))) (orderedProductChart (listChartC M N) H)
      (orderedProductChart H (listChartC M N)) :=
  currentCodeMapBank_frameCable hIso wireH (fun i : Fin (N + 1) => outerCodeWord D period (listL (N + 1) i))
    (fun i => outerCodeChart S.charts (listL (N + 1) i)) (fun _ => outerCodeChart_iso S.charts _)
    (fun _ => outerCode_wire xfer S.charts _) (fun i => Pc.pass (listL (N + 1) i)) (fun _ => pass)

include xfer conj keep in
/-- **The right action `r(η)` on `𝒩 ⊗ Y` is a member** when the right multiplication by `η` and the passage of the
left outer code through `Y` are. -/
theorem list_adjRight_memC (N : ℕ) (η : (OF).Tup (listL (N + 1)) → ℂ)
    (hη : listRight (OF) (listL (N + 1)) η ∈
      (LP).currentCodeMapBank (shores (listWordC D period N)) (shores (listWordC D period N))
        (currents (listWordC D period N)) (currents (listWordC D period N)) (listChartC M N) (listChartC M N))
    {Y : Type} [Fintype Y] [DecidableEq Y] (Pc : (OF).Carrier Y)
    {m : ℕ} {x : Fin m → Bool} {w : Fin m → (LP).PortCurrent} {H : Matrix (Fin m → Fin q ⊕ Fin q) Y ℂ}
    (hIso : Hᴴ * H = 1) (wireH : (1 : Matrix Y Y ℂ) ∈ (LP).currentCodeMapBank x x w w H H)
    (pass : Pc.pass false ∈ (LP).currentCodeMapBank (Fin.append (shores (outerCodeWord D period false)) x)
      (Fin.append x (shores (outerCodeWord D period false))) (Fin.append (currents (outerCodeWord D period false)) w)
      (Fin.append w (currents (outerCodeWord D period false))) (orderedProductChart (outerCodeChart S.charts false) H)
      (orderedProductChart H (outerCodeChart S.charts false))) :
    adjRight (OF) (listL (N + 1)) Pc η ∈
      (LP).currentCodeMapBank (Fin.append (shores (listWordC D period N)) x)
        (Fin.append (shores (listWordC D period N)) x) (Fin.append (currents (listWordC D period N)) w)
        (Fin.append (currents (listWordC D period N)) w) (orderedProductChart (listChartC M N) H)
        (orderedProductChart (listChartC M N) H) := by
  have fp := list_framePassage_memC M xfer N Pc hIso wireH pass
  have mid := (LP).currentCodeMapBank_parallel wireH hη
  have isoHL := orderedProductChart_isometry _ _ hIso (list_isoC M N)
  have one := (LP).currentCodeMapBank_series (B := orderedProductChart H (listChartC M N)) (by convert isoHL) fp mid
  have two := (LP).currentCodeMapBank_series (B := orderedProductChart H (listChartC M N)) (by convert isoHL) one
    (local_adjoint C conj keep fp)
  rw [adjRight_eq_conj, Matrix.mul_assoc]
  exact two

/-! ### The mirror legs and the cuts `r₁(p)`, `r₃(p)` -/

variable (D period) in
/-- The right pin chart of a right charged letter. -/
abbrev legChartR (n : ℕ) : Matrix (Fin (len (rightWord D period n)) → Fin q ⊕ Fin q) (Fin q) ℂ :=
  wordPinChart (rightWord D period n)

variable (D period) in
theorem leg_isoR (n : ℕ) : (legChartR D period n)ᴴ * legChartR D period n = 1 :=
  wordPinChart_iso _

/-- **The identity of a right charged letter is a member** at its pin chart. -/
theorem leg_wireR (Cy : FramedCyclicPresentation D period) (positive : 0 < q) (n : ℕ) :
    (1 : Matrix (Fin q) (Fin q) ℂ) ∈ (LP).currentCodeMapBank (sR n) (sR n) (cR n) (cR n)
      (legChartR D period n) (legChartR D period n) := by
  have h := one_mem_bank_pinChart (thetaData Cy positive) (rightWord D period n) (Equiv.refl _)
  rw [Equiv.coe_refl, Matrix.submatrix_id_id] at h
  exact h

include xfer in
/-- **The passage of the left outer code through `V_(R,-1) = R1` is a member** (06 Q172(d)). -/
theorem legR1_pass_memC :
    M.R1.pass false ∈ (LP).currentCodeMapBank (Fin.append (shores (outerCodeWord D period false)) (sR 1))
      (Fin.append (sR 1) (shores (outerCodeWord D period false)))
      (Fin.append (currents (outerCodeWord D period false)) (cR 1))
      (Fin.append (cR 1) (currents (outerCodeWord D period false)))
      (orderedProductChart (outerCodeChart S.charts false) (legChartR D period 1))
      (orderedProductChart (legChartR D period 1) (outerCodeChart S.charts false)) :=
  ChargedBase.pass_mem xfer (mirrorR1 M) false

include xfer in
/-- **The passage of the left outer code through `V_(R,1) = Rv` is a member** (06 Q172(d)). -/
theorem legRv_pass_memC :
    M.Rv.pass false ∈ (LP).currentCodeMapBank (Fin.append (shores (outerCodeWord D period false)) (sR (period - 1)))
      (Fin.append (sR (period - 1)) (shores (outerCodeWord D period false)))
      (Fin.append (currents (outerCodeWord D period false)) (cR (period - 1)))
      (Fin.append (cR (period - 1)) (currents (outerCodeWord D period false)))
      (orderedProductChart (outerCodeChart S.charts false) (legChartR D period (period - 1)))
      (orderedProductChart (legChartR D period (period - 1)) (outerCodeChart S.charts false)) :=
  ChargedBase.pass_mem xfer (mirrorRv M) false

include xfer in
/-- **The passage of the left outer code through `A' = R_0` is a member** (06 Q172(d)). -/
theorem legAR_pass_memC :
    M.AR.pass false ∈ (LP).currentCodeMapBank (Fin.append (shores (outerCodeWord D period false)) (sR 0))
      (Fin.append (sR 0) (shores (outerCodeWord D period false)))
      (Fin.append (currents (outerCodeWord D period false)) (cR 0))
      (Fin.append (cR 0) (currents (outerCodeWord D period false)))
      (orderedProductChart (outerCodeChart S.charts false) (legChartR D period 0))
      (orderedProductChart (legChartR D period 0) (outerCodeChart S.charts false)) :=
  ChargedBase.pass_mem xfer (rightHostAR M) false

include xfer roots conj keep in
/-- **The cut `r₁(p)`**: the right action of the place projection on `𝒩 ⊗ V_(R,1)` is a member. -/
theorem listRv_adjRight_memC (positive : 0 < q) (N : ℕ) (r : Fin (N + 1)) :
    adjRight (OF) (listL (N + 1)) M.Rv (placeOne (OF) (listL (N + 1)) r S.charts.left.referenceClass) ∈
      (LP).currentCodeMapBank (Fin.append (shores (listWordC D period N)) (sR (period - 1)))
        (Fin.append (shores (listWordC D period N)) (sR (period - 1)))
        (Fin.append (currents (listWordC D period N)) (cR (period - 1)))
        (Fin.append (currents (listWordC D period N)) (cR (period - 1)))
        (orderedProductChart (listChartC M N) (legChartR D period (period - 1)))
        (orderedProductChart (listChartC M N) (legChartR D period (period - 1))) :=
  list_adjRight_memC M xfer conj keep N _ (list_right_memC M xfer roots N r) M.Rv (leg_isoR D period _)
    (leg_wireR C positive _) (legRv_pass_memC M xfer)

include xfer in
/-- **The passage of the left outer code through the string `V_(R,1) V_(R,-1) V_(R,1)` is a member**, letter by
letter. -/
theorem legString_pass_memC (positive : 0 < q) :
    (M.Rv.tensor (M.R1.tensor M.Rv)).pass false ∈ (LP).currentCodeMapBank
      (Fin.append (shores (outerCodeWord D period false)) (Fin.append (sR (period - 1))
        (Fin.append (sR 1) (sR (period - 1)))))
      (Fin.append (Fin.append (sR (period - 1)) (Fin.append (sR 1) (sR (period - 1))))
        (shores (outerCodeWord D period false)))
      (Fin.append (currents (outerCodeWord D period false)) (Fin.append (cR (period - 1))
        (Fin.append (cR 1) (cR (period - 1)))))
      (Fin.append (Fin.append (cR (period - 1)) (Fin.append (cR 1) (cR (period - 1))))
        (currents (outerCodeWord D period false)))
      (orderedProductChart (outerCodeChart S.charts false)
        (orderedProductChart (legChartR D period (period - 1))
          (orderedProductChart (legChartR D period 1) (legChartR D period (period - 1)))))
      (orderedProductChart
        (orderedProductChart (legChartR D period (period - 1))
          (orderedProductChart (legChartR D period 1) (legChartR D period (period - 1))))
        (outerCodeChart S.charts false)) := by
  have inner := (LP).currentCodeMapBank_successiveCarrierPassage (outerCodeChart_iso S.charts false)
    (leg_isoR D period 1) (leg_isoR D period (period - 1)) (legR1_pass_memC M xfer) (legRv_pass_memC M xfer)
    (leg_wireR C positive 1) (leg_wireR C positive (period - 1))
  have wire2 := (LP).currentCodeMapBank_parallel (leg_wireR C positive 1) (leg_wireR C positive (period - 1))
  rw [Matrix.one_kronecker_one] at wire2
  exact (LP).currentCodeMapBank_successiveCarrierPassage (outerCodeChart_iso S.charts false)
    (leg_isoR D period (period - 1))
    (orderedProductChart_isometry _ _ (leg_isoR D period 1) (leg_isoR D period (period - 1)))
    (legRv_pass_memC M xfer) inner (leg_wireR C positive (period - 1)) wire2

include xfer roots conj keep in
/-- **The cut `r₃(p)`**: the right action of the place projection on `𝒩 ⊗ V_(R,1) V_(R,-1) V_(R,1)` is a member. -/
theorem listString_adjRight_memC (positive : 0 < q) (N : ℕ) (r : Fin (N + 1)) :
    adjRight (OF) (listL (N + 1)) (M.Rv.tensor (M.R1.tensor M.Rv))
        (placeOne (OF) (listL (N + 1)) r S.charts.left.referenceClass) ∈
      (LP).currentCodeMapBank
        (Fin.append (shores (listWordC D period N)) (Fin.append (sR (period - 1))
          (Fin.append (sR 1) (sR (period - 1)))))
        (Fin.append (shores (listWordC D period N)) (Fin.append (sR (period - 1))
          (Fin.append (sR 1) (sR (period - 1)))))
        (Fin.append (currents (listWordC D period N)) (Fin.append (cR (period - 1))
          (Fin.append (cR 1) (cR (period - 1)))))
        (Fin.append (currents (listWordC D period N)) (Fin.append (cR (period - 1))
          (Fin.append (cR 1) (cR (period - 1)))))
        (orderedProductChart (listChartC M N)
          (orderedProductChart (legChartR D period (period - 1))
            (orderedProductChart (legChartR D period 1) (legChartR D period (period - 1)))))
        (orderedProductChart (listChartC M N)
          (orderedProductChart (legChartR D period (period - 1))
            (orderedProductChart (legChartR D period 1) (legChartR D period (period - 1))))) := by
  have wire2 := (LP).currentCodeMapBank_parallel (leg_wireR C positive 1) (leg_wireR C positive (period - 1))
  rw [Matrix.one_kronecker_one] at wire2
  have wire3 := (LP).currentCodeMapBank_parallel (leg_wireR C positive (period - 1)) wire2
  rw [Matrix.one_kronecker_one] at wire3
  exact list_adjRight_memC M xfer conj keep N _ (list_right_memC M xfer roots N r) _
    (orderedProductChart_isometry _ _ (leg_isoR D period (period - 1))
      (orderedProductChart_isometry _ _ (leg_isoR D period 1) (leg_isoR D period (period - 1)))) wire3
    (legString_pass_memC M xfer positive)

variable (D period) in
/-- `baseCurrent` of the right shore at the period is the current of grade zero. -/
theorem baseCurrent_right_period : baseCurrent D period true period = baseCurrent D period true 0 := by
  simp only [baseCurrent, PlacedMaskedHadamardForm.rightCyclicCharge, Nat.cast_zero]
  rw [(ZMod.natCast_eq_zero_iff _ _).mpr (localPalette_rightOrder_dvd D period)]

include conj keep in
/-- **The copying `δ : A' → V_(R,1) ⊗ V_(R,-1)`, `e_x ↦ e_x ⊗ e_x`, is a member**, from the right letter of grade
zero to the right letters of the grades `-1` and `1`: the adjoint of their coordinate product. -/
theorem delta_memC (Cy : FramedCyclicPresentation D period) (positive : 0 < q) :
    coordinateCopy (C := Fin q) ∈ (LP).currentCodeMapBank (sR 0) (Fin.append (sR (period - 1)) (sR 1)) (cR 0)
      (Fin.append (cR (period - 1)) (cR 1))
      (legChartR D period 0) (orderedProductChart (legChartR D period (period - 1)) (legChartR D period 1)) := by
  have hp : period - 1 + 1 = period := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (NeZero.ne period))
  have h := rightCopy_mem D period Cy positive (period - 1) 1 period hp
  have e : currents (rightWord D period period) = currents (rightWord D period 0) := by
    funext i
    show baseCurrent D period true period = baseCurrent D period true 0
    exact baseCurrent_right_period D period
  rw [e] at h
  have h' := local_adjoint Cy conj keep h
  rwa [Matrix.conjTranspose_conjTranspose] at h'

/-! ### The string `V_(R,1) V_(R,-1) V_(R,1) V_(R,-1)` and the embedding `ι` -/

variable (D period) in
/-- The shores of the string `V_(R,1) V_(R,-1) V_(R,1) V_(R,-1)` with lists. -/
abbrev ambShoresC (N : ℕ) := Fin.append (shores (listWordC D period N))
  (Fin.append (sR (period - 1)) (Fin.append (sR 1) (Fin.append (sR (period - 1)) (sR 1))))

variable (D period) in
/-- The currents of the string `V_(R,1) V_(R,-1) V_(R,1) V_(R,-1)` with lists. -/
abbrev ambCurrentsC (N : ℕ) := Fin.append (currents (listWordC D period N))
  (Fin.append (cR (period - 1)) (Fin.append (cR 1) (Fin.append (cR (period - 1)) (cR 1))))

/-- **The chart of the string `V_(R,1) V_(R,-1) V_(R,1) V_(R,-1)` with lists**: the list wire and four right pins. -/
abbrev ambChartC (N : ℕ) := orderedProductChart (listChartC M N)
  (orderedProductChart (legChartR D period (period - 1)) (orderedProductChart (legChartR D period 1)
    (orderedProductChart (legChartR D period (period - 1)) (legChartR D period 1))))

variable (D period) in
/-- The shores of the transfer wire `𝒩 ⊗ A' ⊗ A'`. -/
abbrev transShoresC (N : ℕ) := Fin.append (shores (listWordC D period N)) (Fin.append (sR 0) (sR 0))

variable (D period) in
/-- The currents of the transfer wire `𝒩 ⊗ A' ⊗ A'`. -/
abbrev transCurrentsC (N : ℕ) := Fin.append (currents (listWordC D period N)) (Fin.append (cR 0) (cR 0))

/-- **The chart of `𝒩 ⊗ A' ⊗ A'`**: the list wire and two right pins of grade zero. -/
abbrev transChartC (N : ℕ) :=
  orderedProductChart (listChartC M N) (orderedProductChart (legChartR D period 0) (legChartR D period 0))

theorem amb_isoC (N : ℕ) : (ambChartC M N)ᴴ * ambChartC M N = 1 :=
  orderedProductChart_isometry _ _ (list_isoC M N) (orderedProductChart_isometry _ _ (leg_isoR D period _)
    (orderedProductChart_isometry _ _ (leg_isoR D period _)
      (orderedProductChart_isometry _ _ (leg_isoR D period _) (leg_isoR D period _))))

theorem trans_isoC (N : ℕ) : (transChartC M N)ᴴ * transChartC M N = 1 :=
  orderedProductChart_isometry _ _ (list_isoC M N)
    (orderedProductChart_isometry _ _ (leg_isoR D period _) (leg_isoR D period _))

include xfer roots conj keep in
/-- **The cut `r₁(p)` on the string `V_(R,1) V_(R,-1) V_(R,1) V_(R,-1)` is a member.** -/
theorem junction1_memC (positive : 0 < q) (N : ℕ) (r : Fin (N + 1)) :
    Corner.junction1C M (N + 1) (placeOne (OF) (listL (N + 1)) r S.charts.left.referenceClass) ∈
      (LP).currentCodeMapBank (ambShoresC D period N) (ambShoresC D period N) (ambCurrentsC D period N)
        (ambCurrentsC D period N) (ambChartC M N) (ambChartC M N) := by
  have w2 := (LP).currentCodeMapBank_parallel (leg_wireR C positive (period - 1)) (leg_wireR C positive 1)
  rw [Matrix.one_kronecker_one] at w2
  have w3 := (LP).currentCodeMapBank_parallel (leg_wireR C positive 1) w2
  rw [Matrix.one_kronecker_one] at w3
  have T := (LP).currentCodeMapBank_parallel (listRv_adjRight_memC M xfer roots conj keep positive N r) w3
  have T' := (LP).currentCodeMapBank_assocOutputRight ((LP).currentCodeMapBank_assocInputRight T)
  refine Set.mem_of_eq_of_mem ?_ T'
  ext a b
  simp only [Corner.junction1C, Matrix.of_apply, Matrix.submatrix_apply, id, Equiv.prodAssoc_symm_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply]

include xfer roots conj keep in
/-- **The cut `r₃(p)` on the string `V_(R,1) V_(R,-1) V_(R,1) V_(R,-1)` is a member.** -/
theorem junction3_memC (positive : 0 < q) (N : ℕ) (r : Fin (N + 1)) :
    Corner.junction3C M (N + 1) (placeOne (OF) (listL (N + 1)) r S.charts.left.referenceClass) ∈
      (LP).currentCodeMapBank (ambShoresC D period N) (ambShoresC D period N) (ambCurrentsC D period N)
        (ambCurrentsC D period N) (ambChartC M N) (ambChartC M N) := by
  have T := (LP).currentCodeMapBank_parallel (listString_adjRight_memC M xfer roots conj keep positive N r)
    (leg_wireR C positive 1)
  have T' := bank_reassoc_tail T
  refine Set.mem_of_eq_of_mem ?_ T'
  ext a b
  simp only [Corner.junction3C, reassocTail, Matrix.of_apply, Matrix.submatrix_apply, Equiv.coe_fn_mk,
    Matrix.kroneckerMap_apply, Matrix.one_apply]

include xfer conj keep in
/-- **`1 ⊗ δ ⊗ δ` is a member**, from `𝒩 ⊗ A' ⊗ A'` to the string `V_(R,1) V_(R,-1) V_(R,1) V_(R,-1)` with lists. -/
theorem deltaPair_memC (positive : 0 < q) (N : ℕ) :
    (Matrix.of fun (a : Corner.AmbCoordC M (N + 1)) (j : (OF).Tup (listL (N + 1)) × (Fin q × Fin q)) =>
      (if a.1 = j.1 then (1 : ℂ) else 0) * Corner.deltaMat q (a.2.1, a.2.2.1) j.2.1 *
        Corner.deltaMat q (a.2.2.2.1, a.2.2.2.2) j.2.2) ∈
      (LP).currentCodeMapBank (transShoresC D period N) (ambShoresC D period N) (transCurrentsC D period N)
        (ambCurrentsC D period N) (transChartC M N) (ambChartC M N) := by
  have d := delta_memC conj keep C positive
  have dd := (LP).currentCodeMapBank_assocOutputRight ((LP).currentCodeMapBank_parallel d d)
  have T := (LP).currentCodeMapBank_parallel (list_wireC M xfer N) dd
  refine Set.mem_of_eq_of_mem ?_ T
  ext a j
  simp only [Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.submatrix_apply, id, Equiv.prodAssoc_symm_apply,
    Matrix.one_apply, Corner.deltaMat, mul_assoc]

include xfer roots conj keep in
/-- **`ι = r₁(p) r₃(p) (1 ⊗ δ ⊗ δ)` is a member**, from `𝒩 ⊗ A' ⊗ A'` to the string
`V_(R,1) V_(R,-1) V_(R,1) V_(R,-1)` with lists. -/
theorem transferIota_memC (positive : 0 < q) (N : ℕ) (r : Fin (N + 1)) :
    Corner.transferIotaC M (N + 1) r ∈
      (LP).currentCodeMapBank (transShoresC D period N) (ambShoresC D period N) (transCurrentsC D period N)
        (ambCurrentsC D period N) (transChartC M N) (ambChartC M N) := by
  have a := (LP).currentCodeMapBank_series (B := ambChartC M N) (by convert amb_isoC M N)
    (deltaPair_memC M xfer conj keep positive N) (junction3_memC M xfer roots conj keep positive N r)
  have b := (LP).currentCodeMapBank_series (B := ambChartC M N) (by convert amb_isoC M N) a
    (junction1_memC M xfer roots conj keep positive N r)
  refine Set.mem_of_eq_of_mem ?_ b
  unfold Corner.transferIotaC
  exact Matrix.mul_assoc _ _ _

include xfer roots conj keep in
/-- **The projection `l(p) r(p)` of the transfer wire `𝒥'` is a member** on `𝒩 ⊗ A' ⊗ A'`. -/
theorem transferProj_memC (positive : 0 < q) (N : ℕ) (r : Fin (N + 1)) :
    Corner.transferProjC M (N + 1) r ∈
      (LP).currentCodeMapBank (transShoresC D period N) (transShoresC D period N) (transCurrentsC D period N)
        (transCurrentsC D period N) (transChartC M N) (transChartC M N) := by
  have w2 := (LP).currentCodeMapBank_parallel (leg_wireR C positive 0) (leg_wireR C positive 0)
  rw [Matrix.one_kronecker_one] at w2
  have pAA := (LP).currentCodeMapBank_successiveCarrierPassage (outerCodeChart_iso S.charts false)
    (leg_isoR D period 0) (leg_isoR D period 0) (legAR_pass_memC M xfer) (legAR_pass_memC M xfer)
    (leg_wireR C positive 0) (leg_wireR C positive 0)
  have right := list_adjRight_memC M xfer conj keep N _ (list_right_memC M xfer roots N r) (M.AR.tensor M.AR)
    (orderedProductChart_isometry _ _ (leg_isoR D period 0) (leg_isoR D period 0)) w2 pAA
  have left := (LP).currentCodeMapBank_parallel
    (list_leftMul_memC M xfer roots N _ (list_point_memC M xfer roots N r)) w2
  have both := (LP).currentCodeMapBank_series (B := transChartC M N) (by convert trans_isoC M N) right left
  exact both

include xfer roots conj keep in
/-- **`ι l(p) r(p)` is a member**: `ι` restricted to the transfer wire. -/
theorem transferIotaJ_memC (positive : 0 < q) (N : ℕ) (r : Fin (N + 1)) :
    Corner.transferIotaJC M (N + 1) r ∈
      (LP).currentCodeMapBank (transShoresC D period N) (ambShoresC D period N) (transCurrentsC D period N)
        (ambCurrentsC D period N) (transChartC M N) (ambChartC M N) :=
  (LP).currentCodeMapBank_series (B := transChartC M N) (by convert trans_isoC M N)
    (transferProj_memC M xfer roots conj keep positive N r) (transferIota_memC M xfer roots conj keep positive N r)

/-! ### The projection onto `𝒱'` in the string -/

include xfer roots conj keep in
/-- **The corner `Z' = Ū'_m Ū'_m^*` of `V_(R,-1)` is a member**: the entry of the passage of `C_L` through
`V_(R,-1)` at `(rsup, rsup)`. -/
theorem cornerZR_mem (positive : 0 < q) :
    Corner.cornerZR S.charts ∈ (LP).currentCodeMapBank (sR 1) (sR 1) (cR 1) (cR 1) (legChartR D period 1)
      (legChartR D period 1) := by
  rw [← (Corner.cornerProjR_block M).1]
  exact bank_passageBlock (local_adjointClosed conj keep C) (outerCodeChart_iso S.charts false)
    (leg_isoR D period 1) _ _ (legR1_pass_memC M xfer) (leg_wireR C positive 1) _ _
    (outerCode_pointLeft xfer S.charts C finite roots) (outerCode_pointLeft xfer S.charts C finite roots)

include xfer roots conj keep in
/-- **The corner `Z'ᵀ` of `V_(R,1)` is a member.** -/
theorem cornerZRT_mem (positive : 0 < q) :
    (Corner.cornerZR S.charts)ᵀ ∈ (LP).currentCodeMapBank (sR (period - 1)) (sR (period - 1)) (cR (period - 1))
      (cR (period - 1)) (legChartR D period (period - 1)) (legChartR D period (period - 1)) := by
  rw [← (Corner.cornerProjR_block_dual M).1]
  exact bank_passageBlock (local_adjointClosed conj keep C) (outerCodeChart_iso S.charts false)
    (leg_isoR D period (period - 1)) _ _ (legRv_pass_memC M xfer) (leg_wireR C positive (period - 1)) _ _
    (outerCode_pointLeft xfer S.charts C finite roots) (outerCode_pointLeft xfer S.charts C finite roots)

include xfer roots conj keep in
/-- **The projection `G' G'^*` onto the host in `V_(R,-1) V_(R,1)` is a member.** -/
theorem hostGGR_mem (positive : 0 < q) :
    Corner.hostZChartR S.charts * (Corner.hostZChartR S.charts)ᴴ ∈ (LP).currentCodeMapBank
      (Fin.append (sR 1) (sR (period - 1))) (Fin.append (sR 1) (sR (period - 1)))
      (Fin.append (cR 1) (cR (period - 1))) (Fin.append (cR 1) (cR (period - 1)))
      (orderedProductChart (legChartR D period 1) (legChartR D period (period - 1)))
      (orderedProductChart (legChartR D period 1) (legChartR D period (period - 1))) := by
  have G := mirrorChart_mem M xfer positive conj keep roots
  have iso := orderedProductChart_isometry
    (wordPinChart (rightHostAR M).word * fineIncidence S.charts.left) (wordPinChart (leftHostAL M).word)
    (by rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (wordPinChart _)ᴴ, wordPinChart_iso,
      Matrix.one_mul, fineIncidence_isometry]) (wordPinChart_iso _)
  exact (LP).currentCodeMapBank_series (by convert iso) (local_adjoint C conj keep G) G

/-- **`Ξ'` as a Kronecker product**: `1 ⊗ Ū'_m^* ⊗ (G' ⊗ Ū'_m)`, the last two regrouped. -/
theorem ambEmbed_eq_kroneckerC (k : ℕ) :
    Corner.ambEmbedC M k = (1 : Matrix ((OF).Tup (listL k)) ((OF).Tup (listL k)) ℂ) ⊗ₖ
      ((Corner.cornerUR S.charts).map star ⊗ₖ
        ((Corner.hostZChartR S.charts ⊗ₖ Corner.cornerUR S.charts).submatrix
          (Equiv.prodAssoc (Fin q) (Fin q) (Fin q)).symm id)) := by
  ext a v
  simp only [Corner.ambEmbedC, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.map_apply,
    Matrix.submatrix_apply, id, Equiv.prodAssoc_symm_apply, mul_assoc]

/-- **`Ξ'` is an isometry.** -/
theorem ambEmbed_isometryC (k : ℕ) : (Corner.ambEmbedC M k)ᴴ * Corner.ambEmbedC M k = 1 := by
  have hU : (Corner.cornerUR S.charts)ᴴ * Corner.cornerUR S.charts = 1 := Corner.cornerUR_iso M
  have hUb : ((Corner.cornerUR S.charts).map star)ᴴ * (Corner.cornerUR S.charts).map star = 1 :=
    conjugateChart_isometry _ hU
  have hG : (Corner.hostZChartR S.charts)ᴴ * Corner.hostZChartR S.charts = 1 := M.chartR_iso
  have hK : ((Corner.hostZChartR S.charts ⊗ₖ Corner.cornerUR S.charts).submatrix
      (Equiv.prodAssoc (Fin q) (Fin q) (Fin q)).symm id)ᴴ *
      (Corner.hostZChartR S.charts ⊗ₖ Corner.cornerUR S.charts).submatrix
        (Equiv.prodAssoc (Fin q) (Fin q) (Fin q)).symm id = 1 := by
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv _ _ _ _ _, Matrix.submatrix_id_id,
      Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hG, hU, Matrix.one_kronecker_one]
  rw [ambEmbed_eq_kroneckerC, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hUb, hK, Matrix.conjTranspose_one, Matrix.one_mul,
    Matrix.one_kronecker_one, Matrix.one_kronecker_one]

include xfer roots conj keep in
/-- **The projection `Ξ' Ξ'^* = 1 ⊗ Z'ᵀ ⊗ G' G'^* ⊗ Z'` onto `𝒱'` is a member** on the string. -/
theorem ambProj_memC (positive : 0 < q) (N : ℕ) :
    Corner.ambEmbedC M (N + 1) * (Corner.ambEmbedC M (N + 1))ᴴ ∈
      (LP).currentCodeMapBank (ambShoresC D period N) (ambShoresC D period N) (ambCurrentsC D period N)
        (ambCurrentsC D period N) (ambChartC M N) (ambChartC M N) := by
  have gz := (LP).currentCodeMapBank_parallel (hostGGR_mem M xfer roots conj keep positive)
    (cornerZR_mem M xfer roots conj keep positive)
  have gz' := (LP).currentCodeMapBank_assocOutputRight ((LP).currentCodeMapBank_assocInputRight gz)
  have zgz := (LP).currentCodeMapBank_parallel (cornerZRT_mem M xfer roots conj keep positive) gz'
  have T := (LP).currentCodeMapBank_parallel (list_wireC M xfer N) zgz
  rw [Corner.ambEmbed_mul_conjTransposeC]
  refine Set.mem_of_eq_of_mem ?_ T
  ext a b
  simp only [Matrix.kroneckerMap_apply, Corner.regroupKronC, Matrix.of_apply, Matrix.submatrix_apply, id,
    Equiv.prodAssoc_symm_apply]

/-- **The chart of `𝒱' = p𝒩 ⊗ Ȳ' ⊗ Z' ⊗ Y'`**: the string with lists read through `Ξ'`. -/
abbrev vChartC (N : ℕ) := ambChartC M N * Corner.ambEmbedC M (N + 1)

theorem v_isoC (N : ℕ) : (vChartC M N)ᴴ * vChartC M N = 1 := by
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (ambChartC M N)ᴴ, amb_isoC, Matrix.one_mul,
    ambEmbed_isometryC]

include xfer roots conj keep in
/-- **`Ξ' : 𝒱' → V_(R,1) V_(R,-1) V_(R,1) V_(R,-1)` is a member.** -/
theorem ambEmbed_memC (positive : 0 < q) (N : ℕ) :
    Corner.ambEmbedC M (N + 1) ∈ (LP).currentCodeMapBank (ambShoresC D period N) (ambShoresC D period N)
      (ambCurrentsC D period N) (ambCurrentsC D period N) (vChartC M N) (ambChartC M N) := by
  have h := ((LP).currentCodeMapBank_rechart (ambChartC M N) (ambChartC M N) (Corner.ambEmbedC M (N + 1)) 1
    (Corner.ambEmbedC M (N + 1))).mpr
      (by rw [Matrix.one_mul]; exact ambProj_memC M xfer roots conj keep positive N)
  rwa [Matrix.mul_one] at h

include xfer roots conj keep in
/-- **`Ξ'^*` is a member.** -/
theorem ambEmbedAdj_memC (positive : 0 < q) (N : ℕ) :
    (Corner.ambEmbedC M (N + 1))ᴴ ∈ (LP).currentCodeMapBank (ambShoresC D period N) (ambShoresC D period N)
      (ambCurrentsC D period N) (ambCurrentsC D period N) (ambChartC M N) (vChartC M N) :=
  local_adjoint C conj keep (ambEmbed_memC M xfer roots conj keep positive N)

include xfer roots conj keep in
/-- **`ι` read in `𝒱'`, `Ξ'^* ι l(p) r(p)`, is a member** from `𝒩 ⊗ A' ⊗ A'` to `𝒱'`. -/
theorem transferIotaV_memC (positive : 0 < q) (N : ℕ) (r : Fin (N + 1)) :
    Corner.transferIotaVC M (N + 1) r ∈
      (LP).currentCodeMapBank (transShoresC D period N) (ambShoresC D period N) (transCurrentsC D period N)
        (ambCurrentsC D period N) (transChartC M N) (vChartC M N) :=
  (LP).currentCodeMapBank_series (B := ambChartC M N) (by convert amb_isoC M N)
    (transferIotaJ_memC M xfer roots conj keep positive N r) (ambEmbedAdj_memC M xfer roots conj keep positive N)

include xfer roots conj keep in
/-- **`Q_ι = n_L² ι ι^*` is a member** on `𝒱'` (Lemma 15.36 on the other side). -/
theorem transferRangeProj_memC (positive : 0 < q) (N : ℕ) (r : Fin (N + 1)) :
    Corner.transferRangeProjC M (N + 1) r ∈
      (LP).currentCodeMapBank (ambShoresC D period N) (ambShoresC D period N) (ambCurrentsC D period N)
        (ambCurrentsC D period N) (vChartC M N) (vChartC M N) := by
  have i := transferIotaV_memC M xfer roots conj keep positive N r
  have ii := (LP).currentCodeMapBank_series (B := transChartC M N) (by convert trans_isoC M N)
    (local_adjoint C conj keep i) i
  have hT : pair.leftSupport.card ≠ 0 := (card_leftSupport_pos xfer).ne'
  have scaled := ratio_smul_mem_bank ii (n := q ^ 2) (d := pair.leftSupport.card ^ 2)
    (pow_ne_zero 2 positive.ne') (pow_ne_zero 2 hT)
  unfold Corner.transferRangeProjC
  convert scaled using 2
  push_cast
  field_simp

end SymPlGH.Paper.Section15Steps
