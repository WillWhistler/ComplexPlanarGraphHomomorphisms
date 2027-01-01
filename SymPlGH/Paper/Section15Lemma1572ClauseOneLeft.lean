module

public import SymPlGH.Paper.Section15PiecesDual1572
public import SymPlGH.Paper.Section15PiecesNumberedCount

/-!
# Lemma 15.72(i), from a right cut to a left cut

The mirror of Lemma 15.72(i): for a central projection `f ≤ sp` with `Gf ≠ 0` there is a central projection
`f′ ≤ sp′` with `Gf = f′G`. The count of Step 9 is read for the opposite algebra `𝒩ᵒᵖ`, whose right multiplications
are the left multiplications of `𝒩`: in the coordinates `Vᵛ V ⊗ 𝒩` reached by the exchange of the two factors, the left
action `L_z ⊗ 1` of `𝒩` is the right action of `𝒩ᵒᵖ`, and the left weight of the piece is the right weight read
there.

* `regAlgOp`: the opposite of a regular algebra; `swapRefPassage`: the exchange of the two factors as a passage.
* `lemma_15_72_i_mirror_of_counts`: the mirror of Lemma 15.72(i) from the two partial traces of the piece (Step 6) and
  an injective chart of the right dimension into the operators of the cut piece commuting with the left action
  (Step 8).

Paper: Lemma 15.72(i) (Step 9, from a left cut to a right cut, read from the other end); Lemmas 15.69 and 15.71.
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
open SymPlGH.Evaluation.Odd.Codes (ptrL ptrR)
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-! ### The opposite algebra and the exchange of the factors -/

section Opposite

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ]

/-- **The opposite of a regular algebra**: the product `x ·ᵒᵖ y = y x`. -/
def regAlgOp (A : RegAlgebra Λ ℂ) (hmu : ∀ i a, ∑ b, A.unit b * A.mul i (a, b) = if i = a then 1 else 0) :
    RegAlgebra Λ ℂ where
  mul := Matrix.of fun i p => A.mul i (p.2, p.1)
  unit := A.unit
  unit_mul := fun i b => by simpa only [Matrix.of_apply] using hmu i b

variable (A : RegAlgebra Λ ℂ) (hmu : ∀ i a, ∑ b, A.unit b * A.mul i (a, b) = if i = a then 1 else 0)

theorem regAlgOp_leftMulR (x : Λ → ℂ) : leftMulR (regAlgOp A hmu) x = rightMulR A x := by
  ext i b; simp [leftMulR, rightMulR, regAlgOp]

theorem regAlgOp_rightMulR (x : Λ → ℂ) : rightMulR (regAlgOp A hmu) x = leftMulR A x := by
  ext i b; simp [leftMulR, rightMulR, regAlgOp]

theorem regAlgOp_prod (x y : Λ → ℂ) : regAlgProd (regAlgOp A hmu) x y = regAlgProd A y x := by
  funext i
  simp only [regAlgProd, regAlgOp, Matrix.of_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem regAlgOp_mul_unit (i a : Λ) :
    ∑ b, (regAlgOp A hmu).unit b * (regAlgOp A hmu).mul i (a, b) = if i = a then 1 else 0 := by
  simpa [regAlgOp] using A.unit_mul i a

theorem regAlgOp_assoc (hA : A.Assoc) : (regAlgOp A hmu).Assoc := fun i a b c => by
  simpa [regAlgOp] using (hA i c b a).symm

variable {A hmu} in
theorem regAlgOp_central_iff (x : Λ → ℂ) : RegAlgCentral (regAlgOp A hmu) x ↔ RegAlgCentral A x := by
  unfold RegAlgCentral
  rw [regAlgOp_leftMulR, regAlgOp_rightMulR]
  exact eq_comm

/-- **The exchange of the two factors** `Λ ⊗ Y → Y ⊗ Λ`, as a passage. -/
def swapRefPassage (Λ Y : Type) [Fintype Λ] [DecidableEq Λ] [Fintype Y] [DecidableEq Y] : RefPassage Λ Y ℂ where
  c := Matrix.of fun (p : Y × Λ) (q : Λ × Y) => if p.2 = q.1 ∧ p.1 = q.2 then 1 else 0
  cinv := Matrix.of fun (q : Λ × Y) (p : Y × Λ) => if p.2 = q.1 ∧ p.1 = q.2 then 1 else 0
  c_cinv := by
    ext ⟨y, a⟩ ⟨y', a'⟩
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, ite_and, Prod.ext_iff, and_comm, eq_comm]
  cinv_c := by
    ext ⟨a, y⟩ ⟨a', y'⟩
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, ite_and, Prod.ext_iff, eq_comm]

variable {Y : Type} [Fintype Y] [DecidableEq Y]

theorem swapRefPassage_cinv : (swapRefPassage Λ Y).cinv = (swapRefPassage Λ Y).cᴴ := by
  ext ⟨a, y⟩ ⟨y', a'⟩
  simp [swapRefPassage, Matrix.conjTranspose_apply]

theorem passRightAct_regAlgOp_swap (z : Λ → ℂ) :
    SymPlGH.Evaluation.Odd.Record.passRightAct (regAlgOp A hmu) (swapRefPassage Λ Y) z =
      leftMulR A z ⊗ₖ (1 : Matrix Y Y ℂ) := by
  ext ⟨a, y⟩ ⟨b, y'⟩
  simp only [SymPlGH.Evaluation.Odd.Record.passRightAct, regAlgOp_rightMulR, swapRefPassage, Matrix.mul_apply,
    Fintype.sum_prod_type, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  simp [ite_and, eq_comm, mul_comm]

theorem passMatrix_swap_apply (T : Matrix (Λ × Y) (Λ × Y) ℂ) (j j' : Y) (a b : Λ) :
    passMatrix (swapRefPassage Λ Y) T (j, a) (j', b) = T (a, j) (b, j') := by
  change ((swapRefPassage Λ Y).c * T * (swapRefPassage Λ Y).cinv) (j, a) (j', b) = _
  simp [swapRefPassage, Matrix.mul_apply, Fintype.sum_prod_type, ite_and]

end Opposite

theorem trace_mul_one_kron_eq_ptrL {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (M : Matrix (Y × X) (Y × X) ℂ) (N : Matrix X X ℂ) :
    (M * ((1 : Matrix Y Y ℂ) ⊗ₖ N)).trace = (ptrL M * N).trace := by
  have htr : ∀ T : Matrix (Y × X) (Y × X) ℂ, T.trace = ∑ y, (blockR T y y).trace := fun T => by
    simp [Matrix.trace, blockR, Fintype.sum_prod_type]
  have hp : ptrL M = ∑ y, blockR M y y := by
    ext a b; simp [ptrL, blockR, Matrix.sum_apply]
  rw [htr, hp, Finset.sum_mul, Matrix.trace_sum]
  exact Finset.sum_congr rfl fun y _ => by rw [blockR_mul_one_kron]

/-! ### At the pieces of the family of Lemma 15.67(a) -/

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

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "cDW" => R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "DW" => strType q [false, true]

/-- The two actions of `𝒩` on `𝒩 ⊗ Vᵛ V` commute. -/
theorem numLeft_comm_numRight_dual (z w : Fin k → ℂ) :
    numLeft M xfer roots conj keep positive d lxfer hpc R z * numRight M xfer roots conj keep positive d lxfer hpc R w =
      numRight M xfer roots conj keep positive d lxfer hpc R w * numLeft M xfer roots conj keep positive d lxfer hpc R z := by
  have hP := frobRefPass_productLaw R (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
  have hU := frobRefPass_unit R (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
  have hL := passLeft_of_passMul (frobRegAlg R) _ hP
  have e := SymPlGH.Paper.passRightAct_eq_numbered (frobRegAlg R) (frobRegAlg_assoc R) (frobRegAlg_mul_unit R)
    _ hL hU w
  unfold numLeft
  rw [numRight, ← e]
  exact leftMul_comm_rightAct (frobRegAlg R) (frobRegAlg_assoc R) _ hL z w

variable {M xfer roots conj keep positive d lxfer hpc} in
/-- **Lemma 15.72(i) from a right cut to a left cut, from the counts**: given the label projections of `J` on the
doubled wire, the two partial traces of the piece (`r L_{sp′}` and `r L_{sp}`, Step 6) and an injective chart into
the operators of the cut piece `Gf` commuting with the left action, from a domain of dimension `r² tr L_f` (Step 8),
a central projection `f ≤ sp` has a central projection `f′ ≤ sp′` with `Gf = f′G`. -/
theorem lemma_15_72_i_mirror_of_counts (x : Cs.X pieceSort) {sp' sp f : Fin k → ℂ}
    (hsp' : IsLeftEndProj M xfer roots conj keep positive d lxfer hpc R
      (pieceProj M xfer roots conj keep positive d lxfer hpc R x) sp')
    (hsp : IsRightEndProj M xfer roots conj keep positive d lxfer hpc R
      (pieceProj M xfer roots conj keep positive d lxfer hpc R x) sp)
    (hf : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R f)
    (hle : regAlgProd (frobRegAlg R) f sp = f)
    (hLP : SymPlGH.Paper.Section15.LabelProjections R pieceSort (pieceAction M xfer roots conj keep positive d lxfer hpc)
      (doubledCarrier M xfer roots conj keep positive d lxfer hpc))
    (dd : ℂ)
    (hR : ptrR (pieceProj M xfer roots conj keep positive d lxfer hpc R x) = dd • leftMulR (frobRegAlg R) sp')
    (hL : ptrL (cDW * pieceProj M xfer roots conj keep positive d lxfer hpc R x * (cDW)ᴴ) =
      dd • leftMulR (frobRegAlg R) sp)
    {Dm : Type} [AddCommGroup Dm] [Module ℂ Dm] [FiniteDimensional ℂ Dm]
    (ch : Dm →ₗ[ℂ] Matrix (Fin k × DW) (Fin k × DW) ℂ)
    (hinj : Function.Injective ch)
    (hc : ∀ y, rightCut M xfer roots conj keep positive d lxfer hpc R f
        (pieceProj M xfer roots conj keep positive d lxfer hpc R x) * ch y = ch y ∧
      ch y * rightCut M xfer roots conj keep positive d lxfer hpc R f
        (pieceProj M xfer roots conj keep positive d lxfer hpc R x) = ch y ∧
      ∀ z, ch y * numLeft M xfer roots conj keep positive d lxfer hpc R z =
        numLeft M xfer roots conj keep positive d lxfer hpc R z * ch y)
    (hd : (Module.finrank ℂ Dm : ℂ) = dd ^ 2 * (leftMulR (frobRegAlg R) f).trace) :
    ∃ f' : Fin k → ℂ, IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R f' ∧
      regAlgProd (frobRegAlg R) f' sp' = f' ∧
      rightCut M xfer roots conj keep positive d lxfer hpc R f (pieceProj M xfer roots conj keep positive d lxfer hpc R x) =
        leftCut M xfer roots conj keep positive d lxfer hpc R f' (pieceProj M xfer roots conj keep positive d lxfer hpc R x) := by
  have hA := frobRegAlg_assoc R
  have hmu := frobRegAlg_mul_unit R
  have hadj := frobRegAlg_leftMulR_adj R
  set G := pieceProj M xfer roots conj keep positive d lxfer hpc R x with hGdef
  set ρf := numRight M xfer roots conj keep positive d lxfer hpc R f with hρf
  set E := G * ρf with hEdef
  have hGG : G * G = G := pieceProj_idem M xfer roots conj keep positive d lxfer hpc R x
  have hGh : Gᴴ = G := pieceProj_herm M xfer roots conj keep positive d lxfer hpc R x
  have hGr : ∀ z, G * numRight M xfer roots conj keep positive d lxfer hpc R z =
      numRight M xfer roots conj keep positive d lxfer hpc R z * G :=
    pieceProj_comm_numRight M xfer roots conj keep positive d lxfer hpc R hLP x
  have hGl : ∀ z, G * (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix DW DW ℂ)) =
      (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix DW DW ℂ)) * G := fun z =>
    (numLeft_pieceProj_comm M xfer roots conj keep positive d lxfer hpc R x z).symm
  have hLR : ∀ z, (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix DW DW ℂ)) * ρf =
      ρf * (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix DW DW ℂ)) := fun z =>
    numLeft_comm_numRight_dual M xfer roots conj keep positive d lxfer hpc R z f
  have hfc : leftMulR (frobRegAlg R) f = rightMulR (frobRegAlg R) f := hf.1
  -- the right cut by `f` is an orthogonal projection commuting with the left action
  have hρh : ρfᴴ = ρf := by
    rw [hρf, numRight_eq_carrierConj, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← hfc, hadj,
      hf.2.2, Matrix.mul_assoc]
  have hρρ : ρf * ρf = ρf := by rw [hρf, ← numRight_prod, hf.2.1]
  have hE : E * E = E := by
    rw [hEdef, Matrix.mul_assoc, ← Matrix.mul_assoc ρf G, ← hGr, Matrix.mul_assoc, hρρ, ← Matrix.mul_assoc, hGG]
  have hEh : Eᴴ = E := by rw [hEdef, Matrix.conjTranspose_mul, hρh, hGh, hGr]
  have hEl : ∀ z, E * (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix DW DW ℂ)) =
      (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix DW DW ℂ)) * E := fun z => by
    rw [hEdef, Matrix.mul_assoc, ← hLR, ← Matrix.mul_assoc, hGl, Matrix.mul_assoc]
  have hEG : E * G = E := by rw [hEdef, Matrix.mul_assoc, ← hGr, ← Matrix.mul_assoc, hGG]
  -- the count, read for the opposite algebra
  have hρop : ∀ z, leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix DW DW ℂ) =
      SymPlGH.Evaluation.Odd.Record.passRightAct (regAlgOp (frobRegAlg R) hmu) (swapRefPassage (Fin k) DW) z :=
    fun z => (passRightAct_regAlgOp_swap (frobRegAlg R) hmu z).symm
  have hAdjOp : ∀ y, (leftMulR (regAlgOp (frobRegAlg R) hmu) y)ᴴ =
      leftMulR (regAlgOp (frobRegAlg R) hmu) (regAlgStar (regAlgOp (frobRegAlg R) hmu) y) := fun y => by
    unfold regAlgStar
    rw [regAlgOp_leftMulR, regAlgOp_leftMulR]
    exact eq_rightMulR_of_comm_leftMulR' hmu fun c => conjTranspose_rightMulR_comm_leftMulR hA hmu hadj y c
  have hRAdjOp : ∀ y, ∃ w, (rightMulR (regAlgOp (frobRegAlg R) hmu) y)ᴴ = rightMulR (regAlgOp (frobRegAlg R) hmu) w :=
    fun y => ⟨regAlgStar (frobRegAlg R) y, by rw [regAlgOp_rightMulR, regAlgOp_rightMulR, hadj]⟩
  have hsp'c : leftMulR (frobRegAlg R) sp' = rightMulR (frobRegAlg R) sp' := hsp'.1.1
  have hptr : ∀ a b, ∑ j, passMatrix (swapRefPassage (Fin k) DW) G (j, a) (j, b) =
      dd * leftMulR (regAlgOp (frobRegAlg R) hmu) sp' a b := fun a b => by
    simp only [passMatrix_swap_apply]
    rw [regAlgOp_leftMulR, ← hsp'c]
    have := congrFun (congrFun hR a) b
    simpa [ptrR] using this
  have hs : G * (leftMulR (frobRegAlg R) sp' ⊗ₖ (1 : Matrix DW DW ℂ)) = G := by
    rw [hGl]; exact hsp'.2.1
  have htr : E.trace = dd * (leftMulR (frobRegAlg R) f).trace := by
    have hu := (R.carrierPass_unitary (doubledCarrier M xfer roots conj keep positive d lxfer hpc)).1
    have e1 : E.trace = (cDW * G * (cDW)ᴴ * ((1 : Matrix DW DW ℂ) ⊗ₖ rightMulR (frobRegAlg R) f)).trace := by
      rw [hEdef, hρf, numRight_eq_carrierConj, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc]
    rw [e1, trace_mul_one_kron_eq_ptrL, hL, Matrix.smul_mul, Matrix.trace_smul, ← hfc,
      ← leftMulR_regAlgProd _ hA, ← regAlgProd_comm_of_central (z := sp) hf.1, hle, smul_eq_mul]
  obtain ⟨⟨r, hrc, hrr, hrs, hGρ⟩, -⟩ := regular_cut_and_onto (regAlgOp (frobRegAlg R) hmu)
    (regAlgOp_assoc (frobRegAlg R) hmu hA) (regAlgOp_mul_unit (frobRegAlg R) hmu) hAdjOp hRAdjOp
    (swapRefPassage (Fin k) DW) swapRefPassage_cinv (fun z => leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix DW DW ℂ)) hρop
    G E hGG hE hGh hEh hGl hEl hEG sp' dd hptr hs (LinearMap.range ch)
    (by rintro _ ⟨y, rfl⟩; exact hc y)
    (by rw [LinearMap.finrank_range_of_inj hinj, hd, htr]; ring)
  have hrcA : RegAlgCentral (frobRegAlg R) r := (regAlgOp_central_iff r).mp hrc
  have hrP : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R r := by
    refine ⟨hrcA, ?_, ?_⟩
    · rw [← regAlgOp_prod (frobRegAlg R) hmu]; exact hrr
    · have : regAlgStar (regAlgOp (frobRegAlg R) hmu) r = regAlgStar (frobRegAlg R) r := by
        unfold regAlgStar; rw [regAlgOp_leftMulR, ← hrcA]; rfl
      rw [← this]; exact hrs
  refine ⟨regAlgProd (frobRegAlg R) r sp', isRegCentralProj_prod hA hmu hadj hrP hsp'.1, ?_, ?_⟩
  · rw [regAlgProd_assoc_dual hA hmu, hsp'.1.2.1]
  · change E = _
    have h2 : numLeft M xfer roots conj keep positive d lxfer hpc R sp' * G = G := hsp'.2.1
    rw [← hGρ, hGl, leftCut, numLeft_prod, Matrix.mul_assoc, h2]
    rfl

end SymPlGH.Paper.Section15Steps
