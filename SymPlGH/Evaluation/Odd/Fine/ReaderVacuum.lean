module

public import SymPlGH.Evaluation.Odd.Fine.ReaderStrand

/-!
# The opened strand of a carrier with a reader at a component under the vacuum point image

Lemma 15.16 (the vacuum position `0` is the opening of `P_0`;
`μ(P_a ⊗ P_0)μ^* = P_a / s`; `η` lies in `Π_0 F(D)`; the closure of `ρ` on its free side is `r`
times the counit of `K` before opening), for any code family, carrier and reader (the general form of
the fine strand of FineVacuum and FineStrandAssembly).

Fix a point `pt s` of every code, the vacuum point `pt s₀` of the read code, with `ρ_(pt s₀)` fixing
the vector of ones and the vacuum row `Δ^*(ρ_x ⊗ ρ_(pt s₀))Δ = ρ_x / s` of the reader on the carrier.
On a component under the point image of the vacuum at a slot `vac` (`Vᴴ R(h_(vac, pt s₀)) = Vᴴ`) the
opened vacuum reader is `1 ⊗ ρ_(pt s₀)` (`rd_vacComponent_reader`), the unit of the opened strand lies
in it (`rd_fineUnit_vac`) and the vacuum row holds (`rd_fineVacuum`). The closure read of an opened
reader is `s⁻¹` times the read of the norm of the unit, a positive real (`rd_fineClosureRead`,
`rd_fineClosureValue_pos`). So the opened strand is a strand component given the finite rays of the
three tables (`readerStrandComponentAt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix
open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames OrderedCoordinateMatrix
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Even.Record SymPlGH.Evaluation.Symmetric
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Pair.BalObj
open scoped Kronecker ComplexOrder

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {L : Type} {Y : L → Type} [∀ a, Fintype (Y a)]
  [∀ a, DecidableEq (Y a)] (P : ∀ a, F.Carrier (Y a)) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg) (hM : ∀ a t, CarrierMagic ((P a).pass t))
  (hU : ∀ a t, CarrierRowUnit ((P a).pass t))
  (pass : ∀ a, PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass (P a) sort R.ι) (V * Vᴴ))
  (a₀ : L) {s₀ : σ} (ρ : F.Reader (P a₀) s₀) (pt : ∀ s, F.X s) {s : ℕ}
  (hline : ρ.proj (pt s₀) *ᵥ (fun _ => (1 : ℂ)) = fun _ => 1)
  (vacR : ∀ x, (copyMatrix (Y a₀))ᴴ * (ρ.proj x ⊗ₖ ρ.proj (pt s₀)) * copyMatrix (Y a₀) =
    ((s : ℂ))⁻¹ • ρ.proj x)
  (hk : 0 < (cornerRefFrobenius hV).k)
  (ex : ∀ x, (copyMatrix (Y a₀))ᴴ * (ρ.proj x ⊗ₖ (1 : Matrix (Y a₀) (Y a₀) ℂ)) * copyMatrix (Y a₀) =
    ((s : ℂ))⁻¹ • 1)
  (s_pos : 0 < s)


include R pt in
/-- **The coordinate idempotents of the vacuum slot on a component under its point image**: if
`Vᴴ R(h_(vac,0)) = Vᴴ`, then `Vᴴ R(h_(vac,x)) = [x = 0] Vᴴ`. -/
theorem rd_vacComponent_slotIdem (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s))
    (vac : Fin (F.slotCount sort s₀))
    (hz : Vᴴ * rightMulM (F.compMulOf sort R.ι) (slotIdem R s₀ vac (pt s₀)) = Vᴴ)
    (x : F.X s₀) :
    Vᴴ * rightMulM (F.compMulOf sort R.ι) (slotIdem R s₀ vac x) =
      if x = pt s₀ then Vᴴ else 0 := by
  split_ifs with hx
  · subst hx; exact hz
  · have prod := (F.slotPointed R full pt s₀).mul vac x (pt s₀)
    have zero : (fun t => ∑ a, ∑ b, F.compMulOf sort R.ι t (a, b) *
        slotIdem R s₀ vac x a * slotIdem R s₀ vac (pt s₀) b) = 0 := by
      funext t
      exact (prod t).trans (ite_eq_right hx)
    have mm := rightMulM_mul (F.compMulOf sort R.ι) R.compMulOf_assoc
      (slotIdem R s₀ vac (pt s₀)) (slotIdem R s₀ vac x)
    rw [zero] at mm
    have z0 : rightMulM (F.compMulOf sort R.ι) (0 : Fin k → ℂ) = 0 := by
      ext a b; simp [rightMulM]
    rw [z0] at mm
    rw [← hz, Matrix.mul_assoc, mm, Matrix.mul_zero]

include R P a₀ ρ pt in
/-- **On a component under the point image, the opened vacuum reader is `1 ⊗ P_0`**:
`Wᴴ Θ_vac = (1 ⊗ P_0) Wᴴ` with `W = V ⊗ 1`. -/
theorem rd_vacComponent_reader (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s))
    (vac : Fin (F.slotCount sort s₀))
    (hz : Vᴴ * rightMulM (F.compMulOf sort R.ι) (slotIdem R s₀ vac (pt s₀)) = Vᴴ) :
    (Vᴴ ⊗ₖ (1 : Matrix (Y a₀) (Y a₀) ℂ)) * carrierSlotReader R (P a₀) ρ vac =
      ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ ρ.proj (pt s₀)) *
        (Vᴴ ⊗ₖ (1 : Matrix (Y a₀) (Y a₀) ℂ)) := by
  change (Vᴴ ⊗ₖ (1 : Matrix (Y a₀) (Y a₀) ℂ)) *
      (∑ x : F.X s₀, rightMulM (F.compMulOf sort R.ι) (slotIdem R s₀ vac x) ⊗ₖ
        ρ.proj x) = _
  have term : ∀ x : F.X s₀,
      (Vᴴ ⊗ₖ (1 : Matrix (Y a₀) (Y a₀) ℂ)) *
        (rightMulM (F.compMulOf sort R.ι) (slotIdem R s₀ vac x) ⊗ₖ ρ.proj x) =
      if pt s₀ = x then Vᴴ ⊗ₖ ρ.proj (pt s₀) else 0 := by
    intro x
    rw [← mul_kronecker_mul, Matrix.one_mul, rd_vacComponent_slotIdem R pt full vac hz]
    by_cases h : x = pt s₀
    · subst h; simp
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h), zero_kronecker]
  rw [Matrix.mul_sum, Finset.sum_congr rfl fun x _ => term x, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _),
    ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

include P a₀ ρ pt hline in
/-- The root reader projection fixes the all-ones column. -/
theorem rd_root_mul_onesCol :
    ρ.proj (pt s₀) * onesCol (Y a₀) = onesCol (Y a₀) := by
  ext y u
  have h := congrFun hline y
  simpa [Matrix.mul_apply, onesCol, Matrix.mulVec, dotProduct] using h

include R P a₀ ρ pt vacR in
/-- The opened product of the fine strand sandwiching a reader on the first factor and `1 ⊗ P_0` on
the second: `N (Θ_a ⊗ (1 ⊗ P_0)) N^* = Θ_a / s`. -/
theorem rd_openedReader_vacuum (a : Fin (F.slotCount sort s₀)) :
    Structure.openedMul (F.compMulOf sort R.ι)
        (F.compPass (P a₀) sort R.ι)ᴴ
        (coordinateCopy (C := Y a₀))ᴴ *
      (carrierSlotReader R (P a₀) ρ a ⊗ₖ ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ ρ.proj (pt s₀))) *
      (Structure.openedMul (F.compMulOf sort R.ι)
        (F.compPass (P a₀) sort R.ι)ᴴ
        (coordinateCopy (C := Y a₀))ᴴ)ᴴ =
      ((s : ℂ))⁻¹ • carrierSlotReader R (P a₀) ρ a := by
  have u := R.compPass_unitary' (P a₀)
  have he : rightMulM (F.compMulOf sort R.ι) (fun g => R.unitCol g ()) = 1 := by
    apply rightMulM_unit
    intro i a'
    rw [← R.compMulOf_mul_unit i a']
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hae : rightActM (F.compMulOf sort R.ι)
      (F.compPass (P a₀) sort R.ι)ᴴ (fun g => R.unitCol g ()) = 1 := by
    have h1 := openedRight_one R.specialDaggerFrobenius u.1
    rw [openedRight_eq_rightActM u.1 u.2 (R.compPass_mul' _), Matrix.one_mul] at h1
    exact h1
  rw [openedMul_reader_unitReader _ _ _ R.specialDaggerFrobenius.special
    (by rw [conjTranspose_conjTranspose]; exact u.1) R.compMulOf_assoc
    (inverse_productLaw _ _ _ u.1 u.2 (R.compPass_mul' _)) _ he hae _ _ (openedActionReader_right R ρ a)]
  have vac := vacR
  have e : ∀ x, (coordinateCopy (C := Y a₀))ᴴ *
      ((ρ).proj x ⊗ₖ ρ.proj (pt s₀)) *
      (coordinateCopy (C := Y a₀))ᴴᴴ =
        ((s : ℂ))⁻¹ • (ρ).proj x := by
    intro x
    rw [conjTranspose_conjTranspose, coordinateCopy_eq_copyMatrix]
    exact vac x
  simp only [e, kronecker_smul]
  rw [← Finset.smul_sum]
  rfl

/-- The reading `1 ⊗ P_0` of the vacuum reader on the letter at the component. -/
def rdVacFlat : Matrix (openedLetters ((readerLetters R P hV hp hM hU pass)) a₀).bim.ι
    (openedLetters ((readerLetters R P hV hp hM hU pass)) a₀).bim.ι ℂ :=
  (1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ ρ.proj (pt s₀)

include R P hV hp hM hU pass a₀ ρ pt in
/-- **On a component under the point image, the vacuum reader of the opened strand reads as
`1 ⊗ P_0`.** -/
theorem rd_fineProj_vac_flat (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s))
    (vac : Fin (F.slotCount sort s₀))
    (hz : Vᴴ * rightMulM (F.compMulOf sort R.ι) (slotIdem R s₀ vac (pt s₀)) = Vᴴ) :
    bflat (readerProj R P hV hp hM hU pass a₀ ρ vac) = rdVacFlat R P hV hp hM hU pass a₀ ρ pt := by
  refine (OpenedLetterData.bflat_compressEnd (carrierSlotReader_commutes R P hV hp hM hU pass a₀ ρ vac)).trans ?_
  change (V ⊗ₖ (1 : Matrix (Y a₀) (Y a₀) ℂ))ᴴ * carrierSlotReader R (P a₀) ρ vac *
    (V ⊗ₖ (1 : Matrix (Y a₀) (Y a₀) ℂ)) =
    (1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ ρ.proj (pt s₀)
  rw [conjTranspose_kronecker, conjTranspose_one, rd_vacComponent_reader R P a₀ ρ pt full vac hz,
    Matrix.mul_assoc, ← mul_kronecker_mul, hV.iso, Matrix.one_mul, one_kronecker_one, Matrix.mul_one]

include R P hV hp hM hU pass a₀ ρ pt in
/-- The flat vacuum commutes with the left action on the opened letter. -/
theorem rd_vacFlat_left (x : cornerAlg hV) :
    rdVacFlat R P hV hp hM hU pass a₀ ρ pt * ((readerLetters R P hV hp hM hU pass a₀)).letter.bim.left x =
      ((readerLetters R P hV hp hM hU pass a₀)).letter.bim.left x * rdVacFlat R P hV hp hM hU pass a₀ ρ pt := by
  change ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ ρ.proj (pt s₀)) *
      ((Vᴴ * (SymPlGH.Evaluation.Odd.Chains.Supported.pre x : Matrix (Fin k) (Fin k) ℂ) * V) ⊗ₖ
        (1 : Matrix (Y a₀) (Y a₀) ℂ)) =
    ((Vᴴ * (SymPlGH.Evaluation.Odd.Chains.Supported.pre x : Matrix (Fin k) (Fin k) ℂ) * V) ⊗ₖ
        (1 : Matrix (Y a₀) (Y a₀) ℂ)) *
      ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ ρ.proj (pt s₀))
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_one]

include R P hV hp hM hU pass a₀ ρ pt hline in
/-- The flat vacuum fixes the opened unit. -/
theorem rd_vacFlat_unit :
    rdVacFlat R P hV hp hM hU pass a₀ ρ pt * (show Matrix (openedLetters ((readerLetters R P hV hp hM hU pass)) a₀).bim.ι Unit ℂ
        from ((readerLetters R P hV hp hM hU pass a₀)).Wᴴ * ((readerLetters R P hV hp hM hU pass a₀)).u) =
      (show Matrix (openedLetters ((readerLetters R P hV hp hM hU pass)) a₀).bim.ι Unit ℂ
        from ((readerLetters R P hV hp hM hU pass a₀)).Wᴴ * ((readerLetters R P hV hp hM hU pass a₀)).u) := by
  change ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ ρ.proj (pt s₀)) *
      ((V ⊗ₖ (1 : Matrix (Y a₀) (Y a₀) ℂ))ᴴ *
        columnTensor R.unitCol (onesCol (Y a₀))) =
    (V ⊗ₖ (1 : Matrix (Y a₀) (Y a₀) ℂ))ᴴ *
        columnTensor R.unitCol (onesCol (Y a₀))
  rw [conjTranspose_kronecker, conjTranspose_one, kronecker_mul_columnTensor, kronecker_mul_columnTensor,
    Matrix.one_mul, Matrix.one_mul, rd_root_mul_onesCol P a₀ ρ pt hline]

include R P hV hp hM hU pass a₀ ρ pt hline in
/-- **Lemma 15.16, the unit lies in the vacuum reader**: on a component under the point image the unit of the
opened strand lies in `Π_0 F(D)`, since `P_0` fixes the vector of ones. -/
theorem rd_fineUnit_vac (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s))
    (vac : Fin (F.slotCount sort s₀))
    (hz : Vᴴ * rightMulM (F.compMulOf sort R.ι) (slotIdem R s₀ vac (pt s₀)) = Vᴴ) :
    ((readerAlgebra R P hV hp hM hU pass a₀)).unit ≫ readerProj R P hV hp hM hU pass a₀ ρ vac =
      ((readerAlgebra R P hV hp hM hU pass a₀)).unit := by
  apply bflat_injective
  have hu : bflat ((readerAlgebra R P hV hp hM hU pass a₀)).unit =
      unitColumns (cornerRefFrobenius hV) ((readerLetters R P hV hp hM hU pass a₀)).letter.bim
        (show Matrix (openedLetters ((readerLetters R P hV hp hM hU pass)) a₀).bim.ι Unit ℂ
          from ((readerLetters R P hV hp hM hU pass a₀)).Wᴴ * ((readerLetters R P hV hp hM hU pass a₀)).u) :=
    (openedFlatData ((readerLetters R P hV hp hM hU pass)) a₀).bflat_frobeniusAlgebra_unit
  rw [bflat_comp, rd_fineProj_vac_flat R P hV hp hM hU pass a₀ ρ pt full vac hz, hu]
  exact FineCodeData.mul_unitColumns (cornerRefFrobenius hV) ((readerLetters R P hV hp hM hU pass a₀)).letter.bim _
    (rdVacFlat R P hV hp hM hU pass a₀ ρ pt) (rd_vacFlat_left R P hV hp hM hU pass a₀ ρ pt) (rd_vacFlat_unit R P hV hp hM hU pass a₀ ρ pt hline)

include R P hV hp hM hU pass a₀ ρ pt vacR in
/-- The vacuum row on the component in matrices: with `W = V ⊗ 1` and the compressed product
`Wᴴ N (W ⊗ W)`, the reader on the first factor and `1 ⊗ P_0` on the second give `Wᴴ Θ_a W / s`. -/
theorem rd_vacuum_compress (a : Fin (F.slotCount sort s₀)) :
    let W : Matrix (Fin k × Y a₀) (Fin r × Y a₀) ℂ :=
      V ⊗ₖ (1 : Matrix (Y a₀) (Y a₀) ℂ)
    let N := Structure.openedMul (F.compMulOf sort R.ι)
        (F.compPass (P a₀) sort R.ι)ᴴ
        (coordinateCopy (C := Y a₀))ᴴ
    Wᴴ * N * (W ⊗ₖ W) * ((Wᴴ * carrierSlotReader R (P a₀) ρ a * W) ⊗ₖ
        ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ ρ.proj (pt s₀))) * (Wᴴ * N * (W ⊗ₖ W))ᴴ =
      ((s : ℂ))⁻¹ • (Wᴴ * carrierSlotReader R (P a₀) ρ a * W) := by
  intro W N
  have iso : Wᴴ * W = 1 := ((readerLetters R P hV hp hM hU pass a₀)).W_iso
  have hl : N * ((W * Wᴴ) ⊗ₖ (1 : Matrix (Fin k × Y a₀) (Fin k × Y a₀) ℂ)) =
      W * Wᴴ * N := ((readerLetters R P hV hp hM hU pass a₀)).proj_left
  have hr : N * ((1 : Matrix (Fin k × Y a₀) (Fin k × Y a₀) ℂ) ⊗ₖ (W * Wᴴ)) =
      W * Wᴴ * N := ((readerLetters R P hV hp hM hU pass a₀)).proj_right
  have cm : Wᴴ * N * (W ⊗ₖ W) * (W ⊗ₖ W)ᴴ = Wᴴ * N := compress_mul_adj iso hl hr
  have cm' : (W ⊗ₖ W) * (Wᴴ * N * (W ⊗ₖ W))ᴴ = Nᴴ * W := by
    have h := congrArg conjTranspose cm
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc] using h
  have mid : Wᴴ * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ ρ.proj (pt s₀)) * W =
      (1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ ρ.proj (pt s₀) := by
    simp only [W, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.mul_one,
      Matrix.one_mul, hV.iso]
  have split : (Wᴴ * carrierSlotReader R (P a₀) ρ a * W) ⊗ₖ
      ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ ρ.proj (pt s₀)) =
      (W ⊗ₖ W)ᴴ * (carrierSlotReader R (P a₀) ρ a ⊗ₖ ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ ρ.proj (pt s₀))) *
        (W ⊗ₖ W) := by
    rw [Matrix.conjTranspose_kronecker W W, ← mul_kronecker_mul, ← mul_kronecker_mul, mid]
  rw [split]
  calc Wᴴ * N * (W ⊗ₖ W) * ((W ⊗ₖ W)ᴴ * (carrierSlotReader R (P a₀) ρ a ⊗ₖ
          ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ ρ.proj (pt s₀))) * (W ⊗ₖ W)) *
        (Wᴴ * N * (W ⊗ₖ W))ᴴ
      = (Wᴴ * N * (W ⊗ₖ W) * (W ⊗ₖ W)ᴴ) * (carrierSlotReader R (P a₀) ρ a ⊗ₖ
          ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ ρ.proj (pt s₀))) *
          ((W ⊗ₖ W) * (Wᴴ * N * (W ⊗ₖ W))ᴴ) := by simp only [Matrix.mul_assoc]
    _ = Wᴴ * (N * (carrierSlotReader R (P a₀) ρ a ⊗ₖ
          ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ ρ.proj (pt s₀))) * Nᴴ) * W := by
        rw [cm, cm']; simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [rd_openedReader_vacuum R P a₀ ρ pt vacR a, Matrix.mul_smul, Matrix.smul_mul]

include R P hV hp hM hU pass a₀ ρ pt vacR in
/-- **Lemma 15.16, the vacuum row on a component under the point image**:
`F(μ)(Π_a ⊗ Π_vac)F(μ)^* = Π_a / s`. -/
theorem rd_fineVacuum (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s))
    (vac : Fin (F.slotCount sort s₀))
    (hz : Vᴴ * rightMulM (F.compMulOf sort R.ι) (slotIdem R s₀ vac (pt s₀)) = Vᴴ)
    (a : Fin (F.slotCount sort s₀)) :
    ((BalObj.monoidalDagger (openedLetters (readerLetters R P hV hp hM hU pass)))).adjoint ((readerAlgebra R P hV hp hM hU pass a₀)).mul ≫
        (readerProj R P hV hp hM hU pass a₀ ρ a ⊗ₘ readerProj R P hV hp hM hU pass a₀ ρ vac) ≫
          ((readerAlgebra R P hV hp hM hU pass a₀)).mul =
      ((s : ℂ))⁻¹ • readerProj R P hV hp hM hU pass a₀ ρ a := by
  apply bflat_injective
  have hm : bflat ((readerAlgebra R P hV hp hM hU pass a₀)).mul = ((readerLetters R P hV hp hM hU pass a₀)).mF :=
    bflat_openedFrobeniusAlgebra_mul _ a₀
  have hFa : bflat (readerProj R P hV hp hM hU pass a₀ ρ a) =
      (V ⊗ₖ (1 : Matrix (Y a₀) (Y a₀) ℂ))ᴴ * carrierSlotReader R (P a₀) ρ a *
        (V ⊗ₖ (1 : Matrix (Y a₀) (Y a₀) ℂ)) :=
    OpenedLetterData.bflat_compressEnd (carrierSlotReader_commutes R P hV hp hM hU pass a₀ ρ a)
  have hbP := (openedFlatData ((readerLetters R P hV hp hM hU pass)) a₀).mF_bP
  rw [bflat_comp, bflat_comp, bflat_adjoint, bflat_tensor, bflat_smul, hm,
    rd_fineProj_vac_flat R P hV hp hM hU pass a₀ ρ pt full vac hz]
  erw [← Matrix.mul_assoc ((readerLetters R P hV hp hM hU pass a₀)).mF
    (bP (openedLetters (readerLetters R P hV hp hM hU pass))
      ((readerAlgebra R P hV hp hM hU pass a₀).obj.word.tensor (readerAlgebra R P hV hp hM hU pass a₀).obj.word))
    (kroneckerMap (fun x1 x2 => x1 * x2) (bflat (readerProj R P hV hp hM hU pass a₀ ρ a))
      (rdVacFlat R P hV hp hM hU pass a₀ ρ pt)), hbP]
  rw [hFa]
  exact rd_vacuum_compress R P hV hp hM hU pass a₀ ρ pt vacR a


include R hV hk in
/-- The corner of a component with a nonzero Frobenius normalization is nonzero. -/
theorem rd_corner_pos : 0 < r := by
  rcases Nat.eq_zero_or_pos r with h | h
  · exfalso
    subst h
    have o := (cornerRefFrobenius hV).orthonormal ⟨0, hk⟩ ⟨0, hk⟩
    have z : (cornerRefFrobenius hV).b ⟨0, hk⟩ * (cornerRefFrobenius hV).b ⟨0, hk⟩ = 0 :=
      Subtype.ext (funext fun i => i.elim0)
    rw [z, map_zero, ite_eq_left rfl] at o
    exact zero_ne_one o
  · exact h

include R P hV hp hM hU pass a₀ hk in
/-- The opened fine strand at a component is a nonzero object. -/
theorem rd_fineObj_id_ne_zero [Nonempty (Y a₀)] : 𝟙 ((readerAlgebra R P hV hp hM hU pass a₀)).obj ≠ 0 := by
  intro h
  have e := congrArg bflat h
  rw [bflat_id, bflat_zero] at e
  obtain ⟨y⟩ : Nonempty ((readerLetters R P hV hp hM hU pass a₀)).Y := (inferInstance : Nonempty (Y a₀))
  have e1 := congrFun (congrFun e (⟨0, rd_corner_pos R hV hk⟩, y)) (⟨0, rd_corner_pos R hV hk⟩, y)
  erw [bP_letter, Matrix.one_apply_eq] at e1
  exact one_ne_zero e1

include R P hV hp hM hU pass a₀ hk in
/-- The unit of the reader algebra is nonzero. -/
theorem rd_fineUnit_ne_zero [Nonempty (Y a₀)] : ((readerAlgebra R P hV hp hM hU pass a₀)).unit ≠ 0 := by
  intro h
  apply rd_fineObj_id_ne_zero R P hV hp hM hU pass a₀ hk
  have e := ((readerAlgebra R P hV hp hM hU pass a₀)).unit_mul
  rw [h, MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp, Limits.comp_zero] at e
  exact e.symm

/-- The read of the norm of the opened unit. -/
def rdUnitRead : ℂ :=
  ((balPositiveRead (openedLetters (readerLetters R P hV hp hM hU pass)) hk)).read (((readerAlgebra R P hV hp hM hU pass a₀)).unit ≫
    ((BalObj.monoidalDagger (openedLetters (readerLetters R P hV hp hM hU pass)))).adjoint ((readerAlgebra R P hV hp hM hU pass a₀)).unit)

include R P hV hp hM hU pass a₀ ρ hk ex in
/-- **The closure read of an opened reader at a component** (Lemma 15.16): the exposed row closed by
the unit, `s⁻¹ η^* η`. -/
theorem rd_fineClosureRead (a : Fin (F.slotCount sort s₀)) :
    (letI := frobeniusPairing ((readerAlgebra R P hV hp hM hU pass a₀));
      closureRead ((balPositiveRead (openedLetters (readerLetters R P hV hp hM hU pass)) hk)) (readerProj R P hV hp hM hU pass a₀ ρ a)) =
      ((s : ℂ))⁻¹ * rdUnitRead R P hV hp hM hU pass a₀ hk := by
  have ex := readerProj_exposed R P hV hp hM hU pass a₀ ρ ex a
  change ((balPositiveRead (openedLetters (readerLetters R P hV hp hM hU pass)) hk)).read ((((readerAlgebra R P hV hp hM hU pass a₀)).unit ≫
      ((BalObj.monoidalDagger (openedLetters (readerLetters R P hV hp hM hU pass)))).adjoint ((readerAlgebra R P hV hp hM hU pass a₀)).mul) ≫
      (readerProj R P hV hp hM hU pass a₀ ρ a ▷ ((readerAlgebra R P hV hp hM hU pass a₀)).obj) ≫
      ((BalObj.monoidalDagger (openedLetters (readerLetters R P hV hp hM hU pass)))).adjoint (((readerAlgebra R P hV hp hM hU pass a₀)).unit ≫
        ((BalObj.monoidalDagger (openedLetters (readerLetters R P hV hp hM hU pass)))).adjoint ((readerAlgebra R P hV hp hM hU pass a₀)).mul)) = _
  rw [((BalObj.monoidalDagger (openedLetters (readerLetters R P hV hp hM hU pass)))).adjoint_comp, ((BalObj.monoidalDagger (openedLetters (readerLetters R P hV hp hM hU pass)))).adjoint_adjoint]
  simp only [Category.assoc]
  rw [← Category.assoc (readerProj R P hV hp hM hU pass a₀ ρ a ▷ _),
    ← Category.assoc (((BalObj.monoidalDagger (openedLetters (readerLetters R P hV hp hM hU pass)))).adjoint ((readerAlgebra R P hV hp hM hU pass a₀)).mul)]
  erw [ex]
  erw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, map_smul, smul_eq_mul]
  rfl

include R P hV hp hM hU pass a₀ hk in
/-- The unit read of the reader algebra is nonnegative. -/
theorem rd_unitRead_nonneg : 0 ≤ rdUnitRead R P hV hp hM hU pass a₀ hk :=
  ((balPositiveRead (openedLetters (readerLetters R P hV hp hM hU pass)) hk)).nonneg _

include R P hV hp hM hU pass a₀ hk in
/-- The unit read of the reader algebra is nonzero. -/
theorem rd_unitRead_ne_zero [Nonempty (Y a₀)] : rdUnitRead R P hV hp hM hU pass a₀ hk ≠ 0 := fun h =>
  rd_fineUnit_ne_zero R P hV hp hM hU pass a₀ hk (((balPositiveRead (openedLetters (readerLetters R P hV hp hM hU pass)) hk)).faithful _ h)

/-- The closure of the opened readers at a component, a positive real. -/
def rdFineClosureValue : ℝ := (((s : ℂ))⁻¹ * rdUnitRead R P hV hp hM hU pass a₀ hk).re

include R P hV hp hM hU pass a₀ hk in
/-- The closure value of the reader strand is `s⁻¹` times the unit read. -/
theorem rd_fineClosureValue_eq :
    ((rdFineClosureValue R P hV hp hM hU pass a₀ hk (s := s) : ℝ) : ℂ) =
      ((s : ℂ))⁻¹ * rdUnitRead R P hV hp hM hU pass a₀ hk := by
  have hs : (0 : ℂ) ≤ ((s : ℂ))⁻¹ := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv]
    exact Complex.zero_le_real.mpr (by positivity)
  exact (eq_re_of_nonneg (mul_nonneg hs (rd_unitRead_nonneg R P hV hp hM hU pass a₀ hk))).symm

include R P hV hp hM hU pass a₀ hk s_pos in
/-- The closure value of the reader strand is positive. -/
theorem rd_fineClosureValue_pos [Nonempty (Y a₀)] : 0 < rdFineClosureValue R P hV hp hM hU pass a₀ hk (s := s) := by
  have hs : (0 : ℂ) < ((s : ℂ))⁻¹ := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv]
    exact Complex.zero_lt_real.mpr (by have := s_pos; positivity)
  have hu : 0 < rdUnitRead R P hV hp hM hU pass a₀ hk :=
    lt_of_le_of_ne (rd_unitRead_nonneg R P hV hp hM hU pass a₀ hk) (rd_unitRead_ne_zero R P hV hp hM hU pass a₀ hk).symm
  have h := mul_pos hs hu
  rw [← rd_fineClosureValue_eq R P hV hp hM hU pass a₀ hk] at h
  exact Complex.zero_lt_real.mp h


include R P hV hp hM hU pass a₀ ρ pt hline vacR hk ex s_pos in
/-- **The opened strand of a carrier with a reader at a component under the vacuum point image is a
strand component** (Lemma 15.16), given the finite rays of the cup table, of the Gram table and of
the count of commuting positions. -/
def readerStrandComponentAt [Nonempty (Y a₀)]
    (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s))
    (vac : Fin (F.slotCount sort s₀))
    (hz : Vᴴ * rightMulM (F.compMulOf sort R.ι) (slotIdem R s₀ vac (pt s₀)) = Vᴴ)
    (powersU : (projectiveRay ℂ '' Set.range (fun n : ℕ =>
      (fun c : Fin (F.slotCount sort s₀) × Fin (F.slotCount sort s₀) =>
        (letI := frobeniusPairing (readerAlgebra R P hV hp hM hU pass a₀);
          cupRead (balPositiveRead (openedLetters (readerLetters R P hV hp hM hU pass)) hk)
            (readerProj R P hV hp hM hU pass a₀ ρ) c.1 c.2)) ^ (n + 1))).Finite)
    (powersG : (projectiveRay ℂ '' Set.range (fun n : ℕ =>
      (fun c : Fin (F.slotCount sort s₀) × Fin (F.slotCount sort s₀) × Fin (F.slotCount sort s₀) =>
        (letI := frobeniusPairing (readerAlgebra R P hV hp hM hU pass a₀);
          gramRead (balPositiveRead (openedLetters (readerLetters R P hV hp hM hU pass)) hk)
            (readerProj R P hV hp hM hU pass a₀ ρ)
            ((BalObj.monoidalDagger (openedLetters (readerLetters R P hV hp hM hU pass))).adjoint
              (readerAlgebra R P hV hp hM hU pass a₀).mul) c)) ^ (n + 1))).Finite)
    (powersZ : (projectiveRay ℂ '' Set.range (fun n : ℕ =>
      (fun a : Fin (F.slotCount sort s₀) => ∑ b, ∑ c,
        (letI := frobeniusPairing (readerAlgebra R P hV hp hM hU pass a₀);
          gramRead (balPositiveRead (openedLetters (readerLetters R P hV hp hM hU pass)) hk)
            (readerProj R P hV hp hM hU pass a₀ ρ)
            ((BalObj.monoidalDagger (openedLetters (readerLetters R P hV hp hM hU pass))).adjoint
              (readerAlgebra R P hV hp hM hU pass a₀).mul) (c, a, b)) *
        (letI := frobeniusPairing (readerAlgebra R P hV hp hM hU pass a₀);
          gramRead (balPositiveRead (openedLetters (readerLetters R P hV hp hM hU pass)) hk)
            (readerProj R P hV hp hM hU pass a₀ ρ)
            ((BalObj.monoidalDagger (openedLetters (readerLetters R P hV hp hM hU pass))).adjoint
              (readerAlgebra R P hV hp hM hU pass a₀).mul) (c, b, a))) ^ (n + 1))).Finite) :
    StrandComponent (balPositiveRead (openedLetters (readerLetters R P hV hp hM hU pass)) hk) :=
  readerStrandComponent R P hV hp hM hU pass a₀ ρ hk full s s_pos ex vac
    (rdFineClosureValue R P hV hp hM hU pass a₀ hk (s := s))
    (rd_fineClosureValue_pos R P hV hp hM hU pass a₀ hk s_pos)
    (fun a => (rd_fineClosureRead R P hV hp hM hU pass a₀ ρ hk ex a).trans
      (rd_fineClosureValue_eq R P hV hp hM hU pass a₀ hk).symm)
    (rd_fineUnit_vac R P hV hp hM hU pass a₀ ρ pt hline full vac hz) (rd_fineVacuum R P hV hp hM hU pass a₀ ρ pt vacR full vac hz)
    powersU powersG powersZ

end SymPlGH.Evaluation.Odd.Fine
