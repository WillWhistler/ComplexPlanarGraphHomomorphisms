module

public import SymPlGH.Paper.Section15GradeZeroStringShift
public import SymPlGH.Evaluation.Odd.Fine.StrandCopy
public import SymPlGH.Evaluation.Odd.Fine.OpenedStrandLaws
public import SymPlGH.Core.Checkerboard.CheckerboardReturnCovariance

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 15.31, the step "a letter shifts the index", with the numbering adjoined

The positive trace test of the proof of Lemma 15.31 ("One letter"). Let `P_y` be the minimal projections of `𝒜`
on the label wire `D`, with diagonals `1/s`, `p` a projection of the numbering wire, `G_e` orthogonal projections
commuting with `p`, and `C_y` projections on the numbering wire beside `D` whose entrywise products with the `P_y`
on the second leg add up to the numbered part `s⁻¹ Σ_x G_x ⊗ P_x` on `p` (the fusion rule of the component). Then
`(p ⊗ S_{y,e}) C_y = (p G_e ⊗ 1) C_y`, `S_{y,e} = s (P_e ⊙ P_yᵀ)` the shift of the label `y`.

* `schurLeg P C`: the entrywise product of `C` with `P` on the second leg.
* `trace_kron_schurLeg`: moving the entrywise product across the trace transposes it.
* `hadamard_gram`: the entrywise product of two Gram matrices is a Gram matrix (Schur).
* `shift_of_fusion`: the trace test and its consequence, letter by letter.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix
open scoped Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Core

variable {K Dw κ : Type} [Fintype K] [DecidableEq K] [Fintype Dw] [DecidableEq Dw] [Fintype κ] [DecidableEq κ]

/-- **The entrywise product with `P` on the second leg**: `F_P(C)_{(u,i),(v,j)} = C_{(u,i),(v,j)} P_{i,j}`. -/
def schurLeg (P : Matrix Dw Dw ℂ) (C : Matrix (K × Dw) (K × Dw) ℂ) : Matrix (K × Dw) (K × Dw) ℂ :=
  Matrix.of fun a b => C a b * P a.2 b.2

theorem schurLeg_sum {ι : Type} (s : Finset ι) (P : Matrix Dw Dw ℂ) (C : ι → Matrix (K × Dw) (K × Dw) ℂ) :
    ∑ i ∈ s, schurLeg P (C i) = schurLeg P (∑ i ∈ s, C i) := by
  ext a b
  simp only [schurLeg, Matrix.sum_apply, Matrix.of_apply, Finset.sum_mul]

/-- **Moving the entrywise product across the trace transposes it**:
`tr((Q ⊗ P') F_P(C)) = tr((Q ⊗ (P' ⊙ Pᵀ)) C)`. -/
theorem trace_kron_schurLeg (Q : Matrix K K ℂ) (P' P : Matrix Dw Dw ℂ) (C : Matrix (K × Dw) (K × Dw) ℂ) :
    ((Q ⊗ₖ P') * schurLeg P C).trace = ((Q ⊗ₖ (P' ⊙ Pᵀ)) * C).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, schurLeg, Matrix.of_apply, kroneckerMap_apply,
    hadamard_apply, transpose_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun j _ => by ring

/-- The columns of the Gram factor of an entrywise product. -/
def gramZ (X Y : Matrix Dw Dw ℂ) : Matrix (Dw × Dw) Dw ℂ := Matrix.of fun ab i => X ab.1 i * Y ab.2 i

/-- **Schur**: the entrywise product of two Gram matrices is the Gram matrix of the products of columns. -/
theorem hadamard_gram (X Y : Matrix Dw Dw ℂ) : (Xᴴ * X) ⊙ (Yᴴ * Y) = (gramZ X Y)ᴴ * gramZ X Y := by
  ext i j
  simp only [hadamard_apply, Matrix.mul_apply, conjTranspose_apply, gramZ, Matrix.of_apply,
    Fintype.sum_prod_type, star_mul', Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

theorem sub_kron (A B : Matrix K K ℂ) (M : Matrix Dw Dw ℂ) : (A - B) ⊗ₖ M = A ⊗ₖ M - B ⊗ₖ M := by
  ext a b
  simp only [kroneckerMap_apply, Matrix.sub_apply, sub_mul]

/-- **The trace test of a letter** (the proof of Lemma 15.31, "One letter"): if the entrywise products of the
projections `C_y` with the minimal projections `P_y` on the second leg add up to `s⁻¹ (Σ_x G_x ⊗ P_x)(p ⊗ 1)`,
then `(p ⊗ s (P_e ⊙ P_yᵀ)) C_y = (p G_e ⊗ 1) C_y` for all labels `e`, `y`. -/
theorem shift_of_fusion (s : ℂ) (hs : s ≠ 0) (P : κ → Matrix Dw Dw ℂ) (hPh : ∀ y, (P y)ᴴ = P y)
    (hPm : ∀ y y', P y * P y' = if y = y' then P y else 0) (hPsum : ∑ y, P y = 1) (hPd : ∀ y i, P y i i = s⁻¹)
    (p : Matrix K K ℂ) (hph : pᴴ = p) (hpp : p * p = p) (G : κ → Matrix K K ℂ) (hGh : ∀ e, (G e)ᴴ = G e)
    (hGm : ∀ e f, G e * G f = if e = f then G e else 0) (hpG : ∀ e, p * G e = G e * p)
    (C : κ → Matrix (K × Dw) (K × Dw) ℂ) (hCh : ∀ y, (C y)ᴴ = C y) (hCC : ∀ y, C y * C y = C y)
    (hfus : ∑ y, schurLeg (P y) (C y) = s⁻¹ • ((∑ x, G x ⊗ₖ P x) * (p ⊗ₖ (1 : Matrix Dw Dw ℂ))))
    (e y : κ) :
    (p ⊗ₖ (s • (P e ⊙ (P y)ᵀ))) * C y = ((p * G e) ⊗ₖ (1 : Matrix Dw Dw ℂ)) * C y := by
  have hpGp : ∀ f, p * G f * p = p * G f := fun f => by rw [Matrix.mul_assoc, ← hpG, ← Matrix.mul_assoc, hpp]
  have hgram : ∀ y, P y = (P y)ᴴ * P y := fun y => by rw [hPh, hPm, if_pos rfl]
  have hgramT : ∀ y, (P y)ᵀ = ((P y)ᵀ)ᴴ * (P y)ᵀ := fun y => by
    have hT : ((P y)ᵀ)ᴴ = (P y)ᵀ := by
      ext i j
      have h := congrFun (congrFun (hPh y) j) i
      simp only [conjTranspose_apply, transpose_apply] at h ⊢
      exact h
    rw [hT, ← Matrix.transpose_mul, hPm, if_pos rfl]
  -- the vanishing of `(Q_f ⊗ (P_f ⊙ P_yᵀ)) C_y` for every label `f`
  have key : ∀ f y, ((p - p * G f) ⊗ₖ (P f ⊙ (P y)ᵀ)) * C y = 0 := by
    intro f
    set Q := p - p * G f with hQdef
    have hQh : Qᴴ = Q := by
      rw [hQdef, conjTranspose_sub, conjTranspose_mul, hGh, hph, ← hpG]
    have hQQ : Q * Q = Q := by
      rw [hQdef, sub_mul, mul_sub, mul_sub, hpp, ← Matrix.mul_assoc p p, hpp, hpGp,
        show p * G f * (p * G f) = p * G f by rw [← Matrix.mul_assoc, hpGp, Matrix.mul_assoc, hGm, if_pos rfl]]
      abel
    have hQG : Q * G f = 0 := by
      rw [hQdef, sub_mul, Matrix.mul_assoc, hGm, if_pos rfl, sub_self]
    set W : κ → Matrix (K × (Dw × Dw)) (K × Dw) ℂ := fun y => Q ⊗ₖ gramZ (P f) (P y)ᵀ with hW
    have hA : ∀ y, (W y)ᴴ * W y = Q ⊗ₖ (P f ⊙ (P y)ᵀ) := by
      intro y
      rw [hW, conjTranspose_kronecker, ← mul_kronecker_mul, ← hadamard_gram, ← hgram, ← hgramT, hQh, hQQ]
    have htr : ∀ y, ((Q ⊗ₖ (P f ⊙ (P y)ᵀ)) * C y).trace = ((W y * C y)ᴴ * (W y * C y)).trace := by
      intro y
      symm
      calc ((W y * C y)ᴴ * (W y * C y)).trace = (C y * ((Q ⊗ₖ (P f ⊙ (P y)ᵀ)) * C y)).trace := by
            rw [conjTranspose_mul, hCh, Matrix.mul_assoc, ← Matrix.mul_assoc (W y)ᴴ, hA]
        _ = (C y * C y * (Q ⊗ₖ (P f ⊙ (P y)ᵀ))).trace := by
            rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (C y * (Q ⊗ₖ (P f ⊙ (P y)ᵀ))) (C y),
              ← Matrix.mul_assoc]
        _ = _ := by rw [hCC, Matrix.trace_mul_comm]
    have hzero : (Q ⊗ₖ P f) * (∑ x, G x ⊗ₖ P x) = 0 := by
      rw [Matrix.mul_sum]
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [← mul_kronecker_mul]
      by_cases hx : x = f
      · subst hx; rw [hQG, Matrix.zero_kronecker]
      · rw [hPm, if_neg (Ne.symm hx), Matrix.kronecker_zero]
    have hsum : ∑ y, ((W y * C y)ᴴ * (W y * C y)).trace = 0 := by
      simp only [← htr, ← trace_kron_schurLeg]
      rw [← trace_sum, ← Matrix.mul_sum, hfus, Matrix.mul_smul, ← Matrix.mul_assoc, hzero, Matrix.zero_mul,
        smul_zero, trace_zero]
    have hWC : ∀ y, W y * C y = 0 := by
      intro y
      apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
      have hnn : ∀ i, 0 ≤ ((W i * C i)ᴴ * (W i * C i)).trace :=
        fun i => (Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hnn i)).mp hsum y (Finset.mem_univ y)
    intro y
    rw [← hA, Matrix.mul_assoc, hWC, Matrix.mul_zero]
  have hsplit : ∀ f, (p ⊗ₖ (P f ⊙ (P y)ᵀ)) * C y = ((p * G f) ⊗ₖ (P f ⊙ (P y)ᵀ)) * C y := by
    intro f
    have h := key f y
    rw [sub_kron, Matrix.sub_mul] at h
    exact sub_eq_zero.mp h
  have hone : ∑ f, s • (P f ⊙ (P y)ᵀ) = 1 := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, hadamard_apply, transpose_apply, smul_eq_mul]
    rw [← Finset.mul_sum, ← Finset.sum_mul]
    have e1 : ∑ f, P f i j = (1 : Matrix Dw Dw ℂ) i j := by rw [← hPsum, Matrix.sum_apply]
    rw [e1]
    by_cases hij : i = j
    · subst hij; rw [hPd, Matrix.one_apply_eq, one_mul, mul_inv_cancel₀ hs]
    · rw [Matrix.one_apply_ne hij, zero_mul, mul_zero]
  have hterm : ∀ f, ((p * G e) ⊗ₖ (s • (P f ⊙ (P y)ᵀ))) * C y =
      if e = f then (p ⊗ₖ (s • (P e ⊙ (P y)ᵀ))) * C y else 0 := by
    intro f
    rw [Matrix.kronecker_smul, Matrix.kronecker_smul, Matrix.smul_mul, Matrix.smul_mul]
    have e1 : (p * G e) ⊗ₖ (P f ⊙ (P y)ᵀ) = (G e ⊗ₖ (1 : Matrix Dw Dw ℂ)) * (p ⊗ₖ (P f ⊙ (P y)ᵀ)) := by
      rw [← mul_kronecker_mul, Matrix.one_mul, hpG]
    rw [e1, Matrix.mul_assoc, hsplit f, ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul,
      ← Matrix.mul_assoc, ← hpG, Matrix.mul_assoc, hGm]
    split_ifs with hef
    · subst hef; rw [hsplit e]
    · rw [Matrix.mul_zero, Matrix.zero_kronecker, Matrix.zero_mul, smul_zero]
  calc (p ⊗ₖ (s • (P e ⊙ (P y)ᵀ))) * C y
      = ∑ f, ((p * G e) ⊗ₖ (s • (P f ⊙ (P y)ᵀ))) * C y := by
        rw [Finset.sum_congr rfl fun f _ => hterm f, Finset.sum_ite_eq, if_pos (Finset.mem_univ e)]
    _ = _ := by rw [← Matrix.sum_mul, ← sum_kronecker_right', hone]

theorem proj_mul_comm {M : Type} [Fintype M] [DecidableEq M] (A B : Matrix M M ℂ) (hA : A * A = A)
    (hB : B * B = B) (hAB : A * B = B * A) : A * B * (A * B) = A * B := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc B A B, ← hAB, Matrix.mul_assoc, hB, ← Matrix.mul_assoc, hA]

theorem herm_mul_comm {M : Type} [Fintype M] [DecidableEq M] (A B : Matrix M M ℂ) (hA : Aᴴ = A)
    (hB : Bᴴ = B) (hAB : A * B = B * A) : (A * B)ᴴ = A * B := by
  rw [conjTranspose_mul, hA, hB, hAB]

theorem schurLeg_mul_kron (P : Matrix Dw Dw ℂ) (X : Matrix (K × Dw) (K × Dw) ℂ) (M : Matrix K K ℂ) :
    schurLeg P (X * (M ⊗ₖ (1 : Matrix Dw Dw ℂ))) = schurLeg P X * (M ⊗ₖ (1 : Matrix Dw Dw ℂ)) := by
  ext ⟨u, i⟩ ⟨v, j⟩
  simp only [schurLeg, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_mul]
  exact Finset.sum_congr rfl fun w _ => by ring

end Core

section Cut

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Even.Record SymPlGH.TwoSorted MarkedRectangularOperator
  SymPlGH.Paper.StepsFamilyNumbering

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} {d : FineCodeData X CR CL}
  (c : FineCut d) (b : Bool)

theorem cutP_herm : (c.V * c.Vᴴ)ᴴ = c.V * c.Vᴴ := by
  rw [conjTranspose_mul, conjTranspose_conjTranspose]

theorem cutP_idem : c.V * c.Vᴴ * (c.V * c.Vᴴ) = c.V * c.Vᴴ := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc c.Vᴴ, c.hV.iso, Matrix.one_mul]

theorem cutΓ_herm (g : CutNum c b) (x : Fin (fineCount d b)) : (cutΓ c b g x)ᴴ = cutΓ c b g x :=
  slotIdem_herm c.R b g x

theorem cutΓ_mul (g : CutNum c b) (x y : Fin (fineCount d b)) :
    cutΓ c b g x * cutΓ c b g y = if x = y then cutΓ c b g x else 0 :=
  slotIdem_mul_points c.R b g x y

theorem cutΓ_sum (g : CutNum c b) : ∑ x : Fin (fineCount d b), cutΓ c b g x = 1 :=
  sum_points_slotIdem' c.R g

theorem cutΓ_comm (g : CutNum c b) (x : Fin (fineCount d b)) :
    c.V * c.Vᴴ * cutΓ c b g x = cutΓ c b g x * (c.V * c.Vᴴ) :=
  cutGamma_comm c b g x

/-- The minimal projections of `𝒜` have the diagonal `1/s`. -/
theorem fineLabel_diag' (γ : Fin (fineCount d b)) (u : fineWire d b) :
    fineLabel d b γ u u = ((fineCount d b : ℕ) : ℂ)⁻¹ := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, unop, -, -, -⟩ := fine_projection d b
  have h := congrFun (congrFun (unop γ) u) u
  simp only [fineMul, Matrix.conjTranspose_conjTranspose, copy_sandwich_apply, Matrix.smul_apply,
    Matrix.one_apply_eq, mul_one, smul_eq_mul] at h
  exact h

/-- **The list wire passes the projection of the component through a letter of the side.** -/
theorem passV_false : (letterPn c b false)ᴴ * ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ (c.V * c.Vᴴ)) *
    letterPn c b false = (c.V * c.Vᴴ) ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ) := by
  have laws := c.R.specialDaggerFrobenius
  have hR : frobRight (d.codeFamily.compMulOf c.sort c.R.ι) (c.V * c.Vᴴ * c.R.unitCol) = c.V * c.Vᴴ :=
    (eq_frobRight_of_comm laws (c.V * c.Vᴴ) fun a =>
      c.hV.central _ (frobeniusLeftAction_intertwines _ _ laws.assoc)).symm
  have h := c.pass b
  unfold PassesCarrier openedRight at h
  rw [hR] at h
  exact h

theorem letterTheta_false (h : CutNum c b) : letterTheta c b false h = cutTheta c b h := by
  show ∑ x, cutΓ c b h x ⊗ₖ letterRead d (b, false) b x = ∑ a, cutGamma c b h a ⊗ₖ (d.strandReader b).proj a
  refine Finset.sum_congr rfl fun x _ => ?_
  have e := letterRead_self d (b, false) x
  simp only [Bool.false_eq_true, ↓reduceIte] at e
  rw [e]
  rfl

/-- **A number carried across a letter**: `P^* (1 ⊗ Γ(δ,y)) P = Σ_a Γ(δ,a) ⊗ B_{y a}`, the blocks of the passage
of the label wire through the letter. -/
theorem conj_cutΓ (du : Bool) (δ : CutNum c b) (y : Fin (fineCount d b)) :
    (letterPn c b du)ᴴ * ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ cutΓ c b δ y) * letterPn c b du =
      ∑ a, cutΓ c b δ a ⊗ₖ passageBlock (labelCross d (b, du) b) y a := by
  have pm : CheckerboardBlockProjections ((famPass c.R c.full (fineLetterCarrier d (b, du))).listWirePass b) :=
    (fineLetterCarrier d (b, du)).magic b
  have h := conj_rimg (famPass c.R c.full (fineLetterCarrier d (b, du))) rfl b pm δ y
  have hp : (famPass c.R c.full (fineLetterCarrier d (b, du))).listWirePass b = labelCross d (b, du) b := by
    change (fineLetterCarrier d (b, du)).pass b = _
    exact fineLetterCarrier_pass d (b, du) b
  rw [hp] at h
  exact h

/-- The number carried across a letter is the right action of the coordinate idempotent. -/
theorem D_ract (δ : CutNum c b) (y : Fin (fineCount d b)) :
    (letterPn c b false)ᴴ * ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ cutΓ c b δ y) * letterPn c b false =
      rightActM (d.codeFamily.compMulOf c.sort c.R.ι) (d.codeFamily.compPass (d.strandCarrier b) c.sort c.R.ι)ᴴ
        (slotIdem c.R b δ y) := by
  rw [conj_cutΓ]
  refine Eq.trans ?_ (rightActM_slotIdem c.R c.full (d.strandCarrier b) b δ y).symm
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [(((d.strandCarrier b).magic b).hermitian y a).eq]
  rfl

theorem theta_comm_D (h δ : CutNum c b) (y : Fin (fineCount d b)) :
    cutTheta c b h * ((letterPn c b false)ᴴ * ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ cutΓ c b δ y) *
      letterPn c b false) =
    ((letterPn c b false)ᴴ * ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ cutΓ c b δ y) * letterPn c b false) *
      cutTheta c b h := by
  rw [D_ract]
  exact actionReader_right_comm _ _ (openedActionReader_right c.R (d.strandReader b) h) _

theorem theta_p (h : CutNum c b) :
    cutTheta c b h * ((c.V * c.Vᴴ) ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) =
      ((c.V * c.Vᴴ) ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) * cutTheta c b h :=
  actionReader_left_comm c.R.specialDaggerFrobenius _ _ c.hp

theorem schur_kron_copy {K' Dw' : Type} [Fintype K'] [DecidableEq K'] [Fintype Dw'] [DecidableEq Dw']
    (A : Matrix K' K' ℂ) (X Y : Matrix Dw' Dw' ℂ) :
    A ⊗ₖ ((coordinateCopy (C := Dw'))ᴴ * (X ⊗ₖ Y) * (coordinateCopy (C := Dw'))ᴴᴴ) = schurLeg Y (A ⊗ₖ X) := by
  rw [conjTranspose_conjTranspose]
  ext ⟨u, i⟩ ⟨v, j⟩
  simp only [kroneckerMap_apply, schurLeg, Matrix.of_apply, copy_sandwich_apply]
  ring

/-- The number `Γ(δ,y)` carried across a letter of the side `b`. -/
abbrev cutD (du : Bool) (δ : CutNum c b) (y : Fin (fineCount d b)) :
    Matrix (Fin c.k × fineWire d b) (Fin c.k × fineWire d b) ℂ :=
  (letterPn c b du)ᴴ * ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ cutΓ c b δ y) * letterPn c b du

theorem cutD_herm (du : Bool) (δ : CutNum c b) (y : Fin (fineCount d b)) : (cutD c b du δ y)ᴴ = cutD c b du δ y := by
  simp only [cutD, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_kronecker, conjTranspose_one,
    cutΓ_herm, Matrix.mul_assoc]

theorem cutD_idem (du : Bool) (δ : CutNum c b) (y : Fin (fineCount d b)) :
    cutD c b du δ y * cutD c b du δ y = cutD c b du δ y := by
  have hu := letterPn_unitary c b du
  simp only [cutD, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (letterPn c b du) (letterPn c b du)ᴴ, hu.2, Matrix.one_mul,
    ← Matrix.mul_assoc ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ cutΓ c b δ y), ← mul_kronecker_mul,
    Matrix.one_mul, cutΓ_mul, if_pos rfl]

theorem cutD_sum (du : Bool) (δ : CutNum c b) : ∑ y, cutD c b du δ y = 1 := by
  have hu := letterPn_unitary c b du
  simp only [cutD]
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, ← sum_kronecker_right', cutΓ_sum, Matrix.one_kronecker_one, Matrix.mul_one,
    hu.1]

theorem cutD_p (du : Bool) (hpass : (letterPn c b du)ᴴ * ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ (c.V * c.Vᴴ)) *
      letterPn c b du = (c.V * c.Vᴴ) ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ))
    (δ : CutNum c b) (y : Fin (fineCount d b)) :
    cutD c b du δ y * ((c.V * c.Vᴴ) ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) =
      ((c.V * c.Vᴴ) ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) * cutD c b du δ y := by
  have hu := letterPn_unitary c b du
  have hPP : ∀ M : Matrix (fineWire d b × Fin c.k) (Fin c.k × fineWire d b) ℂ,
      letterPn c b du * ((letterPn c b du)ᴴ * M) = M := fun M => by
    rw [← Matrix.mul_assoc, hu.2, Matrix.one_mul]
  rw [← hpass]
  simp only [cutD, Matrix.mul_assoc, hPP]
  rw [← Matrix.mul_assoc ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ cutΓ c b δ y),
    ← Matrix.mul_assoc ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ (c.V * c.Vᴴ)), ← mul_kronecker_mul,
    ← mul_kronecker_mul, cutΓ_comm]

theorem theta_D_expand (γ δ : CutNum c b) (y : Fin (fineCount d b)) :
    cutTheta c b γ * cutD c b false δ y = ∑ a : d.codeFamily.X b, ∑ b' : d.codeFamily.X b,
      (cutGamma c b γ a * cutGamma c b δ b') ⊗ₖ
        ((d.strandReader b).proj a * (passageBlock ((d.strandCarrier b).pass b) y b')ᴴ) := by
  have hα : cutTheta c b γ = ∑ a : d.codeFamily.X b, cutGamma c b γ a ⊗ₖ (d.strandReader b).proj a := rfl
  rw [cutD, D_ract, rightActM_slotIdem c.R c.full (d.strandCarrier b) b δ y, hα, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl fun b' _ => ?_
  rw [← mul_kronecker_mul]

/-- **The fusion rule of the component in Schur form** (70.1):
`Σ_y F_{P_y}(Θ_γ D_y(δ) (p ⊗ 1)) = s⁻¹ Θ_{γ+δ} (p ⊗ 1)`. -/
theorem fusion_schur (γ δ : CutNum c b) :
    ∑ y, schurLeg (fineLabel d b y) (cutTheta c b γ * cutD c b false δ y *
        ((c.V * c.Vᴴ) ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ))) =
      ((fineCount d b : ℕ) : ℂ)⁻¹ • ((∑ x, cutΓ c b (γ + δ) x ⊗ₖ fineLabel d b x) *
        ((c.V * c.Vᴴ) ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ))) := by
  have e' : ∑ y, schurLeg (fineLabel d b y) (cutTheta c b γ * cutD c b false δ y) =
      cutN c b * (cutTheta c b γ ⊗ₖ cutTheta c b δ) * (cutN c b)ᴴ := by
    rw [cutN_two_parts_reader c b γ δ]
    simp only [theta_D_expand, ← schurLeg_sum, ← schur_kron_copy]
    rw [Finset.sum_comm]
    rfl
  have h2 := (cutN_fusion c b γ δ).1
  simp only [schurLeg_mul_kron]
  rw [← Matrix.sum_mul, e']
  exact h2

/-- **(H) for a letter of the side**: `p (Σ_y (1 ⊗ S_{y,e}) D_y(δ)) Θ_γ = p (Γ(δ+γ,e) ⊗ 1) Θ_γ`. -/
theorem shift_false (δ γ : CutNum c b) (e : Fin (fineCount d b)) :
    ((c.V * c.Vᴴ) ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) *
        ((∑ y, ((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ labelShift d b y e) * cutD c b false δ y) *
          cutTheta c b γ) =
      ((c.V * c.Vᴴ) ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) *
        ((cutΓ c b (δ + γ) e ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) * cutTheta c b γ) := by
  obtain ⟨-, -, -, -, herm, mul, hsum, -, -, hpos, -⟩ := fine_projection d b
  have hs : ((fineCount d b : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  have hθh : (cutTheta c b γ)ᴴ = cutTheta c b γ :=
    carrierSlotReader_herm c.R (d.strandCarrier b) (d.strandReader b) γ
  have hθθ : cutTheta c b γ * cutTheta c b γ = cutTheta c b γ := by
    rw [carrierSlotReader_mul c.R (d.strandCarrier b) (d.strandReader b) c.full γ γ]
    exact if_pos rfl
  set P1 := (c.V * c.Vᴴ) ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ) with hP1
  have hP1h : P1ᴴ = P1 := by rw [hP1, conjTranspose_kronecker, conjTranspose_one, cutP_herm]
  have hP1P1 : P1 * P1 = P1 := by rw [hP1, ← mul_kronecker_mul, cutP_idem, Matrix.mul_one]
  have hDp : ∀ y, cutD c b false δ y * P1 = P1 * cutD c b false δ y := cutD_p c b false (passV_false c b) δ
  have hθp : cutTheta c b γ * P1 = P1 * cutTheta c b γ := theta_p c b γ
  have hθD : ∀ y, cutTheta c b γ * cutD c b false δ y = cutD c b false δ y * cutTheta c b γ :=
    fun y => theta_comm_D c b γ δ y
  have hX : ∀ y, P1 * (cutTheta c b γ * cutD c b false δ y) = cutTheta c b γ * cutD c b false δ y * P1 := by
    intro y
    rw [← Matrix.mul_assoc, ← hθp, Matrix.mul_assoc, ← hDp, ← Matrix.mul_assoc]
  have hXh : ∀ y, (cutTheta c b γ * cutD c b false δ y)ᴴ = cutTheta c b γ * cutD c b false δ y :=
    fun y => herm_mul_comm _ _ hθh (cutD_herm c b false δ y) (hθD y)
  have hXX : ∀ y, cutTheta c b γ * cutD c b false δ y * (cutTheta c b γ * cutD c b false δ y) =
      cutTheta c b γ * cutD c b false δ y := fun y => proj_mul_comm _ _ hθθ (cutD_idem c b false δ y) (hθD y)
  have hCh : ∀ y, (cutTheta c b γ * cutD c b false δ y * P1)ᴴ = cutTheta c b γ * cutD c b false δ y * P1 :=
    fun y => herm_mul_comm _ _ (hXh y) hP1h (hX y).symm
  have hCC : ∀ y, cutTheta c b γ * cutD c b false δ y * P1 * (cutTheta c b γ * cutD c b false δ y * P1) =
      cutTheta c b γ * cutD c b false δ y * P1 := fun y => proj_mul_comm _ _ (hXX y) hP1P1 (hX y).symm
  have hfus : ∑ y, schurLeg (fineLabel d b y) (cutTheta c b γ * cutD c b false δ y * P1) =
      ((fineCount d b : ℕ) : ℂ)⁻¹ • ((∑ x, cutΓ c b (δ + γ) x ⊗ₖ fineLabel d b x) * P1) := by
    rw [add_comm δ γ]
    exact fusion_schur c b γ δ
  have core := shift_of_fusion (((fineCount d b : ℕ) : ℂ)) hs (fineLabel d b) (fun y => (herm y).eq) mul hsum
    (fineLabel_diag' b) (c.V * c.Vᴴ) (cutP_herm c) (cutP_idem c) (fun e => cutΓ c b (δ + γ) e)
    (cutΓ_herm c b (δ + γ)) (cutΓ_mul c b (δ + γ)) (cutΓ_comm c b (δ + γ))
    (fun y => cutTheta c b γ * cutD c b false δ y * P1) hCh hCC hfus e
  have e1 : ∀ M : Matrix (fineWire d b) (fineWire d b) ℂ,
      P1 * ((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ M) = (c.V * c.Vᴴ) ⊗ₖ M := by
    intro M; rw [hP1, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have e2 : ∀ M : Matrix (fineWire d b) (fineWire d b) ℂ, (c.V * c.Vᴴ) ⊗ₖ M = ((c.V * c.Vᴴ) ⊗ₖ M) * P1 := by
    intro M; rw [hP1, ← mul_kronecker_mul, cutP_idem, Matrix.mul_one]
  have e3 : P1 * (cutΓ c b (δ + γ) e ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) =
      (c.V * c.Vᴴ * cutΓ c b (δ + γ) e) ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ) := by
    rw [hP1, ← mul_kronecker_mul, Matrix.one_mul]
  have e4 : (c.V * c.Vᴴ * cutΓ c b (δ + γ) e) ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ) =
      ((c.V * c.Vᴴ * cutΓ c b (δ + γ) e) ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) * P1 := by
    rw [hP1, ← mul_kronecker_mul, Matrix.mul_one, Matrix.mul_assoc (c.V * c.Vᴴ) (cutΓ c b (δ + γ) e), ← cutΓ_comm,
      ← Matrix.mul_assoc, cutP_idem]
  conv_rhs => rw [← Matrix.mul_one (cutTheta c b γ), ← cutD_sum c b false δ, Matrix.mul_sum, Matrix.mul_sum,
    Matrix.mul_sum]
  rw [Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  calc P1 * (((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ labelShift d b y e) * cutD c b false δ y * cutTheta c b γ)
      = ((c.V * c.Vᴴ) ⊗ₖ labelShift d b y e) * (cutTheta c b γ * cutD c b false δ y) := by
        rw [Matrix.mul_assoc _ (cutD c b false δ y), ← hθD, ← Matrix.mul_assoc, e1]
    _ = ((c.V * c.Vᴴ) ⊗ₖ labelShift d b y e) * (cutTheta c b γ * cutD c b false δ y * P1) := by
        conv_lhs => rw [e2]
        rw [Matrix.mul_assoc, hX]
    _ = ((c.V * c.Vᴴ * cutΓ c b (δ + γ) e) ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) *
          (cutTheta c b γ * cutD c b false δ y * P1) := core y
    _ = _ := by rw [← hX, ← Matrix.mul_assoc, ← e4, ← e3, Matrix.mul_assoc]

/-- **The step "a letter shifts the index" for a letter of the side.** -/
theorem letterShiftAt_false : LetterShiftAt c b false where
  passV := passV_false c b
  comm h γ x := by
    rw [letterTheta_false, theta_comm_D c b h γ x]
  shift δ γ e := by
    rw [letterTheta_false]
    exact shift_false c b δ γ e

/-! ### A dual letter -/

/-- The blocks of the passage of a fine strand through a code are Hermitian. -/
theorem strandPass_blocks_herm (s : Bool) (z z' : fineWire d b) :
    (passageBlock (d.strandPass b s) z z').IsHermitian := by
  have u := d.pass_unitary s b
  have iso : (d.strandPass b s)ᴴ * d.strandPass b s = 1 := by
    have h := u.2
    simpa only [FineCodeData.pass, Matrix.conjTranspose_conjTranspose] using h
  have coiso : d.strandPass b s * (d.strandPass b s)ᴴ = 1 := by
    have h := u.1
    simpa only [FineCodeData.pass, Matrix.conjTranspose_conjTranspose] using h
  have cab := successiveCablePassage_unitary (d.strandPass b s) (d.strandPass b s) iso coiso iso coiso
  have nat := (d.strandCopyNatural b s).adjoint coiso cab.1
  exact (checkerboardBlockProjections_of_copyNatural (d.strandPass b s) iso coiso nat
    (d.strandPass_rowUnit b s)).hermitian z z'

/-- **The passage of the label wire through a dual letter is that through the letter** (the blocks of the
passage of the strand through the code being Hermitian). -/
theorem labelPassDual_adj {Xl C : Type} [Fintype Xl] [DecidableEq Xl] [Fintype C] [DecidableEq C]
    (M : Matrix (Xl × C) (C × Xl) ℂ) (herm : ∀ a a', (passageBlock M a a').IsHermitian) :
    labelPassDual Mᴴ = Mᴴ := by
  ext ⟨z, y⟩ ⟨x, z'⟩
  have h := congrFun (congrFun (herm z' z).eq y) x
  simp only [Matrix.conjTranspose_apply, passageBlock] at h
  simp only [labelPassDual, Matrix.of_apply, Matrix.conjTranspose_apply, star_star]
  rw [← h]

theorem labelPassDual_pass (s : Bool) : labelPassDual (d.pass s b) = d.pass s b :=
  labelPassDual_adj (d.strandPass b s) fun z z' => strandPass_blocks_herm b s z z'

theorem letterPn_dual : letterPn c b true = letterPn c b false := by
  have e : (fineLetterCarrier d (b, true)).pass = (fineLetterCarrier d (b, false)).pass := by
    funext s
    rw [fineLetterCarrier_pass, fineLetterCarrier_pass]
    exact labelPassDual_pass b s
  unfold letterPn CodeFamily.compPass CodeFamily.framePassage
  rw [e]

/-- The number `Γ(g,x)` on the component: `p Γ(g,x) = V u(g,x) Vᴴ`. -/
theorem pΓ_eq (g : CutNum c b) (x : Fin (fineCount d b)) :
    c.V * c.Vᴴ * cutΓ c b g x = c.V * cutU c b g x * c.Vᴴ := by
  unfold cutU
  calc c.V * c.Vᴴ * cutΓ c b g x = c.V * c.Vᴴ * (c.V * c.Vᴴ * cutΓ c b g x) := by
        rw [← Matrix.mul_assoc, cutP_idem]
    _ = c.V * c.Vᴴ * (cutΓ c b g x * (c.V * c.Vᴴ)) := by rw [cutΓ_comm]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- **A label read on a dual letter counts with the negative of its number** on the component:
`p Γ(-h,a) = Σ_x ϑ(x,a,0) p Γ(h,x)`. -/
theorem pΓ_antipode (h : CutNum c b) (a : Fin (fineCount d b)) :
    c.V * c.Vᴴ * cutΓ c b (-h) a = ∑ x, gradeTable d b x a (fineZero d b) • (c.V * c.Vᴴ * cutΓ c b h x) := by
  rw [pΓ_eq, (cutU_magic c b).antipode (fun a a' e => gradeTable d b a a' e) (fun α β e => cutU_fuse c b α β e)
    (cutU_zero c b) h a, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul]
  exact congrArg _ (pΓ_eq c b h x).symm

/-- **The numbered part of a dual letter is that of the letter at the negative number**, on the component. -/
theorem letterTheta_true (h : CutNum c b) :
    ((c.V * c.Vᴴ) ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) * letterTheta c b true h =
      ((c.V * c.Vᴴ) ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) * cutTheta c b (-h) := by
  have hd : ∀ x, letterRead d (b, true) b x = dualHead d b x := fun x => by
    have e := letterRead_self d (b, true) x
    simp only [↓reduceIte] at e
    exact e
  show ((c.V * c.Vᴴ) ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) *
      ∑ x, cutΓ c b h x ⊗ₖ letterRead d (b, true) b x =
    ((c.V * c.Vᴴ) ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) *
      ∑ a : Fin (fineCount d b), cutΓ c b (-h) a ⊗ₖ fineLabel d b a
  simp only [hd, dualHead, Matrix.mul_sum, ← mul_kronecker_mul, Matrix.one_mul, sum_kronecker_right',
    Matrix.kronecker_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [pΓ_antipode, sum_kronecker_left']
  simp only [Matrix.smul_kronecker, Matrix.mul_smul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← mul_kronecker_mul, Matrix.one_mul]

/-- **The step "a letter shifts the index" for a dual letter of the side.** -/
theorem letterShiftAt_true : LetterShiftAt c b true where
  passV := by rw [letterPn_dual]; exact passV_false c b
  comm h γ x := by
    rw [letterPn_dual]
    have hD := cutD_p c b false (passV_false c b) γ x
    have hT := letterTheta_true c b h
    have hc := theta_comm_D c b (-h) γ x
    calc ((c.V * c.Vᴴ) ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) * (letterTheta c b true h * cutD c b false γ x)
        = ((c.V * c.Vᴴ) ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) * cutTheta c b (-h) * cutD c b false γ x := by
          rw [← Matrix.mul_assoc, hT]
      _ = cutD c b false γ x * (((c.V * c.Vᴴ) ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) * cutTheta c b (-h)) := by
          rw [Matrix.mul_assoc, hc, ← Matrix.mul_assoc, ← hD, Matrix.mul_assoc]
      _ = _ := by rw [← hT, ← Matrix.mul_assoc, hD, Matrix.mul_assoc]
  shift δ γ e := by
    rw [letterPn_dual, if_pos rfl]
    have hT := letterTheta_true c b γ
    have hs := shift_false c b δ (-γ) e
    set P1 := (c.V * c.Vᴴ) ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ) with hP1
    have hM : P1 * (∑ y, ((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ labelShift d b y e) * cutD c b false δ y) =
        (∑ y, ((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ labelShift d b y e) * cutD c b false δ y) * P1 := by
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hS1 : P1 * ((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ labelShift d b y e) =
          ((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ labelShift d b y e) * P1 := by
        rw [hP1, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one,
          Matrix.one_mul]
      rw [← Matrix.mul_assoc, hS1, Matrix.mul_assoc, ← cutD_p c b false (passV_false c b) δ y,
        ← Matrix.mul_assoc]
    have hG : P1 * (cutΓ c b (δ - γ) e ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) =
        (cutΓ c b (δ - γ) e ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) * P1 := by
      rw [hP1, ← mul_kronecker_mul, ← mul_kronecker_mul, cutΓ_comm]
    rw [sub_eq_add_neg] at hG ⊢
    rw [← Matrix.mul_assoc, hM, Matrix.mul_assoc, hT, ← Matrix.mul_assoc, ← hM, Matrix.mul_assoc, hs,
      ← Matrix.mul_assoc, hG, Matrix.mul_assoc, ← hT, ← Matrix.mul_assoc, ← hG, Matrix.mul_assoc]

/-- **Every letter of the side shifts the index** at the component. -/
theorem letterShiftAt_all : ∀ du, LetterShiftAt c b du
  | false => letterShiftAt_false c b
  | true => letterShiftAt_true c b

end Cut

end SymPlGH.Paper.Section15Steps
