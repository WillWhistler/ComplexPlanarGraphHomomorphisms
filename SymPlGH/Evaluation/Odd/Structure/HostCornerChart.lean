module

public import SymPlGH.Evaluation.Odd.Structure.CornerCable
public import SymPlGH.Evaluation.Odd.Structure.FineCrossingChart
public import SymPlGH.Evaluation.Odd.Structure.OuterBlockTrace

@[expose] public section

attribute [local simp] Function.swap

/-!
# The chart of the S-host read on the corner (Lemma 15.16)

The block of `J_0`: `P_λ` commutes with `Z_0`, so `G_L(D_L ⊗ C^S)` lies in `Z_0 E Z_0 = End(U Y)`, and there
`c^S` equals the cable `ĉ` of `c` transported by `U` (Lemma 15.16).

* `fourCycleS_offClass`: the four-cycle `S` is block diagonal over the outer column classes: its entry
  vanishes between columns of different classes;
* `chart_corner`: the left chart `G_L(e_λ ⊗ e_y)` compressed to the corner in the coordinates of the
  masked source `U_m` (the embedding `X ↦ U_m X U_m^*` reads `U_m ⊗ conj U_m` on `End V = V ⊗ Vᵛ`) is
  `[y = col(J₀, t)] κ₀ (U_m^* Δ_λ U_m)(s, t)`: the product `j_L(λ)ᵀ E_tt` up to the scale
  `κ₀ = q^(1/2) h^(-1/2)`, and zero off the reference class;
* `MaskedDoubleHadamardForm.familyTranspose_column`: `∑_λ j_L(λ)ᵀ(s,t) conj j_L(λ)ᵀ(s₀,t) = [s = s₀]/|S|`
  (the fine basis is unbiased to the coordinate basis), so the `j_L(λ)ᵀ E_tt` span the matrices;
* `SupportFinePalette.cornerCable_chart`: the cable of `c~` in these coordinates, from its values on the
  transposed fine algebra (`R_L`) and on the diagonal (the four-cycle) and its multiplicativity;
* `sHostMatrix`, `SupportFinePalette.hostCorner_eq_cable`: the S-host `(I ⊗ S)(R_L ⊗ I)` read through
  `G_L` and compressed to the corner is the cable of `c~`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Positions SymPlGH.TwoSorted
  SymPlGH.TwoSorted.MaskedDoubleHadamardForm
open scoped Kronecker ComplexConjugate

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S : Finset (Fin q)}
  (C : MaskedHadamardClassNumbering H S) (F : MaskedDoubleHadamardForm C) (hadamard : H.IsHadamard)
  [Nonempty S]

/-- **The four-cycle is block diagonal over the outer column classes.** -/
theorem fourCycleS_offClass (y' : Fin q) (κ t : S) (y : Fin q) (h : (C.column y').1 ≠ (C.column y).1) :
    fourCycleS C F hadamard (y', κ) (t, y) = 0 := by
  simp only [fourCycleS, Matrix.map_apply, transitS_apply]
  rw [← Prod.mk.eta (p := C.column y'), ← Prod.mk.eta (p := C.column y), FlatForm.transit_apply]
  simp [h]

include hadamard in
/-- **The left chart on the corner** (Lemma 15.16): `(U_m ⊗ conj U_m)^* G_L(e_λ ⊗ e_y)` is
`[y = col(J₀, t)] κ₀ j_L(λ)ᵀ(s, t)` at `(s, t)`. -/
theorem chart_corner (s t l : S) (y : Fin q) :
    ((C.maskedSource ⊗ₖ C.maskedSource.map star)ᴴ * outerChartL H (fineIncidence C)) (s, t) (l, y) =
      if y = C.column.symm (C.referenceClass, t) then
        (hadamardClassScale (Fin q))⁻¹ * hadamardClassScale (Fin (Fintype.card (Fin q) / S.card)) *
          C.fineSourceCorner l s t
      else 0 := by
  set σ := hadamardClassScale (Fin q)
  have hσ : σ * σ = (q : ℂ)⁻¹ := by
    rw [hadamardClassScale_mul_self, Fintype.card_fin]
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos s.1).ne'
  have hσ0 : σ ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hσ; exact inv_ne_zero hq hσ.symm
  have hU : ∀ x (r : S), C.maskedSource x r = σ * H x (C.column.symm (C.referenceClass, r)) := by
    intro x r; rfl
  have orth : ∑ j, H j (C.column.symm (C.referenceClass, t)) * star (H j y) = if y =
      C.column.symm (C.referenceClass, t) then (q : ℂ) else 0 := by
    have e := congrFun (congrFun hadamard.conjTranspose_mul y) (C.column.symm (C.referenceClass, t))
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero, Fintype.card_fin] at e
    rw [← e]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have expand : ((C.maskedSource ⊗ₖ C.maskedSource.map star)ᴴ * outerChartL H (fineIncidence C)) (s, t) (l, y) =
      σ * σ * (∑ i, star (C.maskedSource i s) * fineIncidence C i l * H i y) *
        ∑ j, H j (C.column.symm (C.referenceClass, t)) * star (H j y) := by
    simp only [Matrix.mul_apply, conjTranspose_apply, kroneckerMap_apply, Matrix.map_apply, outerChartL,
      Matrix.of_apply, Fintype.sum_prod_type, star_mul', star_star, hU, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [expand, orth]
  split_ifs with hy
  · subst hy
    simp only [MaskedHadamardClassNumbering.fineSourceCorner, Matrix.mul_apply, conjTranspose_apply,
      Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      fineIncidence, submatrix_apply, hadamardClassIncidence, Matrix.of_apply, Equiv.refl_apply, Finset.mul_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hU i t]
    split_ifs
    · have h2 : σ * σ * (q : ℂ) = 1 := by rw [hσ, inv_mul_cancel₀ hq]
      have h3 : σ * σ⁻¹ = 1 := mul_inv_cancel₀ hσ0
      linear_combination (star (C.maskedSource i s) * hadamardClassScale (Fin (Fintype.card (Fin q) / S.card)) *
        H i (C.column.symm (C.referenceClass, t))) * h2 -
        (star (C.maskedSource i s) * hadamardClassScale (Fin (Fintype.card (Fin q) / S.card)) *
        H i (C.column.symm (C.referenceClass, t))) * h3
    · simp
  · simp

end SymPlGH.Evaluation.Odd

namespace SymPlGH.TwoSorted

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd
open scoped Classical Matrix Kronecker

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S : Finset (Fin q)}

/-- **The transposed fine projections resolve the identity on each column** (mutual unbiasedness of the
fine basis and the coordinate basis): `∑_λ j_L(λ)ᵀ(s,t) conj j_L(λ)ᵀ(s₀,t) = [s = s₀] / |S|`. -/
theorem MaskedDoubleHadamardForm.familyTranspose_column {C : MaskedHadamardClassNumbering H S}
    (F : MaskedDoubleHadamardForm C) (s s₀ t : S) :
    ∑ l, familyTranspose F.referenceSourceEndInclusion (s, t) l *
        star (familyTranspose F.referenceSourceEndInclusion (s₀, t) l) =
      if s = s₀ then (Fintype.card S : ℂ)⁻¹ else 0 := by
  set A := F.columnFactor C.referenceClass with hAdef
  have hA := F.columnHadamard C.referenceClass
  have um : ∀ x y, star (A x y) * A x y = 1 := fun x y => Unitary.star_mul_self_of_mem (hA.apply_mem x y)
  have hB := F.referenceSourceBasis_unitary.2
  have hBe : ∀ x l, F.referenceSourceBasis x l = hadamardClassScale S * star (A l x) := by
    intro x l; rfl
  have hsc : hadamardClassScale S * star (hadamardClassScale S) = (Fintype.card S : ℂ)⁻¹ := by
    rw [hadamardClassScale_adjoint, hadamardClassScale_mul_self, Fintype.card_coe]
  have row := congrFun (congrFun hB s) s₀
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] at row
  simp only [familyTranspose, Matrix.of_apply, F.referenceSourceEndInclusion_apply, star_mul', star_star]
  have e : ∀ l, star (F.referenceSourceBasis t l) * F.referenceSourceBasis s l *
      (F.referenceSourceBasis t l * star (F.referenceSourceBasis s₀ l)) =
      (Fintype.card S : ℂ)⁻¹ * (F.referenceSourceBasis s l * star (F.referenceSourceBasis s₀ l)) := by
    intro l
    rw [hBe t l]
    have u := um l t
    simp only [star_mul', star_star]
    rw [← hsc]
    linear_combination (hadamardClassScale S * star (hadamardClassScale S) *
      (F.referenceSourceBasis s l * star (F.referenceSourceBasis s₀ l))) * u
  rw [Finset.sum_congr rfl fun l _ => e l, ← Finset.mul_sum, row]
  split_ifs <;> simp

/-- **The cable of the corner passage in the coordinates of the chart** (Lemma 15.16): at the fine
palette of a support pair, the cable of `c~` at `((s,t),d') ← (d,(s₀,t₀))` is
`|S| ∑_(l,k,i) conj j_L(l)ᵀ(s₀,t₀) R_L(i,k)(d,l) j_L(i)ᵀ(s,t) X(t,d')(k,t₀)`, `X` the source crossing of
the reference block: the cable is `R_L` on the transposed fine algebra followed by the four-cycle on the
diagonal, through the basis `j_L(l)ᵀ E_(t₀t₀)` of the matrices. -/
theorem SupportFinePalette.cornerCable_chart {T : Finset (Fin q)} (X : SupportFinePalette H S T)
    (CR : MaskedHadamardClassNumbering H S) (FR : MaskedDoubleHadamardForm CR) :
    let w := fun s : S => X.presentation.field.complexEmbedding (X.fieldR (CR.column.symm (CR.referenceClass, s)))
    let c := FR.chargedFineCrossing w
    let ct := FR.chargedFineCrossing (star w)
    let V := FR.referenceSourceEndInclusion
    let RL := restrictProbePassage V (reverseEndPassage (checkerboardMatePassage c))
    ∀ (s t d' d s₀ t₀ : S), reverseEndPassage (checkerboardMatePassage ct) ((s, t), d') (d, (s₀, t₀)) =
      (Fintype.card S : ℂ) * ∑ l, ∑ k, ∑ i, star (familyTranspose V (s₀, t₀) l) * RL (i, k) (d, l) *
        familyTranspose V (s, t) i *
          checkerboardSourceCrossing (FR.columnFactor CR.referenceClass)ᵀ (t, d') (k, t₀) := by
  intro w c ct V RL s t d' d s₀ t₀
  have flat (x : S) : star ((star w) x) * (star w) x = 1 := by
    have h : star (w x) * w x = 1 := by
      apply X.unitR
      apply (CR.maskClass _).mp
      rw [Equiv.apply_symm_apply]
    simp only [Pi.star_apply, star_star]
    rw [mul_comm]; exact h
  have magic := FR.chargedFineCrossing_blocks (star w) flat
  obtain ⟨mul, -, -⟩ := reverseEnd_morita (checkerboardMatePassage ct) magic.matePassage
  set blk := fun (b a : S) (Y : Matrix S S ℂ) => Matrix.of fun x y =>
    ∑ x', ∑ y', reverseEndPassage (checkerboardMatePassage ct) ((x, y), b) (a, (x', y')) * Y x' y' with hblk
  let Fm : S → Matrix S S ℂ := fun l => Matrix.of fun x y => familyTranspose V (x, y) l
  let E₀ : Matrix S S ℂ := Matrix.of fun x y => if x = t₀ ∧ y = t₀ then 1 else 0
  let E₁ : Matrix S S ℂ := Matrix.of fun x y => if x = s₀ ∧ y = t₀ then 1 else 0
  -- the entry is the block on the matrix unit
  have entry : reverseEndPassage (checkerboardMatePassage ct) ((s, t), d') (d, (s₀, t₀)) = blk d' d E₁ s t := by
    simp only [hblk, E₁, Matrix.of_apply, mul_ite, mul_one, mul_zero, ite_and]
    rw [Finset.sum_eq_single s₀]
    · simp
    · intro x _ hx; simp [hx]
    · simp
  -- the matrix unit in the basis `j_L(l)ᵀ E_(t₀t₀)`
  have basis : E₁ = ∑ l, ((Fintype.card S : ℂ) * star (familyTranspose V (s₀, t₀) l)) • (Fm l * E₀) := by
    ext x y
    simp only [E₁, E₀, Fm, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      mul_ite, mul_one, mul_zero, ite_and]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hS : (Fintype.card S : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨s₀⟩).ne'
    by_cases hy : y = t₀
    · subst hy
      have hc := FR.familyTranspose_column x s₀ y
      have e : ∑ l, (Fintype.card S : ℂ) * star (familyTranspose V (s₀, y) l) * familyTranspose V (x, y) l =
          (Fintype.card S : ℂ) * (if x = s₀ then (Fintype.card S : ℂ)⁻¹ else 0) := by
        rw [← hc, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      simp only [ite_true]
      rw [e]
      split_ifs
      · field_simp
      · ring
    · simp [hy]
  have lin : ∀ (b a : S) (cf : S → ℂ) (Y : S → Matrix S S ℂ), blk b a (∑ l, cf l • Y l) = ∑ l, cf l •
      blk b a (Y l) := by
    intro b a cf Y
    ext x y
    simp only [hblk, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans ?_
    refine Finset.sum_comm.trans ?_
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  have fam : ∀ k l, blk k d (Fm l) = ∑ i, RL (i, k) (d, l) • Fm i := by
    intro k l
    ext x y
    have h := X.cornerCable_family CR FR x y k d l
    simp only [hblk, Fm, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [h]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have diag : ∀ k, blk d' k E₀ = Matrix.of fun x y =>
      if x = y then checkerboardSourceCrossing (FR.columnFactor CR.referenceClass)ᵀ (x, d') (k, t₀) else 0 := by
    intro k
    ext x y
    have h := FR.cable_diagonal (star w) flat x y d' k t₀
    simp only [hblk, E₀, Matrix.of_apply, mul_ite, mul_one, mul_zero, ite_and]
    rw [Finset.sum_eq_single t₀ (fun b _ hb => by simp [hb]) (by simp)]
    rw [Finset.sum_eq_single t₀ (fun b _ hb => by simp [hb]) (by simp)]
    simp only [ite_true, endCable_apply]
    exact h
  rw [entry, basis, lin]
  simp only [mul, fam, diag]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.of_apply, Fm,
    Matrix.sum_mul, Matrix.smul_mul, mul_ite, mul_zero, Finset.mul_sum]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  ring

/-- **The S-host** `c^S = (I ⊗ S)(R_L ⊗ I)` of `D_L` through `D_L ⊗ A_R`, as a matrix from `D_L ⊗ (D_L ⊗ A_R)`
to `(D_L ⊗ A_R) ⊗ D_L` (Lemma 15.16). -/
def sHostMatrix {q : ℕ} {S : Finset (Fin q)} (r : Matrix (S × S) (S × S) ℂ)
    (s4 : Matrix (Fin q × S) (S × Fin q) ℂ) : Matrix ((S × Fin q) × S) (S × (S × Fin q)) ℂ :=
  Matrix.of fun ayf dlz => ∑ e, r (ayf.1.1, e) (dlz.1, dlz.2.1) * s4 (ayf.1.2, ayf.2) (e, dlz.2.2)

/-- **The S-host on the corner is the cable of the label-transposed masked passage** (Lemma 15.16: `c^S` equals the
cable of `c` transported by `U`, read with `c~`): at the fine palette of a support
pair, the S-host `(I ⊗ S)(R_L ⊗ I)` read through the left chart `G_L` and compressed to the corner in the
coordinates of the masked source is the cable of `c~ = chargedFineCrossing (star w)`. -/
theorem SupportFinePalette.hostCorner_eq_cable {T : Finset (Fin q)} (X : SupportFinePalette H S T)
    (CR : MaskedHadamardClassNumbering H S) (FR : MaskedDoubleHadamardForm CR) [Nonempty S] :
    let w := fun s : S => X.presentation.field.complexEmbedding (X.fieldR (CR.column.symm (CR.referenceClass, s)))
    let c := FR.chargedFineCrossing w
    let ct := FR.chargedFineCrossing (star w)
    let V := FR.referenceSourceEndInclusion
    let RL := restrictProbePassage V (reverseEndPassage (checkerboardMatePassage c))
    let hadamard : H.IsHadamard := X.core ▸ X.hadamard
    let K := (CR.maskedSource ⊗ₖ CR.maskedSource.map star)ᴴ * outerChartL H (fineIncidence CR)
    (K ⊗ₖ (1 : Matrix S S ℂ)) * sHostMatrix RL (fourCycleS CR FR hadamard) * ((1 : Matrix S S ℂ) ⊗ₖ Kᴴ) =
      reverseEndPassage (checkerboardMatePassage ct) := by
  intro w c ct V RL hadamard K
  have hK : ∀ s t l y, K (s, t) (l, y) = if y = CR.column.symm (CR.referenceClass, t) then
      (hadamardClassScale (Fin q))⁻¹ * hadamardClassScale (Fin (Fintype.card (Fin q) / S.card)) *
        familyTranspose V (s, t) l else 0 := by
    intro s t l y
    refine (chart_corner CR hadamard s t l y).trans ?_
    rw [FR.fineSourceCorner_eq_transpose hadamard l]
    rfl
  ext ⟨⟨s, t⟩, d'⟩ ⟨d, ⟨s₀, t₀⟩⟩
  rw [X.cornerCable_chart CR FR s t d' d s₀ t₀]
  simp only [Matrix.mul_apply, kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, conjTranspose_apply,
    hK, sHostMatrix, Matrix.of_apply]
  simp only [mul_ite, ite_mul, zero_mul, mul_zero, one_mul, mul_one, apply_ite (star : ℂ → ℂ), star_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul, Finset.mul_sum]
  have collapseD : ∀ (f : S → S → ℂ), ∑ x, ∑ x1, (if x = d then f x x1 else 0) = ∑ x1, f d x1 := by
    intro f
    rw [Finset.sum_eq_single d (fun b _ hb => Finset.sum_eq_zero fun _ _ => by simp [hb]) (by simp)]
    simp
  have collapseF : ∀ (f : S → S → ℂ), ∑ x4, ∑ x5, (if d' = x4 then f x4 x5 else 0) = ∑ x5, f d' x5 := by
    intro f
    rw [Finset.sum_eq_single d' (fun b _ hb => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hb]) (by simp)]
    simp
  have collapseY : ∀ (f : Fin q → S → ℂ), ∑ x3, ∑ x5, (if x3 = CR.column.symm (CR.referenceClass, t) then
      f x3 x5 else 0) = ∑ x5, f (CR.column.symm (CR.referenceClass, t)) x5 := by
    intro f
    rw [Finset.sum_eq_single (CR.column.symm (CR.referenceClass, t))
      (fun b _ hb => Finset.sum_eq_zero fun _ _ => by simp [hb]) (by simp)]
    simp
  have hκ : (hadamardClassScale (Fin q))⁻¹ * hadamardClassScale (Fin (Fintype.card (Fin q) / S.card)) *
      star ((hadamardClassScale (Fin q))⁻¹ * hadamardClassScale (Fin (Fintype.card (Fin q) / S.card))) =
      (Fintype.card S : ℂ) := by
    have hq := MaskedDoubleHadamardForm.card_mul_classCount CR
    rw [star_mul', star_inv₀, hadamardClassScale_adjoint, hadamardClassScale_adjoint]
    have e1 := hadamardClassScale_mul_self (D := Fin q)
    have e2 := hadamardClassScale_mul_self (D := Fin (Fintype.card (Fin q) / S.card))
    simp only [Fintype.card_fin] at hq
    have hqc : (q : ℂ) = (S.card : ℂ) * ((q / S.card : ℕ) : ℂ) := by exact_mod_cast hq.symm
    have h0 : ((q / S.card : ℕ) : ℂ) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hqc
      exact (Nat.cast_ne_zero.mpr (Fin.pos (Classical.arbitrary S).val).ne') hqc
    calc _ = ((hadamardClassScale (Fin q)) * hadamardClassScale (Fin q))⁻¹ *
          (hadamardClassScale (Fin (Fintype.card (Fin q) / S.card)) *
            hadamardClassScale (Fin (Fintype.card (Fin q) / S.card))) := by
          rw [mul_inv]; ring
      _ = _ := by
          rw [e1, e2, inv_inv]
          simp only [Fintype.card_fin, Fintype.card_coe]
          rw [hqc]
          field_simp
  rw [collapseD]
  simp only [collapseF, collapseY, fourCycleS_reference_apply CR FR hadamard]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  rw [← hκ]
  simp only [star_mul']
  ring

end SymPlGH.TwoSorted
