module

public import SymPlGH.Evaluation.Frames.SlotLiteral

/-!
# The passage of a compressed slot image through a carrier (Section 15)

See Lemma 13.19 and Theorem 15.11.

For a carrier `P` of a family and a point `c`, the passage of the slot image `γ_i(c)` through the
carrier is read from the blocks `B_{b c}` of the passage of the code of `c`:
`c_Y (γ_i(e_c) ⊗ e) = ∑_b B_{b c} e ⊗ γ_i(e_b)`.

* `passNatural_mul_kronecker`: a matrix natural for two passages carries the passage of `v` to the
  passage of `M v`;
* `cable_one_basisPoint`: the one-wire cable on a basis point;
* `fusedCable_fusedSlotPoint`: the fused slot point at the slot `i`, through the cable of the frame;
* `SlotResolution.compPass_compSlotImage`: the compressed slot image, through the compressed
  passage of the reference. With every block at input `c` the delta this is
  `SlotResolution.passesLit_compSlotImage`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames.CodeFamily

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

section Natural

variable {Y U V : Type} [Fintype Y] [DecidableEq Y] [Fintype U] [DecidableEq U] [Fintype V]
  [DecidableEq V]

/-- **A natural matrix carries passages**: `t ((M v) ⊗ e) = (1 ⊗ M) (s (v ⊗ e))`. -/
theorem passNatural_mul_kronecker {src : Matrix (Y × U) (U × Y) ℂ} {tgt : Matrix (Y × V) (V × Y) ℂ}
    {M : Matrix V U ℂ} (nat : MatrixPassNatural src tgt M) (v : Matrix U Unit ℂ)
    (e : Matrix Y Unit ℂ) :
    tgt * ((M * v) ⊗ₖ e) = ((1 : Matrix Y Y ℂ) ⊗ₖ M) * (src * (v ⊗ₖ e)) := by
  have hv : (M * v) ⊗ₖ e = (M ⊗ₖ (1 : Matrix Y Y ℂ)) * (v ⊗ₖ e) := by
    rw [← mul_kronecker_mul, Matrix.one_mul]
  rw [hv, ← Matrix.mul_assoc, nat, Matrix.mul_assoc]

/-- `1 ⊗ₖ M` applied to a sum of column tensors. -/
theorem one_kronecker_mul_sum {ι : Type} [Fintype ι] (M : Matrix V U ℂ) (x : ι → Matrix Y Unit ℂ)
    (w : ι → Matrix U Unit ℂ) :
    ((1 : Matrix Y Y ℂ) ⊗ₖ M) * ∑ b, x b ⊗ₖ w b = ∑ b, x b ⊗ₖ (M * w b) := by
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← mul_kronecker_mul, Matrix.one_mul]

/-- **The one-wire cable on a basis point**: `c (e_c ⊗ e) = ∑_b B_{b c} e ⊗ e_b`. -/
theorem cable_one_basisPoint {C : Type} [Fintype C] [DecidableEq C] (p : Matrix (Y × C) (C × Y) ℂ)
    (c : C) (e : Matrix Y Unit ℂ) :
    orderedCablePassage p 1 * (oneWireBasisPoint (fun _ : Fin 1 => c) ⊗ₖ e) =
      ∑ b, (passageBlock p b c * e) ⊗ₖ oneWireBasisPoint (fun _ : Fin 1 => b) := by
  ext ⟨y, x⟩ ⟨u₁, u₂⟩
  have hx : ∀ b : C, (x = fun _ : Fin 1 => b) ↔ x 0 = b := by
    intro b
    constructor
    · intro h; rw [h]
    · intro h; funext i; rw [Fin.fin_one_eq_zero i, h]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, oneWireBasisPoint,
    Matrix.of_apply, ite_mul, one_mul, zero_mul, Matrix.sum_apply]
  rw [Finset.sum_eq_single (fun _ : Fin 1 => c) (fun b _ hb => by simp [hb]) (by simp)]
  simp only [ite_true, mul_ite, mul_one, mul_zero, hx]
  rw [Finset.sum_eq_single (x 0) (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp [orderedCablePassage, passageBlock, Matrix.mul_apply, Matrix.one_apply]

end Natural

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ)
  {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y)

/-- **The fused slot point through the cable of the frame**:
`c (γ_i(e_c) ⊗ e) = ∑_b B_{b c} e ⊗ γ_i(e_b)`. -/
theorem fusedCable_fusedSlotPoint {n : ℕ} (c : F.Pt) (i : Fin (n + 2)) (e : Matrix Y Unit ℂ) :
    F.fusedCable P n * (F.fusedSlotPoint (n := n) c i ⊗ₖ e) =
      ∑ b, (passageBlock (F.fusedPass P) b c * e) ⊗ₖ F.fusedSlotPoint (n := n) b i := by
  have h := passNatural_mul_kronecker (F.fused.slotMap_passNatural () (F.fusedCarrier P) n i)
    (oneWireBasisPoint (fun _ : Fin 1 => c)) e
  erw [cable_one_basisPoint ((F.fusedCarrier P).pass ()) c e, one_kronecker_mul_sum] at h
  exact h

variable {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ} (R : F.SlotResolution sort k)

/-- **The compressed slot image through the compressed passage of the reference**
(Lemma 13.19, opened points; Theorem 15.11): `c (γ_i(e_c) ⊗ e) = ∑_b B_{b c} e ⊗ γ_i(e_b)`. -/
theorem SlotResolution.compPass_compSlotImage (c : F.Pt) (i : Fin (n + 2)) (e : Matrix Y Unit ℂ) :
    F.compPass P sort R.ι * (F.compSlotImage sort R c i ⊗ₖ e) =
      ∑ b, (F.carrierBlock P b c * e) ⊗ₖ F.compSlotImage sort R b i := by
  have hf := F.fusedCable_fusedSlotPoint P c i (n := n) e
  have hfix := R.range_fix (F.fusedSlotPoint_supported c i)
  unfold compSlotImage compPass
  rw [F.framePassage_eq_fused P sort]
  have step1 : (R.ι ⊗ₖ (1 : Matrix Y Y ℂ)) * ((R.ιᴴ * ((F.sectorMat sort)ᴴ *
      F.fusedSlotPoint c i)) ⊗ₖ e) = ((F.sectorMat sort)ᴴ * F.fusedSlotPoint c i) ⊗ₖ e := by
    rw [← mul_kronecker_mul, Matrix.one_mul, hfix]
  have step2 : (F.sectorMat sort ⊗ₖ (1 : Matrix Y Y ℂ)) *
      (((F.sectorMat sort)ᴴ * F.fusedSlotPoint c i) ⊗ₖ e) =
      (F.sortProjection sort ⊗ₖ (1 : Matrix Y Y ℂ)) * (F.fusedSlotPoint c i ⊗ₖ e) := by
    simp only [← mul_kronecker_mul, Matrix.one_mul]
    rw [← Matrix.mul_assoc, F.sectorMat_range sort]
  calc ((1 : Matrix Y Y ℂ) ⊗ₖ R.ιᴴ) * (((1 : Matrix Y Y ℂ) ⊗ₖ (F.sectorMat sort)ᴴ) *
        F.fusedCable P n * (F.sectorMat sort ⊗ₖ (1 : Matrix Y Y ℂ))) *
        (R.ι ⊗ₖ (1 : Matrix Y Y ℂ)) * ((R.ιᴴ * ((F.sectorMat sort)ᴴ * F.fusedSlotPoint c i)) ⊗ₖ e)
      = ((1 : Matrix Y Y ℂ) ⊗ₖ R.ιᴴ) * ((1 : Matrix Y Y ℂ) ⊗ₖ (F.sectorMat sort)ᴴ) *
          (F.fusedCable P n * (F.sortProjection sort ⊗ₖ (1 : Matrix Y Y ℂ))) *
          (F.fusedSlotPoint c i ⊗ₖ e) := by
        rw [Matrix.mul_assoc _ (R.ι ⊗ₖ _), step1]
        simp only [Matrix.mul_assoc]
        rw [step2]
    _ = ((1 : Matrix Y Y ℂ) ⊗ₖ R.ιᴴ) * ((1 : Matrix Y Y ℂ) ⊗ₖ (F.sectorMat sort)ᴴ) *
          ((1 : Matrix Y Y ℂ) ⊗ₖ F.sortProjection sort) * (F.fusedCable P n *
          (F.fusedSlotPoint c i ⊗ₖ e)) := by
        rw [F.fusedCable_sector P sort]
        simp only [Matrix.mul_assoc]
    _ = ∑ b, (F.carrierBlock P b c * e) ⊗ₖ (R.ιᴴ * ((F.sectorMat sort)ᴴ * F.fusedSlotPoint b i)) := by
        rw [hf]
        simp only [← mul_kronecker_mul, Matrix.mul_one, one_kronecker_mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [passageBlock_fusedPass, Matrix.mul_assoc R.ιᴴ (F.sectorMat sort)ᴴ, sectorMat_adj_sort,
          Matrix.mul_assoc]

/-- **Every image of the code of `c` at the slot**: with `c = ⟨s, x⟩`, only the points of the
code `s` occur, with the blocks of the passage of that code. -/
theorem SlotResolution.compPass_compSlotImage_code (s : σ) (x : F.X s) (i : Fin (n + 2))
    (e : Matrix Y Unit ℂ) :
    F.compPass P sort R.ι * (F.compSlotImage sort R ⟨s, x⟩ i ⊗ₖ e) =
      ∑ b : F.X s, (passageBlock (P.pass s) b x * e) ⊗ₖ F.compSlotImage sort R ⟨s, b⟩ i := by
  rw [R.compPass_compSlotImage (P := P), Fintype.sum_sigma, Finset.sum_eq_single s]
  · exact Finset.sum_congr rfl fun b _ => by rw [carrierBlock_mk]
  · intro t _ ht
    exact Finset.sum_eq_zero fun b _ => by
      rw [F.carrierBlock_ne P (a := ⟨t, b⟩) (b := ⟨s, x⟩) (Ne.symm ht)]; simp
  · simp

end SymPlGH.Evaluation.Frames.CodeFamily
