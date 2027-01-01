module

public import SymPlGH.Evaluation.Odd.Record.PositionMapCentral
public import SymPlGH.Evaluation.Odd.Record.CodeVectorImages

/-!
# The image of a vector at one slot is central when the vector crosses every code as a unit (Lemmas 15.17 and 13.19)

Lemma 15.17 (the `Z` controls of the comparison code are kept by the crossings and the
passages), Lemma 13.19 (moving `γ_i(d)` across the reference by the passage of the code).

For a vector `v` of a code `s` on its whole space that crosses every code as a unit (a map of carriers from the unit
carrier to the line of `s`):

* `lineCompress_vec`: the adjoint passage through the line of `s` carries `v` to itself;
* `imageSum_comm_of_line`: images moving the reference through a line, summed with such coefficients, commute with
  every vector of the frame;
* `codeImage_central`: so the image `γ_i(v)` is central in the regular frame;
* `carrierPass_codeImage`, `carrierPass_leftMulM_codeImage`: when `v` passes a carrier as a unit, `γ_i(v)` passes the
  carrier as a unit and by left multiplication.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record
open SymPlGH.Evaluation.Odd.Structure (leftMulM rightMulM)
open scoped Kronecker Matrix

section Generic

variable {k : ℕ} (m : Matrix (Fin k) (Fin k × Fin k) ℂ)

/-- The vector product of `a` and `b` is the left multiplication by `a` applied to `b`. -/
theorem vecProd_eq_sum_leftMulM (a b : Fin k → ℂ) (t : Fin k) :
    vecProd m a b t = ∑ w, leftMulM m a t w * b w := by
  simp only [vecProd, leftMulM, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- The vector product of `a` and `b` is the right multiplication by `b` applied to `a`. -/
theorem vecProd_eq_sum_rightMulM (a b : Fin k → ℂ) (t : Fin k) :
    vecProd m a b t = ∑ u, rightMulM m b t u * a u := by
  simp only [vecProd, rightMulM, Matrix.of_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Reordering a fourfold finite sum. -/
theorem sum_comm_four {A B C' D' : Type} [Fintype A] [Fintype B] [Fintype C'] [Fintype D'] (f : A → B → C' → D' → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ a, ∑ c, ∑ b, ∑ d, f a b c d :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a, ∑ c, ∑ d, ∑ b, f a b c d :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, f a b c d := Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := Finset.sum_congr rfl fun c _ => Finset.sum_comm

/-- **Images moving the reference through a line commute with every vector when summed with coefficients fixed by
the line** (Lemma 13.19). -/
theorem imageSum_comm_of_line {X : Type} [Fintype X] {h : X → Fin k → ℂ} {l : Matrix (X × Fin k) (Fin k × X) ℂ}
    (hp : ImagesPass m h l) (v : X → ℂ)
    (hF : ∀ (u : Fin k) (x' : X) (w' : Fin k), ∑ x, v x * lᴴ (u, x') (x, w') = if u = w' then v x' else 0)
    (W : Fin k → ℂ) :
    vecProd m (∑ x, v x • h x) W = vecProd m W (∑ x, v x • h x) := by
  funext t
  have hl : ∀ w, leftMulM m (∑ x, v x • h x) t w = ∑ x, v x * leftMulM m (h x) t w := fun w => by
    simp only [leftMulM, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hr : ∀ u, rightMulM m (∑ x, v x • h x) t u = ∑ x, v x * rightMulM m (h x) t u := fun u => by
    simp only [rightMulM, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [vecProd_eq_sum_leftMulM, vecProd_eq_sum_rightMulM]
  simp only [hl, hr, hp.leftMul_apply]
  calc ∑ w, (∑ x, v x * ∑ u, ∑ x', rightMulM m (h x') t u * lᴴ (u, x') (x, w)) * W w
      = ∑ u, ∑ x', rightMulM m (h x') t u * ∑ w, (∑ x, v x * lᴴ (u, x') (x, w)) * W w := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [sum_comm_four]
        exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun w _ =>
          Finset.sum_congr rfl fun x _ => by ring
    _ = ∑ u, ∑ x', rightMulM m (h x') t u * (v x' * W u) := by
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun x' _ => ?_
        simp only [hF, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    _ = ∑ u, (∑ x, v x * rightMulM m (h x) t u) * W u := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun x _ => by ring

end Generic

section Frame

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {C : F.Coords} {k : ℕ}
  (R : C.FrameResolution k) {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **The adjoint passage through the line of a code carries a vector crossing every code as a unit to itself**, for
codes on their whole spaces. -/
theorem lineCompress_vec (hP : ∀ s, (F.code s).P = 1) {s : σ} (v : (F.code s).H → ℂ)
    (hE : FrobCodeFamily.Carrier.Hom (FrobCodeFamily.Carrier.unitC F) (F.lineCarrier s) (vecCol v))
    (u : Fin k) (x' : (F.code s).H) (w' : Fin k) :
    ∑ x, v x * (R.lineCompress s)ᴴ (u, x') (x, w') = if u = w' then v x' else 0 := by
  set wv : Matrix (F.code s).H Unit ℂ := vecCol v with hwv
  set c := R.carrierPass (F.lineCarrier s) with hc
  set D := (unitCarrierPassage (H := Fin k))ᴴ with hD
  have hd : c * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ wv) = (wv ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * D := by
    ext ⟨y', r⟩ ⟨r', ⟨⟩⟩
    have e := R.carrierPass_sum_of_hom hE y' r r' ()
    rw [R.carrierPass_unitC] at e
    rw [Matrix.mul_apply, Fintype.sum_prod_type,
      Finset.sum_eq_single r' (fun r'' _ hr => Finset.sum_eq_zero fun w _ => by
        simp [Matrix.kroneckerMap_apply, hr]) (by simp)]
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul]
    rw [← hc] at e
    rw [e, Matrix.mul_apply, Fintype.sum_prod_type]
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply, hD, unitCarrierPassage, eq_comm]
  have hcu := R.carrierPass_unitary (F.lineCarrier s)
  have hDu : D * Dᴴ = 1 := by
    rw [hD, Matrix.conjTranspose_conjTranspose]
    exact (unitCarrierPassage_unitary (X := Fin k)).1
  have hadj : cᴴ * (wv ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) = ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ wv) * Dᴴ := by
    calc cᴴ * (wv ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ))
        = cᴴ * (wv ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * (D * Dᴴ) := by rw [hDu, Matrix.mul_one]
      _ = cᴴ * (c * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ wv)) * Dᴴ := by
          rw [hd]
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [← Matrix.mul_assoc, hcu.1, Matrix.one_mul]
  have hcs : cᴴ = (R.lineCompress s)ᴴ := by rw [hc, lineCompress_eq_carrierPass_of_full R hP s]
  have eL : (cᴴ * (wv ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ))) (u, x') ((), w') =
      ∑ y, cᴴ (u, x') (y, w') * wv y () := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_eq_single w' (fun r _ hr => by simp [Matrix.kroneckerMap_apply, hr]) (by simp)]
    simp [Matrix.kroneckerMap_apply]
  have eR : (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ wv) * Dᴴ) (u, x') ((), w') =
      wv x' () * if u = w' then 1 else 0 := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single u (fun r _ hr => by simp [Matrix.kroneckerMap_apply, Ne.symm hr]) (by simp)]
    simp [Matrix.kroneckerMap_apply, hD, unitCarrierPassage, Matrix.one_apply, eq_comm]
  have lhs : ∑ x, v x * (R.lineCompress s)ᴴ (u, x') (x, w') = ∑ y, (R.lineCompress s)ᴴ (u, x') (y, w') * wv y () :=
    Finset.sum_congr rfl fun x _ => mul_comm _ _
  rw [lhs, ← hcs, ← eL, hadj, eR, hwv]
  by_cases h : u = w' <;> simp [h]

/-- **The image at a slot of a vector crossing every code as a unit is central in the regular
frame** (Lemmas 15.17 and 13.19), for codes on their whole spaces. -/
theorem codeImage_central (hP : ∀ s, (F.code s).P = 1) {s : σ} (i : Fin (Fintype.card (C.X s)))
    (v : (F.code s).H → ℂ)
    (hE : FrobCodeFamily.Carrier.Hom (FrobCodeFamily.Carrier.unitC F) (F.lineCarrier s) (vecCol v)) :
    leftMulM R.toSlotFrame.mul (codeImage R s i v) = rightMulM R.toSlotFrame.mul (codeImage R s i v) :=
  leftMulM_eq_rightMulM_of_comm _ fun W =>
    imageSum_comm_of_line R.toSlotFrame.mul (copyImage_imagesPass R s i) v (lineCompress_vec R hP v hE) W

/-- **The image of a vector passing a carrier as a unit passes the carrier as a unit** (Lemma 13.19). -/
theorem carrierPass_codeImage (V : F.Carrier Y) {s : σ} (i : Fin (Fintype.card (C.X s))) (v : (F.code s).H → ℂ)
    (hV : MatrixPassNatural (unitCarrierPassage (H := Y)) (V.pass s) (vecCol v)) :
    MatrixPassNatural (unitCarrierPassage (H := Y)) (R.carrierPass V) (vecCol (codeImage R s i v)) := by
  have n1 : MatrixPassNatural (V.pass s) (R.carrierPass V)
      (Matrix.of fun t (x : (F.code s).H) => R.copyImage s i x t) := R.carrierPass_copyImage V s i
  have h := n1.mul hV
  have e : (Matrix.of fun t (x : (F.code s).H) => R.copyImage s i x t) * vecCol v = vecCol (codeImage R s i v) := by
    ext t ⟨⟩
    simp only [Matrix.mul_apply, Matrix.of_apply, codeImage, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rwa [e] at h

/-- **The image of a vector passing a carrier as a unit passes the carrier by left multiplication.** -/
theorem carrierPass_leftMulM_codeImage (V : F.Carrier Y) {s : σ} (i : Fin (Fintype.card (C.X s)))
    (v : (F.code s).H → ℂ) (hV : MatrixPassNatural (unitCarrierPassage (H := Y)) (V.pass s) (vecCol v)) :
    MatrixPassNatural (R.carrierPass V) (R.carrierPass V) (leftMulM (C.compMul R.ι) (codeImage R s i v)) :=
  leftMulM_passNatural_of_unit (R.carrierPass_natural_mul V) (carrierPass_codeImage R V i v hV)

end Frame

end SymPlGH.Evaluation.Odd.Record
