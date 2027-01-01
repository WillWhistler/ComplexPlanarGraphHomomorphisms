module

public import SymPlGH.Evaluation.Frames.SlotPointed
public import SymPlGH.Evaluation.Frames.SlotResolutionPassage
public import SymPlGH.Evaluation.Frames.SlotPassage

/-!
# Slot images of a literally passed point pass the reference literally (Lemma 13.19)

See Lemma 13.19 and Theorem 15.11 (the positions commute with the opened algebras whose carriers they pass literally).

A vector `v` is passed literally by a passage `c` when `c (v ⊗ e) = e ⊗ v` for every vector `e` of
the carrier (`PassesLit`). Literal passage is carried along matrices natural for two passages
(`PassesLit.of_passNatural`). If the fused passage of a carrier passes a point `c` literally (every
block at input `c` is the delta of the output), the one-wire cable passes the basis point
(`passesLit_cable_one`), so the slot point `γ_i(c)` passes the cable of the frame
(`passesLit_fusedSlotPoint`, by the naturality of the slot maps `slotMap_passNatural` for the fused
code), and its compressed image passes the reference of a slot resolution
(`SlotResolution.passesLit_compSlotImage`); a point passed literally by its code's passage is passed literally
by the fused passage (`fusedPass_literal_of_code`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames.CodeFamily

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

section Lit

variable {Y U : Type} [Fintype Y] [DecidableEq Y] [Fintype U] [DecidableEq U]

/-- **A vector passed literally** by a passage: `c (v ⊗ e) = e ⊗ v` for every vector `e`. -/
def PassesLit (c : Matrix (Y × U) (U × Y) ℂ) (v : Matrix U Unit ℂ) : Prop :=
  ∀ e : Matrix Y Unit ℂ, c * (v ⊗ₖ e) = e ⊗ₖ v

/-- **Literal passage is carried along natural matrices.** -/
theorem PassesLit.of_passNatural {V : Type} [Fintype V] [DecidableEq V]
    {src : Matrix (Y × U) (U × Y) ℂ} {tgt : Matrix (Y × V) (V × Y) ℂ} {M : Matrix V U ℂ}
    (nat : MatrixPassNatural src tgt M) {v : Matrix U Unit ℂ} (h : PassesLit src v) :
    PassesLit tgt (M * v) := by
  intro e
  have hv : (M * v) ⊗ₖ e = (M ⊗ₖ (1 : Matrix Y Y ℂ)) * (v ⊗ₖ e) := by
    rw [← mul_kronecker_mul, Matrix.one_mul]
  have he : e ⊗ₖ (M * v) = ((1 : Matrix Y Y ℂ) ⊗ₖ M) * (e ⊗ₖ v) := by
    rw [← mul_kronecker_mul, Matrix.one_mul]
  rw [hv, ← Matrix.mul_assoc, nat, Matrix.mul_assoc, h e, he]

end Lit

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ)
  {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y)

/-- **The one-wire cable passes a literally passed point.** -/
theorem passesLit_cable_one (c : F.Pt)
    (hc : ∀ b, passageBlock (F.fusedPass P) b c = if b = c then 1 else 0) :
    PassesLit (orderedCablePassage (F.fusedPass P) 1) (oneWireBasisPoint (fun _ : Fin 1 => c)) := by
  intro e
  have hentry : ∀ (y : Y) (x x' : Fin 1 → F.Pt) (z : Y),
      orderedCablePassage (F.fusedPass P) 1 (y, x) (x', z) = F.fusedPass P (y, x 0) (x' 0, z) := by
    intro y x x' z
    simp [orderedCablePassage, passageBlock]
  ext ⟨y, x⟩ ⟨u₁, u₂⟩
  have hblock : ∀ z, F.fusedPass P (y, x 0) (c, z) = if x 0 = c then (1 : Matrix Y Y ℂ) y z else 0 := by
    intro z
    have := congrFun (congrFun (hc (x 0)) y) z
    simp only [passageBlock] at this
    rw [this]
    split_ifs <;> rfl
  have hx : (x = fun _ : Fin 1 => c) ↔ x 0 = c := by
    constructor
    · intro h; rw [h]
    · intro h; funext i; rw [Fin.fin_one_eq_zero i, h]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, oneWireBasisPoint,
    Matrix.of_apply, hentry, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (fun _ : Fin 1 => c) (fun b _ hb => by simp [hb]) (by simp)]
  simp only [ite_true, hblock]
  by_cases h0 : x 0 = c
  · simp [hx.2 h0, Matrix.one_apply]
  · have : ¬ (x = fun _ : Fin 1 => c) := fun h => h0 (hx.1 h)
    simp [h0, this]

/-- **The slot point of a literally passed point passes the fused cable literally.** -/
theorem passesLit_fusedSlotPoint {n : ℕ} (c : F.Pt) (i : Fin (n + 2))
    (hc : ∀ b, passageBlock (F.fusedPass P) b c = if b = c then 1 else 0) :
    PassesLit (F.fusedCable P n) (F.fusedSlotPoint (n := n) c i) :=
  PassesLit.of_passNatural (F.fused.slotMap_passNatural () (F.fusedCarrier P) n i)
    (F.passesLit_cable_one P c hc)

/-- **A point passed literally by its code's passage is passed literally by the fused passage.** -/
theorem fusedPass_literal_of_code (s : σ) (x : F.X s)
    (hx : ∀ x', passageBlock (P.pass s) x' x = if x' = x then 1 else 0) :
    ∀ b, passageBlock (F.fusedPass P) b ⟨s, x⟩ = if b = ⟨s, x⟩ then 1 else 0 := by
  rintro ⟨s', x'⟩
  rw [passageBlock_fusedPass]
  by_cases h : s = s'
  · subst h
    rw [carrierBlock_mk, hx x']
    by_cases e : x' = x
    · subst e; simp
    · have : (⟨s, x'⟩ : F.Pt) ≠ ⟨s, x⟩ := fun h' => e (eq_of_heq (Sigma.mk.inj_iff.mp h').2)
      simp [e, this]
  · rw [F.carrierBlock_ne P (a := ⟨s', x'⟩) (b := ⟨s, x⟩) h]
    have : (⟨s', x'⟩ : F.Pt) ≠ ⟨s, x⟩ := fun h' => h (Sigma.mk.inj_iff.mp h').1.symm
    simp [this]

variable {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ} (R : F.SlotResolution sort k)

/-- **The compressed slot image of a literally passed point passes the reference literally**
(Lemma 13.19, opened points). -/
theorem SlotResolution.passesLit_compSlotImage (c : F.Pt) (i : Fin (n + 2))
    (hc : ∀ b, passageBlock (F.fusedPass P) b c = if b = c then 1 else 0) :
    PassesLit (F.compPass P sort R.ι) (F.compSlotImage sort R c i) := by
  intro e
  have hf := F.passesLit_fusedSlotPoint P c i (n := n) hc e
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
    _ = e ⊗ₖ (R.ιᴴ * ((F.sectorMat sort)ᴴ * F.fusedSlotPoint c i)) := by
        rw [hf]
        simp only [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
        rw [Matrix.mul_assoc R.ιᴴ, sectorMat_adj_sort, Matrix.mul_assoc]

end SymPlGH.Evaluation.Frames.CodeFamily
