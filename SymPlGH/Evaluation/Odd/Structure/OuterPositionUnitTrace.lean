module

public import SymPlGH.Evaluation.Odd.Fine.OpenedPositionCentral
public import SymPlGH.Evaluation.Odd.Structure.OuterPositionTrace

/-!
# The trace of a position on a carrier passed by unit blocks (Lemma 15.16)

Lemma 15.16 (the dimension count of `F(Z_R) = Σ_j E_(z^R_j)`).

* `OuterOpening.trace_position_unitBlock`: if the code of a point `x` carrying the point flips passes
  the carrier `P` by the blocks `B_(b x) = δ_(b x) 1`, the position `z = γ_i(x)` has
  `Tr_(F(P))(l(z) r(z)) = |Y| τ(z)`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains
open scoped Kronecker

namespace OuterOpening

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} (O : OuterOpening F) {Y : Type} [Fintype Y]
  [DecidableEq Y]
  (P : F.Carrier Y) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ} (hV : CornerData O.res.refAlg V)
  (hp : V * Vᴴ ∈ O.res.refAlg)
  (pass : PassesCarrier (F.compMulOf O.sort O.res.ι) O.res.unitCol (F.compPass P O.sort O.res.ι)
    (V * Vᴴ))

/-- **The trace of a position on a carrier passed by unit blocks**: `Tr(l(z) r(z)) = |Y| τ(z)`. -/
theorem trace_position_unitBlock {s : σ} {x : F.X s} (flips : F.PointFlips s x)
    (i : Fin (O.n + 2)) (hB : ∀ b, passageBlock (P.pass s) b x = if b = x then 1 else 0)
    (hidem : (⟨cornerHom hV (O.position x i), O.position x i, rfl⟩ : cornerAlg hV) *
      ⟨cornerHom hV (O.position x i), O.position x i, rfl⟩ =
      ⟨cornerHom hV (O.position x i), O.position x i, rfl⟩) :
    ((carrierData O.res P hV hp pass).letter.bim.left
        (⟨cornerHom hV (O.position x i), O.position x i, rfl⟩ : cornerAlg hV) *
      (carrierData O.res P hV hp pass).letter.bim.right
        (op (⟨cornerHom hV (O.position x i), O.position x i, rfl⟩ : cornerAlg hV))).trace =
      (Fintype.card Y : ℂ) *
        (cornerRefFrobenius hV).τ ⟨cornerHom hV (O.position x i), O.position x i, rfl⟩ := by
  set zc : cornerAlg hV := ⟨cornerHom hV (O.position x i), O.position x i, rfl⟩
  set z := F.compSlotImage O.sort O.res ⟨s, x⟩ i
  have hz : ∀ e : Matrix Y Unit ℂ, F.compPass P O.sort O.res.ι * (z ⊗ₖ e) =
      ∑ _b : Unit, ((1 : Matrix Y Y ℂ) * e) ⊗ₖ z := by
    intro e
    rw [SlotResolution.compPass_compSlotImage_code F P O.res s x i e, Finset.sum_eq_single x]
    · simp [hB, z]
    · intro b _ hb
      simp [hB b, hb]
    · simp
  have central : ∀ _b : Unit, frobeniusLeftAction O.mul z = frobeniusRightAction O.mul z := by
    intro _
    exact O.res.compSlotImage_central (F.card_pt_of_full O.sort O.full) flips i
  have h := OpenedCarrierData.trace_left_right_central (carrierData O.res P hV hp pass) hz central zc rfl zc
  rw [h, Fintype.sum_unique]
  erw [Matrix.trace_one]
  rw [cornerTau_eq_trace (laws := O.res.specialDaggerFrobenius) (hp := hp)]
  congr 1
  have hL : frobeniusLeftAction O.mul z ∈ O.res.refAlg := (O.position x i).2
  set Pm : Matrix (Fin O.k) (Fin O.k) ℂ := (↑(Supported.pre zc) : Matrix (Fin O.k) (Fin O.k) ℂ)
  set Lz : Matrix (Fin O.k) (Fin O.k) ℂ := frobeniusLeftAction O.mul z
  have hpre : Vᴴ * Pm * V = Vᴴ * Lz * V := by
    have e := Supported.pre_spec zc
    rw [cornerHom_apply] at e
    exact e
  have hc : V * Vᴴ * Lz = Lz * (V * Vᴴ) := hV.central _ hL
  have step : Vᴴ * (Lz * Pm) * V = (Vᴴ * Lz * V) * (Vᴴ * Pm * V) := by
    calc Vᴴ * (Lz * Pm) * V = (Vᴴ * V) * Vᴴ * Lz * Pm * V := by
          rw [hV.iso, Matrix.one_mul]; simp only [Matrix.mul_assoc]
      _ = Vᴴ * (V * Vᴴ * Lz) * Pm * V := by simp only [Matrix.mul_assoc]
      _ = (Vᴴ * Lz * V) * (Vᴴ * Pm * V) := by rw [hc]; simp only [Matrix.mul_assoc]
  first | rw [step, hpre] | (rw [step]; dsimp only; rw [hpre])
  change (((zc * zc : cornerAlg hV)) : Matrix (Fin r) (Fin r) ℂ).trace = _
  rw [hidem]

end OuterOpening

end SymPlGH.Evaluation.Odd
