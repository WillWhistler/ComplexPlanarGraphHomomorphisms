module

public import SymPlGH.Problem.Native.NativeChannelChoiProjection

/-!
# From a placed Choi matrix to its native channel

The quarter-turn has a literal planar inverse formed by three
further turns. Rechecking the physical host chart keeps the
same exact coefficient-field multiplier.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH
open SymPlGH.ChannelProjection (entries)
open scoped Matrix Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I : Type} [Fintype I] [DecidableEq I] {side : Bool}
  (colour : I ↪ (Fin l ⊕ Fin r)) (embed : P.field.K →+* ℂ)

local notation "hostWord" => MarkedRectangularOperator.neutralChannelWord side
local notation "pins" => physicalChannelNumbering colour

/-- A host chart with identity read on the physical numbering
keeps that entire square submatrix, including its scalar. -/
theorem supportedHostTable_to_physicalRead
    (G : MarkedRectangularOperator R hostWord hostWord (fun _ => 0) (fun _ => 0))
    (K : Matrix (Fin 2 → Fin l ⊕ Fin r) (I×I) ℂ)
    (onPins : K.submatrix pins id = 1)
    (T : Matrix (I×I) (I×I) ℂ) (s : P.field.K)
    (read : G.table.map embed = embed s • (K*T*Kᴴ)) :
    (G.table.submatrix pins pins).map embed = embed s • T := by
  have selected : (K*T*Kᴴ).submatrix pins pins = (K.submatrix pins id) * T * (K.submatrix pins id)ᴴ := by
    rw [Matrix.conjTranspose_submatrix]
    change _ = K.submatrix pins (Equiv.refl (I×I)) * T.submatrix (Equiv.refl (I×I)) (Equiv.refl (I×I)) *
      Kᴴ.submatrix (Equiv.refl (I×I)) pins
    rw [Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv]
  have h := congrArg (fun M : Matrix (Fin 2 → Fin l ⊕ Fin r) (Fin 2 → Fin l ⊕ Fin r) ℂ =>
    M.submatrix pins pins) read
  change (G.table.submatrix pins pins).map embed = embed s • ((K*T*Kᴴ).submatrix pins pins) at h
  rwa [selected,onPins,Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one] at h

omit [Fintype I] [DecidableEq I] in
/-- The inverse planar rotation reads the normalized channel with
its given original field multiplier. -/
theorem exists_nativeChannelPlacement_of_choi
    (G : MarkedRectangularOperator R hostWord hostWord (fun _ => 0) (fun _ => 0))
    (T : Matrix (I×I) (I×I) ℂ) (s : P.field.K)
    (read : (G.table.submatrix pins pins).map embed = embed s • adjacentChoiOperator T) :
    ∃ H : MarkedRectangularOperator R hostWord hostWord (fun _ => 0) (fun _ => 0),
      (H.table.submatrix pins pins).map embed = embed s • T := by
  let G₁ := G.rotateNeutralChannel
  let G₂ := G₁.rotateNeutralChannel
  let G₃ := G₂.rotateNeutralChannel
  have step₁ := neutralPhysicalChannel_rotate_read colour embed G (adjacentChoiOperator T) s read
  have step₂ := neutralPhysicalChannel_rotate_read colour embed G₁ (adjacentChoiOperator (adjacentChoiOperator T)) s step₁
  have step₃ := neutralPhysicalChannel_rotate_read colour embed G₂
    (adjacentChoiOperator (adjacentChoiOperator (adjacentChoiOperator T))) s step₂
  exact ⟨G₃,step₃⟩

namespace NativeAnchoredChannel

/-- Anchors of the normalized channel and the actual calibrated
Choi read suffice to form the native channel certificate. -/
theorem of_nativeChoi {Z : Type} [Fintype Z] (U : Matrix (I×I) Z ℂ) {mass : ℕ} (positive : 0 < mass)
    (identity : normalizedGramChannel U mass *ᵥ entries (1 : Matrix I I ℂ) = entries 1)
    (traceIdentity : (normalizedGramChannel U mass)ᴴ *ᵥ entries (1 : Matrix I I ℂ) = entries 1)
    (uniform : normalizedGramChannel U mass *ᵥ (fun _ => 1) = (fun _ => 1))
    (G : MarkedRectangularOperator R hostWord hostWord (fun _ => 0) (fun _ => 0))
    (s : P.field.K) (live : s ≠ 0)
    (read : (G.table.submatrix pins pins).map embed = embed s • adjacentChoiOperator (normalizedGramChannel U mass)) :
    NativeAnchoredChannel R hostWord pins embed (normalizedGramChannel U mass) := by
  obtain ⟨H,h⟩ := exists_nativeChannelPlacement_of_choi colour embed G _ s read
  exact ⟨⟨H,s,live,h⟩,⟨Z,inferInstance,U,mass,positive,rfl⟩,identity,traceIdentity,uniform⟩

end NativeAnchoredChannel
end SymPlGH.TwoSorted
