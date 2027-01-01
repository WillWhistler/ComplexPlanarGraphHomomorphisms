module

public import SymPlGH.Problem.Native.NativeBankCodeRange

/-!
# Place the mixed-source passage on the original bank label

The bank projector is the actual inclusion and return for this
supported cut. Both source passage scales and the original
spectator scales are retained.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator Matrix
open scoped Matrix

variable {l r b : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I C : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype C] [DecidableEq C] [Nonempty C]
  {side : Bool} {colour : I ↪ Fin l ⊕ Fin r} {emb : P.field.K →+* ℂ}
  {Q : NativeUniformCodeModel R side colour emb}
  {word : Fin b → Bool} {J : Matrix (Fin b → Fin l ⊕ Fin r) C ℂ}

/-- The original code identity on this chart is the projector of
its occupied packet. The normalization is already paid by the
code projector. -/
def NativeProbePlacement.occupiedCut (A : NativeProbePlacement R colour emb side word J) :
    NativePacketCut R emb word 0 C where
  chart := J
  isometry := A.chartIso
  gauge := 1
  projector := A.identity
  projectorScale := Units.mk0 _ A.identityLive
  projectorRead := A.identityRead

namespace NativeBankShoreData

variable (B : NativeBankShoreData Q) (x : B.Label)
  (A D : NativeProbePlacement R colour emb side word J)

local notation "H" => physicalPinChart (physicalChannelNumbering colour)
local notation "V" => Q.carriedAtomProbeChart x.selected.representative B.root
local notation "K" => B.labelPacketCut x

/-- The exact originally marked crossing uses both source
placements and the selected bank's own occupied projector. -/
theorem exists_label_mixedSourceProbe :
    let pass := restrictProbePassage V (mixedProbePassage A.passage D.passage)
    CheckerboardBlockProjections pass ∧
    ∃ G : (A.occupiedCut.tensor K).PaidMap ((K).tensor A.occupiedCut) pass,
      (G.scale : P.field.K) =
        (((K).projectorScale : P.field.K) * A.identityScale) *
          (((B.control.wireScale : P.field.K)^2 * A.placementScale * D.placementScale) *
            (A.identityScale * ((K).projectorScale : P.field.K))) := by
  intro pass
  have chart : (K).chart = H * V := B.labelPacketCut_chart x
  have inRead : (K).projector.table.map emb = emb ((K).projectorScale : P.field.K) •
      (H * V * (K).chartᴴ) := by rw [← chart]; exact (K).projectorRead
  have outRead : (K).projector.table.map emb = emb ((K).projectorScale : P.field.K) •
      ((K).chart * Vᴴ * Hᴴ) := by
    rw [(K).projectorRead, Matrix.mul_assoc, ← Matrix.conjTranspose_mul, ← chart]
  obtain ⟨live,laws,G,readG⟩ := A.exists_nativeMixedLetterProbe D B.control.complete B.control.wire
    B.control.wireScale B.control.wireScale.ne_zero B.control.readWire
    V (Q.carriedAtomProbeChart_isometry _ x.selected.iso x.selected.coiso B.root)
    (K).chart (K).projector (K).projector (K).projectorScale (K).projectorScale
    (K).projectorScale.ne_zero (K).projectorScale.ne_zero inRead outRead (B.label_mixedSourceProbe_keeps x A D)
  let s := Units.mk0 _ live
  have pay : (A.occupiedCut.tensor K).multiplier ((K).tensor A.occupiedCut) s = emb (s : P.field.K) := by
    change emb (s : P.field.K) * ↑(((K).gauge * 1) / (1 * (K).gauge)) = _
    simp
  exact ⟨laws,⟨⟨G,s,by rw [pay]; exact readG⟩,rfl⟩⟩

end NativeBankShoreData
end SymPlGH.TwoSorted
