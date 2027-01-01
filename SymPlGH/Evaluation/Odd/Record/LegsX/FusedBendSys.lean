module

public import SymPlGH.Evaluation.Odd.Record.LegsX.FusedMates

/-!
# The bends of the fused charged datum with any reader system

See Section 15.

The snake identities and the standard and pivotal bends of the fused datum do not involve its readers. At the fused
datum with any reader system on the fused pairs (`ResolvedChargedData.fusedSys`) the bend datum has the snake
identities, standard bends and pivotal bends of the fused datum with the readers of the slots.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Evaluation.Frames SymPlGH.TwoSorted RecordDatum

namespace ResolvedChargedData

variable {qP : ℕ} {P : Presentation qP qP} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ} {k : ℕ} {Fr : ResolvedFrame (SlotPerm slots) k}
  {Lt : ResolvedLetters Fr (2 * period) (fun _ => qP)} {letterSort : Fin (2 * period) → σ}
  {lrd : (a : Fin (2 * period)) → Fin (slots (letterSort a)) → Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  (X : ResolvedChargedData D period Fr Lt letterSort lrd) (srt : Fin 2 → X.base.sorts)
  (rs : (k : Fin 2) → ReaderSystem X.base.slots (srt k))
  (reader : ∀ k, Fin (rs k).n →
    Matrix (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf k))
      (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf k)) X.L.K)

/-- The zero readers at the slots of the sorts of the fused pairs. -/
abbrev zeroReader : ∀ k, Fin (X.base.slots (srt k)) →
    Matrix (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf k))
      (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf k)) X.L.K := fun _ _ => 0

/-- The snake identities of the fused datum with a reader system and the rotations. -/
theorem fusedBend_snakeSys :
    ((X.fusedSys srt rs reader).bendDatum (X.fused_dual_dualSys srt rs reader)).Snake :=
  bendDatum_snake _ _ (X.fused_snakeSys srt rs reader)

/-- **The standard bends of the fused datum with a reader system and the rotations** (Section 15): its cups and caps
are those of the fused datum with the readers of the slots. -/
theorem fusedBend_standardBendsSys :
    ((X.fusedSys srt rs reader).bendDatum (X.fused_dual_dualSys srt rs reader)).StandardBends :=
  X.fusedBend_standardBends srt (X.zeroReader srt)

/-- **The pivotal bends of the fused datum with a reader system and the rotations**: its cups, caps and duals are
those of the fused datum with the readers of the slots. -/
theorem fusedBend_pivotalBends'Sys :
    ((X.fusedSys srt rs reader).bendDatum (X.fused_dual_dualSys srt rs reader)).PivotalBends' :=
  X.fusedBend_pivotalBends' srt (X.zeroReader srt)

end ResolvedChargedData

end SymPlGH.Evaluation.Odd.Record
