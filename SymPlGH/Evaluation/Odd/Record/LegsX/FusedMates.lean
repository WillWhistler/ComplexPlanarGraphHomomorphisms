module

public import SymPlGH.Evaluation.Odd.Record.MateMate
public import SymPlGH.Evaluation.Odd.Record.LegsX.FusedWirePivot
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedPlacement

/-!
# The pivotal bends and the involution of the mates at the fused charged datum

Lemma 15.17 (the fused letter of a shore is the wire word `V^v V`), Section 15
(the genuine dual readers), Lemma 15.17 (the mate of a reader is obtained by bending through the
cup of the pair), Lemma 15.17 (the physical bends are standard).

The fused letter of the shore `s` is its own dual, and its cup and cap are the nested cup and cap of the wire word
`V^v V` (`fusedShore_cup`, `fusedShore_cap`). The charged bends are the coordinate pairings, so the cap of `V` is the
conjugate of the cup of `V^v` and the cap of `V^v` the conjugate of the cup of `V`
(`chargedResolvedWire_cap_pivot`, `chargedResolvedWire_capDual_pivot`); the nested cap of the wire word is therefore the
conjugate of its nested cup, entry by entry, and the fused datum has pivotal bends
(`ResolvedChargedData.fused_pivotalBends'`), as has the fused datum with the rotations
(`ResolvedChargedData.fusedBend_pivotalBends'`), whose cups and caps are those of the fused datum.
With its snake identities and standard bends, the genuine dual of the genuine dual of the reader of a slot is the
reader there (`ResolvedChargedData.fusedBend_mateLetter_mateLetter_oreader`). On a slot resolution of a code family
(`ChargedInputData`) these are the statements at the data on its resolved frame.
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
  (reader : ∀ k, Fin (X.base.slots (srt k)) →
    Matrix (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf k))
      (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf k)) X.L.K)

open ChargedInputData (shoreIdx shoreIdx_eq_one)

/-- **The fused charged datum has pivotal bends** (Lemma 15.17): every fused letter is its own dual and its
cap is the adjoint of its cup, the nested cap of the wire word `V^v V` being the conjugate of its nested cup. -/
theorem fused_pivotalBends' : (X.fused srt reader).PivotalBends' := by
  refine ⟨X.fused_dual_dual srt reader, fun a => heq_of_eq ?_⟩
  have ha : ∀ b : Fin 2, shoreIdx (decide (b = 1)) = b := by decide
  obtain ⟨s, rfl⟩ : ∃ s, shoreIdx s = a := ⟨_, ha a⟩
  ext u ⟨p₁, p₂, ⟨⟩⟩
  cases u
  have hc := X.fusedShore_cap srt reader s p₂ p₁
  have hu := X.fusedShore_cup srt reader s p₁ p₂
  show (X.fused srt reader).cap (shoreIdx s) () (p₁, (p₂, ())) =
    (X.fused srt reader).conj ((X.fused srt reader).cup (shoreIdx s) (p₁, (p₂, ())) ())
  rw [hc, hu]
  generalize X.fusedShoreEquiv srt reader s (p₁, ()) = x
  generalize X.fusedShoreEquiv srt reader s (p₂, ()) = y
  obtain ⟨x1, x2, ⟨⟩⟩ := x
  obtain ⟨y1, y2, ⟨⟩⟩ := y
  have h1 : (X.fusedWire srt reader s).cap () (x1, (y2, ())) =
      (X.fused srt reader).conj ((X.fusedWire srt reader s).cupDual (x1, (y2, ())) ()) :=
    chargedResolvedWire_cap_pivot period (recordPresentation D X.ι) (recordPalette D period X.ι)
      X.fields X.block X.invRoot X.seed letterSort Fr Lt lrd X.h X.e X.L X.f X.conj X.hf s x1 y2
  have h2 : (X.fusedWire srt reader s).capDual () (x2, (y1, ())) =
      (X.fused srt reader).conj ((X.fusedWire srt reader s).cup (x2, (y1, ())) ()) :=
    chargedResolvedWire_capDual_pivot period (recordPresentation D X.ι) (recordPalette D period X.ι)
      X.fields X.block X.invRoot X.seed letterSort Fr Lt lrd X.h X.e X.L X.f X.conj X.hf s x2 y1
  show (1 : Matrix Unit Unit X.L.K) () () * (X.fusedWire srt reader s).cap () (x1, (y2, ())) *
      (X.fusedWire srt reader s).capDual () (x2, (y1, ())) =
    (X.fused srt reader).conj ((X.fusedWire srt reader s).cupDual (x1, (y2, ())) () *
      ((X.fusedWire srt reader s).cup (x2, (y1, ())) () * (1 : Matrix Unit Unit X.L.K) () ()))
  rw [h1, h2, Matrix.one_apply_eq, map_mul, map_mul, map_one]
  ring

/-- **The fused charged datum with the rotations has pivotal bends**: its cups, caps and duals are those of the fused
datum. -/
theorem fusedBend_pivotalBends' :
    ((X.fused srt reader).bendDatum (X.fused_dual_dual srt reader)).PivotalBends' :=
  X.fused_pivotalBends' srt reader

/-- The snake identities of the fused charged datum with the rotations. -/
theorem fusedBend_snake : ((X.fused srt reader).bendDatum (X.fused_dual_dual srt reader)).Snake :=
  bendDatum_snake _ _ (X.fused_snake srt reader)

/-- The standard bends of the fused charged datum with the rotations (Section 15). -/
theorem fusedBend_standardBends :
    ((X.fused srt reader).bendDatum (X.fused_dual_dual srt reader)).StandardBends :=
  bendDatum_standardBends _ _ (X.fused_standardBends srt reader)

end ResolvedChargedData

namespace ChargedInputData

variable {qP : ℕ} {P : Presentation qP qP} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} {R : F.SlotResolution sort k} {V W : ℕ → F.Carrier (Fin qP)} {letterSort : Fin (2 * period) → σ}
  {rd : ∀ a, F.Reader (chargedCarrier period V W a) (letterSort a)}
  (X : ChargedInputData D period R V W letterSort rd) (srt : Fin 2 → X.base.sorts)
  (reader : ∀ k, Fin (X.base.slots (srt k)) →
    Matrix (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf k))
      (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf k)) X.L.K)

/-- **The fused charged datum has pivotal bends** (Lemma 15.17): every fused letter is its own dual and its
cap is the adjoint of its cup, the nested cap of the wire word `V^v V` being the conjugate of its nested cup. -/
theorem fused_pivotalBends' : (X.fused srt reader).PivotalBends' :=
  X.toResolved.fused_pivotalBends' srt reader

/-- **The fused charged datum with the rotations has pivotal bends**: its cups, caps and duals are those of the fused
datum. -/
theorem fusedBend_pivotalBends' :
    ((X.fused srt reader).bendDatum (X.fused_dual_dual srt reader)).PivotalBends' :=
  X.toResolved.fusedBend_pivotalBends' srt reader

/-- The snake identities of the fused charged datum with the rotations. -/
theorem fusedBend_snake : ((X.fused srt reader).bendDatum (X.fused_dual_dual srt reader)).Snake :=
  X.toResolved.fusedBend_snake srt reader

/-- The standard bends of the fused charged datum with the rotations (Section 15). -/
theorem fusedBend_standardBends :
    ((X.fused srt reader).bendDatum (X.fused_dual_dual srt reader)).StandardBends :=
  X.toResolved.fusedBend_standardBends srt reader

end ChargedInputData

end SymPlGH.Evaluation.Odd.Record
