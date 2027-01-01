module

public import SymPlGH.Evaluation.Odd.Record.LegsX.FusedWireCoords
public import SymPlGH.Evaluation.Odd.Record.Support.SupportPassagesNeutral

@[expose] public section

attribute [local simp] Function.swap

/-!
# The pivotal bends of the wire letters at the fused charged datum

Lemma 15.17 (the wire `V` and its dual `V^v`).

The cups and caps of the charged datum are the coordinate pairings `[y = x]` (genuine bends;
`chargedResolvedLift_cup_genuine`, `chargedResolvedLift_cap_genuine` on a resolved frame, and `chargedLift_cup_genuine`,
`chargedLift_cap_genuine` on a slot resolution). For the wire letters read off a letter and its dual of a datum with
genuine bends, the cap of `V` is the conjugate of the cup of `V^v` and the cap of `V^v` the conjugate of the cup of `V`
(`letterWire_cap_pivot`, `letterWire_capDual_pivot`). The fused wire keeps the cups and caps of the charged wire, so
its opened bends are pivotal: `(cup_{V^v})^† = cap_V` and `(cup_V)^† = cap_{V^v}`
(`ResolvedChargedData.fusedWire_pivotD`, `fusedWire_pivotV`), the inputs of the support passages of a neutral range
(`NeutralWirePassages.support`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L) (x : Fin R.letters)
  (hdim : R.letterDim (R.dual x) = R.letterDim x) (hdd : R.dual (R.dual x) = x)
  (hg : ∀ a, R.letterDim (R.dual a) = R.letterDim a)
  (hcup : ∀ a (x : Fin (R.letterDim a)) (y : Fin (R.letterDim (R.dual a))),
    R.cup a (x, (y, ())) () = if Fin.cast (hg a) y = x then 1 else 0)
  (hcap : ∀ a (y : Fin (R.letterDim (R.dual a))) (x : Fin (R.letterDim a)),
    R.cap a () (y, (x, ())) = if Fin.cast (hg a) y = x then 1 else 0)
include hcup hcap

/-- **The cap of `V` is the conjugate of the cup of `V^v`** for the wire letters read off a letter of a datum with
genuine bends. -/
theorem letterWire_cap_pivot (y z : Fin (R.letterDim x)) :
    (R.letterWire x hdim hdd).cap () (y, (z, ())) = R.conj ((R.letterWire x hdim hdd).cupDual (y, (z, ())) ()) := by
  change R.cap x () (R.dualCast x hdim y, (z, ())) =
    R.conj (R.cup (R.dual x) (R.dualCast x hdim y, (R.ddCast x hdd z, ())) ())
  rw [hcap, hcup]
  have e : (Fin.cast (hg (R.dual x)) (R.ddCast x hdd z) = R.dualCast x hdim y) ↔
      (Fin.cast (hg x) (R.dualCast x hdim y) = z) := by
    simp only [Fin.ext_iff, Fin.val_cast, dualCast, ddCast, finCongr_apply]
    exact eq_comm
  simp only [e]
  split_ifs <;> simp

/-- **The cap of `V^v` is the conjugate of the cup of `V`** for the wire letters read off a letter of a datum with
genuine bends. -/
theorem letterWire_capDual_pivot (z y : Fin (R.letterDim x)) :
    (R.letterWire x hdim hdd).capDual () (z, (y, ())) = R.conj ((R.letterWire x hdim hdd).cup (z, (y, ())) ()) := by
  change R.cap (R.dual x) () (R.ddCast x hdd z, (R.dualCast x hdim y, ())) =
    R.conj (R.cup x (z, (R.dualCast x hdim y, ())) ())
  rw [hcap, hcup]
  have e : (Fin.cast (hg x) (R.dualCast x hdim y) = z) ↔
      (Fin.cast (hg (R.dual x)) (R.ddCast x hdd z) = R.dualCast x hdim y) := by
    simp only [Fin.ext_iff, Fin.val_cast, dualCast, ddCast, finCongr_apply]
    exact eq_comm
  simp only [e]
  split_ifs <;> simp

end RecordDatum

section ResolvedLift

variable (N : ℕ) [NeZero N] {q : ℕ} (Pr : Presentation q q) (Res : ResiduePalette Pr)
variable {σ : Type} [Fintype σ] [DecidableEq σ] {k : ℕ}
  (fields : ∀ s, Fin (shoreFields Pr s).length → Fin q → ℂ) (block : Bool → Fin q → Fin q → ℂ)
  (invRoot : ℂ) (seed : Bool → Fin q → ℂ) (letterSort : Fin (2 * N) → σ)
  {slots : σ → ℕ} (Fr : ResolvedFrame (SlotPerm slots) k) (Lt : ResolvedLetters Fr (2 * N) (fun _ => q))
  (reader : (a : Fin (2 * N)) → Fin (slots (letterSort a)) → Matrix (Fin k × Fin q) (Fin k × Fin q) ℂ)
  (h e : Fin k → ℂ) (L : ExactFieldPresentation) (f : ℂ → L.K) (conj : L.K →+* L.K)
  (hf : ∀ z ∈ (chargedResolvedData N Pr Res fields block invRoot seed letterSort Fr Lt reader h e).entries,
    L.complexEmbedding (f z) = z)
include hf

/-- **The cap of `V` is the conjugate of the cup of `V^v`** for the charged wire on a resolved frame. -/
theorem chargedResolvedWire_cap_pivot (s : Bool)
    (y z : Fin (chargedResolvedWire N Pr Res fields block invRoot seed letterSort Fr Lt reader h e L f conj s).dim) :
    (chargedResolvedWire N Pr Res fields block invRoot seed letterSort Fr Lt reader h e L f conj s).cap ()
        (y, (z, ())) =
      ((chargedResolvedData N Pr Res fields block invRoot seed letterSort Fr Lt reader h e).lift L f conj).conj
        ((chargedResolvedWire N Pr Res fields block invRoot seed letterSort Fr Lt reader h e L f conj s).cupDual
          (y, (z, ())) ()) :=
  RecordDatum.letterWire_cap_pivot _ _ rfl
    (chargedResolvedLift_dual_dual N Pr Res fields block invRoot seed letterSort Fr Lt reader h e L f conj _)
    (fun _ => rfl)
    (chargedResolvedLift_cup_genuine N Pr Res fields block invRoot seed letterSort Fr Lt reader h e L f conj hf)
    (chargedResolvedLift_cap_genuine N Pr Res fields block invRoot seed letterSort Fr Lt reader h e L f conj hf) y z

/-- **The cap of `V^v` is the conjugate of the cup of `V`** for the charged wire on a resolved frame. -/
theorem chargedResolvedWire_capDual_pivot (s : Bool)
    (z y : Fin (chargedResolvedWire N Pr Res fields block invRoot seed letterSort Fr Lt reader h e L f conj s).dim) :
    (chargedResolvedWire N Pr Res fields block invRoot seed letterSort Fr Lt reader h e L f conj s).capDual ()
        (z, (y, ())) =
      ((chargedResolvedData N Pr Res fields block invRoot seed letterSort Fr Lt reader h e).lift L f conj).conj
        ((chargedResolvedWire N Pr Res fields block invRoot seed letterSort Fr Lt reader h e L f conj s).cup
          (z, (y, ())) ()) :=
  RecordDatum.letterWire_capDual_pivot _ _ rfl
    (chargedResolvedLift_dual_dual N Pr Res fields block invRoot seed letterSort Fr Lt reader h e L f conj _)
    (fun _ => rfl)
    (chargedResolvedLift_cup_genuine N Pr Res fields block invRoot seed letterSort Fr Lt reader h e L f conj hf)
    (chargedResolvedLift_cap_genuine N Pr Res fields block invRoot seed letterSort Fr Lt reader h e L f conj hf) z y

end ResolvedLift

section Lift

variable (N : ℕ) [NeZero N] {q : ℕ} (Pr : Presentation q q) (Res : ResiduePalette Pr)
variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) (V W : ℕ → F.Carrier (Fin q))
  (fields : ∀ s, Fin (shoreFields Pr s).length → Fin q → ℂ) (block : Bool → Fin q → Fin q → ℂ)
  (invRoot : ℂ) (seed : Bool → Fin q → ℂ) (letterSort : Fin (2 * N) → σ)
  (rd : ∀ a, F.Reader (chargedCarrier N V W a) (letterSort a)) (h e : Fin k → ℂ)
  (L : ExactFieldPresentation) (f : ℂ → L.K) (conj : L.K →+* L.K)
  (hf : ∀ z ∈ (chargedFrameDatum N Pr Res R V W fields block invRoot seed letterSort rd h e).entries,
    L.complexEmbedding (f z) = z)
include hf

end Lift

namespace ResolvedChargedData

open RecordDatum

variable {qP : ℕ} {P : Presentation qP qP} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ} {k : ℕ}
  {Fr : ResolvedFrame (SlotPerm slots) k} {Lt : ResolvedLetters Fr (2 * period) (fun _ => qP)}
  {letterSort : Fin (2 * period) → σ}
  {lrd : (a : Fin (2 * period)) → Fin (slots (letterSort a)) → Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  (X : ResolvedChargedData D period Fr Lt letterSort lrd) (srt : Fin 2 → X.base.sorts)
  (reader : ∀ k, Fin (X.base.slots (srt k)) →
    Matrix (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf k))
      (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf k)) X.L.K)
  (hR : ((X.pairGrouping srt reader).fuseData).ReaderLaws)

/-- **The pivotal bend of `V^v` against `V` at the fused charged datum**: `(cup_{V^v})^† = cap_V`. -/
theorem fusedWire_pivotD (s : Bool) :
    oadj (adjoinWire_laws (X.fused_laws srt reader hR) (X.fusedWire_laws srt reader s))
        (wireCupD (laws := X.fused_laws srt reader hR) (X.fusedWire_laws srt reader s)) =
      wireCapV (laws := X.fused_laws srt reader hR) (X.fusedWire_laws srt reader s) :=
  oadj_wireCupD (laws := X.fused_laws srt reader hR) (X.fusedWire_laws srt reader s)
    (chargedResolvedWire_cap_pivot period (recordPresentation D X.ι) (recordPalette D period X.ι) X.fields X.block
      X.invRoot X.seed letterSort Fr Lt lrd X.h X.e X.L X.f X.conj X.hf s)

/-- **The pivotal bend of `V` against `V^v` at the fused charged datum**: `(cup_V)^† = cap_{V^v}`. -/
theorem fusedWire_pivotV (s : Bool) :
    oadj (adjoinWire_laws (X.fused_laws srt reader hR) (X.fusedWire_laws srt reader s))
        (wireCupV (laws := X.fused_laws srt reader hR) (X.fusedWire_laws srt reader s)) =
      wireCapD (laws := X.fused_laws srt reader hR) (X.fusedWire_laws srt reader s) :=
  oadj_wireCupV (laws := X.fused_laws srt reader hR) (X.fusedWire_laws srt reader s)
    (chargedResolvedWire_capDual_pivot period (recordPresentation D X.ι) (recordPalette D period X.ι) X.fields
      X.block X.invRoot X.seed letterSort Fr Lt lrd X.h X.e X.L X.f X.conj X.hf s)

end ResolvedChargedData

namespace ChargedInputData

open RecordDatum

variable {qP : ℕ} {P : Presentation qP qP} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} {R : F.SlotResolution sort k} {V W : ℕ → F.Carrier (Fin qP)} {letterSort : Fin (2 * period) → σ}
  {rd : ∀ a, F.Reader (chargedCarrier period V W a) (letterSort a)}
  (X : ChargedInputData D period R V W letterSort rd) (srt : Fin 2 → X.base.sorts)
  (reader : ∀ k, Fin (X.base.slots (srt k)) →
    Matrix (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf k))
      (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf k)) X.L.K)
  (hR : ((X.pairGrouping srt reader).fuseData).ReaderLaws)

/-- **The pivotal bend of `V^v` against `V` at the fused charged datum**: `(cup_{V^v})^† = cap_V`. -/
theorem fusedWire_pivotD (s : Bool) :
    oadj (adjoinWire_laws (X.fused_laws srt reader hR) (X.fusedWire_laws srt reader s))
        (wireCupD (laws := X.fused_laws srt reader hR) (X.fusedWire_laws srt reader s)) =
      wireCapV (laws := X.fused_laws srt reader hR) (X.fusedWire_laws srt reader s) :=
  X.toResolved.fusedWire_pivotD srt reader hR s

/-- **The pivotal bend of `V` against `V^v` at the fused charged datum**: `(cup_V)^† = cap_{V^v}`. -/
theorem fusedWire_pivotV (s : Bool) :
    oadj (adjoinWire_laws (X.fused_laws srt reader hR) (X.fusedWire_laws srt reader s))
        (wireCupV (laws := X.fused_laws srt reader hR) (X.fusedWire_laws srt reader s)) =
      wireCapD (laws := X.fused_laws srt reader hR) (X.fusedWire_laws srt reader s) :=
  X.toResolved.fusedWire_pivotV srt reader hR s

end ChargedInputData

end SymPlGH.Evaluation.Odd.Record
