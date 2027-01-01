module

public import SymPlGH.Evaluation.Odd.Record.Fused.FusedPlacement
public import SymPlGH.Evaluation.Odd.Record.LegsX.MemberFusedSig
public import SymPlGH.Evaluation.Odd.Record.WordCSingle

/-!
# The frame parts at the fused datum with the wire of a shore adjoined

Lemma 15.17 (the wire `V` of a shore and its dual; the pairs `V^v V`),
Lemma 15.19, Theorem 13.16 and Lemmas 13.19, 13.25, 13.27 and 13.28, Theorem 15.22, Lemma 15.17.

The fused datum of charged data on any resolved frame with the wire of a shore adjoined
(`ResolvedChargedData.adjoinWireDatum`): the wire `V = l(s, −e)` (`e = 1` on the shore `true`, `e = −1` on the shore
`false`) and its dual in front of the fused pairs. Every letter is a word of charged letters
(`ResolvedChargedData.adjoinWirePairOf`, `ResolvedChargedData.adjoinWireCoord`), and every coupon of its signature is
zero or read on the flat words by a palette map (Theorem 15.22,
`ResolvedChargedData.adjoinWire_flatRead`): the coupons of the
fused datum by their palette maps (`CouponsFlat`), the cups and caps of the pairs by the nested genuine pairings, those
of the wire letters by the genuine pairings.

The whole lifts of Lemma 15.17 live over the fused datum with the wire letters of a shore adjoined, at charged input
data that of their resolved data (`ChargedInputData.adjoinWireDatum`): the wire `V` is the charged letter `l(s, −e)`,
its dual `V^v` is the dual charged letter, and the old letters are the fused pairs. Every letter of this datum is a
word of charged letters (`adjoinWirePairOf`: `[l(s, −e)]`, its dual and the pairs), placed on the typed word of its
charged letters with the pin chart read through its coordinates (`adjoinWireCoord`,
`FusedPlacementInputs.adjoinWirePlacement`); its carrier is the tensor carrier of its charged letters
(`adjoinWireCarrier`), and the passages of the codes through it are members (`FusedPlacementInputs.adjoinWirePass_mem`).
The ties of the member frame are those of the charged datum at the wire letters and those of the fused datum at the
pairs (`adjoinWireTies`).

Its coupons are read on the flat words by the resolved reads (`FusedPlacementInputs.adjoinWire_flatRead`). With the
coactions of the readers of the two wire letters members (Lemma 15.17, `FusedPlacementInputs.LetterReaderActual`), the
frame parts of Lemma 15.19 hold at the datum with the wire (`FusedPlacementInputs.adjoinWire_frameParts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.CopyPartition
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces Word PhysicalFrame
open SymPlGH.Record.Direct (emptyChart unitColumn copyProduct isometry_submatrix)
open PlanarCounting.Statement (ExactFieldPresentation)
open ExpansionTable (pairDegV)

namespace ChargedInputData

variable {q : ℕ} {period : ℕ} [NeZero period] (s : Bool)

local notation "dq" => (fun _ : Fin (Charged.dLetters period) => q)

/-- The passage through a one-letter word is the passage through its letter. -/
theorem wordC_singleton {m : ℕ} {dim : Fin m → ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] {𝕜 : Type} [CommRing 𝕜]
    (c : ∀ a, Matrix (Fin (dim a) × Λ) (Λ × Fin (dim a)) 𝕜) (a : Fin m) (y'' : Fin (dim a)) (r r' : Λ)
    (y : Fin (dim a)) : wordC c [a] ((y'', ()), r) (r', (y, ())) = c a (y'', r) (r', y) :=
  wordC_single c a (y'', ()) r r' (y, ())

/-- The flat coordinates along equal words. -/
theorem flatOf_cast {L : ExactFieldPresentation} (Dd : RecordDatum L)
    (pw' : Fin Dd.letters → List (Fin (Charged.dLetters period)))
    (pc' : ∀ a, Fin (Dd.letterDim a) ≃ WordIdx dq (pw' a)) {U U' : List (Fin Dd.letters)} (h : U = U')
    (z : WordIdx Dd.letterDim U) :
    HEq (LegsX.flatOf Dd pw' pc' U z) (LegsX.flatOf Dd pw' pc' U' (cast (congrArg (WordIdx Dd.letterDim) h) z)) := by
  subst h
  rfl

/-- The wire letter of the doubly negated degree is the wire letter of the degree. -/
theorem wireLetter_neg_neg :
    Charged.dletter period s (-(-(pairDegV period s))) = Charged.dletter period s (pairDegV period s) :=
  congrArg (Charged.dletter period s) (Degree.neg_neg _)

/-- The generator caps of equal letters are heterogeneously equal. -/
theorem heq_genCap {b b' c c' : Fin (Charged.dLetters period)} (hb : b = b') (hc : c = c') :
    HEq (LegsX.genCap (qP := q) period b c) (LegsX.genCap (qP := q) period b' c') := by
  subst hb hc
  rfl

end ChargedInputData

namespace ResolvedChargedData

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ} {k : ℕ}
  {Fr : ResolvedFrame (SlotPerm slots) k} {Lt : ResolvedLetters Fr (2 * period) (fun _ => qP)}
  {letterSort : Fin (2 * period) → σ}
  {lrd : (a : Fin (2 * period)) → Fin (slots (letterSort a)) → Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  (X : ResolvedChargedData D period Fr Lt letterSort lrd) (E : X.ExtendedReaders) (s : Bool)

/-! ## The datum with the wire -/

/-- **The fused datum with the wire of the shore `s` adjoined** (Lemma 15.17): the wire `V = l(s, −e)` and its dual in
front of the fused pairs, with the reference of the fused datum. -/
abbrev adjoinWireDatum : RecordDatum X.L :=
  (X.fusedSys E.srt E.rs E.readerL).adjoinWire (X.fusedWireSys E.srt E.rs E.readerL s)

/-- The laws of the fused datum with the wire. -/
theorem adjoinWireDatum_laws : (X.adjoinWireDatum E s).Laws :=
  RecordDatum.adjoinWire_laws (X.fused_lawsSys E.srt E.rs E.readerL E.readerLaws)
    (X.fusedWire_lawsSys E.srt E.rs E.readerL s)

/-- **The charged letters of the letters of the datum with the wire**: `l(s, −e)`, its dual, and the pairs of the
fused letters. -/
def adjoinWirePairOf : Fin ((X.fusedSys E.srt E.rs E.readerL).letters + 2) → List (Fin X.base.letters) :=
  Fin.cases [Charged.dletter period s (pairDegV period s)]
    (Fin.cases [X.base.dual (Charged.dletter period s (pairDegV period s))] X.pairOf)

/-- **The coordinates of a letter of the datum with the wire** as those of its charged letters. -/
def adjoinWireCoord : ∀ a, Fin ((X.adjoinWireDatum E s).letterDim a) ≃
    WordIdx X.base.letterDim (X.adjoinWirePairOf E s a) :=
  fun a => Fin.cases (motive := fun a => Fin ((X.adjoinWireDatum E s).letterDim a) ≃
      WordIdx X.base.letterDim (X.adjoinWirePairOf E s a))
    (Equiv.prodPUnit _).symm
    (fun b => Fin.cases (motive := fun b => Fin ((X.adjoinWireDatum E s).letterDim b.succ) ≃
        WordIdx X.base.letterDim (X.adjoinWirePairOf E s b.succ))
      (Equiv.prodPUnit _).symm (fun j => X.fusedCoord E j) b) a

/-! ## The coupons read on the flat words -/

section Flat

local notation "Rl" => FramedCyclicPresentation.localPalette D period
local notation "hLo" => localPalette_leftOrder_dvd D period
local notation "hRo" => localPalette_rightOrder_dvd D period
local notation "dq" => (fun _ : Fin (Charged.dLetters period) => qP)
local notation "PMc" => LegsX.PM Rl period hLo hRo (frameEmb D)
local notation "Rw" => X.adjoinWireDatum E s
local notation "pw" => X.adjoinWirePairOf E s
local notation "pc" => X.adjoinWireCoord E s

/-- The flat words of a word of fused letters read in the datum with the wire are those of the fused datum. -/
theorem adjoinWire_flatWords_map (U : List (Fin (X.fusedSys E.srt E.rs E.readerL).letters)) :
    RecordDatum.flatWords pw (U.map RecordDatum.wemb) = RecordDatum.flatWords X.pairOf U := by
  induction U with
  | nil => rfl
  | cons j U ih => exact congrArg (X.pairOf j ++ ·) ih

variable (pair : OddSupportPair (FramedCyclicPresentation.localPalette D period))
  (C : FramedCyclicPresentation D period)

/-- **The cup of a letter of the datum with the wire read on the flat words by a palette map**: the genuine cup at the
wire letters, the nested genuine cup at the pairs. -/
def AdjoinWireCupRead (a : Fin ((X.fusedSys E.srt E.rs E.readerL).letters + 2)) : Prop :=
  ∃ M : Matrix (WordIdx dq (RecordDatum.flatWords pw [a, (Rw).dual a])) (WordIdx dq []) ℂ,
    PMc [] (RecordDatum.flatWords pw [a, (Rw).dual a]) M ∧
    ∀ z, M (LegsX.flatOf (Rw) pw pc [a, (Rw).dual a] z) () = X.L.complexEmbedding ((Rw).cup a z ())

/-- **The cap of a letter of the datum with the wire read on the flat words by a palette map.** -/
def AdjoinWireCapRead (a : Fin ((X.fusedSys E.srt E.rs E.readerL).letters + 2)) : Prop :=
  ∃ M : Matrix (WordIdx dq []) (WordIdx dq (RecordDatum.flatWords pw [(Rw).dual a, a])) ℂ,
    PMc (RecordDatum.flatWords pw [(Rw).dual a, a]) [] M ∧
    ∀ z, M () (LegsX.flatOf (Rw) pw pc [(Rw).dual a, a] z) = X.L.complexEmbedding ((Rw).cap a () z)

/-- The dual of a wire letter is the wire letter of the negated degree. -/
theorem dual_wireLetter :
    X.base.dual (Charged.dletter period s (pairDegV period s)) = Charged.dletter period s (-(pairDegV period s)) :=
  Charged.ddual_dletter period s (pairDegV period s)

include pair C in
/-- The cup reading of the adjoined wire holds at every letter. -/
theorem adjoinWire_cupRead (a : Fin ((X.fusedSys E.srt E.rs E.readerL).letters + 2)) : X.AdjoinWireCupRead E s a := by
  have hd := X.dual_wireLetter s
  have hn := ChargedInputData.wireLetter_neg_neg (period := period) s
  cases a using Fin.cases with
  | zero =>
    refine ⟨LegsX.genCup period (Charged.dletter period s (pairDegV period s))
        (X.base.dual (Charged.dletter period s (pairDegV period s))),
      LegsX.pm_congr D period rfl
        (by exact congrArg (fun t => [Charged.dletter period s (pairDegV period s), t]) hd.symm)
        (LegsX.pm_genCup D period pair C s (pairDegV period s)) _ (LegsX.heq_genCup period rfl hd.symm), fun z => ?_⟩
    obtain ⟨z₁, z₂, ⟨⟩⟩ := z
    exact ((LegsX.base_cup_apply X (Charged.dletter period s (pairDegV period s)) z₁ z₂).trans
      (Record.if_swap (q := qP) z₂ z₁)).symm
  | succ b =>
    cases b using Fin.cases with
    | zero =>
      refine ⟨LegsX.genCup period (X.base.dual (Charged.dletter period s (pairDegV period s)))
          (Charged.dletter period s (pairDegV period s)),
        LegsX.pm_congr D period rfl (by exact congrArg₂ (fun t t' => [t, t']) hd.symm hn)
          (LegsX.pm_genCup D period pair C s (-(pairDegV period s))) _ (LegsX.heq_genCup period hd.symm
              hn), fun z => ?_⟩
      obtain ⟨z₁, z₂, ⟨⟩⟩ := z
      exact ((LegsX.base_cup_apply X (X.base.dual (Charged.dletter period s (pairDegV period s))) z₁ z₂).trans
        (Record.if_swap (q := qP) z₂ z₁)).symm
    | succ j =>
      exact ⟨LegsX.pairCupMat period _, LegsX.pm_pairCup D period pair C _,
        fun z => LegsX.cup_flat X E.srt E.rs (fun _ _ => 0) j [j, j] rfl z⟩

include pair C in
/-- The cap reading of the adjoined wire holds at every letter. -/
theorem adjoinWire_capRead (a : Fin ((X.fusedSys E.srt E.rs E.readerL).letters + 2)) : X.AdjoinWireCapRead E s a := by
  have hd := X.dual_wireLetter s
  have hn := ChargedInputData.wireLetter_neg_neg (period := period) s
  cases a using Fin.cases with
  | zero =>
    refine ⟨LegsX.genCap period (X.base.dual (Charged.dletter period s (pairDegV period s)))
        (Charged.dletter period s (pairDegV period s)),
      LegsX.pm_congr D period (by exact congrArg₂ (fun t t' => [t, t']) hd.symm hn) rfl
        (LegsX.pm_genCap D period pair C s (-(pairDegV period s))) _ (ChargedInputData.heq_genCap (q := qP) hd.symm hn),
      fun z => ?_⟩
    obtain ⟨z₁, z₂, ⟨⟩⟩ := z
    exact (LegsX.base_cap_apply X (Charged.dletter period s (pairDegV period s)) z₁ z₂).symm
  | succ b =>
    cases b using Fin.cases with
    | zero =>
      refine ⟨LegsX.genCap period (Charged.dletter period s (pairDegV period s))
          (X.base.dual (Charged.dletter period s (pairDegV period s))),
        LegsX.pm_congr D period (by exact congrArg (fun t => [Charged.dletter period s (pairDegV period s), t]) hd.symm)
          rfl (LegsX.pm_genCap D period pair C s (pairDegV period s)) _ (ChargedInputData.heq_genCap (q := qP) rfl
              hd.symm),
        fun z => ?_⟩
      obtain ⟨z₁, z₂, ⟨⟩⟩ := z
      exact (LegsX.base_cap_apply X (X.base.dual (Charged.dletter period s (pairDegV period s))) z₁ z₂).symm
    | succ j =>
      exact ⟨LegsX.pairCapMat period _, LegsX.pm_pairCap D period pair C _,
        fun z => LegsX.cap_flat X E.srt E.rs (fun _ _ => 0) j [j, j] rfl z⟩

variable (hcoup : X.CouponsFlat E)

end Flat

end ResolvedChargedData

namespace ChargedInputData

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} {R : F.SlotResolution sort k} {V W : ℕ → F.Carrier (Fin q)} {letterSort : Fin (2 * period) → σ}
  {rd : ∀ a, F.Reader (chargedCarrier period V W a) (letterSort a)}
  (X : ChargedInputData D period R V W letterSort rd) (E : X.ExtendedReaders) (s : Bool)

/-! ## The datum with the wire -/

/-- **The fused datum with the wire of the shore `s` adjoined** (Lemma 15.17): that of the resolved charged data. -/
abbrev adjoinWireDatum : RecordDatum X.L := X.toResolved.adjoinWireDatum E.toResolved s

/-- The laws of the fused datum with the wire. -/
theorem adjoinWireDatum_laws : (X.adjoinWireDatum E s).Laws := X.toResolved.adjoinWireDatum_laws E.toResolved s

/-- **The charged letters of the letters of the datum with the wire**: `l(s, −e)`, its dual, and the pairs of the
fused letters. -/
abbrev adjoinWirePairOf : Fin ((X.fused E.srt E.readerL).letters + 2) → List (Fin X.base.letters) :=
  X.toResolved.adjoinWirePairOf E.toResolved s

/-- **The coordinates of a letter of the datum with the wire** as those of its charged letters. -/
abbrev adjoinWireCoord : ∀ a, Fin ((X.adjoinWireDatum E s).letterDim a) ≃
    WordIdx X.base.letterDim (X.adjoinWirePairOf E s a) :=
  X.toResolved.adjoinWireCoord E.toResolved s

/-! ## The ties -/

/-! ## The coupons read on the flat words -/

section Flat

local notation "Rl" => FramedCyclicPresentation.localPalette D period
local notation "hLo" => localPalette_leftOrder_dvd D period
local notation "hRo" => localPalette_rightOrder_dvd D period
local notation "dq" => (fun _ : Fin (Charged.dLetters period) => q)
local notation "PMc" => LegsX.PM Rl period hLo hRo (frameEmb D)
local notation "Rw" => X.adjoinWireDatum E s
local notation "pw" => X.adjoinWirePairOf E s
local notation "pc" => X.adjoinWireCoord E s

end Flat

/-! ## The placement at the datum with the wire -/

namespace FusedPlacementInputs

variable {X E} (Pl : X.FusedPlacementInputs E) (C : FramedCyclicPresentation D period) (positive : 0 < q)

section Placement

local notation "Rl" => FramedCyclicPresentation.localPalette D period
local notation "hLo" => localPalette_leftOrder_dvd D period
local notation "hRo" => localPalette_rightOrder_dvd D period
local notation "dq" => (fun _ : Fin (Charged.dLetters period) => q)
local notation "cw" => chargeWord Rl period hLo hRo
local notation "Rw" => X.adjoinWireDatum E s
local notation "pw" => X.adjoinWirePairOf E s
local notation "pc" => X.adjoinWireCoord E s

variable (pair : OddSupportPair (FramedCyclicPresentation.localPalette D period))

variable (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))

end Placement

end FusedPlacementInputs

end ChargedInputData

end SymPlGH.Evaluation.Odd.Record
