module

public import SymPlGH.Evaluation.Odd.Record.Wire.WireFrameFrob
public import SymPlGH.Evaluation.Odd.Codes.FrobPassCompress
public import SymPlGH.Core.GroupedAtomReturnNaturality

/-!
# The wire carriers pass a code by compressions (Lemmas 13.19, 15.16 and 15.17)

Lemmas 13.19 and 15.17 (a new code passes the letters `V`, `Vᵛ` by the restrictions
of the passages of its opened word), Lemma 15.16.

When every charged letter passes a code by the compression of a passage of a larger base keeping the range, so does
the carrier of a word of charged letters (`frobChargedWordCarrier_pass_compress`), every letter of the datum with the
wire (`adjoinWireLetterCarrier_pass_compress`) and every word of these letters (`adjoinWireWordCarrier_pass_compress`),
by the successive passages of the larger base through the letters.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.CopyPartition
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces Word PhysicalFrame SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

section Charged

variable {q : ℕ} {period : ℕ} [NeZero period] {τ : Type} [Fintype τ] [DecidableEq τ] {F : FrobCodeFamily τ}
  (V W : ℕ → F.Carrier (Fin q)) {Ω : Type} [Fintype Ω] [DecidableEq Ω]

variable (period) in
/-- The successive passage of a larger base through the letters of a word of charged letters. -/
def chargedWordPassOf (Q : Fin (Charged.dLetters period) → Matrix (Fin q × Ω) (Ω × Fin q) ℂ) :
    ∀ w : List (Fin (Charged.dLetters period)),
      Matrix (WordIdx (fun _ : Fin (Charged.dLetters period) => q) w × Ω)
        (Ω × WordIdx (fun _ : Fin (Charged.dLetters period) => q) w) ℂ
  | [] => coordinateCodeExchange (D := Ω) (X := WordIdx (fun _ : Fin (Charged.dLetters period) => q) [])
  | a :: w => successiveCarrierPassage (Q a) (chargedWordPassOf Q w)

/-- **The carrier of a word of charged letters passes a code by a compression** when its letters do. -/
theorem frobChargedWordCarrier_pass_compress (s : τ) (e : Matrix Ω (F.code s).H ℂ) (hiso : eᴴ * e = 1)
    (Q : Fin (Charged.dLetters period) → Matrix (Fin q × Ω) (Ω × Fin q) ℂ) :
    ∀ w : List (Fin (Charged.dLetters period)),
      (∀ a ∈ w, (chargedSel period V W (Charged.chargeOf period a)).pass s = compressBase e (Q a) ∧
        MatrixPassNatural (Q a) (Q a) (e * eᴴ)) →
      (frobChargedWordCarrier period V W w).pass s = compressBase e (chargedWordPassOf period Q w) ∧
        MatrixPassNatural (chargedWordPassOf period Q w) (chargedWordPassOf period Q w) (e * eᴴ)
  | [], _ => ⟨(compressBase_exchange e hiso).symm, exchange_keepsRange _⟩
  | a :: w, h => by
    obtain ⟨hw, rw⟩ := frobChargedWordCarrier_pass_compress s e hiso Q w fun b hb => h b (List.mem_cons_of_mem a hb)
    obtain ⟨ha, ra⟩ := h a List.mem_cons_self
    exact ⟨FrobCodeFamily.Carrier.tensor_pass_compress _ _ s e hiso ha hw rw, successive_keepsRange e ra rw⟩

end Charged

/-- **A carrier read on new coordinates passes a code by a compression** when the carrier does. -/
theorem FrobCodeFamily.Carrier.ofEquiv_pass_compress {τ : Type} [Fintype τ] [DecidableEq τ] {F : FrobCodeFamily τ}
    {Y Y' Ω : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y'] [Fintype Ω] [DecidableEq Ω]
    (r : Y' ≃ Y) (V : F.Carrier Y) (s : τ) (e : Matrix Ω (F.code s).H ℂ) {Q : Matrix (Y × Ω) (Ω × Y) ℂ}
    (h : V.pass s = compressBase e Q) (hr : MatrixPassNatural Q Q (e * eᴴ)) :
    (V.ofEquiv r).pass s = compressBase e (reindexCarrierPassage r Q) ∧
      MatrixPassNatural (reindexCarrierPassage r Q) (reindexCarrierPassage r Q) (e * eᴴ) :=
  ⟨by rw [FrobCodeFamily.Carrier.ofEquiv_pass, h, reindex_compressBase], hr.reindexCarrier r⟩

namespace ResolvedChargedData

open SymPlGH.Even.Record

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period]

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {Cd : F.Coords} {k : ℕ}
  (R : Cd.FrameResolution k) {V W : ℕ → F.Carrier (Fin qP)} {letterSort : Fin (2 * period) → σ}
  {pts : ∀ c, SortPoints R.toSlotFrame (letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin qP)}
  (X : ResolvedChargedData D period R.toSlotFrame (R.carrierLetters (frobChargedCarrier period V W)) letterSort
    (pointReaders R.toSlotFrame pts rdr))
  (E : X.ExtendedReaders) (s : Bool) {Ω : Type} [Fintype Ω] [DecidableEq Ω]

/-- The successive passage of a larger base through a letter of the datum with the wire. -/
def adjoinWireLetterPassOf (Q : Fin (Charged.dLetters period) → Matrix (Fin qP × Ω) (Ω × Fin qP) ℂ)
    (a : Fin ((X.fusedSys E.srt E.rs E.readerL).letters + 2)) :
    Matrix (Fin ((X.adjoinWireDatum E s).letterDim a) × Ω) (Ω × Fin ((X.adjoinWireDatum E s).letterDim a)) ℂ :=
  reindexCarrierPassage (X.adjoinWireCoord E s a) (chargedWordPassOf period Q (X.adjoinWirePairOf E s a))

/-- The successive passage of a larger base through a word of letters of the datum with the wire. -/
def adjoinWireWordPassOf (Q : Fin (Charged.dLetters period) → Matrix (Fin qP × Ω) (Ω × Fin qP) ℂ) :
    ∀ w : List (Fin (X.adjoinWireDatum E s).letters),
      Matrix (WordIdx (X.adjoinWireDatum E s).letterDim w × Ω) (Ω × WordIdx (X.adjoinWireDatum E s).letterDim w) ℂ
  | [] => coordinateCodeExchange (D := Ω) (X := WordIdx (X.adjoinWireDatum E s).letterDim [])
  | a :: w => successiveCarrierPassage (X.adjoinWireLetterPassOf R E s Q a) (adjoinWireWordPassOf Q w)

/-- **The carrier of a word of letters of the datum with the wire passes a code by a compression** when the charged
letters of its letters do. -/
theorem adjoinWireWordCarrier_pass_compress (c : σ) (e : Matrix Ω (F.code c).H ℂ) (hiso : eᴴ * e = 1)
    (Q : Fin (Charged.dLetters period) → Matrix (Fin qP × Ω) (Ω × Fin qP) ℂ) :
    ∀ w : List (Fin (X.adjoinWireDatum E s).letters),
      (∀ a ∈ w, ∀ b ∈ X.adjoinWirePairOf E s a,
        (chargedSel period V W (Charged.chargeOf period b)).pass c = compressBase e (Q b) ∧
          MatrixPassNatural (Q b) (Q b) (e * eᴴ)) →
      (X.adjoinWireWordCarrier R E s w).pass c = compressBase e (X.adjoinWireWordPassOf R E s Q w) ∧
        MatrixPassNatural (X.adjoinWireWordPassOf R E s Q w) (X.adjoinWireWordPassOf R E s Q w) (e * eᴴ)
  | [], _ => ⟨(compressBase_exchange e hiso).symm, exchange_keepsRange _⟩
  | a :: w, h => by
    obtain ⟨hw, rw⟩ := adjoinWireWordCarrier_pass_compress c e hiso Q w fun b hb =>
      h b (List.mem_cons_of_mem a hb)
    obtain ⟨hp, rp⟩ := frobChargedWordCarrier_pass_compress V W c e hiso Q (X.adjoinWirePairOf E s a)
      (h a List.mem_cons_self)
    obtain ⟨ha, ra⟩ := FrobCodeFamily.Carrier.ofEquiv_pass_compress (X.adjoinWireCoord E s a) _ c e hp rp
    exact ⟨FrobCodeFamily.Carrier.tensor_pass_compress _ _ c e hiso ha hw rw, successive_keepsRange e ra rw⟩

end ResolvedChargedData

end SymPlGH.Evaluation.Odd.Record
