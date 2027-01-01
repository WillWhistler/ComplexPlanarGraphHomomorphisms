module

public import SymPlGH.Evaluation.Odd.Record.CouponsTransfer
public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedWholeInputs
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# The cup, cap and crossed-product laws of a host at a datum with other coupons (Section 15 and Theorem 15.20)

Section 15, Lemma 15.16, Theorem 15.20.

The datum `R.withCoupons n cin cout cp` has the opened maps of `R`, and its record cables and crossings are those of
`R` (`letterCable_withCoupons`, `vcrossOf_withCoupons`). So a host passes the cup and the cap of a letter at the datum
with other coupons exactly when it does at `R` (`withCoupons_cupLaw_iff`, `withCoupons_capLaw_iff`), and the
crossed-product law of a host holds at one exactly when it holds at the other (`withCoupons_oCrossedHostLaw_iff`).
The bent datum with the wire is the datum with the wire with other coupons, which gives the transfers from the datum
with the wire to the bent datum (`ResolvedChargedData.bendWire_cupLaw_iff`, `bendWire_capLaw_iff`,
`bendWire_oCrossedHostLaw_iff`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws) (n : ℕ)
  (cin cout : Fin n → List (Fin R.letters))
  (cp : ∀ k, Matrix (WordIdx R.letterDim (cout k)) (WordIdx R.letterDim (cin k)) L.K)

open scoped Notation.Dc Notation.lc

/-- **The cup law of a host at a datum with other coupons is the cup law at the datum.** -/
theorem withCoupons_cupLaw_iff {h : List (Fin R.letters)} (e : R.OMap h h)
    (p : ∀ c : Fin R.letters, R.OMap (h ++ [c]) ([c] ++ h)) (c : Fin R.letters) :
    (ocomp (lc) (letterCable (lc) e p [c, (Dc).dual c]) (otensor (lc) (oid (lc) h) (ocup (lc) c)) =
      ocast (Dc) (List.append_nil _).symm rfl (otensor (lc) (ocup (lc) c) e)) ↔
    (ocomp laws (letterCable laws e p [c, R.dual c]) (otensor laws (oid laws h) (ocup laws c)) =
      ocast R (List.append_nil _).symm rfl (otensor laws (ocup laws c) e)) := by
  rw [letterCable_withCoupons laws n cin cout cp e p]
  exact Iff.rfl

/-- **The cap law of a host at a datum with other coupons is the cap law at the datum.** -/
theorem withCoupons_capLaw_iff {h : List (Fin R.letters)} (e : R.OMap h h)
    (p : ∀ c : Fin R.letters, R.OMap (h ++ [c]) ([c] ++ h)) (c : Fin R.letters) :
    (ocomp (lc) (otensor (lc) (ocap (lc) c) (oid (lc) h)) (letterCable (lc) e p [(Dc).dual c, c]) =
      ocast (Dc) rfl (List.append_nil _) (otensor (lc) e (ocap (lc) c))) ↔
    (ocomp laws (otensor laws (ocap laws c) (oid laws h)) (letterCable laws e p [R.dual c, c]) =
      ocast R rfl (List.append_nil _) (otensor laws e (ocap laws c))) := by
  rw [letterCable_withCoupons laws n cin cout cp e p]
  exact Iff.rfl

/-- **The crossed-product law of a host at a datum with other coupons is the law at the datum**: the crossings agree
(`vcrossOf_withCoupons`) and the other opened maps are those of the datum. -/
theorem withCoupons_oCrossedHostLaw_iff {a b h : List (Fin R.letters)} (hH : h = a ++ b) (ξ : L.K)
    (e : R.OMap h h) (mul : R.OMap (h ++ h) h) (pass : ∀ c : Fin R.letters, R.OMap (h ++ [c]) ([c] ++ h))
    (κ : R.OMap (b ++ a) (a ++ b)) (m₁ : R.OMap (a ++ a) a) (m₂ : R.OMap (b ++ b) b) :
    OCrossedHostLaw (lc) hH ξ e mul pass κ m₁ m₂ ↔ OCrossedHostLaw laws hH ξ e mul pass κ m₁ m₂ := by
  unfold OCrossedHostLaw
  rw [vcrossOf_withCoupons laws n cin cout cp e e pass]
  exact Iff.rfl

end RecordDatum

namespace ResolvedChargedData

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ} {k : ℕ}
  {Fr : ResolvedFrame (SlotPerm slots) k} {Lt : ResolvedLetters Fr (2 * period) (fun _ => qP)}
  {letterSort : Fin (2 * period) → σ}
  {lrd : (a : Fin (2 * period)) → Fin (slots (letterSort a)) → Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  (X : ResolvedChargedData D period Fr Lt letterSort lrd) (E : X.ExtendedReaders) (s : Bool)

open scoped Notation.Rn_RLaws_etc Notation.lawsb

/-- **The cup law of a host at the bent datum is the cup law at the datum with the wire.** -/
theorem bendWire_cupLaw_iff {h : List (Fin (Rn).letters)} (e : (Rn).OMap h h)
    (p : ∀ c : Fin (Rn).letters, (Rn).OMap (h ++ [c]) ([c] ++ h)) (c : Fin (Rn).letters) :
    (RecordDatum.ocomp (lawsb) (RecordDatum.letterCable (lawsb) e p [c, (Rb).dual c])
        (RecordDatum.otensor (lawsb) (RecordDatum.oid (lawsb) h) (RecordDatum.ocup (lawsb) c)) =
      RecordDatum.ocast (Rb) (List.append_nil _).symm rfl
        (RecordDatum.otensor (lawsb) (RecordDatum.ocup (lawsb) c) e)) ↔
    (RecordDatum.ocomp (RLaws) (RecordDatum.letterCable (RLaws) e p [c, (Rn).dual c])
        (RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) h) (RecordDatum.ocup (RLaws) c)) =
      RecordDatum.ocast (Rn) (List.append_nil _).symm rfl
        (RecordDatum.otensor (RLaws) (RecordDatum.ocup (RLaws) c) e)) :=
  RecordDatum.withCoupons_cupLaw_iff (RLaws) (Rb).coupons (Rb).couponIn (Rb).couponOut (Rb).coupon e p c

/-- **The cap law of a host at the bent datum is the cap law at the datum with the wire.** -/
theorem bendWire_capLaw_iff {h : List (Fin (Rn).letters)} (e : (Rn).OMap h h)
    (p : ∀ c : Fin (Rn).letters, (Rn).OMap (h ++ [c]) ([c] ++ h)) (c : Fin (Rn).letters) :
    (RecordDatum.ocomp (lawsb) (RecordDatum.otensor (lawsb) (RecordDatum.ocap (lawsb) c)
        (RecordDatum.oid (lawsb) h)) (RecordDatum.letterCable (lawsb) e p [(Rb).dual c, c]) =
      RecordDatum.ocast (Rb) rfl (List.append_nil _) (RecordDatum.otensor (lawsb) e (RecordDatum.ocap (lawsb) c))) ↔
    (RecordDatum.ocomp (RLaws) (RecordDatum.otensor (RLaws) (RecordDatum.ocap (RLaws) c)
        (RecordDatum.oid (RLaws) h)) (RecordDatum.letterCable (RLaws) e p [(Rn).dual c, c]) =
      RecordDatum.ocast (Rn) rfl (List.append_nil _) (RecordDatum.otensor (RLaws) e (RecordDatum.ocap (RLaws) c))) :=
  RecordDatum.withCoupons_capLaw_iff (RLaws) (Rb).coupons (Rb).couponIn (Rb).couponOut (Rb).coupon e p c

/-- **The crossed-product law of a host at the bent datum is the law at the datum with the wire.** -/
theorem bendWire_oCrossedHostLaw_iff {a b h : List (Fin (Rn).letters)} (hH : h = a ++ b) (ξ : X.L.K)
    (e : (Rn).OMap h h) (mul : (Rn).OMap (h ++ h) h) (pass : ∀ c : Fin (Rn).letters, (Rn).OMap (h ++ [c]) ([c] ++ h))
    (κ : (Rn).OMap (b ++ a) (a ++ b)) (m₁ : (Rn).OMap (a ++ a) a) (m₂ : (Rn).OMap (b ++ b) b) :
    RecordDatum.OCrossedHostLaw (lawsb) hH ξ e mul pass κ m₁ m₂ ↔
      RecordDatum.OCrossedHostLaw (RLaws) hH ξ e mul pass κ m₁ m₂ :=
  RecordDatum.withCoupons_oCrossedHostLaw_iff (RLaws) (Rb).coupons (Rb).couponIn (Rb).couponOut (Rb).coupon hH ξ e
    mul pass κ m₁ m₂

end ResolvedChargedData

end SymPlGH.Evaluation.Odd.Record
