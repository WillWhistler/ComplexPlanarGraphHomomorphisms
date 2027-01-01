module

public import SymPlGH.Evaluation.Odd.Record.FrameCoupons
public import SymPlGH.Evaluation.Odd.Record.VacuaCrossOfTwists
public import SymPlGH.Evaluation.Odd.Record.Copy.CopyCutLaws
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedPassLaws
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# The opened calculus of a datum with other coupons (Section 15 and Theorem 15.20)

Section 15 (the wire `V` of a shore and its dual, read at the fused datum with the rotations of
its coupons), Theorem 15.20.

The datum `R.withCoupons n cin cout cp` keeps the reference, the letters, their passages, readers, cups and caps of `R`
and replaces only its coupons. The opened maps, their composites, tensor products, identities, adjoints, casts, slot
twists and cuts are those of `R` (`ocomp_withCoupons` and its companions), and so are the bimodule maps, the laws of
hosts and of their passages, the copy cut data, the naturality of a cable and the involutivity of the crossings at
the base (`obimod_withCoupons`, `openedHostLaws_withCoupons`, `openedPassLaws_withCoupons`,
`copyCutData_withCoupons`, `cabNat_withCoupons`, `hinvBase_withCoupons`). Each is checked on the abstract datum,
where it is definitional. The bent datum with the wire is the datum with the wire with other coupons, so these give
the transfers from the datum with the wire to the bent datum (`ResolvedChargedData.bend_obimod` and its companions).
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

/-- Composition does not depend on the coupons. -/
theorem ocomp_withCoupons {u v w : List (Fin R.letters)} (g : R.OMap v w) (f : R.OMap u v) :
    ocomp (lc) g f = ocomp laws g f := rfl

/-- The tensor product does not depend on the coupons. -/
theorem otensor_withCoupons {u v u' v' : List (Fin R.letters)} (f : R.OMap u v) (g : R.OMap u' v') :
    otensor (lc) f g = otensor laws f g := rfl

/-- The identities do not depend on the coupons. -/
theorem oid_withCoupons (u : List (Fin R.letters)) : oid (lc) u = oid laws u := rfl

/-- Twisting does not depend on the coupons. -/
theorem otwist_withCoupons (g : R.Perms) {u v : List (Fin R.letters)} (f : R.OMap u v) :
    otwist (lc) g f = otwist laws g f := rfl

/-- The letter cable does not depend on the coupons. -/
theorem letterCable_withCoupons {h : List (Fin R.letters)} (e : R.OMap h h)
    (pass : ∀ c, R.OMap (h ++ [c]) ([c] ++ h)) :
    ∀ x : List (Fin R.letters), letterCable (lc) e pass x = letterCable laws e pass x
  | [] => rfl
  | c :: x => by
    rw [letterCable, letterCable, letterCable_withCoupons e pass x]
    rfl

/-- The crossing does not depend on the coupons. -/
theorem vcrossOf_withCoupons {h k : List (Fin R.letters)} (ev : R.OMap h h) (ew : R.OMap k k)
    (pass : ∀ c, R.OMap (h ++ [c]) ([c] ++ h)) : vcrossOf (lc) ev ew pass = vcrossOf laws ev ew pass := by
  rw [vcrossOf, vcrossOf, letterCable_withCoupons]
  rfl

/-- **The bimodule maps of a datum are those of the datum with other coupons.** -/
theorem obimod_withCoupons {u v : List (Fin R.letters)} {f : R.OMap u v} (hf : R.OBimod laws f) :
    (Dc).OBimod (lc) f := hf

/-- **The laws of a host of opened maps are kept with other coupons.** -/
theorem openedHostLaws_withCoupons {h : List (Fin R.letters)} {E : R.OMap h h} {M : R.OMap (h ++ h) h}
    {U : R.OMap [] h} (hH : OpenedHostLaws laws E M U) : OpenedHostLaws (lc) E M U := { hH with }

/-- **The naturality of the cable of the passages of an opened word is kept with other coupons.** -/
theorem cabNat_withCoupons {h : List (Fin R.letters)} {e : R.OMap h h} {p : ∀ c, R.OMap (h ++ [c]) ([c] ++ h)}
    {x y : List (Fin R.letters)} {f : R.OMap x y} (he : R.OBimod laws e) (hp : ∀ c, R.OBimod laws (p c))
    (hψ : R.OBimod laws f)
    (hf : CabNat (laws := laws) (h := (⟨h⟩ : WordCat laws)) (wordRd laws e) (fun c => wordRd laws (p c))
      (wordRd laws f)) :
    CabNat (laws := lc) (h := (⟨h⟩ : WordCat (lc))) (wordRd (lc) e) (fun c => wordRd (lc) (p c))
      (wordRd (lc) f) :=
  (cabNat_iff_omap (laws := lc) he hp hψ).mpr (by
    exact (congrArg₂ (fun A B => ocomp laws A (otensor laws (oid laws h) f) =
        ocomp laws (otensor laws f (oid laws h)) B) (letterCable_withCoupons laws n cin cout cp e p y).symm
      (letterCable_withCoupons laws n cin cout cp e p x).symm).mp ((cabNat_iff_omap (laws := laws) he hp hψ).mp hf))

/-- **The involutivity of the crossings at the base for a slot twist is kept with other coupons.** -/
theorem hinvBase_withCoupons {h : List (Fin R.letters)} {e₀ : R.OMap h h} {pass₀ : ∀ c, R.OMap (h ++ [c]) ([c] ++ h)}
    {k : R.Perms}
    (hb : ocomp laws (otwist laws k (vcrossOf laws e₀ (otwist laws k⁻¹ e₀) pass₀))
      (vcrossOf laws e₀ (otwist laws k e₀) pass₀) = otensor laws e₀ (otwist laws k e₀)) :
    ocomp (lc) (otwist (lc) k (vcrossOf (lc) e₀ (otwist (lc) k⁻¹ e₀) pass₀))
      (vcrossOf (lc) e₀ (otwist (lc) k e₀) pass₀) = otensor (lc) e₀ (otwist (lc) k e₀) := by
  have h1 := vcrossOf_withCoupons laws n cin cout cp e₀ (otwist laws k⁻¹ e₀) pass₀
  have h2 := vcrossOf_withCoupons laws n cin cout cp e₀ (otwist laws k e₀) pass₀
  exact (congrArg₂ (fun A B => ocomp laws (otwist laws k A) B = otensor laws e₀ (otwist laws k e₀)) h1.symm
    h2.symm).mp hb

end RecordDatum

namespace ResolvedChargedData

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ} {k : ℕ}
  {Fr : ResolvedFrame (SlotPerm slots) k} {Lt : ResolvedLetters Fr (2 * period) (fun _ => qP)}
  {letterSort : Fin (2 * period) → σ}
  {lrd : (a : Fin (2 * period)) → Fin (slots (letterSort a)) → Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  (X : ResolvedChargedData D period Fr Lt letterSort lrd) (E : X.ExtendedReaders) (s : Bool)

open scoped Notation.Rn_RLaws_etc Notation.lawsb

/-- **A bimodule map at the datum with the wire is a bimodule map at the bent datum.** -/
theorem bend_obimod {u v : List (Fin (Rn).letters)} {f : (Rn).OMap u v} (hf : (Rn).OBimod (RLaws) f) :
    (Rb).OBimod (lawsb) f :=
  RecordDatum.obimod_withCoupons (RLaws) (Rb).coupons (Rb).couponIn (Rb).couponOut (Rb).coupon hf

/-- **The laws of a host of opened maps at the datum with the wire hold at the bent datum.** -/
theorem bend_openedHostLaws {h : List (Fin (Rn).letters)} {E₀ : (Rn).OMap h h} {M : (Rn).OMap (h ++ h) h}
    {U : (Rn).OMap [] h} (hH : RecordDatum.OpenedHostLaws (RLaws) E₀ M U) :
    RecordDatum.OpenedHostLaws (lawsb) E₀ M U :=
  RecordDatum.openedHostLaws_withCoupons (RLaws) (Rb).coupons (Rb).couponIn (Rb).couponOut (Rb).coupon hH

/-- **The naturality of a cable at the datum with the wire is the naturality at the bent datum.** -/
theorem bend_cabNat {h : List (Fin (Rn).letters)} {e : (Rn).OMap h h} {p : ∀ c, (Rn).OMap (h ++ [c]) ([c] ++ h)}
    {x y : List (Fin (Rn).letters)} {f : (Rn).OMap x y} (he : (Rn).OBimod (RLaws) e)
    (hp : ∀ c, (Rn).OBimod (RLaws) (p c)) (hψ : (Rn).OBimod (RLaws) f)
    (hf : RecordDatum.CabNat (laws := RLaws) (h := (⟨h⟩ : RecordDatum.WordCat (RLaws)))
      (RecordDatum.wordRd (RLaws) e) (fun c => RecordDatum.wordRd (RLaws) (p c)) (RecordDatum.wordRd (RLaws) f)) :
    RecordDatum.CabNat (laws := lawsb) (h := (⟨h⟩ : RecordDatum.WordCat (lawsb)))
      (RecordDatum.wordRd (lawsb) e) (fun c => RecordDatum.wordRd (lawsb) (p c)) (RecordDatum.wordRd (lawsb) f) :=
  RecordDatum.cabNat_withCoupons (RLaws) (Rb).coupons (Rb).couponIn (Rb).couponOut (Rb).coupon he hp hψ hf

/-- **The involutivity at the base at the datum with the wire holds at the bent datum.** -/
theorem bend_hinvBase {h : List (Fin (Rn).letters)} {e₀ : (Rn).OMap h h}
    {pass₀ : ∀ c, (Rn).OMap (h ++ [c]) ([c] ++ h)} {k : (Rn).Perms}
    (hb : RecordDatum.ocomp (RLaws) (RecordDatum.otwist (RLaws) k (RecordDatum.vcrossOf (RLaws) e₀
        (RecordDatum.otwist (RLaws) k⁻¹ e₀) pass₀))
      (RecordDatum.vcrossOf (RLaws) e₀ (RecordDatum.otwist (RLaws) k e₀) pass₀) =
        RecordDatum.otensor (RLaws) e₀ (RecordDatum.otwist (RLaws) k e₀)) :
    RecordDatum.ocomp (lawsb) (RecordDatum.otwist (lawsb) k (RecordDatum.vcrossOf (lawsb) e₀
        (RecordDatum.otwist (lawsb) k⁻¹ e₀) pass₀))
      (RecordDatum.vcrossOf (lawsb) e₀ (RecordDatum.otwist (lawsb) k e₀) pass₀) =
        RecordDatum.otensor (lawsb) e₀ (RecordDatum.otwist (lawsb) k e₀) :=
  RecordDatum.hinvBase_withCoupons (RLaws) (Rb).coupons (Rb).couponIn (Rb).couponOut (Rb).coupon hb

end ResolvedChargedData

end SymPlGH.Evaluation.Odd.Record
