module

public import SymPlGH.Evaluation.Odd.Record.Wire.WireFrame

/-!
# The datum with the wire with other coupons

Section 15 (the wire `V` of a shore and its dual), Theorem 15.20 (the rotations of
the coupons), Theorem 15.22 and Lemma 15.19.

The datum `R.withCoupons n cin cout cp` keeps the reference, the letters, their passages, readers, cups and caps of `R`
and replaces its coupons; its laws are those of `R` (`withCoupons_laws`).

At the fused datum with the wire of a shore adjoined (`ResolvedChargedData.adjoinWireDatum`) with other coupons, the
cups and caps of its signature are read on the flat words by palette maps as at the datum with the wire
(`ResolvedChargedData.wireCoupons_couponsRead`), so that every coupon of its signature is zero or read on the flat
words when its own coupons are (`ResolvedChargedData.WireCouponsRead`). This holds at the datum with the wire itself
(`ResolvedChargedData.adjoinWire_couponsRead`) and at the bend datum of the fused datum with the wire, whose coupons
are those of the fused datum with their rotations (`ResolvedChargedData.bendWire_couponsRead`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.CopyPartition
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces Word PhysicalFrame
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation}

/-- **The datum with the coupons `cp` in place of those of `R`.** -/
abbrev withCoupons (R : RecordDatum L) (n : ℕ) (cin cout : Fin n → List (Fin R.letters))
    (cp : ∀ k, Matrix (WordIdx R.letterDim (cout k)) (WordIdx R.letterDim (cin k)) L.K) : RecordDatum L :=
  { R with coupons := n, couponIn := cin, couponOut := cout, coupon := cp }

variable (R : RecordDatum L) (n : ℕ) (cin cout : Fin n → List (Fin R.letters))
  (cp : ∀ k, Matrix (WordIdx R.letterDim (cout k)) (WordIdx R.letterDim (cin k)) L.K)

/-- The laws of a datum do not involve its coupons. -/
theorem withCoupons_laws (laws : R.Laws) : (R.withCoupons n cin cout cp).Laws := by
  cases laws; constructor <;> assumption

end RecordDatum

namespace ResolvedChargedData

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ} {k : ℕ}
  {Fr : ResolvedFrame (SlotPerm slots) k} {Lt : ResolvedLetters Fr (2 * period) (fun _ => qP)}
  {letterSort : Fin (2 * period) → σ}
  {lrd : (a : Fin (2 * period)) → Fin (slots (letterSort a)) → Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  (X : ResolvedChargedData D period Fr Lt letterSort lrd) (E : X.ExtendedReaders) (s : Bool)
  (n : ℕ) (cin cout : Fin n → List (Fin (X.adjoinWireDatum E s).letters))
  (cp : ∀ k, Matrix (WordIdx (X.adjoinWireDatum E s).letterDim (cout k))
    (WordIdx (X.adjoinWireDatum E s).letterDim (cin k)) X.L.K)

local notation "Rl" => FramedCyclicPresentation.localPalette D period
local notation "hLo" => localPalette_leftOrder_dvd D period
local notation "hRo" => localPalette_rightOrder_dvd D period
local notation "dq" => (fun _ : Fin (Charged.dLetters period) => qP)
local notation "PMc" => LegsX.PM Rl period hLo hRo (frameEmb D)
local notation "Rw" => X.adjoinWireDatum E s
local notation "Dc" => RecordDatum.withCoupons (X.adjoinWireDatum E s) n cin cout cp
local notation "pw" => X.adjoinWirePairOf E s
local notation "pc" => X.adjoinWireCoord E s

/-- **A coupon of a datum whose letters are words of charged letters read on the flat words by a palette map**
(Theorem 15.22): a palette map on the flat words of its two words whose entries at the coordinates
of the letters are those
of the coupon. -/
def CouponFlatRead (Dd : RecordDatum X.L) (pw' : Fin Dd.letters → List (Fin (Charged.dLetters period)))
    (pc' : ∀ a, Fin (Dd.letterDim a) ≃ WordIdx dq (pw' a)) (kk : Fin Dd.signature.coupons) : Prop :=
  ∃ M : Matrix (WordIdx dq (RecordDatum.flatWords pw' (Dd.signature.output kk)))
      (WordIdx dq (RecordDatum.flatWords pw' (Dd.signature.input kk))) ℂ,
    PMc (RecordDatum.flatWords pw' (Dd.signature.input kk)) (RecordDatum.flatWords pw' (Dd.signature.output kk)) M ∧
    ∀ z z', M (LegsX.flatOf Dd pw' pc' _ z) (LegsX.flatOf Dd pw' pc' _ z') =
      X.L.complexEmbedding (Dd.signatureMat kk z z')

/-- **A coupon of the signature of the datum with the wire with other coupons read on the flat words by a palette
map** (Theorem 15.22). -/
abbrev WireCouponRead (kk : Fin (Dc).signature.coupons) : Prop :=
  X.CouponFlatRead (Dc) pw pc kk

/-- **Every coupon of the signature of the datum with the wire with other coupons is zero or read on the flat words
by a palette map** (Theorem 15.22). -/
def WireCouponsRead : Prop :=
  ∀ kk : Fin (Dc).signature.coupons, (Dc).signatureMat kk = 0 ∨ X.WireCouponRead E s n cin cout cp kk

/-- The flat coordinates of a word do not involve the coupons. -/
theorem flatOf_withCoupons : ∀ (U : List (Fin (Rw).letters)) (z : WordIdx (Rw).letterDim U),
    LegsX.flatOf (Dc) pw pc U z = LegsX.flatOf (Rw) pw pc U z
  | [] => fun _ => rfl
  | a :: U => fun z => congrArg (fun t => (appendEquiv dq (pw a) (RecordDatum.flatWords pw U)).symm (pc a z.1, t))
      (flatOf_withCoupons U z.2)

variable (pair : OddSupportPair (FramedCyclicPresentation.localPalette D period))
  (C : FramedCyclicPresentation D period)

include pair C in
/-- **The cups of the letters are read on the flat words by palette maps** at the datum with the wire with other
coupons: those of the datum with the wire (`adjoinWire_cupRead`). -/
theorem wireCoupons_flatRead_cup (kk : Fin (Dc).signature.coupons) (h1 : ¬ kk.val < n)
    (h2 : kk.val < n + (Rw).letters) : X.WireCouponRead E s n cin cout cp kk := by
  let a : Fin (Rw).letters := ⟨kk.val - n, by omega⟩
  have hout : (Dc).signature.output kk = [a, (Rw).dual a] := RecordDatum.signature_cup_output kk h1 h2
  have hin : (Dc).signature.input kk = [] := RecordDatum.signature_cup_input kk h1 h2
  obtain ⟨M, hPM, hM⟩ := X.adjoinWire_cupRead E s pair C a
  have hfo : RecordDatum.flatWords pw ((Dc).signature.output kk) = RecordDatum.flatWords pw [a, (Rw).dual a] := by
    rw [hout]
  have hfi : RecordDatum.flatWords pw ((Dc).signature.input kk) = [] := by
    rw [hin]
    rfl
  refine ⟨Matrix.of fun y _ => M (cast (congrArg (WordIdx dq) hfo) y) (),
    LegsX.pm_congr D period hfi.symm hfo.symm hPM _ (LegsX.heq_wordMat hfi.symm hfo.symm fun y x => rfl),
    fun z z' => ?_⟩
  refine Eq.trans ?_ (congrArg X.L.complexEmbedding (RecordDatum.signatureMat_cup_apply (R := Dc) kk h1 h2 z z')).symm
  have hz : cast (congrArg (WordIdx dq) hfo) (LegsX.flatOf (Dc) pw pc _ z) =
      LegsX.flatOf (Rw) pw pc [a, (Rw).dual a] (cast (congrArg (WordIdx (Dc).letterDim) hout) z) :=
    eq_of_heq ((cast_heq _ _).trans ((ChargedInputData.flatOf_cast (q := qP) (Dc) pw pc hout z).trans
      (heq_of_eq (X.flatOf_withCoupons E s n cin cout cp _ _))))
  exact (congrArg (fun w => M w ()) hz).trans (hM _)

include pair C in
/-- **The caps of the letters are read on the flat words by palette maps** at the datum with the wire with other
coupons: those of the datum with the wire (`adjoinWire_capRead`). -/
theorem wireCoupons_flatRead_cap (kk : Fin (Dc).signature.coupons) (h1 : ¬ kk.val < n)
    (h2 : ¬ kk.val < n + (Rw).letters) : X.WireCouponRead E s n cin cout cp kk := by
  have hk := kk.2
  change kk.val < n + (Rw).letters + (Rw).letters at hk
  let a : Fin (Rw).letters := ⟨kk.val - n - (Rw).letters, by omega⟩
  have hin : (Dc).signature.input kk = [(Rw).dual a, a] := RecordDatum.signature_cap_input kk h1 h2
  have hout : (Dc).signature.output kk = [] := RecordDatum.signature_cap_output kk h1 h2
  obtain ⟨M, hPM, hM⟩ := X.adjoinWire_capRead E s pair C a
  have hfi : RecordDatum.flatWords pw ((Dc).signature.input kk) = RecordDatum.flatWords pw [(Rw).dual a, a] := by
    rw [hin]
  have hfo : RecordDatum.flatWords pw ((Dc).signature.output kk) = [] := by
    rw [hout]
    rfl
  refine ⟨Matrix.of fun _ x => M () (cast (congrArg (WordIdx dq) hfi) x),
    LegsX.pm_congr D period hfi.symm hfo.symm hPM _ (LegsX.heq_wordMat hfi.symm hfo.symm fun y x => rfl),
    fun z z' => ?_⟩
  refine Eq.trans ?_ (congrArg X.L.complexEmbedding (RecordDatum.signatureMat_cap_apply (R := Dc) kk h1 h2 z z')).symm
  have hz : cast (congrArg (WordIdx dq) hfi) (LegsX.flatOf (Dc) pw pc _ z') =
      LegsX.flatOf (Rw) pw pc [(Rw).dual a, a] (cast (congrArg (WordIdx (Dc).letterDim) hin) z') :=
    eq_of_heq ((cast_heq _ _).trans ((ChargedInputData.flatOf_cast (q := qP) (Dc) pw pc hin z').trans
      (heq_of_eq (X.flatOf_withCoupons E s n cin cout cp _ _))))
  exact (congrArg (M ()) hz).trans (hM _)

include pair C in
/-- **Every coupon of the signature of the datum with the wire with other coupons is zero or read on the flat words**
when its own coupons are (Theorem 15.22): the cups and caps are those of the datum with the wire. -/
theorem wireCoupons_couponsRead
    (hcp : ∀ kk : Fin (Dc).signature.coupons, kk.val < n →
      (Dc).signatureMat kk = 0 ∨ X.WireCouponRead E s n cin cout cp kk) :
    X.WireCouponsRead E s n cin cout cp := by
  intro kk
  by_cases h1 : kk.val < n
  · exact hcp kk h1
  by_cases h2 : kk.val < n + (Rw).letters
  · exact .inr (X.wireCoupons_flatRead_cup E s n cin cout cp pair C kk h1 h2)
  · exact .inr (X.wireCoupons_flatRead_cap E s n cin cout cp pair C kk h1 h2)

variable (hcoup : X.CouponsFlat E)

/-! ## The bend datum of the fused datum with the wire -/

local notation "Wb" =>
  RecordDatum.WireLetters.toBend (X.fused_dual_dualSys E.srt E.rs E.readerL) (X.fusedWireSys E.srt E.rs E.readerL s)
/-- **The bend datum of the fused datum with the wire of the shore `s` adjoined** (Theorem 15.20): the datum with
the wire, with the coupons of the fused datum and their rotations read on the old letters. -/
abbrev bendWireDatum : RecordDatum X.L :=
  RecordDatum.withCoupons (X.adjoinWireDatum E s) (X.fusedDatum E).coupons
    (fun k => ((X.fusedDatum E).couponIn k).map RecordDatum.wemb)
    (fun k => ((X.fusedDatum E).couponOut k).map RecordDatum.wemb)
    (fun k => ((X.fusedDatum E).coupon k).submatrix ((Wb).wordEquiv ((X.fusedDatum E).couponOut k)).symm
      ((Wb).wordEquiv ((X.fusedDatum E).couponIn k)).symm)

local notation "Rwb" => X.bendWireDatum E s

/-- The laws of the bend datum with the wire are those of the datum with the wire. -/
theorem bendWireDatum_laws : (Rwb).Laws :=
  RecordDatum.withCoupons_laws (X.adjoinWireDatum E s) (Rwb).coupons (Rwb).couponIn (Rwb).couponOut (Rwb).coupon
    (X.adjoinWireDatum_laws E s)

/-- The flat coordinates of a word of fused letters read in the bend datum with the wire are those of the fused
datum. -/
theorem bendWire_flatOf_map (U : List (Fin (X.fusedDatum E).letters))
    (z : WordIdx (Rwb).letterDim (U.map RecordDatum.wemb)) :
    HEq (LegsX.flatOf (Rwb) pw pc _ z)
      (LegsX.flatOf (X.fusedDatum E) X.pairOf (X.fusedCoord E) U (((Wb).wordEquiv U).symm z)) := by
  induction U with
  | nil => exact HEq.rfl
  | cons j U ih =>
    obtain ⟨z₁, z₂⟩ := z
    have key : ∀ {v v' : List (Fin (Charged.dLetters period))} (_ : v = v') (b : WordIdx dq v) (b' : WordIdx dq v'),
        HEq b b' → ∀ c : WordIdx dq (X.pairOf j),
          HEq ((appendEquiv dq (X.pairOf j) v).symm (c, b)) ((appendEquiv dq (X.pairOf j) v').symm (c, b')) := by
      intro v v' h b b' hb c
      subst h
      cases hb
      rfl
    exact key (X.adjoinWire_flatWords_map E s U) _ _ (ih z₂) _

include hcoup in
/-- **The coupons of the bend datum with the wire are read on the flat words** (Section 15): they are the
coupons of the fused datum with their rotations, read by `CouponsFlat`. -/
theorem bendWire_flatRead_coupon (kk : Fin (Rwb).signature.coupons) (hk : kk.val < (Rwb).coupons) :
    (Rwb).signatureMat kk = 0 ∨ X.CouponFlatRead (Rwb) pw pc kk := by
  have hjS : kk.val < (X.fusedDatum E).signature.coupons := by
    have hk' : kk.val < (X.fusedDatum E).coupons := hk
    show kk.val < (X.fusedDatum E).coupons + (X.fusedDatum E).letters + (X.fusedDatum E).letters
    omega
  let jj : Fin (X.fusedDatum E).signature.coupons := ⟨kk.val, hjS⟩
  let k : Fin (X.fusedDatum E).coupons := ⟨kk.val, hk⟩
  have hDin : (X.fusedDatum E).signature.input jj = (X.fusedDatum E).couponIn k := RecordDatum.signature_input_lt jj hk
  have hDout : (X.fusedDatum E).signature.output jj = (X.fusedDatum E).couponOut k :=
    RecordDatum.signature_output_lt jj hk
  have hPin : (Rwb).signature.input kk = ((X.fusedDatum E).couponIn k).map RecordDatum.wemb :=
    RecordDatum.signature_input_lt kk hk
  have hPout : (Rwb).signature.output kk = ((X.fusedDatum E).couponOut k).map RecordDatum.wemb :=
    RecordDatum.signature_output_lt kk hk
  have hHD : HEq ((X.fusedDatum E).signatureMat jj) ((X.fusedDatum E).coupon k) :=
    (X.fusedDatum E).signatureMat_heq_coupon jj hk
  have hHP : HEq ((Rwb).signatureMat kk) ((Rwb).coupon k) := (Rwb).signatureMat_heq_coupon kk hk
  -- the coordinates of the fused datum reached from those of the bend datum with the wire
  let tr : ∀ {U U'' : List (Fin (X.fusedDatum E).letters)} {U' : List (Fin (Rwb).letters)},
      U' = U.map RecordDatum.wemb → U'' = U →
      WordIdx (Rwb).letterDim U' → WordIdx (X.fusedDatum E).letterDim U'' := fun {U U'' U'} hU' hU'' z =>
    cast (congrArg (WordIdx (X.fusedDatum E).letterDim) hU''.symm)
      (((Wb).wordEquiv U).symm (cast (congrArg (WordIdx (Rwb).letterDim) hU') z))
  have hentry : ∀ z z', (Rwb).signatureMat kk z z' =
      (X.fusedDatum E).signatureMat jj (tr hPout hDout z) (tr hPin hDin z') := by
    intro z z'
    refine (entry_of_heq hHP (congrArg (WordIdx (Rwb).letterDim) hPout) (congrArg (WordIdx (Rwb).letterDim) hPin) z
      z').trans (Eq.trans ?_ (entry_of_heq hHD (congrArg (WordIdx (X.fusedDatum E).letterDim) hDout)
        (congrArg (WordIdx (X.fusedDatum E).letterDim) hDin) _ _).symm)
    exact congrArg₂ ((X.fusedDatum E).coupon k)
      (eq_of_heq ((cast_heq _ _).trans (cast_heq _ _)).symm) (eq_of_heq ((cast_heq _ _).trans (cast_heq _ _)).symm)
  rcases hcoup jj with h0 | ⟨M, hPM, hM⟩
  · left
    ext z z'
    exact (hentry z z').trans (congrFun (congrFun h0 _) _)
  · right
    have hfin : RecordDatum.flatWords pw ((Rwb).signature.input kk) =
        RecordDatum.flatWords X.pairOf ((X.fusedDatum E).signature.input jj) :=
      (congrArg (RecordDatum.flatWords pw) hPin).trans ((X.adjoinWire_flatWords_map E s _).trans
        (congrArg (RecordDatum.flatWords X.pairOf) hDin.symm))
    have hfout : RecordDatum.flatWords pw ((Rwb).signature.output kk) =
        RecordDatum.flatWords X.pairOf ((X.fusedDatum E).signature.output jj) :=
      (congrArg (RecordDatum.flatWords pw) hPout).trans ((X.adjoinWire_flatWords_map E s _).trans
        (congrArg (RecordDatum.flatWords X.pairOf) hDout.symm))
    refine ⟨Matrix.of fun y x => M (cast (congrArg (WordIdx dq) hfout) y) (cast (congrArg (WordIdx dq) hfin) x),
      LegsX.pm_congr D period hfin.symm hfout.symm hPM _ (LegsX.heq_wordMat hfin.symm hfout.symm fun y x => rfl),
      fun z z' => ?_⟩
    have hz : ∀ {U U'' : List (Fin (X.fusedDatum E).letters)} {U' : List (Fin (Rwb).letters)}
        (hU' : U' = U.map RecordDatum.wemb) (hU'' : U'' = U)
        (hf : RecordDatum.flatWords pw U' = RecordDatum.flatWords X.pairOf U'') (w : WordIdx (Rwb).letterDim U'),
        cast (congrArg (WordIdx dq) hf) (LegsX.flatOf (Rwb) pw pc U' w) =
          LegsX.flatOf (X.fusedDatum E) X.pairOf (X.fusedCoord E) U'' (tr hU' hU'' w) := by
      intro U U'' U' hU' hU'' hf w
      exact eq_of_heq ((cast_heq _ _).trans ((ChargedInputData.flatOf_cast (q := qP) (Rwb) pw pc hU' w).trans
        ((X.bendWire_flatOf_map E s U _).trans
          (ChargedInputData.flatOf_cast (q := qP) (X.fusedDatum E) X.pairOf (X.fusedCoord E) hU''.symm _))))
    exact (congrArg₂ M (hz hPout hDout hfout z) (hz hPin hDin hfin z')).trans
      ((hM _ _).trans (congrArg X.L.complexEmbedding (hentry z z').symm))

include pair C hcoup in
/-- **The coupons of the bend datum of the fused datum with the wire are zero or read on the flat
words** (Section 15): the coupons of the fused datum with their rotations (`CouponsFlat`), the cups
and caps of the pairs and of
the wire letters. -/
theorem bendWire_couponsRead :
    X.WireCouponsRead E s (Rwb).coupons (Rwb).couponIn (Rwb).couponOut (Rwb).coupon :=
  X.wireCoupons_couponsRead E s _ _ _ _ pair C (X.bendWire_flatRead_coupon E s hcoup)

end ResolvedChargedData

end SymPlGH.Evaluation.Odd.Record
