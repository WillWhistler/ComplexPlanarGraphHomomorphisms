module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalReadCups
public import SymPlGH.Evaluation.Odd.Record.LetterTurnLines

/-!
# The read cup of a letter by its leaf, at the leaves on line letters

Sections 12 and 14.

The entry of the read cup of a letter (`letterCupH`, the leaf of the cup coupon of its datum letter read at its output)
represents the full row of the read cup of the letter (`letterCupH_rep_out`) when the leaves represent their full rows
at their output words on line letters and the cups of line letters carry no position: the read cup is a line
expression, so the letter and its dual are line letters
(`lineExpr_letterCupOf_iff`), and the cup coupon read at its output is a line expression whose output word is the
selected word of the read cup (`outSel_readsLabelsOf`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.NativeOwner
open SymPlGH.Record.Direct (CExpr CompressedExpansion WordProgram Forced OExpr castTarget castSource Letter Word
  readsOn readsPos wordCup wordCupSplit wordCupSplit_target wordCupSplit_source readCup readCupSplit dualLetter
  cupRep)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

section LetterLeaf

open SymPlGH.Record.Direct (datumCup letterCupOf CupsGenuine)

variable {lo : Letter → Fin R.letters} {hdual : ∀ a, lo (dualLetter a) = R.dual (lo a)}
  {A : SelAlg R} {T : EvenTables M hsize Λ val}
  {leaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.Labels R.Perms R.readerCount e →
    R.Perms → SelWord R → Fin M.blocks → T.Entry}

/-- **The entry of the read cup of a letter represents its full row** (Sections 12 and 14), when the leaves
represent their full rows at their output words on line letters (`letterCupH_rep` at the leaves on line letters). -/
theorem letterCupH_rep_out (W : WordLines M) {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}
    {carries : Fin R.signature.coupons → Bool}
    (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
      (couponOut k g su).letters = R.signature.output k)
    (hcarry : ∀ b, M.isLine b → carries (datumCup R b) = false) (cups : CupsGenuine R)
    (hleaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v) (ℓ : Expr.Labels R.Perms R.readerCount e)
      (h : R.Perms) (su sv : SelWord R) (eu : su.letters = u) (ev : sv.letters = v) (c : Fin M.blocks),
      e.IsLeaf carries → R.ConsistentNode laws e ℓ → LineExpr M e → sv = outSel couponOut e ℓ (SelWord.move h su) →
      T.Represents (leaf e ℓ h su c) (W.fullRowOf hsize e ℓ h su sv eu ev c)) (a : Letter) :
    ReadCupRep (laws := laws) (hsize := hsize) lo (letterCupOf lo hdual) A T couponOut
      (letterCupH lo A T leaf a) W [a] := by
  intro hL ℓ h h' hc hh τ hτ su eu sv ev col hsv
  subst h'
  have hsu : su = [] := List.map_eq_nil_iff.mp eu
  subst hsu
  have hi : R.signature.input (datumCup R (lo a)) = [] := SymPlGH.Record.Direct.datumCup_input R (lo a)
  have ho : R.signature.output (datumCup R (lo a)) = ([a] ++ WordNode.dualWord [a]).map lo := by
    rw [SymPlGH.Record.Direct.datumCup_output, ← hdual]
    rfl
  have hsL : SelWord.letters (A.den τ) = ([a] ++ WordNode.dualWord [a]).map lo := by
    rw [hτ]
    exact letters_outSel couponLetters _ ℓ [] rfl
  have hs : SelWord.letters (A.den τ) = R.signature.output (datumCup R (lo a)) := hsL.trans ho.symm
  unfold letterCupH
  simp only [hs, ↓reduceDIte]
  let ℓk : Expr.Labels R.Perms R.readerCount (letterCupExpr (R := R) (lo a)) :=
    ((1 : R.Perms), (1 : R.Perms), RecordDatum.readsLabelsOf _ (A.den τ) hs)
  have hcr := RecordDatum.consistent_readsLabelsOf (laws := laws) _ (A.den τ) hs
  have hck : R.ConsistentNode laws (letterCupExpr (R := R) (lo a)) ℓk := by
    refine ⟨fun _ => rfl, hcr, ?_⟩
    change (1 : R.Perms) = R.topLabel (readsOn (S := R.signature) _) (RecordDatum.readsLabelsOf _ (A.den τ) hs) * 1
    rw [SymPlGH.Record.Direct.readsOn_topLabel _ _ hcr, one_mul]
  obtain ⟨ℓ1, hq1, hc1⟩ := castSource_labels_rev (laws := laws) hi _ ℓk
  obtain ⟨ℓ2, hq2, hc2⟩ := castTarget_labels_rev (laws := laws) ho _ ℓ1
  have hFc : Forced R laws (Expr.coupon (S := R.signature) (datumCup R (lo a))) :=
    SymPlGH.Record.Direct.naturalCoupon_datumCup laws (lo a)
  have m1 : SymPlGH.Record.Direct.MapRep R.letterDim R.signatureMat
      (castTarget ho (castSource hi (Expr.coupon (S := R.signature) (datumCup R (lo a))))) (cupRep 1) := by
    rw [SymPlGH.Record.Direct.mapRep_castTarget, SymPlGH.Record.Direct.mapRep_castSource]
    exact SymPlGH.Record.Direct.mapRep_cupCoupon R cups (lo a)
  have m2 := SymPlGH.Record.Direct.mapRep_wordCup (mapRep_letterCupOf lo hdual cups) [a]
  have hv : Expr.value R.letterDim R.signatureMat (wordCup lo (letterCupOf lo hdual) [a]) =
      Expr.value R.letterDim R.signatureMat
        (castTarget ho (castSource hi (Expr.coupon (S := R.signature) (datumCup R (lo a))))) := by
    ext y x
    rw [m2 y x, m1 y x]
    rfl
  have hU : R.unitOf laws (readCup lo (letterCupOf lo hdual) [a]) ℓ =
      R.unitOf laws (castTarget ho (castSource hi (letterCupExpr (R := R) (lo a)))) ℓ2 :=
    RecordDatum.unitOf_reads_cast laws hi ho (wordCup lo (letterCupOf lo hdual) [a])
    (Expr.coupon (datumCup R (lo a))) (forced_wordCup_of lo _ (fun b => by
      unfold letterCupOf
      rw [SymPlGH.Record.Direct.forced_castTarget, SymPlGH.Record.Direct.forced_castSource]
      exact SymPlGH.Record.Direct.naturalCoupon_datumCup laws (lo b)) [a]) hFc hv ℓ hc ℓ2 (hc2.mpr (hc1.mpr hck))
    (fun ℓB hq => by
      have e : ℓB = ℓk := eq_of_heq (hq.symm.trans (hq2.trans hq1))
      subst e
      rw [RecordDatum.readsPos_eq_posOf couponOut _ ℓ.2.2 _ (letters_outSel couponLetters _ ℓ.2.1 [] rfl),
        RecordDatum.readsPos_eq_posOf couponOut _ _ _ hs, RecordDatum.outSel_readsLabelsOf couponOut _ _ hs _ hs, hτ]
      rfl)
  rw [W.fullRowOf_congr hsize hU]
  rw [show W.fullRowOf hsize (castTarget ho (castSource hi (letterCupExpr (R := R) (lo a)))) ℓ2 h [] sv eu ev col =
      _ from W.fullRowOf_cast_target hsize ho _ ℓ1 ℓ2 hq2 h [] sv eu ev col]
  rw [show W.fullRowOf hsize (castSource hi (letterCupExpr (R := R) (lo a))) ℓ1 h [] sv eu _ col = _ from
    W.fullRowOf_cast_source hsize hi _ ℓk ℓ1 hq1 h [] sv eu _ col]
  have hl2 := (lineExpr_letterCupOf_iff M lo hdual a).mp
    ((lineExpr_readCup lo (letterCupOf lo hdual) [a]).mp hL a List.mem_cons_self)
  have hline : LineExpr M (letterCupExpr (R := R) (lo a)) := by
    refine ⟨?_, (lineExpr_readsOn _).mpr ?_⟩
    · change ∀ b ∈ R.signature.input (datumCup R (lo a)) ++ R.signature.output (datumCup R (lo a)), M.isLine b
      rw [SymPlGH.Record.Direct.datumCup_input, SymPlGH.Record.Direct.datumCup_output]
      simp [hl2.1, hl2.2]
    · rw [SymPlGH.Record.Direct.datumCup_output]
      simp [hl2.1, hl2.2]
  have hk0 : SelWord.letters (couponOut (datumCup R (lo a)) 1 []) = R.signature.output (datumCup R (lo a)) :=
    couponLetters _ _ [] (by rw [SymPlGH.Record.Direct.datumCup_input]; rfl)
  have hsvk : sv = outSel couponOut (letterCupExpr (R := R) (lo a)) ℓk (SelWord.move h []) := by
    rw [hsv, show SelWord.move h ([] : SelWord R) = [] from rfl, ← hτ]
    exact (RecordDatum.outSel_readsLabelsOf couponOut _ (A.den τ) hs _ hk0).symm
  exact hleaf _ ℓk h [] sv _ _ col ⟨by simp [Expr.occHead, hcarry _ hl2.1], isReads_readsOn _⟩ hck hline hsvk

end LetterLeaf

end SymPlGH.Evaluation.Odd.Record
