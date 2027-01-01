module

public import SymPlGH.Evaluation.Odd.Record.BendWholeFusedPins
public import SymPlGH.Evaluation.Odd.Record.CouponsTransfer

/-!
# The whole turned actions of vacua of a datum with coupons read on pins from maps of the datum
(Lemma 15.17)

Lemma 15.17.

The operations of a datum with other coupons (`RecordDatum.withCoupons`) are those of the datum, so the whole turned
left and right actions of vacua of the datum with coupons are read on the twisted pins of maps of the datum
(`RecordDatum.RecordVacua.wordMatChart_wholeFusedLact_pins_withCoupons`,
`RecordDatum.RecordVacua.wordMatChart_wholeFusedRact_pins_withCoupons`), as for a bend datum with the wire.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Structure (rightMulM)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws) {n : ℕ}
  {cin cout : Fin n → List (Fin R.letters)}
  {cp : ∀ k, Matrix (WordIdx R.letterDim (cout k)) (WordIdx R.letterDim (cin k)) L.K}
  {lawsb : (R.withCoupons n cin cout cp).Laws}

set_option hygiene false in
local notation "Rb" => R.withCoupons n cin cout cp

set_option hygiene false in
local notation "Rw" => R

namespace RecordVacua

/-- **The whole turned left action of vacua of a datum with coupons read on pins from maps of the datum**
(Lemma 15.17). -/
theorem wordMatChart_wholeFusedLact_pins_withCoupons (V : RecordVacua lawsb) {d : Fin (Rb).letters}
    (B : V.BlockLetterActs d) (hB : B.Obimod) (ξ : L.K) (k : (Rb).Perms) (v : V.V)
    (hH : V.host v = [d, (Rb).dual d, d, (Rb).dual d, d, (Rb).dual d, d, (Rb).dual d])
    (P : Bool → (Rb).OMap ([d, (Rb).dual d, d, (Rb).dual d] ++ [d]) ([d] ++ [d, (Rb).dual d, d, (Rb).dual d]))
    (F : Bool → (Rb).OMap [d, (Rb).dual d, d, (Rb).dual d] [(Rb).dual d, d])
    (hP : ∀ b, B.passD v b = otwist lawsb k (P b)) (hF : ∀ b, B.chart v b = otwist lawsb k (F b))
    (e₀ : (Rb).OMap (V.host v) (V.host v)) (he : V.e v = otwist lawsb k e₀)
    {uH uT uF uHT uG vG : List (Fin (Rw).letters)} (hh : V.host v = uH) (hwT : [d] = uT) (hwF : [(Rb).dual d] = uF)
    (hHT : uHT = uH ++ uT)
    (S : (Rw).OMap uHT uT)
    (hS : HEq S (ocomp laws (ocomp laws (ocomp laws (rightActD laws d B.hdd) (otensor laws (oid laws [d]) (F true)))
        (P true)) (otensor laws (oid laws [d, (Rb).dual d, d, (Rb).dual d])
          (ocomp laws (ocomp laws (rightActD laws d B.hdd) (otensor laws (oid laws [d]) (F false))) (P false)))))
    (E : (Rw).OMap uH uH) (hE : HEq e₀ E) (G : (Rw).OMap uG vG)
    (hG : HEq G (otensor laws (ocomp laws (ocast (Rw) hHT rfl S) (otensor laws E (oid laws uT))) (oid laws uF)))
    {m : Matrix (Rb).Reg ((Rb).Reg × (Rb).Reg) ℂ} (hm : ∀ i a b, L.complexEmbedding ((Rb).mul i (a, b)) = m i (a, b))
    {T : Type} [Fintype T] (bv : T → (Rb).Reg → ℂ) (Pin : T → Matrix (WordIdx (Rb).letterDim vG)
      (WordIdx (Rb).letterDim uG) ℂ) (hGv : (Rw).unitValC laws G = ∑ s, rightMulM m (bv s) ⊗ₖ Pin s)
    (hu : V.host v ++ [fusedX (Rb) d true, fusedY (Rb) d true] = uG)
    (hv : [fusedX (Rb) d true, fusedY (Rb) d true] = vG) :
    wordMatChart lawsb (wholeFusedLact B ξ v hH true) =
      ∑ s, rightMulM m (((Rb).slotAction k).map L.complexEmbedding *ᵥ bv s) ⊗ₖ
        (L.complexEmbedding ξ • (Pin s).submatrix (Equiv.cast (congrArg (WordIdx (Rb).letterDim) hv))
          (Equiv.cast (congrArg (WordIdx (Rb).letterDim) hu))) := by
  have hS' := V.turnedSideRU_eq_otwist B (fun _ => k) v hH P F hP hF
  have hR := (obimod_rightActD (laws := lawsb) d B.hdd).1
  have eP := (otwist_otwist_inv lawsb k (V.obimod_pass v ((Rb).dual d)).1).symm
  refine wordMatChart_wholeFusedLact_pins ξ hB v hH k ?_ hS' he eP true hm bv _ ?_
  · exact leftLinear_ocast _ _ (leftLinear_ocomp (laws := lawsb) (leftLinear_ocomp (laws := lawsb)
      (leftLinear_ocomp (laws := lawsb) hR _) _) _)
  have hw1 : V.host v ++ [d] = uH ++ uT := by subst hh hwT; rfl
  have hL : [d, (Rb).dual d, d, (Rb).dual d] ++ ([d, (Rb).dual d, d, (Rb).dual d] ++ [d]) = V.host v ++ [d] := by
    rw [hH]; rfl
  have eT : ocomp lawsb (ocomp lawsb (ocomp lawsb (rightActD lawsb d B.hdd) (otensor lawsb (oid lawsb [d]) (F true)))
        (P true)) (otensor lawsb (oid lawsb [d, (Rb).dual d, d, (Rb).dual d])
          (ocomp lawsb (ocomp lawsb (rightActD lawsb d B.hdd) (otensor lawsb (oid lawsb [d]) (F false))) (P false))) =
      ocomp laws (ocomp laws (ocomp laws (rightActD laws d B.hdd) (otensor laws (oid laws [d]) (F true)))
        (P true)) (otensor laws (oid laws [d, (Rb).dual d, d, (Rb).dual d])
          (ocomp laws (ocomp laws (rightActD laws d B.hdd) (otensor laws (oid laws [d]) (F false))) (P false))) := rfl
  have hS0 : HEq (ocast (Rb) hL rfl
      (ocomp lawsb (ocomp lawsb (ocomp lawsb (rightActD lawsb d B.hdd) (otensor lawsb (oid lawsb [d]) (F true)))
        (P true)) (otensor lawsb (oid lawsb [d, (Rb).dual d, d, (Rb).dual d])
          (ocomp lawsb (ocomp lawsb (rightActD lawsb d B.hdd) (otensor lawsb (oid lawsb [d]) (F false))) (P false)))))
      (ocast (Rw) hHT rfl S) :=
    (heq_ocast (R := Rb) hL rfl _).trans ((heq_of_eq eT).trans (hS.symm.trans (heq_ocast (R := Rw) hHT rfl S).symm))
  have hin := (heq_of_eq (one_smul L.K _)).trans (heq_ocomp_congr lawsb hw1 hw1 hwT hS0
    (heq_otensor_congr lawsb hh hh hwT hwT hE (heq_oid_congr lawsb hwT)))
  have hout := heq_otensor_congr lawsb hw1 hwT hwF hwF hin (heq_oid_congr lawsb hwF)
  have eG : otensor lawsb (ocomp lawsb (ocast (Rw) hHT rfl S) (otensor lawsb E (oid lawsb uT))) (oid lawsb uF) =
      otensor laws (ocomp laws (ocast (Rw) hHT rfl S) (otensor laws E (oid laws uT))) (oid laws uF) := rfl
  have hg := (heq_ocast (R := Rb) (List.append_assoc _ _ _) rfl _).trans (hout.trans ((heq_of_eq eG).trans hG.symm))
  exact RecordDatum.unitValC_pins_of_heq lawsb hu hv hg _ Pin hGv

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
