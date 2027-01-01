module

public import SymPlGH.Paper.Section14PlusRotDenFrames

/-!
# One port of the regrouping of the wraps (proof of Lemma 14.36, with Lemma 14.43)

The wrap by a port `q` (the cup of the string `X` of `q`, the colour wires of the two sides crossing `X`, a seam on each
side, and inside the regrouped wraps by the later ports) agrees with the regrouping by all the ports: the cup of `X`
with the cups of the later ports inside, the left side crossing all the ports with its seams, then the right side. The
parts are abstract: a cup `cupq`, crossings `chiL`, `chiR`, seams `sL`, `sR`, the cups `cups` of the later ports, the
sides `CL`, `CR` past the later ports and the inside `inner`. The seams and the right side move past the cups of the
later ports and past the left side (`deq_frame_swap`, Lemma 13.25).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum
open scoped BigOperators

attribute [local instance] Classical.propDecidable
attribute [local instance] PTData.grp

variable {n : ℕ} {S : CouponSignature n} {d : ℕ} {Dt : PTData S d} {X : CompressedExpansion S} {ws : WordProgram}

/-- **The wrap by one port with its seams**, around the regrouped wraps by the later ports. -/
def stepLHS (I0 IA IAR IAL IX IXd IR IRd cupq chiL chiR sL sR cups CL CR inner : CExpr S) : CExpr S :=
  .comp (.tensor IA cupq) (.comp (.tensor (.comp (.tensor IAR chiL) (.tensor chiR IAL)) IXd)
    (.tensor IX (.tensor (.comp (.comp (.tensor IAR sL) (.tensor sR IAL))
      (.comp (.tensor IA cups) (.comp (.tensor (.comp (.tensor IAR CL) (.tensor CR IAL)) IRd)
        (.tensor IR (.tensor inner IRd))))) IXd)))

/-- **The regrouped wraps by all the ports**: all cups, then the left side past all ports, then the right side. -/
def stepRHS (IA IAR IAL IX' IXd' IR IQ IQd cupq chiL chiR sL sR cups CL CR inner : CExpr S) : CExpr S :=
  .comp (.tensor IA (.comp cupq (.tensor IX' (.tensor cups IXd'))))
    (.comp (.tensor (.comp (.tensor IAR (.comp (.tensor chiL IR) (.tensor IX' (.comp (.tensor sL IR) CL))))
        (.tensor (.comp (.tensor chiR IR) (.tensor IX' (.comp (.tensor sR IR) CR))) IAL)) IQd)
      (.tensor IQ (.tensor inner IQd)))

section Step

variable {AR AL Xw Xd Rw Rd : List (Fin n)}
  {I0 IA IAR IAL IX IXd IX' IXd' IR IRd IQ IQd : CExpr S}
  {cupq chiL chiR sL sR cups CL CR inner : CExpr S} {ksL ksR kL kR kI : List PlusVarKey}


/-- **The wrap by one port as a chain of parts beside units.** -/
theorem step_lhs_chain
    (h0 : UnitOn Dt X ws I0 []) (hA : UnitOn Dt X ws IA (AR ++ AL)) (hAR : UnitOn Dt X ws IAR AR)
    (hAL : UnitOn Dt X ws IAL AL) (hX : UnitOn Dt X ws IX Xw) (hXd : UnitOn Dt X ws IXd Xd)
    (hR : UnitOn Dt X ws IR Rw) (hRd : UnitOn Dt X ws IRd Rd)
    (kcup : KOk X ws cupq []) (kchiL : KOk X ws chiL []) (kchiR : KOk X ws chiR []) (ksL' : KOk X ws sL ksL)
    (ksR' : KOk X ws sR ksR) (kcups : KOk X ws cups []) (kCL : KOk X ws CL kL) (kCR : KOk X ws CR kR)
    (kin : KOk X ws inner kI) :
    DEq Dt X ws (stepLHS I0 IA IAR IAL IX IXd IR IRd cupq chiL chiR sL sR cups CL CR inner)
      (ksL ++ ksR ++ kL ++ kR ++ kI)
      (layChain (besideU IA cupq I0, []) [(besideU IAR chiL IXd, []), (besideU I0 chiR (.tensor IAL IXd), []),
        (besideU (.tensor IX IAR) sL IXd, ksL), (besideU IX sR (.tensor IAL IXd), ksR),
        (besideU (.tensor IX IA) cups IXd, []), (besideU (.tensor IX IAR) CL (.tensor IRd IXd), kL),
        (besideU IX CR (.tensor IAL (.tensor IRd IXd)), kR), (besideU (.tensor IX IR) inner (.tensor IRd IXd), kI)])
      (ksL ++ ksR ++ kL ++ kR ++ kI) := by
  -- the layers
  have k1 : KOk X ws (besideU IA cupq I0) [] := kcup.wb hA h0
  have k2 : KOk X ws (besideU IAR chiL IXd) [] := kchiL.wb hAR hXd
  have k3 : KOk X ws (besideU I0 chiR (.tensor IAL IXd)) [] := kchiR.wb h0 (hAL.tensor hXd)
  have k4 : KOk X ws (besideU (.tensor IX IAR) sL IXd) ksL := ksL'.wb (hX.tensor hAR) hXd
  have k5 : KOk X ws (besideU IX sR (.tensor IAL IXd)) ksR := ksR'.wb hX (hAL.tensor hXd)
  have k6 : KOk X ws (besideU (.tensor IX IA) cups IXd) [] := kcups.wb (hX.tensor hA) hXd
  have k7 : KOk X ws (besideU (.tensor IX IAR) CL (.tensor IRd IXd)) kL := kCL.wb (hX.tensor hAR) (hRd.tensor hXd)
  have k8 : KOk X ws (besideU IX CR (.tensor IAL (.tensor IRd IXd))) kR :=
    kCR.wb hX (hAL.tensor (hRd.tensor hXd))
  have k9 : KOk X ws (besideU (.tensor IX IR) inner (.tensor IRd IXd)) kI := kin.wb (hX.tensor hR) (hRd.tensor hXd)
  -- the cup
  have P1 : DEq Dt X ws (.tensor IA cupq) [] (besideU IA cupq I0) [] := deq_tensor_left_frame hA hA h0 kcup
  -- the crossings
  have kchi : KOk X ws (.comp (.tensor IAR chiL) (.tensor chiR IAL)) [] :=
    (kchiL.unit_tensor hAR).comp (kchiR.tensor_unit hAL)
  have P23 : DEq Dt X ws (.tensor (.comp (.tensor IAR chiL) (.tensor chiR IAL)) IXd) []
      (.comp (besideU IAR chiL IXd) (besideU I0 chiR (.tensor IAL IXd))) [] := by
    have e1 : DEq Dt X ws (.tensor (.comp (.tensor IAR chiL) (.tensor chiR IAL)) IXd) []
        (besideU I0 (.comp (.tensor IAR chiL) (.tensor chiR IAL)) IXd) [] := deq_tensor_right_frame hXd h0 hXd kchi
    have e2 : DEq Dt X ws (besideU I0 (.comp (.tensor IAR chiL) (.tensor chiR IAL)) IXd) []
        (.comp (besideU I0 (.tensor IAR chiL) IXd) (besideU I0 (.tensor chiR IAL) IXd)) [] :=
      deq_frame_comp (kp := []) (kp' := []) h0 hXd h0 hXd h0 hXd (kchiL.unit_tensor hAR) (kchiR.tensor_unit hAL)
    have e3 : DEq Dt X ws (besideU I0 (.tensor IAR chiL) IXd) [] (besideU IAR chiL IXd) [] :=
      (DEq.besideU h0 hXd (deq_tensor_left_frame hAR hAR h0 kchiL) (kchiL.unit_tensor hAR) (kchiL.wb hAR h0)).trans
        (deq_frame_frame h0 hXd hAR h0 hAR hXd kchiL)
    have e4 : DEq Dt X ws (besideU I0 (.tensor chiR IAL) IXd) [] (besideU I0 chiR (.tensor IAL IXd)) [] :=
      (DEq.besideU h0 hXd (deq_tensor_right_frame hAL h0 hAL kchiR) (kchiR.tensor_unit hAL) (kchiR.wb h0 hAL)).trans
        (deq_frame_frame h0 hXd h0 hAL h0 (hAL.tensor hXd) kchiR)
    exact (e1.trans e2).trans ((deq_comp e3 e4 ((kchiL.unit_tensor hAR).wb h0 hXd) k2).keys (List.nil_append [])
      (List.nil_append []))
  -- the seams
  have kseam : KOk X ws (.comp (.tensor IAR sL) (.tensor sR IAL)) (ksL ++ ksR) :=
    (ksL'.unit_tensor hAR).comp (ksR'.tensor_unit hAL)
  have P45 : DEq Dt X ws (besideU IX (.comp (.tensor IAR sL) (.tensor sR IAL)) IXd) (ksL ++ ksR)
      (.comp (besideU (.tensor IX IAR) sL IXd) (besideU IX sR (.tensor IAL IXd))) (ksL ++ ksR) := by
    have e2 := deq_frame_comp hX hXd hX hXd hX hXd (ksL'.unit_tensor hAR) (ksR'.tensor_unit hAL)
    have e3 : DEq Dt X ws (besideU IX (.tensor IAR sL) IXd) ksL (besideU (.tensor IX IAR) sL IXd) ksL :=
      (DEq.besideU hX hXd (deq_tensor_left_frame hAR hAR h0 ksL') (ksL'.unit_tensor hAR) (ksL'.wb hAR h0)).trans
        (deq_frame_frame hX hXd hAR h0 (hX.tensor hAR) hXd ksL')
    have e4 : DEq Dt X ws (besideU IX (.tensor sR IAL) IXd) ksR (besideU IX sR (.tensor IAL IXd)) ksR :=
      (DEq.besideU hX hXd (deq_tensor_right_frame hAL h0 hAL ksR') (ksR'.tensor_unit hAL) (ksR'.wb h0 hAL)).trans
        (deq_frame_frame hX hXd h0 hAL (hX.of_eq (List.append_nil Xw).symm) (hAL.tensor hXd) ksR')
    exact e2.trans (deq_comp e3 e4 ((ksL'.unit_tensor hAR).wb hX hXd) k4)
  -- the later wraps
  have kcupsA : KOk X ws (.tensor IA cups) [] := kcups.unit_tensor hA
  have kCHI : KOk X ws (.comp (.tensor IAR CL) (.tensor CR IAL)) (kL ++ kR) :=
    (kCL.unit_tensor hAR).comp (kCR.tensor_unit hAL)
  have kB : KOk X ws (.tensor (.comp (.tensor IAR CL) (.tensor CR IAL)) IRd) (kL ++ kR) := kCHI.tensor_unit hRd
  have kC : KOk X ws (.tensor IR (.tensor inner IRd)) kI := (kin.tensor_unit hRd).unit_tensor hR
  have P6 : DEq Dt X ws (besideU IX (.tensor IA cups) IXd) [] (besideU (.tensor IX IA) cups IXd) [] :=
    (DEq.besideU hX hXd (deq_tensor_left_frame hA hA h0 kcups) kcupsA (kcups.wb hA h0)).trans
      (deq_frame_frame hX hXd hA h0 (hX.tensor hA) hXd kcups)
  have P78 : DEq Dt X ws (besideU IX (.tensor (.comp (.tensor IAR CL) (.tensor CR IAL)) IRd) IXd) (kL ++ kR)
      (.comp (besideU (.tensor IX IAR) CL (.tensor IRd IXd)) (besideU IX CR (.tensor IAL (.tensor IRd IXd))))
      (kL ++ kR) := by
    have e1 : DEq Dt X ws (besideU IX (.tensor (.comp (.tensor IAR CL) (.tensor CR IAL)) IRd) IXd) (kL ++ kR)
        (besideU IX (.comp (.tensor IAR CL) (.tensor CR IAL)) (.tensor IRd IXd)) (kL ++ kR) :=
      (DEq.besideU hX hXd (deq_tensor_right_frame hRd h0 hRd kCHI) kB (kCHI.wb h0 hRd)).trans
        (deq_frame_frame hX hXd h0 hRd (hX.of_eq (List.append_nil Xw).symm) (hRd.tensor hXd) kCHI)
    have e2 := deq_frame_comp hX (hRd.tensor hXd) hX (hRd.tensor hXd) hX (hRd.tensor hXd)
      (kCL.unit_tensor hAR) (kCR.tensor_unit hAL)
    have e3 : DEq Dt X ws (besideU IX (.tensor IAR CL) (.tensor IRd IXd)) kL
        (besideU (.tensor IX IAR) CL (.tensor IRd IXd)) kL :=
      (DEq.besideU hX (hRd.tensor hXd) (deq_tensor_left_frame hAR hAR h0 kCL) (kCL.unit_tensor hAR)
        (kCL.wb hAR h0)).trans (deq_frame_frame hX (hRd.tensor hXd) hAR h0 (hX.tensor hAR) (hRd.tensor hXd) kCL)
    have e4 : DEq Dt X ws (besideU IX (.tensor CR IAL) (.tensor IRd IXd)) kR
        (besideU IX CR (.tensor IAL (.tensor IRd IXd))) kR :=
      (DEq.besideU hX (hRd.tensor hXd) (deq_tensor_right_frame hAL h0 hAL kCR) (kCR.tensor_unit hAL)
        (kCR.wb h0 hAL)).trans (deq_frame_frame hX (hRd.tensor hXd) h0 hAL (hX.of_eq (List.append_nil Xw).symm)
          (hAL.tensor (hRd.tensor hXd)) kCR)
    exact (e1.trans e2).trans (deq_comp e3 e4 ((kCL.unit_tensor hAR).wb hX (hRd.tensor hXd)) k7)
  have P9 : DEq Dt X ws (besideU IX (.tensor IR (.tensor inner IRd)) IXd) kI
      (besideU (.tensor IX IR) inner (.tensor IRd IXd)) kI :=
    deq_frame_frame hX hXd hR hRd (hX.tensor hR) (hRd.tensor hXd) kin
  have PW : DEq Dt X ws (besideU IX (.comp (.tensor IA cups) (.comp (.tensor (.comp (.tensor IAR CL)
      (.tensor CR IAL)) IRd) (.tensor IR (.tensor inner IRd)))) IXd) (kL ++ kR ++ kI)
      (layChain (besideU (.tensor IX IA) cups IXd, []) [(besideU (.tensor IX IAR) CL (.tensor IRd IXd), kL),
        (besideU IX CR (.tensor IAL (.tensor IRd IXd)), kR), (besideU (.tensor IX IR) inner (.tensor IRd IXd), kI)])
      (kL ++ kR ++ kI) := by
    have e1 := deq_frame_comp hX hXd hX hXd hX hXd kcupsA (kB.comp kC)
    have e2 := deq_frame_comp hX hXd hX hXd hX hXd kB kC
    have e3 := deq_chain_append (Dt := Dt) (besideU (.tensor IX IAR) CL (.tensor IRd IXd), kL)
      [(besideU IX CR (.tensor IAL (.tensor IRd IXd)), kR)] (besideU (.tensor IX IR) inner (.tensor IRd IXd), kI) []
      k7 (by intro l hl; simp at hl; subst hl; exact k8)
    have e23 : DEq Dt X ws (besideU IX (.comp (.tensor (.comp (.tensor IAR CL) (.tensor CR IAL)) IRd)
        (.tensor IR (.tensor inner IRd))) IXd) (kL ++ kR ++ kI)
        (layChain (besideU (.tensor IX IAR) CL (.tensor IRd IXd), kL)
          [(besideU IX CR (.tensor IAL (.tensor IRd IXd)), kR), (besideU (.tensor IX IR) inner (.tensor IRd IXd), kI)])
        (kL ++ kR ++ kI) :=
      (e2.trans (deq_comp P78 P9 (kB.wb hX hXd) (k7.comp k8))).trans (e3.keys (k₁ := (kL ++ kR ++ kI)) (k₁' := (kL ++ kR ++ kI))
        (by simp [layKeys]) (by simp [layKeys]))
    exact (e1.keys (k₁ := (kL ++ kR ++ kI)) (k₁' := (kL ++ kR ++ kI)) (by simp) (by simp)).trans
      ((deq_comp P6 e23 (kcupsA.wb hX hXd) k6).keys (k₁ := (kL ++ kR ++ kI)) (k₁' := (kL ++ kR ++ kI)) (by simp) (by simp [layKeys]))
  -- assembly
  have PM : DEq Dt X ws (besideU IX (.comp (.comp (.tensor IAR sL) (.tensor sR IAL))
      (.comp (.tensor IA cups) (.comp (.tensor (.comp (.tensor IAR CL) (.tensor CR IAL)) IRd)
        (.tensor IR (.tensor inner IRd))))) IXd) (ksL ++ ksR ++ kL ++ kR ++ kI)
      (layChain (besideU (.tensor IX IAR) sL IXd, ksL) [(besideU IX sR (.tensor IAL IXd), ksR),
        (besideU (.tensor IX IA) cups IXd, []), (besideU (.tensor IX IAR) CL (.tensor IRd IXd), kL),
        (besideU IX CR (.tensor IAL (.tensor IRd IXd)), kR), (besideU (.tensor IX IR) inner (.tensor IRd IXd), kI)])
      (ksL ++ ksR ++ kL ++ kR ++ kI) := by
    have kW : KOk X ws (.comp (.tensor IA cups) (.comp (.tensor (.comp (.tensor IAR CL) (.tensor CR IAL)) IRd)
        (.tensor IR (.tensor inner IRd)))) (kL ++ kR ++ kI) := by
      have := kcupsA.comp (kB.comp kC)
      simpa using this
    have e1 := deq_frame_comp hX hXd hX hXd hX hXd kseam kW
    have e2 := deq_comp P45 PW (kseam.wb hX hXd) (k4.comp k5)
    have e3 := deq_chain_append (Dt := Dt) (besideU (.tensor IX IAR) sL IXd, ksL)
      [(besideU IX sR (.tensor IAL IXd), ksR)] (besideU (.tensor IX IA) cups IXd, [])
      [(besideU (.tensor IX IAR) CL (.tensor IRd IXd), kL), (besideU IX CR (.tensor IAL (.tensor IRd IXd)), kR),
        (besideU (.tensor IX IR) inner (.tensor IRd IXd), kI)] k4 (by intro l hl; simp at hl; subst hl; exact k5)
    exact ((e1.trans e2).keys (k₁ := (ksL ++ ksR ++ kL ++ kR ++ kI)) (k₁' := (ksL ++ ksR ++ kL ++ kR ++ kI)) (by simp) (by simp [layKeys])).trans
      (e3.keys (k₁ := (ksL ++ ksR ++ kL ++ kR ++ kI)) (k₁' := (ksL ++ ksR ++ kL ++ kR ++ kI)) (by simp [layKeys]) (by simp [layKeys]))
  have e1 := deq_comp P23 PM (kchi.tensor_unit hXd) (k2.comp k3)
  have e2 := deq_chain_append (Dt := Dt) (besideU IAR chiL IXd, []) [(besideU I0 chiR (.tensor IAL IXd), [])]
    (besideU (.tensor IX IAR) sL IXd, ksL)
    [(besideU IX sR (.tensor IAL IXd), ksR), (besideU (.tensor IX IA) cups IXd, []),
      (besideU (.tensor IX IAR) CL (.tensor IRd IXd), kL), (besideU IX CR (.tensor IAL (.tensor IRd IXd)), kR),
      (besideU (.tensor IX IR) inner (.tensor IRd IXd), kI)] k2 (by intro l hl; simp at hl; subst hl; exact k3)
  have e12 := (e1.keys (k₁ := (ksL ++ ksR ++ kL ++ kR ++ kI)) (k₁' := (ksL ++ ksR ++ kL ++ kR ++ kI)) (by simp) (by simp [layKeys])).trans
    (e2.keys (k₁ := (ksL ++ ksR ++ kL ++ kR ++ kI)) (k₁' := (ksL ++ ksR ++ kL ++ kR ++ kI)) (by simp [layKeys]) (by simp [layKeys]))
  exact (deq_comp P1 e12 (kcup.unit_tensor hA) k1).keys (k₁ := (ksL ++ ksR ++ kL ++ kR ++ kI)) (k₁' := (ksL ++ ksR ++ kL ++ kR ++ kI)) (by simp) (by simp [layKeys])

/-- **The regrouped wraps by all the ports as a chain of parts beside units.** -/
theorem step_rhs_chain
    (h0 : UnitOn Dt X ws I0 []) (hA : UnitOn Dt X ws IA (AR ++ AL)) (hAR : UnitOn Dt X ws IAR AR)
    (hAL : UnitOn Dt X ws IAL AL) (hX' : UnitOn Dt X ws IX' Xw) (hXd' : UnitOn Dt X ws IXd' Xd)
    (hR : UnitOn Dt X ws IR Rw) (hQ : UnitOn Dt X ws IQ (Xw ++ Rw)) (hQd : UnitOn Dt X ws IQd (Rd ++ Xd))
    (kcup : KOk X ws cupq []) (kchiL : KOk X ws chiL []) (kchiR : KOk X ws chiR []) (ksL' : KOk X ws sL ksL)
    (ksR' : KOk X ws sR ksR) (kcups : KOk X ws cups []) (kCL : KOk X ws CL kL) (kCR : KOk X ws CR kR)
    (kin : KOk X ws inner kI) :
    DEq Dt X ws (stepRHS IA IAR IAL IX' IXd' IR IQ IQd cupq chiL chiR sL sR cups CL CR inner)
      (ksL ++ kL ++ ksR ++ kR ++ kI)
      (layChain (besideU IA cupq I0, []) [(besideU (.tensor IA IX') cups IXd', []),
        (besideU IAR chiL (.tensor IR IQd), []), (besideU (.tensor IAR IX') sL (.tensor IR IQd), ksL),
        (besideU (.tensor IAR IX') CL IQd, kL), (besideU I0 chiR (.tensor IR (.tensor IAL IQd)), []),
        (besideU IX' sR (.tensor IR (.tensor IAL IQd)), ksR), (besideU IX' CR (.tensor IAL IQd), kR),
        (besideU IQ inner IQd, kI)])
      (ksL ++ kL ++ ksR ++ kR ++ kI) := by
  have k1 : KOk X ws (besideU IA cupq I0) [] := kcup.wb hA h0
  have k2 : KOk X ws (besideU (.tensor IA IX') cups IXd') [] := kcups.wb (hA.tensor hX') hXd'
  have k3 : KOk X ws (besideU IAR chiL (.tensor IR IQd)) [] := kchiL.wb hAR (hR.tensor hQd)
  have k4 : KOk X ws (besideU (.tensor IAR IX') sL (.tensor IR IQd)) ksL := ksL'.wb (hAR.tensor hX') (hR.tensor hQd)
  have k5 : KOk X ws (besideU (.tensor IAR IX') CL IQd) kL := kCL.wb (hAR.tensor hX') hQd
  have k6 : KOk X ws (besideU I0 chiR (.tensor IR (.tensor IAL IQd))) [] := kchiR.wb h0 (hR.tensor (hAL.tensor hQd))
  have k7 : KOk X ws (besideU IX' sR (.tensor IR (.tensor IAL IQd))) ksR := ksR'.wb hX' (hR.tensor (hAL.tensor hQd))
  have k8 : KOk X ws (besideU IX' CR (.tensor IAL IQd)) kR := kCR.wb hX' (hAL.tensor hQd)
  have k9 : KOk X ws (besideU IQ inner IQd) kI := kin.wb hQ hQd
  -- the cups
  have kcs : KOk X ws (.tensor IX' (.tensor cups IXd')) [] := kcups.wb hX' hXd'
  have P12 : DEq Dt X ws (.tensor IA (.comp cupq (.tensor IX' (.tensor cups IXd')))) []
      (.comp (besideU IA cupq I0) (besideU (.tensor IA IX') cups IXd')) [] := by
    have e1 := deq_tensor_left_frame hA hA h0 (kcup.comp kcs)
    have e2 : DEq Dt X ws (besideU IA (.comp cupq (.tensor IX' (.tensor cups IXd'))) I0) []
        (.comp (besideU IA cupq I0) (besideU IA (besideU IX' cups IXd') I0)) [] :=
      deq_frame_comp (kp := []) (kp' := []) hA h0 hA h0 hA h0 kcup kcs
    have e3 : DEq Dt X ws (besideU IA (besideU IX' cups IXd') I0) [] (besideU (.tensor IA IX') cups IXd') [] :=
      deq_frame_frame hA h0 hX' hXd' (hA.tensor hX') (hXd'.of_eq (List.append_nil Xd).symm) kcups
    exact (e1.trans e2).trans ((deq_comp (DEq.refl _ _) e3 k1 k1).keys (List.nil_append []) (List.nil_append []))
  -- the left side
  have kchiLR : KOk X ws (.tensor chiL IR) [] := kchiL.tensor_unit hR
  have ksLR : KOk X ws (.tensor sL IR) ksL := ksL'.tensor_unit hR
  have kSC : KOk X ws (.comp (.tensor sL IR) CL) (ksL ++ kL) := ksLR.comp kCL
  have kXSC : KOk X ws (.tensor IX' (.comp (.tensor sL IR) CL)) (ksL ++ kL) := kSC.unit_tensor hX'
  have kCLf : KOk X ws (.comp (.tensor chiL IR) (.tensor IX' (.comp (.tensor sL IR) CL))) (ksL ++ kL) := by
    have := kchiLR.comp kXSC
    simpa using this
  have PL : DEq Dt X ws (besideU IAR (.comp (.tensor chiL IR) (.tensor IX' (.comp (.tensor sL IR) CL))) IQd)
      (ksL ++ kL)
      (layChain (besideU IAR chiL (.tensor IR IQd), []) [(besideU (.tensor IAR IX') sL (.tensor IR IQd), ksL),
        (besideU (.tensor IAR IX') CL IQd, kL)]) (ksL ++ kL) := by
    have e1 : DEq Dt X ws (besideU IAR (.comp (.tensor chiL IR) (.tensor IX' (.comp (.tensor sL IR) CL))) IQd)
        (ksL ++ kL) (.comp (besideU IAR (.tensor chiL IR) IQd) (besideU IAR (.tensor IX' (.comp (.tensor sL IR) CL))
          IQd)) (ksL ++ kL) :=
      (deq_frame_comp hAR hQd hAR hQd hAR hQd kchiLR kXSC).keys (List.nil_append _) (List.nil_append _)
    have e2 : DEq Dt X ws (besideU IAR (.tensor chiL IR) IQd) [] (besideU IAR chiL (.tensor IR IQd)) [] :=
      (DEq.besideU hAR hQd (deq_tensor_right_frame hR h0 hR kchiL) kchiLR (kchiL.wb h0 hR)).trans
        (deq_frame_frame hAR hQd h0 hR (hAR.of_eq (List.append_nil AR).symm) (hR.tensor hQd) kchiL)
    have e3 : DEq Dt X ws (besideU IAR (.tensor IX' (.comp (.tensor sL IR) CL)) IQd) (ksL ++ kL)
        (layChain (besideU (.tensor IAR IX') sL (.tensor IR IQd), ksL) [(besideU (.tensor IAR IX') CL IQd, kL)])
        (ksL ++ kL) := by
      have f1 : DEq Dt X ws (besideU IAR (.tensor IX' (.comp (.tensor sL IR) CL)) IQd) (ksL ++ kL)
          (besideU (.tensor IAR IX') (.comp (.tensor sL IR) CL) IQd) (ksL ++ kL) :=
        (DEq.besideU hAR hQd (deq_tensor_left_frame hX' hX' h0 kSC) kXSC (kSC.wb hX' h0)).trans
          (deq_frame_frame hAR hQd hX' h0 (hAR.tensor hX') hQd kSC)
      have f2 := deq_frame_comp (hAR.tensor hX') hQd (hAR.tensor hX') hQd (hAR.tensor hX') hQd ksLR kCL
      have f3 : DEq Dt X ws (besideU (.tensor IAR IX') (.tensor sL IR) IQd) ksL
          (besideU (.tensor IAR IX') sL (.tensor IR IQd)) ksL :=
        (DEq.besideU (hAR.tensor hX') hQd (deq_tensor_right_frame hR h0 hR ksL') ksLR (ksL'.wb h0 hR)).trans
          (deq_frame_frame (hAR.tensor hX') hQd h0 hR ((hAR.tensor hX').of_eq (List.append_nil _).symm)
            (hR.tensor hQd) ksL')
      exact (f1.trans f2).trans (deq_comp f3 (DEq.refl _ _) (ksLR.wb (hAR.tensor hX') hQd) k4)
    exact e1.trans ((deq_comp e2 e3 (kchiLR.wb hAR hQd) k3).keys (List.nil_append _) (List.nil_append _))
  -- the right side
  have kchiRR : KOk X ws (.tensor chiR IR) [] := kchiR.tensor_unit hR
  have ksRR : KOk X ws (.tensor sR IR) ksR := ksR'.tensor_unit hR
  have kSCR : KOk X ws (.comp (.tensor sR IR) CR) (ksR ++ kR) := ksRR.comp kCR
  have kXSCR : KOk X ws (.tensor IX' (.comp (.tensor sR IR) CR)) (ksR ++ kR) := kSCR.unit_tensor hX'
  have kCRf : KOk X ws (.comp (.tensor chiR IR) (.tensor IX' (.comp (.tensor sR IR) CR))) (ksR ++ kR) := by
    have := kchiRR.comp kXSCR
    simpa using this
  have hALQ := hAL.tensor hQd
  have PR : DEq Dt X ws (besideU I0 (.comp (.tensor chiR IR) (.tensor IX' (.comp (.tensor sR IR) CR)))
      (.tensor IAL IQd)) (ksR ++ kR)
      (layChain (besideU I0 chiR (.tensor IR (.tensor IAL IQd)), []) [(besideU IX' sR (.tensor IR (.tensor IAL IQd)), ksR),
        (besideU IX' CR (.tensor IAL IQd), kR)]) (ksR ++ kR) := by
    have e1 : DEq Dt X ws (besideU I0 (.comp (.tensor chiR IR) (.tensor IX' (.comp (.tensor sR IR) CR)))
        (.tensor IAL IQd)) (ksR ++ kR) (.comp (besideU I0 (.tensor chiR IR) (.tensor IAL IQd))
          (besideU I0 (.tensor IX' (.comp (.tensor sR IR) CR)) (.tensor IAL IQd))) (ksR ++ kR) :=
      (deq_frame_comp h0 hALQ h0 hALQ h0 hALQ kchiRR kXSCR).keys (List.nil_append _) (List.nil_append _)
    have e2 : DEq Dt X ws (besideU I0 (.tensor chiR IR) (.tensor IAL IQd)) []
        (besideU I0 chiR (.tensor IR (.tensor IAL IQd))) [] :=
      (DEq.besideU h0 hALQ (deq_tensor_right_frame hR h0 hR kchiR) kchiRR (kchiR.wb h0 hR)).trans
        (deq_frame_frame h0 hALQ h0 hR h0 (hR.tensor hALQ) kchiR)
    have e3 : DEq Dt X ws (besideU I0 (.tensor IX' (.comp (.tensor sR IR) CR)) (.tensor IAL IQd)) (ksR ++ kR)
        (layChain (besideU IX' sR (.tensor IR (.tensor IAL IQd)), ksR) [(besideU IX' CR (.tensor IAL IQd), kR)])
        (ksR ++ kR) := by
      have f1 : DEq Dt X ws (besideU I0 (.tensor IX' (.comp (.tensor sR IR) CR)) (.tensor IAL IQd)) (ksR ++ kR)
          (besideU IX' (.comp (.tensor sR IR) CR) (.tensor IAL IQd)) (ksR ++ kR) :=
        (DEq.besideU h0 hALQ (deq_tensor_left_frame hX' hX' h0 kSCR) kXSCR (kSCR.wb hX' h0)).trans
          (deq_frame_frame h0 hALQ hX' h0 hX' hALQ kSCR)
      have f2 := deq_frame_comp hX' hALQ hX' hALQ hX' hALQ ksRR kCR
      have f3 : DEq Dt X ws (besideU IX' (.tensor sR IR) (.tensor IAL IQd)) ksR
          (besideU IX' sR (.tensor IR (.tensor IAL IQd))) ksR :=
        (DEq.besideU hX' hALQ (deq_tensor_right_frame hR h0 hR ksR') ksRR (ksR'.wb h0 hR)).trans
          (deq_frame_frame hX' hALQ h0 hR (hX'.of_eq (List.append_nil _).symm) (hR.tensor hALQ) ksR')
      exact (f1.trans f2).trans (deq_comp f3 (DEq.refl _ _) (ksRR.wb hX' hALQ) k7)
    exact e1.trans ((deq_comp e2 e3 (kchiRR.wb h0 hALQ) k6).keys (List.nil_append _) (List.nil_append _))
  -- the two sides
  have kCHI : KOk X ws (.comp (.tensor IAR (.comp (.tensor chiL IR) (.tensor IX' (.comp (.tensor sL IR) CL))))
      (.tensor (.comp (.tensor chiR IR) (.tensor IX' (.comp (.tensor sR IR) CR))) IAL)) (ksL ++ kL ++ (ksR ++ kR)) :=
    (kCLf.unit_tensor hAR).comp (kCRf.tensor_unit hAL)
  have PS : DEq Dt X ws (.tensor (.comp (.tensor IAR (.comp (.tensor chiL IR) (.tensor IX' (.comp (.tensor sL IR) CL))))
      (.tensor (.comp (.tensor chiR IR) (.tensor IX' (.comp (.tensor sR IR) CR))) IAL)) IQd) (ksL ++ kL ++ (ksR ++ kR))
      (layChain (besideU IAR chiL (.tensor IR IQd), []) [(besideU (.tensor IAR IX') sL (.tensor IR IQd), ksL),
        (besideU (.tensor IAR IX') CL IQd, kL), (besideU I0 chiR (.tensor IR (.tensor IAL IQd)), []),
        (besideU IX' sR (.tensor IR (.tensor IAL IQd)), ksR), (besideU IX' CR (.tensor IAL IQd), kR)])
      (ksL ++ kL ++ (ksR ++ kR)) := by
    have e1 := deq_tensor_right_frame hQd h0 hQd kCHI
    have e2 := deq_frame_comp h0 hQd h0 hQd h0 hQd (kCLf.unit_tensor hAR) (kCRf.tensor_unit hAL)
    have e3 : DEq Dt X ws (besideU I0 (.tensor IAR (.comp (.tensor chiL IR) (.tensor IX' (.comp (.tensor sL IR) CL))))
        IQd) (ksL ++ kL) (besideU IAR (.comp (.tensor chiL IR) (.tensor IX' (.comp (.tensor sL IR) CL))) IQd)
        (ksL ++ kL) :=
      (DEq.besideU h0 hQd (deq_tensor_left_frame hAR hAR h0 kCLf) (kCLf.unit_tensor hAR) (kCLf.wb hAR h0)).trans
        (deq_frame_frame h0 hQd hAR h0 hAR hQd kCLf)
    have e4 : DEq Dt X ws (besideU I0 (.tensor (.comp (.tensor chiR IR) (.tensor IX' (.comp (.tensor sR IR) CR))) IAL)
        IQd) (ksR ++ kR) (besideU I0 (.comp (.tensor chiR IR) (.tensor IX' (.comp (.tensor sR IR) CR)))
          (.tensor IAL IQd)) (ksR ++ kR) :=
      (DEq.besideU h0 hQd (deq_tensor_right_frame hAL h0 hAL kCRf) (kCRf.tensor_unit hAL) (kCRf.wb h0 hAL)).trans
        (deq_frame_frame h0 hQd h0 hAL h0 hALQ kCRf)
    have e5 := deq_chain_append (Dt := Dt) (besideU IAR chiL (.tensor IR IQd), [])
      [(besideU (.tensor IAR IX') sL (.tensor IR IQd), ksL), (besideU (.tensor IAR IX') CL IQd, kL)]
      (besideU I0 chiR (.tensor IR (.tensor IAL IQd)), [])
      [(besideU IX' sR (.tensor IR (.tensor IAL IQd)), ksR), (besideU IX' CR (.tensor IAL IQd), kR)] k3
      (by intro l hl; simp at hl; rcases hl with rfl | rfl; exact k4; exact k5)
    have e34 := deq_comp (e3.trans PL) (e4.trans PR) ((kCLf.unit_tensor hAR).wb h0 hQd) (k3.comp (k4.comp k5))
    exact (e1.trans (e2.trans e34)).trans (e5.keys (k₁ := ksL ++ kL ++ (ksR ++ kR))
      (k₁' := ksL ++ kL ++ (ksR ++ kR)) (by simp [layKeys]) (by simp [layKeys]))
  -- assembly
  have kT : KOk X ws (.tensor IQ (.tensor inner IQd)) kI := k9
  have e1 := deq_chain_append (Dt := Dt) (besideU IAR chiL (.tensor IR IQd), [])
    [(besideU (.tensor IAR IX') sL (.tensor IR IQd), ksL), (besideU (.tensor IAR IX') CL IQd, kL),
      (besideU I0 chiR (.tensor IR (.tensor IAL IQd)), []), (besideU IX' sR (.tensor IR (.tensor IAL IQd)), ksR),
      (besideU IX' CR (.tensor IAL IQd), kR)] (besideU IQ inner IQd, kI) [] k3
    (by intro l hl; simp at hl; rcases hl with rfl | rfl | rfl | rfl | rfl <;> assumption)
  have kPS : KOk X ws (layChain (besideU IAR chiL (.tensor IR IQd), [])
      [(besideU (.tensor IAR IX') sL (.tensor IR IQd), ksL), (besideU (.tensor IAR IX') CL IQd, kL),
        (besideU I0 chiR (.tensor IR (.tensor IAL IQd)), []), (besideU IX' sR (.tensor IR (.tensor IAL IQd)), ksR),
        (besideU IX' CR (.tensor IAL IQd), kR)]) (ksL ++ kL ++ (ksR ++ kR)) := by
    have := KOk.chain (X := X) (ws := ws) (besideU IAR chiL (.tensor IR IQd), [])
      [(besideU (.tensor IAR IX') sL (.tensor IR IQd), ksL), (besideU (.tensor IAR IX') CL IQd, kL),
        (besideU I0 chiR (.tensor IR (.tensor IAL IQd)), []), (besideU IX' sR (.tensor IR (.tensor IAL IQd)), ksR),
        (besideU IX' CR (.tensor IAL IQd), kR)] k3
      (by intro l hl; simp at hl; rcases hl with rfl | rfl | rfl | rfl | rfl <;> assumption)
    simpa [layKeys] using this
  have e2 := deq_comp PS (DEq.refl (besideU IQ inner IQd) kI) (kCHI.tensor_unit hQd) kPS
  have e12 := e2.trans (e1.keys (k₁ := ksL ++ kL ++ (ksR ++ kR) ++ kI) (k₁' := ksL ++ kL ++ (ksR ++ kR) ++ kI)
    (by simp [layKeys]) (by simp [layKeys]))
  have e3 := deq_chain_append (Dt := Dt) (besideU IA cupq I0, []) [(besideU (.tensor IA IX') cups IXd', [])]
    (besideU IAR chiL (.tensor IR IQd), [])
    [(besideU (.tensor IAR IX') sL (.tensor IR IQd), ksL), (besideU (.tensor IAR IX') CL IQd, kL),
      (besideU I0 chiR (.tensor IR (.tensor IAL IQd)), []), (besideU IX' sR (.tensor IR (.tensor IAL IQd)), ksR),
      (besideU IX' CR (.tensor IAL IQd), kR), (besideU IQ inner IQd, kI)] k1
    (by intro l hl; simp at hl; subst hl; exact k2)
  have e4 := deq_comp P12 e12 ((kcup.comp kcs).unit_tensor hA) (k1.comp k2)
  exact (e4.keys (k₁ := ksL ++ kL ++ ksR ++ kR ++ kI) (k₁' := ksL ++ kL ++ ksR ++ kR ++ kI) (by simp)
    (by simp [layKeys])).trans (e3.keys (k₁ := ksL ++ kL ++ ksR ++ kR ++ kI) (k₁' := ksL ++ kL ++ ksR ++ kR ++ kI)
      (by simp [layKeys]) (by simp [layKeys]))

/-- **The parts of the wrap by one port moved into the order of the regrouping.** -/
theorem step_swaps (hP : ∀ l a, (Dt.P l a).PassLeft (Dt.R.regAlgebra Dt.laws))
    (h0 : UnitOn Dt X ws I0 []) (hA : UnitOn Dt X ws IA (AR ++ AL)) (hAR : UnitOn Dt X ws IAR AR)
    (hAL : UnitOn Dt X ws IAL AL) (hX : UnitOn Dt X ws IX Xw) (hXd : UnitOn Dt X ws IXd Xd)
    (hX' : UnitOn Dt X ws IX' Xw) (hXd' : UnitOn Dt X ws IXd' Xd) (hR : UnitOn Dt X ws IR Rw)
    (hRd : UnitOn Dt X ws IRd Rd) (hQ : UnitOn Dt X ws IQ (Xw ++ Rw)) (hQd : UnitOn Dt X ws IQd (Rd ++ Xd))
    (wchiL : Words X ws chiL (AL ++ Xw) (Xw ++ AL)) (wchiR : Words X ws chiR (AR ++ Xw) (Xw ++ AR))
    (wsL : Words X ws sL AL AL) (wsR : Words X ws sR AR AR) (wcups : Words X ws cups [] (Rw ++ Rd))
    (wCL : Words X ws CL (AL ++ Rw) (Rw ++ AL))
    (kcup : KOk X ws cupq []) (kchiL : KOk X ws chiL []) (kchiR : KOk X ws chiR []) (ksL' : KOk X ws sL ksL)
    (ksR' : KOk X ws sR ksR) (kcups : KOk X ws cups []) (kCL : KOk X ws CL kL) (kCR : KOk X ws CR kR)
    (kin : KOk X ws inner kI)
    (rsL : RLc Dt X ws sL ksL) (rsR : RLc Dt X ws sR ksR) (lcups : LCc Dt X ws cups []) (ucups : UTc Dt X ws cups)
    (lCL : LCc Dt X ws CL kL) (uCL : UTc Dt X ws CL) :
    DEq Dt X ws
      (layChain (besideU IA cupq I0, []) [(besideU IAR chiL IXd, []), (besideU I0 chiR (.tensor IAL IXd), []),
        (besideU (.tensor IX IAR) sL IXd, ksL), (besideU IX sR (.tensor IAL IXd), ksR),
        (besideU (.tensor IX IA) cups IXd, []), (besideU (.tensor IX IAR) CL (.tensor IRd IXd), kL),
        (besideU IX CR (.tensor IAL (.tensor IRd IXd)), kR), (besideU (.tensor IX IR) inner (.tensor IRd IXd), kI)])
      (ksL ++ ksR ++ kL ++ kR ++ kI)
      (layChain (besideU IA cupq I0, []) [(besideU (.tensor IA IX') cups IXd', []),
        (besideU IAR chiL (.tensor IR IQd), []), (besideU (.tensor IAR IX') sL (.tensor IR IQd), ksL),
        (besideU (.tensor IAR IX') CL IQd, kL), (besideU I0 chiR (.tensor IR (.tensor IAL IQd)), []),
        (besideU IX' sR (.tensor IR (.tensor IAL IQd)), ksR), (besideU IX' CR (.tensor IAL IQd), kR),
        (besideU IQ inner IQd, kI)])
      (ksL ++ kL ++ ksR ++ kR ++ kI) := by
  -- units
  have hRR := hR.tensor hRd
  have JL := hAL.tensor (hRR.tensor hXd)
  -- keys of the layers
  have k1 : KOk X ws (besideU IA cupq I0) [] := kcup.wb hA h0
  have k2 : KOk X ws (besideU IAR chiL IXd) [] := kchiL.wb hAR hXd
  have k3 : KOk X ws (besideU I0 chiR (.tensor IAL IXd)) [] := kchiR.wb h0 (hAL.tensor hXd)
  have k4 : KOk X ws (besideU (.tensor IX IAR) sL IXd) ksL := ksL'.wb (hX.tensor hAR) hXd
  have k5 : KOk X ws (besideU IX sR (.tensor IAL IXd)) ksR := ksR'.wb hX (hAL.tensor hXd)
  have k6 : KOk X ws (besideU (.tensor IX IA) cups IXd) [] := kcups.wb (hX.tensor hA) hXd
  have k7 : KOk X ws (besideU (.tensor IX IAR) CL (.tensor IRd IXd)) kL := kCL.wb (hX.tensor hAR) (hRd.tensor hXd)
  -- S1: the cups of the later ports before the right seam
  have S1 := deq_frame_swap (Dt := Dt) (a := Xw) (b := Xd) (m := AL) (ux := AR) (vx := AR) (uy := [])
    (vy := Rw ++ Rd) (J₅ := .tensor IX IA) (J₆ := IXd) (J₇ := IX) (J₈ := .tensor IAL (.tensor (.tensor IR IRd) IXd))
    hP hAL ⟨_, hAR⟩ ⟨_, hAR⟩ ⟨_, h0⟩ ⟨_, hRR⟩ hX ((hAL.tensor hXd).of_eq (by simp))
    ((hX.tensor hA).of_eq (by simp)) hXd ((hX.tensor hA).of_eq (by simp)) hXd hX (JL.of_eq (by simp))
    wsR wcups ksR' kcups rsR lcups ucups
  have kS5a : KOk X ws (besideU IX sR (.tensor IAL (.tensor (.tensor IR IRd) IXd))) ksR := ksR'.wb hX JL
  have C1 := deq_chain_at (Dt := Dt) (besideU IA cupq I0, [])
    (a := (besideU IX sR (.tensor IAL IXd), ksR)) (b := (besideU (.tensor IX IA) cups IXd, []))
    (a' := (besideU (.tensor IX IA) cups IXd, [])) (b' := (besideU IX sR (.tensor IAL (.tensor (.tensor IR IRd) IXd)), ksR))
    [(besideU IAR chiL IXd, []), (besideU I0 chiR (.tensor IAL IXd), []), (besideU (.tensor IX IAR) sL IXd, ksL)]
    [(besideU (.tensor IX IAR) CL (.tensor IRd IXd), kL), (besideU IX CR (.tensor IAL (.tensor IRd IXd)), kR),
      (besideU (.tensor IX IR) inner (.tensor IRd IXd), kI)] k1
    (by intro l hl; simp at hl; rcases hl with rfl | rfl | rfl <;> assumption) S1 k5 k6 k6 kS5a
  -- S2: the cups of the later ports before the left seam
  have hRRX := hRR.tensor hXd
  have S2 := deq_frame_swap (Dt := Dt) (a := Xw ++ AR) (b := Xd) (m := []) (ux := AL) (vx := AL) (uy := [])
    (vy := Rw ++ Rd) (J₅ := .tensor IX IA) (J₆ := IXd) (J₇ := .tensor IX IAR) (J₈ := .tensor (.tensor IR IRd) IXd)
    hP h0 ⟨_, hAL⟩ ⟨_, hAL⟩ ⟨_, h0⟩ ⟨_, hRR⟩ (hX.tensor hAR) (hXd.of_eq (by simp))
    ((hX.tensor hA).of_eq (by simp)) hXd ((hX.tensor hA).of_eq (by simp)) hXd (hX.tensor hAR) (hRRX.of_eq (by simp))
    wsL wcups ksL' kcups rsL lcups ucups
  have kS4a : KOk X ws (besideU (.tensor IX IAR) sL (.tensor (.tensor IR IRd) IXd)) ksL := ksL'.wb (hX.tensor hAR) hRRX
  have C2 := deq_chain_at (Dt := Dt) (besideU IA cupq I0, [])
    (a := (besideU (.tensor IX IAR) sL IXd, ksL)) (b := (besideU (.tensor IX IA) cups IXd, []))
    (a' := (besideU (.tensor IX IA) cups IXd, [])) (b' := (besideU (.tensor IX IAR) sL (.tensor (.tensor IR IRd) IXd), ksL))
    [(besideU IAR chiL IXd, []), (besideU I0 chiR (.tensor IAL IXd), [])]
    [(besideU IX sR (.tensor IAL (.tensor (.tensor IR IRd) IXd)), ksR),
      (besideU (.tensor IX IAR) CL (.tensor IRd IXd), kL), (besideU IX CR (.tensor IAL (.tensor IRd IXd)), kR),
      (besideU (.tensor IX IR) inner (.tensor IRd IXd), kI)] k1
    (by intro l hl; simp at hl; rcases hl with rfl | rfl <;> assumption) S2 k4 k6 k6 kS4a
  -- S3: the cups of the later ports before the right crossing
  have hARXAL := (hAR.tensor hX).tensor hAL
  have S3 := deq_frame_swap_free (Dt := Dt) (a := []) (b := Xd) (m := AL) (ux := AR ++ Xw) (vx := Xw ++ AR)
    (uy := []) (vy := Rw ++ Rd) (J₅ := .tensor (.tensor IAR IX) IAL) (J₆ := IXd) (J₇ := I0)
    (J₈ := .tensor IAL (.tensor (.tensor IR IRd) IXd))
    hAL ⟨_, hAR.tensor hX⟩ ⟨_, hX.tensor hAR⟩ ⟨_, h0⟩ ⟨_, hRR⟩ h0 ((hAL.tensor hXd).of_eq (by simp))
    ((hX.tensor hA).of_eq (by simp)) hXd (hARXAL.of_eq (by simp)) hXd h0 (JL.of_eq (by simp))
    wchiR wcups kchiR kcups
  have kC6c : KOk X ws (besideU (.tensor (.tensor IAR IX) IAL) cups IXd) [] := kcups.wb hARXAL hXd
  have kX3a : KOk X ws (besideU I0 chiR (.tensor IAL (.tensor (.tensor IR IRd) IXd))) [] := kchiR.wb h0 JL
  have C3 := deq_chain_at (Dt := Dt) (besideU IA cupq I0, [])
    (a := (besideU I0 chiR (.tensor IAL IXd), [])) (b := (besideU (.tensor IX IA) cups IXd, []))
    (a' := (besideU (.tensor (.tensor IAR IX) IAL) cups IXd, []))
    (b' := (besideU I0 chiR (.tensor IAL (.tensor (.tensor IR IRd) IXd)), [])) [(besideU IAR chiL IXd, [])]
    [(besideU (.tensor IX IAR) sL (.tensor (.tensor IR IRd) IXd), ksL),
      (besideU IX sR (.tensor IAL (.tensor (.tensor IR IRd) IXd)), ksR),
      (besideU (.tensor IX IAR) CL (.tensor IRd IXd), kL), (besideU IX CR (.tensor IAL (.tensor IRd IXd)), kR),
      (besideU (.tensor IX IR) inner (.tensor IRd IXd), kI)] k1
    (by intro l hl; simp at hl; subst hl; assumption)
    (S3.keys (k₁ := [] ++ []) (k₁' := [] ++ []) rfl rfl) k3 k6 kC6c kX3a
  -- S4: the cups of the later ports before the left crossing
  have hIQd := hR.tensor hQd
  have S4 := deq_frame_swap_free (Dt := Dt) (a := AR) (b := Xd) (m := []) (ux := AL ++ Xw) (vx := Xw ++ AL)
    (uy := []) (vy := Rw ++ Rd) (J₅ := .tensor IA IX') (J₆ := IXd') (J₇ := IAR) (J₈ := .tensor IR IQd)
    h0 ⟨_, hAL.tensor hX⟩ ⟨_, hX.tensor hAL⟩ ⟨_, h0⟩ ⟨_, hRR⟩ hAR (hXd.of_eq (by simp))
    (hARXAL.of_eq (by simp)) hXd ((hA.tensor hX').of_eq (by simp)) hXd' hAR (hIQd.of_eq (by simp))
    wchiL wcups kchiL kcups
  have kR2 : KOk X ws (besideU (.tensor IA IX') cups IXd') [] := kcups.wb (hA.tensor hX') hXd'
  have kR3 : KOk X ws (besideU IAR chiL (.tensor IR IQd)) [] := kchiL.wb hAR hIQd
  have C4 := deq_chain_at (Dt := Dt) (besideU IA cupq I0, [])
    (a := (besideU IAR chiL IXd, [])) (b := (besideU (.tensor (.tensor IAR IX) IAL) cups IXd, []))
    (a' := (besideU (.tensor IA IX') cups IXd', [])) (b' := (besideU IAR chiL (.tensor IR IQd), [])) []
    [(besideU I0 chiR (.tensor IAL (.tensor (.tensor IR IRd) IXd)), []),
      (besideU (.tensor IX IAR) sL (.tensor (.tensor IR IRd) IXd), ksL),
      (besideU IX sR (.tensor IAL (.tensor (.tensor IR IRd) IXd)), ksR),
      (besideU (.tensor IX IAR) CL (.tensor IRd IXd), kL), (besideU IX CR (.tensor IAL (.tensor IRd IXd)), kR),
      (besideU (.tensor IX IR) inner (.tensor IRd IXd), kI)] k1
    (by intro l hl; simp at hl)
    (S4.keys (k₁ := [] ++ []) (k₁' := [] ++ []) rfl rfl) k2 kC6c kR2 kR3
  -- S5: the left seam before the right crossing
  have S5 := deq_frame_swap_free (Dt := Dt) (a := []) (b := (Rw ++ Rd) ++ Xd) (m := []) (ux := AR ++ Xw)
    (vx := Xw ++ AR) (uy := AL) (vy := AL) (J₅ := .tensor IAR IX') (J₆ := .tensor IR IQd) (J₇ := I0)
    (J₈ := .tensor IAL (.tensor (.tensor IR IRd) IXd))
    h0 ⟨_, hAR.tensor hX⟩ ⟨_, hX.tensor hAR⟩ ⟨_, hAL⟩ ⟨_, hAL⟩ h0 (JL.of_eq (by simp))
    ((hX.tensor hAR).of_eq (by simp)) hRRX ((hAR.tensor hX').of_eq (by simp)) (hIQd.of_eq (by simp)) h0
    (JL.of_eq (by simp)) wchiR wsL kchiR ksL'
  have kR4 : KOk X ws (besideU (.tensor IAR IX') sL (.tensor IR IQd)) ksL := ksL'.wb (hAR.tensor hX') hIQd
  have C5 := deq_chain_at (Dt := Dt) (besideU IA cupq I0, [])
    (a := (besideU I0 chiR (.tensor IAL (.tensor (.tensor IR IRd) IXd)), []))
    (b := (besideU (.tensor IX IAR) sL (.tensor (.tensor IR IRd) IXd), ksL))
    (a' := (besideU (.tensor IAR IX') sL (.tensor IR IQd), ksL))
    (b' := (besideU I0 chiR (.tensor IAL (.tensor (.tensor IR IRd) IXd)), []))
    [(besideU (.tensor IA IX') cups IXd', []), (besideU IAR chiL (.tensor IR IQd), [])]
    [(besideU IX sR (.tensor IAL (.tensor (.tensor IR IRd) IXd)), ksR),
      (besideU (.tensor IX IAR) CL (.tensor IRd IXd), kL), (besideU IX CR (.tensor IAL (.tensor IRd IXd)), kR),
      (besideU (.tensor IX IR) inner (.tensor IRd IXd), kI)] k1
    (by intro l hl; simp at hl; rcases hl with rfl | rfl <;> assumption)
    (S5.keys (k₁ := [] ++ ksL) (k₁' := ksL ++ []) rfl (List.append_nil _).symm) kX3a kS4a kR4 kX3a
  -- S6: the right seam, then the right crossing, after the left side past the later ports
  have JR := hR.tensor (hAL.tensor hQd)
  have S6a := deq_frame_swap (Dt := Dt) (a := Xw) (b := Rd ++ Xd) (m := []) (ux := AR) (vx := AR)
    (uy := AL ++ Rw) (vy := Rw ++ AL) (J₅ := .tensor IX IAR) (J₆ := .tensor IRd IXd) (J₇ := IX)
    (J₈ := .tensor IR (.tensor IAL IQd))
    hP h0 ⟨_, hAR⟩ ⟨_, hAR⟩ ⟨_, hAL.tensor hR⟩ ⟨_, hR.tensor hAL⟩ hX (JL.of_eq (by simp))
    ((hX.tensor hAR).of_eq (by simp)) (hRd.tensor hXd) ((hX.tensor hAR).of_eq (by simp)) (hRd.tensor hXd) hX
    (JR.of_eq (by simp)) wsR wCL ksR' kCL rsR lCL uCL
  have kS5b : KOk X ws (besideU IX sR (.tensor IR (.tensor IAL IQd))) ksR := ksR'.wb hX JR
  have C6a := deq_chain_at (Dt := Dt) (besideU IA cupq I0, [])
    (a := (besideU IX sR (.tensor IAL (.tensor (.tensor IR IRd) IXd)), ksR))
    (b := (besideU (.tensor IX IAR) CL (.tensor IRd IXd), kL))
    (a' := (besideU (.tensor IX IAR) CL (.tensor IRd IXd), kL)) (b' := (besideU IX sR (.tensor IR (.tensor IAL IQd)), ksR))
    [(besideU (.tensor IA IX') cups IXd', []), (besideU IAR chiL (.tensor IR IQd), []),
      (besideU (.tensor IAR IX') sL (.tensor IR IQd), ksL),
      (besideU I0 chiR (.tensor IAL (.tensor (.tensor IR IRd) IXd)), [])]
    [(besideU IX CR (.tensor IAL (.tensor IRd IXd)), kR), (besideU (.tensor IX IR) inner (.tensor IRd IXd), kI)] k1
    (by intro l hl; simp at hl; rcases hl with rfl | rfl | rfl | rfl <;> assumption) S6a kS5a k7 k7 kS5b
  have S6b := deq_frame_swap_free (Dt := Dt) (a := []) (b := Rd ++ Xd) (m := []) (ux := AR ++ Xw) (vx := Xw ++ AR)
    (uy := AL ++ Rw) (vy := Rw ++ AL) (J₅ := .tensor IAR IX') (J₆ := IQd) (J₇ := I0)
    (J₈ := .tensor IR (.tensor IAL IQd))
    h0 ⟨_, hAR.tensor hX⟩ ⟨_, hX.tensor hAR⟩ ⟨_, hAL.tensor hR⟩ ⟨_, hR.tensor hAL⟩ h0 (JL.of_eq (by simp))
    ((hX.tensor hAR).of_eq (by simp)) (hRd.tensor hXd) ((hAR.tensor hX').of_eq (by simp)) hQd h0
    (JR.of_eq (by simp)) wchiR wCL kchiR kCL
  have kR5 : KOk X ws (besideU (.tensor IAR IX') CL IQd) kL := kCL.wb (hAR.tensor hX') hQd
  have kR6 : KOk X ws (besideU I0 chiR (.tensor IR (.tensor IAL IQd))) [] := kchiR.wb h0 JR
  have C6b := deq_chain_at (Dt := Dt) (besideU IA cupq I0, [])
    (a := (besideU I0 chiR (.tensor IAL (.tensor (.tensor IR IRd) IXd)), []))
    (b := (besideU (.tensor IX IAR) CL (.tensor IRd IXd), kL))
    (a' := (besideU (.tensor IAR IX') CL IQd, kL)) (b' := (besideU I0 chiR (.tensor IR (.tensor IAL IQd)), []))
    [(besideU (.tensor IA IX') cups IXd', []), (besideU IAR chiL (.tensor IR IQd), []),
      (besideU (.tensor IAR IX') sL (.tensor IR IQd), ksL)]
    [(besideU IX sR (.tensor IR (.tensor IAL IQd)), ksR), (besideU IX CR (.tensor IAL (.tensor IRd IXd)), kR),
      (besideU (.tensor IX IR) inner (.tensor IRd IXd), kI)] k1
    (by intro l hl; simp at hl; rcases hl with rfl | rfl | rfl <;> assumption)
    (S6b.keys (k₁ := [] ++ kL) (k₁' := kL ++ []) rfl (List.append_nil _).symm) kX3a k7 kR5 kR6
  -- the units of the last parts
  have kR7 : KOk X ws (besideU IX' sR (.tensor IR (.tensor IAL IQd))) ksR := ksR'.wb hX' JR
  have kR8 : KOk X ws (besideU IX' CR (.tensor IAL IQd)) kR := kCR.wb hX' (hAL.tensor hQd)
  have U7 := deq_chain_at1 (Dt := Dt) (besideU IA cupq I0, [])
    [(besideU (.tensor IA IX') cups IXd', []), (besideU IAR chiL (.tensor IR IQd), []),
      (besideU (.tensor IAR IX') sL (.tensor IR IQd), ksL), (besideU (.tensor IAR IX') CL IQd, kL),
      (besideU I0 chiR (.tensor IR (.tensor IAL IQd)), [])]
    [(besideU IX CR (.tensor IAL (.tensor IRd IXd)), kR), (besideU (.tensor IX IR) inner (.tensor IRd IXd), kI)] k1
    (by intro l hl; simp at hl; rcases hl with rfl | rfl | rfl | rfl | rfl <;> assumption)
    (a := (besideU IX sR (.tensor IR (.tensor IAL IQd)), ksR)) (a' := (besideU IX' sR (.tensor IR (.tensor IAL IQd)), ksR))
    (deq_besideU_units hX hX' JR JR ksR') kS5b kR7
  have U8 := deq_chain_at1 (Dt := Dt) (besideU IA cupq I0, [])
    [(besideU (.tensor IA IX') cups IXd', []), (besideU IAR chiL (.tensor IR IQd), []),
      (besideU (.tensor IAR IX') sL (.tensor IR IQd), ksL), (besideU (.tensor IAR IX') CL IQd, kL),
      (besideU I0 chiR (.tensor IR (.tensor IAL IQd)), []), (besideU IX' sR (.tensor IR (.tensor IAL IQd)), ksR)]
    [(besideU (.tensor IX IR) inner (.tensor IRd IXd), kI)] k1
    (by intro l hl; simp at hl; rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
    (a := (besideU IX CR (.tensor IAL (.tensor IRd IXd)), kR)) (a' := (besideU IX' CR (.tensor IAL IQd), kR))
    (deq_besideU_units hX hX' (hAL.tensor (hRd.tensor hXd)) ((hAL.tensor hQd).of_eq (by simp)) kCR)
    (kCR.wb hX (hAL.tensor (hRd.tensor hXd))) kR8
  have U9 := deq_chain_at1 (Dt := Dt) (besideU IA cupq I0, [])
    [(besideU (.tensor IA IX') cups IXd', []), (besideU IAR chiL (.tensor IR IQd), []),
      (besideU (.tensor IAR IX') sL (.tensor IR IQd), ksL), (besideU (.tensor IAR IX') CL IQd, kL),
      (besideU I0 chiR (.tensor IR (.tensor IAL IQd)), []), (besideU IX' sR (.tensor IR (.tensor IAL IQd)), ksR),
      (besideU IX' CR (.tensor IAL IQd), kR)] [] k1
    (by intro l hl; simp at hl; rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
    (a := (besideU (.tensor IX IR) inner (.tensor IRd IXd), kI)) (a' := (besideU IQ inner IQd, kI))
    (deq_besideU_units (hX.tensor hR) hQ (hRd.tensor hXd) hQd kin) (kin.wb (hX.tensor hR) (hRd.tensor hXd))
    (kin.wb hQ hQd)
  have C := ((((((((C1.trans C2).trans C3).trans C4).trans C5).trans C6a).trans C6b).trans U7).trans U8).trans U9
  exact C.keys (by simp [layKeys]) (by simp [layKeys])


/-- **One port of the regrouping of the wraps.** -/
theorem deq_step (hP : ∀ l a, (Dt.P l a).PassLeft (Dt.R.regAlgebra Dt.laws))
    (h0 : UnitOn Dt X ws I0 []) (hA : UnitOn Dt X ws IA (AR ++ AL)) (hAR : UnitOn Dt X ws IAR AR)
    (hAL : UnitOn Dt X ws IAL AL) (hX : UnitOn Dt X ws IX Xw) (hXd : UnitOn Dt X ws IXd Xd)
    (hX' : UnitOn Dt X ws IX' Xw) (hXd' : UnitOn Dt X ws IXd' Xd) (hR : UnitOn Dt X ws IR Rw)
    (hRd : UnitOn Dt X ws IRd Rd) (hQ : UnitOn Dt X ws IQ (Xw ++ Rw)) (hQd : UnitOn Dt X ws IQd (Rd ++ Xd))
    (wchiL : Words X ws chiL (AL ++ Xw) (Xw ++ AL)) (wchiR : Words X ws chiR (AR ++ Xw) (Xw ++ AR))
    (wsL : Words X ws sL AL AL) (wsR : Words X ws sR AR AR) (wcups : Words X ws cups [] (Rw ++ Rd))
    (wCL : Words X ws CL (AL ++ Rw) (Rw ++ AL))
    (kcup : KOk X ws cupq []) (kchiL : KOk X ws chiL []) (kchiR : KOk X ws chiR []) (ksL' : KOk X ws sL ksL)
    (ksR' : KOk X ws sR ksR) (kcups : KOk X ws cups []) (kCL : KOk X ws CL kL) (kCR : KOk X ws CR kR)
    (kin : KOk X ws inner kI)
    (rsL : RLc Dt X ws sL ksL) (rsR : RLc Dt X ws sR ksR) (lcups : LCc Dt X ws cups []) (ucups : UTc Dt X ws cups)
    (lCL : LCc Dt X ws CL kL) (uCL : UTc Dt X ws CL) :
    DEq Dt X ws (stepLHS I0 IA IAR IAL IX IXd IR IRd cupq chiL chiR sL sR cups CL CR inner)
      (ksL ++ ksR ++ kL ++ kR ++ kI)
      (stepRHS IA IAR IAL IX' IXd' IR IQ IQd cupq chiL chiR sL sR cups CL CR inner)
      (ksL ++ kL ++ ksR ++ kR ++ kI) := by
  exact ((step_lhs_chain h0 hA hAR hAL hX hXd hR hRd kcup kchiL kchiR ksL' ksR' kcups kCL kCR kin).trans
    (step_swaps hP h0 hA hAR hAL hX hXd hX' hXd' hR hRd hQ hQd wchiL wchiR wsL wsR wcups wCL kcup kchiL kchiR ksL'
      ksR' kcups kCL kCR kin rsL rsR lcups ucups lCL uCL)).trans
    (step_rhs_chain h0 hA hAR hAL hX' hXd' hR hQ hQd kcup kchiL kchiR ksL' ksR' kcups kCL kCR kin).symm

end Step

end SymPlGH.Paper.Section14Record
