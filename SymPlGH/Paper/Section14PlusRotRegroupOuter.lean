module

public import SymPlGH.Paper.Section14PlusRotRegroupChains

/-!
# The outer layer of the regrouping (proof of Lemma 14.36, with Lemma 14.43)

The disc with the seams, once its wraps are regrouped, is a chain of parts beside units: the inclusion of the right
side, that of the left side, the cups of the ports, the left side crossing them, the right side, the adjoints of the
inclusions, the disc of the map and the pairing. The regrouped disc has the same parts in the order of the expansion:
the cups, the chain of the left side, the chain of the right side, the disc of the map and the pairing. Six moves of
parts on disjoint wires (`deq_frame_swap`, Lemma 13.25) take one to the other (`outer_swaps`).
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

variable {NR NL AR AL ML Qw Qd P2 : List (Fin n)}
  {I0 INR INL IAR IAL IML IQ IQd IP2 : CExpr S} {inR inL cups CL CR adL adR J cap : CExpr S}
  {kRi kLi kCL kCR kLa kRa kJ : List PlusVarKey} {IA IRt INRL IMLt IQp IPp IR2 cupsP capP : CExpr S}

theorem KOk.keq {c : CExpr S} {k k' : List PlusVarKey} (h : KOk X ws c k) (hk : k = k') : KOk X ws c k' := hk ▸ h

/-- **The parts of the disc with its wraps regrouped moved into the order of the regrouped disc.** -/
theorem outer_swaps (hP : ∀ l a, (Dt.P l a).PassLeft (Dt.R.regAlgebra Dt.laws))
    (h0 : UnitOn Dt X ws I0 []) (hNR : UnitOn Dt X ws INR NR) (hNL : UnitOn Dt X ws INL NL)
    (hAR : UnitOn Dt X ws IAR AR) (hAL : UnitOn Dt X ws IAL AL) (hML : UnitOn Dt X ws IML ML)
    (hQ : UnitOn Dt X ws IQ Qw) (hQd : UnitOn Dt X ws IQd Qd) (hP2 : UnitOn Dt X ws IP2 P2)
    (winR : Words X ws inR NR AR) (winL : Words X ws inL NL AL) (wcups : Words X ws cups [] (Qw ++ Qd))
    (wCL : Words X ws CL (AL ++ Qw) (Qw ++ AL)) (wCR : Words X ws CR (AR ++ Qw) (Qw ++ AR))
    (wadL : Words X ws adL AL ML)
    (kinR : KOk X ws inR kRi) (kinL : KOk X ws inL kLi) (kcups : KOk X ws cups []) (kCL' : KOk X ws CL kCL)
    (kCR' : KOk X ws CR kCR) (kadL : KOk X ws adL kLa) (kadR : KOk X ws adR kRa) (kJ' : KOk X ws J kJ)
    (kcap : KOk X ws cap [])
    (rinR : RLc Dt X ws inR kRi) (rinL : RLc Dt X ws inL kLi) (rCR : RLc Dt X ws CR kCR)
    (lcups : LCc Dt X ws cups []) (ucups : UTc Dt X ws cups) (linL : LCc Dt X ws inL kLi) (uinL : UTc Dt X ws inL)
    (lCL : LCc Dt X ws CL kCL) (uCL : UTc Dt X ws CL) (ladL : LCc Dt X ws adL kLa) (uadL : UTc Dt X ws adL) :
    DEq Dt X ws
      (layChain (besideU I0 inR INL, kRi) [(besideU IAR inL I0, kLi), (besideU (.tensor IAR IAL) cups I0, ([] : List PlusVarKey)), (besideU IAR CL IQd, kCL), (besideU I0 CR (.tensor IAL IQd), kCR), (besideU (.tensor IQ IAR) adL IQd, kLa), (besideU IQ adR (.tensor IML IQd), kRa), (besideU IQ J IQd, kJ), (besideU I0 cap (.tensor IP2 IQd), ([] : List PlusVarKey))])
      (kRi ++ kLi ++ kCL ++ kCR ++ kLa ++ kRa ++ kJ)
      (layChain (besideU (.tensor INR INL) cups I0, ([] : List PlusVarKey)) [(besideU INR inL (.tensor IQ IQd), kLi), (besideU INR CL IQd, kCL), (besideU (.tensor INR IQ) adL IQd, kLa), (besideU I0 inR (.tensor IQ (.tensor IML IQd)), kRi), (besideU I0 CR (.tensor IML IQd), kCR), (besideU IQ adR (.tensor IML IQd), kRa), (besideU IQ J IQd, kJ), (besideU I0 cap (.tensor IP2 IQd), ([] : List PlusVarKey))])
      (kLi ++ kCL ++ kLa ++ kRi ++ kCR ++ kRa ++ kJ) := by
  have k1 : KOk X ws (besideU I0 inR INL) kRi := kinR.wb h0 hNL
  have k2 : KOk X ws (besideU IAR inL I0) kLi := kinL.wb hAR h0
  have k3 : KOk X ws (besideU (.tensor IAR IAL) cups I0) ([] : List PlusVarKey) := kcups.wb (hAR.tensor hAL) h0
  have k4 : KOk X ws (besideU IAR CL IQd) kCL := kCL'.wb hAR hQd
  have k5 : KOk X ws (besideU I0 CR (.tensor IAL IQd)) kCR := kCR'.wb h0 (hAL.tensor hQd)
  have k6 : KOk X ws (besideU (.tensor IQ IAR) adL IQd) kLa := kadL.wb (hQ.tensor hAR) hQd
  have k7 : KOk X ws (besideU IQ adR (.tensor IML IQd)) kRa := kadR.wb hQ (hML.tensor hQd)
  have k8 : KOk X ws (besideU IQ J IQd) kJ := kJ'.wb hQ hQd
  have k9 : KOk X ws (besideU I0 cap (.tensor IP2 IQd)) ([] : List PlusVarKey) := kcap.wb h0 (hP2.tensor hQd)
  have kc1 : KOk X ws (besideU (.tensor IAR INL) cups I0) ([] : List PlusVarKey) := kcups.wb (hAR.tensor hNL) h0
  have k2a : KOk X ws (besideU IAR inL (.tensor IQ IQd)) kLi := kinL.wb hAR (hQ.tensor hQd)
  have km1 : KOk X ws (besideU (.tensor INR INL) cups I0) ([] : List PlusVarKey) := kcups.wb (hNR.tensor hNL) h0
  have kr1a : KOk X ws (besideU I0 inR (.tensor INL (.tensor IQ IQd))) kRi := kinR.wb h0 (hNL.tensor (hQ.tensor hQd))
  have km2 : KOk X ws (besideU INR inL (.tensor IQ IQd)) kLi := kinL.wb hNR (hQ.tensor hQd)
  have kr1b : KOk X ws (besideU I0 inR (.tensor IAL (.tensor IQ IQd))) kRi := kinR.wb h0 (hAL.tensor (hQ.tensor hQd))
  have km3 : KOk X ws (besideU INR CL IQd) kCL := kCL'.wb hNR hQd
  have kr1c : KOk X ws (besideU I0 inR (.tensor IQ (.tensor IAL IQd))) kRi := kinR.wb h0 (hQ.tensor (hAL.tensor hQd))
  have ka6 : KOk X ws (besideU (.tensor IAR IQ) adL IQd) kLa := kadL.wb (hAR.tensor hQ) hQd
  have km6 : KOk X ws (besideU I0 CR (.tensor IML IQd)) kCR := kCR'.wb h0 (hML.tensor hQd)
  have km4 : KOk X ws (besideU (.tensor INR IQ) adL IQd) kLa := kadL.wb (hNR.tensor hQ) hQd
  have km5 : KOk X ws (besideU I0 inR (.tensor IQ (.tensor IML IQd))) kRi := kinR.wb h0 (hQ.tensor (hML.tensor hQd))
  have S1 := deq_frame_swap (Dt := Dt) (a := AR) (b := []) (m := []) (ux := NL) (vx := AL) (uy := [])
    (vy := (Qw ++ Qd)) (J₅ := (.tensor IAR INL)) (J₆ := I0) (J₇ := IAR) (J₈ := (.tensor IQ IQd))
    hP h0 ⟨_, hNL⟩ ⟨_, hAL⟩ ⟨_, h0⟩ ⟨_, hQ.tensor hQd⟩ hAR (h0.of_eq (by simp))
    ((hAR.tensor hAL).of_eq (by simp)) h0 ((hAR.tensor hNL).of_eq (by simp)) h0 hAR ((hQ.tensor hQd).of_eq (by simp))
    winL wcups kinL kcups rinL lcups ucups
  have C1 := deq_chain_at (Dt := Dt) (a := (besideU IAR inL I0, kLi)) (b := (besideU (.tensor IAR IAL) cups I0, ([] : List PlusVarKey))) (a' := (besideU (.tensor IAR INL) cups I0, ([] : List PlusVarKey))) (b' := (besideU IAR inL (.tensor IQ IQd), kLi)) (besideU I0 inR INL, kRi) []
    [(besideU IAR CL IQd, kCL), (besideU I0 CR (.tensor IAL IQd), kCR), (besideU (.tensor IQ IAR) adL IQd, kLa), (besideU IQ adR (.tensor IML IQd), kRa), (besideU IQ J IQd, kJ), (besideU I0 cap (.tensor IP2 IQd), ([] : List PlusVarKey))] k1 (by intro l hl; simp at hl) S1 k2 k3 kc1 k2a
  have S2 := deq_frame_swap (Dt := Dt) (a := []) (b := []) (m := NL) (ux := NR) (vx := AR) (uy := [])
    (vy := (Qw ++ Qd)) (J₅ := (.tensor INR INL)) (J₆ := I0) (J₇ := I0) (J₈ := (.tensor INL (.tensor IQ IQd)))
    hP hNL ⟨_, hNR⟩ ⟨_, hAR⟩ ⟨_, h0⟩ ⟨_, hQ.tensor hQd⟩ h0 (hNL.of_eq (by simp))
    ((hAR.tensor hNL).of_eq (by simp)) h0 ((hNR.tensor hNL).of_eq (by simp)) h0 h0 ((hNL.tensor (hQ.tensor hQd)).of_eq (by simp))
    winR wcups kinR kcups rinR lcups ucups
  have C2 := deq_chain_pair (Dt := Dt) (a := (besideU I0 inR INL, kRi)) (b := (besideU (.tensor IAR INL) cups I0, ([] : List PlusVarKey))) (a' := (besideU (.tensor INR INL) cups I0, ([] : List PlusVarKey))) (b' := (besideU I0 inR (.tensor INL (.tensor IQ IQd)), kRi))
    [(besideU IAR inL (.tensor IQ IQd), kLi), (besideU IAR CL IQd, kCL), (besideU I0 CR (.tensor IAL IQd), kCR), (besideU (.tensor IQ IAR) adL IQd, kLa), (besideU IQ adR (.tensor IML IQd), kRa), (besideU IQ J IQd, kJ), (besideU I0 cap (.tensor IP2 IQd), ([] : List PlusVarKey))] S2 k1 kc1 km1 kr1a
  have S3 := deq_frame_swap (Dt := Dt) (a := []) (b := (Qw ++ Qd)) (m := []) (ux := NR) (vx := AR) (uy := NL)
    (vy := AL) (J₅ := INR) (J₆ := (.tensor IQ IQd)) (J₇ := I0) (J₈ := (.tensor IAL (.tensor IQ IQd)))
    hP h0 ⟨_, hNR⟩ ⟨_, hAR⟩ ⟨_, hNL⟩ ⟨_, hAL⟩ h0 ((hNL.tensor (hQ.tensor hQd)).of_eq (by simp))
    (hAR.of_eq (by simp)) (hQ.tensor hQd) (hNR.of_eq (by simp)) (hQ.tensor hQd) h0 ((hAL.tensor (hQ.tensor hQd)).of_eq (by simp))
    winR winL kinR kinL rinR linL uinL
  have C3 := deq_chain_at (Dt := Dt) (a := (besideU I0 inR (.tensor INL (.tensor IQ IQd)), kRi)) (b := (besideU IAR inL (.tensor IQ IQd), kLi)) (a' := (besideU INR inL (.tensor IQ IQd), kLi)) (b' := (besideU I0 inR (.tensor IAL (.tensor IQ IQd)), kRi)) (besideU (.tensor INR INL) cups I0, ([] : List PlusVarKey)) []
    [(besideU IAR CL IQd, kCL), (besideU I0 CR (.tensor IAL IQd), kCR), (besideU (.tensor IQ IAR) adL IQd, kLa), (besideU IQ adR (.tensor IML IQd), kRa), (besideU IQ J IQd, kJ), (besideU I0 cap (.tensor IP2 IQd), ([] : List PlusVarKey))] km1 (by intro l hl; simp at hl) S3 kr1a k2a km2 kr1b
  have S4 := deq_frame_swap (Dt := Dt) (a := []) (b := Qd) (m := []) (ux := NR) (vx := AR) (uy := (AL ++ Qw))
    (vy := (Qw ++ AL)) (J₅ := INR) (J₆ := IQd) (J₇ := I0) (J₈ := (.tensor IQ (.tensor IAL IQd)))
    hP h0 ⟨_, hNR⟩ ⟨_, hAR⟩ ⟨_, hAL.tensor hQ⟩ ⟨_, hQ.tensor hAL⟩ h0 ((hAL.tensor (hQ.tensor hQd)).of_eq (by simp))
    (hAR.of_eq (by simp)) hQd (hNR.of_eq (by simp)) hQd h0 ((hQ.tensor (hAL.tensor hQd)).of_eq (by simp))
    winR wCL kinR kCL' rinR lCL uCL
  have C4 := deq_chain_at (Dt := Dt) (a := (besideU I0 inR (.tensor IAL (.tensor IQ IQd)), kRi)) (b := (besideU IAR CL IQd, kCL)) (a' := (besideU INR CL IQd, kCL)) (b' := (besideU I0 inR (.tensor IQ (.tensor IAL IQd)), kRi)) (besideU (.tensor INR INL) cups I0, ([] : List PlusVarKey)) [(besideU INR inL (.tensor IQ IQd), kLi)]
    [(besideU I0 CR (.tensor IAL IQd), kCR), (besideU (.tensor IQ IAR) adL IQd, kLa), (besideU IQ adR (.tensor IML IQd), kRa), (besideU IQ J IQd, kJ), (besideU I0 cap (.tensor IP2 IQd), ([] : List PlusVarKey))] km1 (by intro l hl; simp at hl; subst hl; assumption) S4 kr1b k4 km3 kr1c
  have S5 := deq_frame_swap (Dt := Dt) (a := []) (b := Qd) (m := []) (ux := (AR ++ Qw)) (vx := (Qw ++ AR)) (uy := AL)
    (vy := ML) (J₅ := (.tensor IAR IQ)) (J₆ := IQd) (J₇ := I0) (J₈ := (.tensor IML IQd))
    hP h0 ⟨_, hAR.tensor hQ⟩ ⟨_, hQ.tensor hAR⟩ ⟨_, hAL⟩ ⟨_, hML⟩ h0 ((hAL.tensor hQd).of_eq (by simp))
    ((hQ.tensor hAR).of_eq (by simp)) hQd ((hAR.tensor hQ).of_eq (by simp)) hQd h0 ((hML.tensor hQd).of_eq (by simp))
    wCR wadL kCR' kadL rCR ladL uadL
  have C5 := deq_chain_at (Dt := Dt) (a := (besideU I0 CR (.tensor IAL IQd), kCR)) (b := (besideU (.tensor IQ IAR) adL IQd, kLa)) (a' := (besideU (.tensor IAR IQ) adL IQd, kLa)) (b' := (besideU I0 CR (.tensor IML IQd), kCR)) (besideU (.tensor INR INL) cups I0, ([] : List PlusVarKey)) [(besideU INR inL (.tensor IQ IQd), kLi), (besideU INR CL IQd, kCL), (besideU I0 inR (.tensor IQ (.tensor IAL IQd)), kRi)]
    [(besideU IQ adR (.tensor IML IQd), kRa), (besideU IQ J IQd, kJ), (besideU I0 cap (.tensor IP2 IQd), ([] : List PlusVarKey))] km1 (by intro l hl; simp at hl; rcases hl with rfl | rfl | rfl <;> assumption) S5 k5 k6 ka6 km6
  have S6 := deq_frame_swap (Dt := Dt) (a := []) (b := Qd) (m := Qw) (ux := NR) (vx := AR) (uy := AL)
    (vy := ML) (J₅ := (.tensor INR IQ)) (J₆ := IQd) (J₇ := I0) (J₈ := (.tensor IQ (.tensor IML IQd)))
    hP hQ ⟨_, hNR⟩ ⟨_, hAR⟩ ⟨_, hAL⟩ ⟨_, hML⟩ h0 ((hQ.tensor (hAL.tensor hQd)).of_eq (by simp))
    ((hAR.tensor hQ).of_eq (by simp)) hQd ((hNR.tensor hQ).of_eq (by simp)) hQd h0 ((hQ.tensor (hML.tensor hQd)).of_eq (by simp))
    winR wadL kinR kadL rinR ladL uadL
  have C6 := deq_chain_at (Dt := Dt) (a := (besideU I0 inR (.tensor IQ (.tensor IAL IQd)), kRi)) (b := (besideU (.tensor IAR IQ) adL IQd, kLa)) (a' := (besideU (.tensor INR IQ) adL IQd, kLa)) (b' := (besideU I0 inR (.tensor IQ (.tensor IML IQd)), kRi)) (besideU (.tensor INR INL) cups I0, ([] : List PlusVarKey)) [(besideU INR inL (.tensor IQ IQd), kLi), (besideU INR CL IQd, kCL)]
    [(besideU I0 CR (.tensor IML IQd), kCR), (besideU IQ adR (.tensor IML IQd), kRa), (besideU IQ J IQd, kJ), (besideU I0 cap (.tensor IP2 IQd), ([] : List PlusVarKey))] km1 (by intro l hl; simp at hl; rcases hl with rfl | rfl <;> assumption) S6 kr1c ka6 km4 km5
  exact (((((C1.trans C2).trans C3).trans C4).trans C5).trans C6).keys (by simp [layKeys]) (by simp [layKeys])

/-- **The disc with its wraps regrouped as a chain of parts beside units.** -/
theorem outer_lhs_chain
    (h0 : UnitOn Dt X ws I0 []) (hNL : UnitOn Dt X ws INL NL) (hA : UnitOn Dt X ws IA (AR ++ AL))
    (hAR : UnitOn Dt X ws IAR AR) (hAL : UnitOn Dt X ws IAL AL) (hML : UnitOn Dt X ws IML ML)
    (hQ : UnitOn Dt X ws IQ Qw) (hQd : UnitOn Dt X ws IQd Qd) (hP2 : UnitOn Dt X ws IP2 P2)
    (hRt : UnitOn Dt X ws IRt (P2 ++ Qd))
    (kinR : KOk X ws inR kRi) (kinL : KOk X ws inL kLi) (kcups : KOk X ws cups []) (kCL' : KOk X ws CL kCL)
    (kCR' : KOk X ws CR kCR) (kadL : KOk X ws adL kLa) (kadR : KOk X ws adR kRa) (kJ' : KOk X ws J kJ)
    (kcap : KOk X ws cap []) :
    DEq Dt X ws
      (.comp (.comp (.tensor inR INL) (.comp (.tensor IAR inL)
        (.comp (.tensor IA cups) (.comp (.tensor (.comp (.tensor IAR CL) (.tensor CR IAL)) IQd)
          (.tensor IQ (.tensor (.comp (.tensor IAR adL) (.comp (.tensor adR IML) J)) IQd))))))
        (.tensor I0 (.tensor cap IRt)))
      (kRi ++ kLi ++ kCL ++ kCR ++ kLa ++ kRa ++ kJ)
      (layChain (besideU I0 inR INL, kRi) [(besideU IAR inL I0, kLi), (besideU (.tensor IAR IAL) cups I0, ([] : List PlusVarKey)), (besideU IAR CL IQd, kCL), (besideU I0 CR (.tensor IAL IQd), kCR), (besideU (.tensor IQ IAR) adL IQd, kLa), (besideU IQ adR (.tensor IML IQd), kRa), (besideU IQ J IQd, kJ), (besideU I0 cap (.tensor IP2 IQd), ([] : List PlusVarKey))])
      (kRi ++ kLi ++ kCL ++ kCR ++ kLa ++ kRa ++ kJ) := by
  have kA1 : KOk X ws (.tensor inR INL) kRi := kinR.tensor_unit hNL
  have kB1 : KOk X ws (.tensor IAR inL) kLi := kinL.unit_tensor hAR
  have kC1 : KOk X ws (.tensor IA cups) [] := kcups.unit_tensor hA
  have kCHI : KOk X ws (.comp (.tensor IAR CL) (.tensor CR IAL)) (kCL ++ kCR) :=
    (kCL'.unit_tensor hAR).comp (kCR'.tensor_unit hAL)
  have kD1 : KOk X ws (.tensor (.comp (.tensor IAR CL) (.tensor CR IAL)) IQd) (kCL ++ kCR) := kCHI.tensor_unit hQd
  have kIN : KOk X ws (.comp (.tensor IAR adL) (.comp (.tensor adR IML) J)) (kLa ++ (kRa ++ kJ)) :=
    (kadL.unit_tensor hAR).comp ((kadR.tensor_unit hML).comp kJ')
  have kE1 : KOk X ws (.tensor IQ (.tensor (.comp (.tensor IAR adL) (.comp (.tensor adR IML) J)) IQd))
      (kLa ++ (kRa ++ kJ)) := (kIN.tensor_unit hQd).unit_tensor hQ
  have k1 : KOk X ws (besideU I0 inR INL) kRi := kinR.wb h0 hNL
  have k2 : KOk X ws (besideU IAR inL I0) kLi := kinL.wb hAR h0
  have k3 : KOk X ws (besideU (.tensor IAR IAL) cups I0) ([] : List PlusVarKey) := kcups.wb (hAR.tensor hAL) h0
  have k4 : KOk X ws (besideU IAR CL IQd) kCL := kCL'.wb hAR hQd
  have k5 : KOk X ws (besideU I0 CR (.tensor IAL IQd)) kCR := kCR'.wb h0 (hAL.tensor hQd)
  have k6 : KOk X ws (besideU (.tensor IQ IAR) adL IQd) kLa := kadL.wb (hQ.tensor hAR) hQd
  have k7 : KOk X ws (besideU IQ adR (.tensor IML IQd)) kRa := kadR.wb hQ (hML.tensor hQd)
  have k8 : KOk X ws (besideU IQ J IQd) kJ := kJ'.wb hQ hQd
  have k9 : KOk X ws (besideU I0 cap (.tensor IP2 IQd)) ([] : List PlusVarKey) := kcap.wb h0 (hP2.tensor hQd)
  -- the single parts
  have e1 : DEq Dt X ws (.tensor inR INL) kRi (besideU I0 inR INL) kRi := deq_tensor_right_frame hNL h0 hNL kinR
  have e2 : DEq Dt X ws (.tensor IAR inL) kLi (besideU IAR inL I0) kLi := deq_tensor_left_frame hAR hAR h0 kinL
  have e3 : DEq Dt X ws (.tensor IA cups) [] (besideU (.tensor IAR IAL) cups I0) [] := deq_tensor_left_frame hA (hAR.tensor hAL) h0 kcups
  have e9 : DEq Dt X ws (.tensor I0 (.tensor cap IRt)) [] (besideU I0 cap (.tensor IP2 IQd)) [] :=
    deq_besideU_units h0 h0 hRt (hP2.tensor hQd) kcap
  -- the two sides
  have e45 : DEq Dt X ws (.tensor (.comp (.tensor IAR CL) (.tensor CR IAL)) IQd) (kCL ++ kCR)
      (.comp (besideU IAR CL IQd) (besideU I0 CR (.tensor IAL IQd))) (kCL ++ kCR) := by
    have f1 := deq_tensor_right_frame hQd h0 hQd kCHI
    have f2 := deq_frame_comp h0 hQd h0 hQd h0 hQd (kCL'.unit_tensor hAR) (kCR'.tensor_unit hAL)
    have f3 : DEq Dt X ws (besideU I0 (.tensor IAR CL) IQd) kCL (besideU IAR CL IQd) kCL :=
      (DEq.besideU h0 hQd (deq_tensor_left_frame hAR hAR h0 kCL') (kCL'.unit_tensor hAR) (kCL'.wb hAR h0)).trans
        (deq_frame_frame h0 hQd hAR h0 hAR hQd kCL')
    have f4 : DEq Dt X ws (besideU I0 (.tensor CR IAL) IQd) kCR (besideU I0 CR (.tensor IAL IQd)) kCR :=
      (DEq.besideU h0 hQd (deq_tensor_right_frame hAL h0 hAL kCR') (kCR'.tensor_unit hAL) (kCR'.wb h0 hAL)).trans
        (deq_frame_frame h0 hQd h0 hAL h0 (hAL.tensor hQd) kCR')
    exact (f1.trans f2).trans (deq_comp f3 f4 ((kCL'.unit_tensor hAR).wb h0 hQd) k4)
  -- the inside: the adjoints and the map
  have e678 : DEq Dt X ws (.tensor IQ (.tensor (.comp (.tensor IAR adL) (.comp (.tensor adR IML) J)) IQd))
      (kLa ++ (kRa ++ kJ)) (layChain (besideU (.tensor IQ IAR) adL IQd, kLa) [(besideU IQ adR (.tensor IML IQd), kRa), (besideU IQ J IQd, kJ)]) (kLa ++ (kRa ++ kJ)) := by
    have f1 := deq_frame_comp hQ hQd hQ hQd hQ hQd (kadL.unit_tensor hAR) ((kadR.tensor_unit hML).comp kJ')
    have f2 := deq_frame_comp hQ hQd hQ hQd hQ hQd (kadR.tensor_unit hML) kJ'
    have f6 : DEq Dt X ws (besideU IQ (.tensor IAR adL) IQd) kLa (besideU (.tensor IQ IAR) adL IQd) kLa :=
      (DEq.besideU hQ hQd (deq_tensor_left_frame hAR hAR h0 kadL) (kadL.unit_tensor hAR) (kadL.wb hAR h0)).trans
        (deq_frame_frame hQ hQd hAR h0 (hQ.tensor hAR) hQd kadL)
    have f7 : DEq Dt X ws (besideU IQ (.tensor adR IML) IQd) kRa (besideU IQ adR (.tensor IML IQd)) kRa :=
      (DEq.besideU hQ hQd (deq_tensor_right_frame hML h0 hML kadR) (kadR.tensor_unit hML) (kadR.wb h0 hML)).trans
        (deq_frame_frame hQ hQd h0 hML (hQ.of_eq (List.append_nil _).symm) (hML.tensor hQd) kadR)
    have f278 := f2.trans (deq_comp f7 (DEq.refl _ kJ) ((kadR.tensor_unit hML).wb hQ hQd) k7)
    exact f1.trans (deq_comp f6 f278 ((kadL.unit_tensor hAR).wb hQ hQd) k6)
  -- assembly
  have a1 := deq_comp e45 e678 kD1 (k4.comp k5)
  have a2 := deq_chain_append (Dt := Dt) (besideU IAR CL IQd, kCL) [(besideU I0 CR (.tensor IAL IQd), kCR)] (besideU (.tensor IQ IAR) adL IQd, kLa) [(besideU IQ adR (.tensor IML IQd), kRa), (besideU IQ J IQd, kJ)] k4
    (by intro l hl; simp at hl; subst hl; assumption)
  have a12 := a1.trans (a2.keys (k₁ := kCL ++ kCR ++ (kLa ++ (kRa ++ kJ))) (k₁' := kCL ++ kCR ++ (kLa ++ (kRa ++ kJ)))
    (by simp [layKeys]) (by simp [layKeys]))
  have kT4 := KOk.chain (X := X) (ws := ws) (besideU IAR CL IQd, kCL) [(besideU I0 CR (.tensor IAL IQd), kCR), (besideU (.tensor IQ IAR) adL IQd, kLa), (besideU IQ adR (.tensor IML IQd), kRa), (besideU IQ J IQd, kJ)] k4
    (by intro l hl; simp at hl; rcases hl with rfl | rfl | rfl | rfl <;> assumption)
  have a3 := deq_comp e3 a12 kC1 k3
  have a4 := deq_comp e2 a3 kB1 k2
  have kT3 := KOk.chain (X := X) (ws := ws) (besideU (.tensor IAR IAL) cups I0, ([] : List PlusVarKey)) [(besideU IAR CL IQd, kCL), (besideU I0 CR (.tensor IAL IQd), kCR), (besideU (.tensor IQ IAR) adL IQd, kLa), (besideU IQ adR (.tensor IML IQd), kRa), (besideU IQ J IQd, kJ)] k3
    (by intro l hl; simp at hl; rcases hl with rfl | rfl | rfl | rfl | rfl <;> assumption)
  have kT2 := KOk.chain (X := X) (ws := ws) (besideU IAR inL I0, kLi) [(besideU (.tensor IAR IAL) cups I0, ([] : List PlusVarKey)), (besideU IAR CL IQd, kCL), (besideU I0 CR (.tensor IAL IQd), kCR), (besideU (.tensor IQ IAR) adL IQd, kLa), (besideU IQ adR (.tensor IML IQd), kRa), (besideU IQ J IQd, kJ)] k2
    (by intro l hl; simp at hl; rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
  have a5 := deq_comp e1 a4 kA1 k1
  have kT1 := KOk.chain (X := X) (ws := ws) (besideU I0 inR INL, kRi) [(besideU IAR inL I0, kLi), (besideU (.tensor IAR IAL) cups I0, ([] : List PlusVarKey)), (besideU IAR CL IQd, kCL), (besideU I0 CR (.tensor IAL IQd), kCR), (besideU (.tensor IQ IAR) adL IQd, kLa), (besideU IQ adR (.tensor IML IQd), kRa), (besideU IQ J IQd, kJ)] k1
    (by intro l hl; simp at hl; rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
  have kL : KOk X ws (.comp (.tensor inR INL) (.comp (.tensor IAR inL)
        (.comp (.tensor IA cups) (.comp (.tensor (.comp (.tensor IAR CL) (.tensor CR IAL)) IQd)
          (.tensor IQ (.tensor (.comp (.tensor IAR adL) (.comp (.tensor adR IML) J)) IQd))))))
      (kRi ++ (kLi ++ ([] ++ (kCL ++ kCR ++ (kLa ++ (kRa ++ kJ)))))) :=
    kA1.comp (kB1.comp (kC1.comp (kD1.comp kE1)))
  have a6 := deq_comp a5 e9 kL (KOk.keq kT1 (by simp [layKeys]))
  have a7 := deq_chain_append (Dt := Dt) (besideU I0 inR INL, kRi) [(besideU IAR inL I0, kLi), (besideU (.tensor IAR IAL) cups I0, ([] : List PlusVarKey)), (besideU IAR CL IQd, kCL), (besideU I0 CR (.tensor IAL IQd), kCR), (besideU (.tensor IQ IAR) adL IQd, kLa), (besideU IQ adR (.tensor IML IQd), kRa), (besideU IQ J IQd, kJ)] (besideU I0 cap (.tensor IP2 IQd), ([] : List PlusVarKey)) [] k1
    (by intro l hl; simp at hl; rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
  exact (a6.keys (k₁ := kRi ++ kLi ++ kCL ++ kCR ++ kLa ++ kRa ++ kJ) (k₁' := kRi ++ kLi ++ kCL ++ kCR ++ kLa ++ kRa ++ kJ)
    (by simp) (by simp [layKeys])).trans (a7.keys (by simp [layKeys]) (by simp [layKeys]))

/-- **The regrouped disc as a chain of parts beside units**, its cups and its pairing replaced by agreeing ones. -/
theorem outer_rhs_chain
    (h0 : UnitOn Dt X ws I0 []) (hNR : UnitOn Dt X ws INR NR) (hNL : UnitOn Dt X ws INL NL)
    (hNRL : UnitOn Dt X ws INRL (NR ++ NL)) (hML : UnitOn Dt X ws IML ML) (hMLt : UnitOn Dt X ws IMLt ML)
    (hQ : UnitOn Dt X ws IQ Qw) (hQp : UnitOn Dt X ws IQp Qw) (hQd : UnitOn Dt X ws IQd Qd)
    (hPp : UnitOn Dt X ws IPp Qd) (hP2 : UnitOn Dt X ws IP2 P2) (hR2 : UnitOn Dt X ws IR2 (P2 ++ Qd))
    (kinR : KOk X ws inR kRi) (kinL : KOk X ws inL kLi) (kcups : KOk X ws cups []) (kCL' : KOk X ws CL kCL)
    (kCR' : KOk X ws CR kCR) (kadL : KOk X ws adL kLa) (kadR : KOk X ws adR kRa) (kJ' : KOk X ws J kJ)
    (kcap : KOk X ws cap []) (kcupsP : KOk X ws cupsP []) (kcapP : KOk X ws capP [])
    (ecups : DEq Dt X ws cupsP [] cups []) (ecap : DEq Dt X ws capP [] cap []) :
    DEq Dt X ws
      (.comp (.tensor INRL cupsP) (.comp (.tensor (.comp (.tensor INR (.comp (.tensor inL IQ) (.comp CL (.tensor IQ adL)))) (.tensor (.comp (.tensor inR IQ) (.comp CR (.tensor IQ adR))) IMLt)) IPp) (.comp (.tensor IQp (.tensor J IPp)) (.tensor capP IR2))))
      (kLi ++ kCL ++ kLa ++ kRi ++ kCR ++ kRa ++ kJ)
      (layChain (besideU (.tensor INR INL) cups I0, ([] : List PlusVarKey)) [(besideU INR inL (.tensor IQ IQd), kLi), (besideU INR CL IQd, kCL), (besideU (.tensor INR IQ) adL IQd, kLa), (besideU I0 inR (.tensor IQ (.tensor IML IQd)), kRi), (besideU I0 CR (.tensor IML IQd), kCR), (besideU IQ adR (.tensor IML IQd), kRa), (besideU IQ J IQd, kJ), (besideU I0 cap (.tensor IP2 IQd), ([] : List PlusVarKey))])
      (kLi ++ kCL ++ kLa ++ kRi ++ kCR ++ kRa ++ kJ) := by
  have k1 : KOk X ws (besideU (.tensor INR INL) cups I0) ([] : List PlusVarKey) := kcups.wb (hNR.tensor hNL) h0
  have k2 : KOk X ws (besideU INR inL (.tensor IQ IQd)) kLi := kinL.wb hNR (hQ.tensor hQd)
  have k3 : KOk X ws (besideU INR CL IQd) kCL := kCL'.wb hNR hQd
  have k4 : KOk X ws (besideU (.tensor INR IQ) adL IQd) kLa := kadL.wb (hNR.tensor hQ) hQd
  have k5 : KOk X ws (besideU I0 inR (.tensor IQ (.tensor IML IQd))) kRi := kinR.wb h0 (hQ.tensor (hML.tensor hQd))
  have k6 : KOk X ws (besideU I0 CR (.tensor IML IQd)) kCR := kCR'.wb h0 (hML.tensor hQd)
  have k7 : KOk X ws (besideU IQ adR (.tensor IML IQd)) kRa := kadR.wb hQ (hML.tensor hQd)
  have k8 : KOk X ws (besideU IQ J IQd) kJ := kJ'.wb hQ hQd
  have k9 : KOk X ws (besideU I0 cap (.tensor IP2 IQd)) ([] : List PlusVarKey) := kcap.wb h0 (hP2.tensor hQd)
  have hJ := hMLt.tensor hPp
  have kSL : KOk X ws (.comp (.tensor inL IQ) (.comp CL (.tensor IQ adL))) (kLi ++ (kCL ++ kLa)) := (kinL.tensor_unit hQ).comp (kCL'.comp (kadL.unit_tensor hQ))
  have kSR : KOk X ws (.comp (.tensor inR IQ) (.comp CR (.tensor IQ adR))) (kRi ++ (kCR ++ kRa)) := (kinR.tensor_unit hQ).comp (kCR'.comp (kadR.unit_tensor hQ))
  have kG : KOk X ws (.comp (.tensor INR (.comp (.tensor inL IQ) (.comp CL (.tensor IQ adL)))) (.tensor (.comp (.tensor inR IQ) (.comp CR (.tensor IQ adR))) IMLt)) (kLi ++ (kCL ++ kLa) ++ (kRi ++ (kCR ++ kRa))) := (kSL.unit_tensor hNR).comp (kSR.tensor_unit hMLt)
  -- the cups and the pairing
  have e1 : DEq Dt X ws (.tensor INRL cupsP) [] (besideU (.tensor INR INL) cups I0) [] :=
    (deq_tensor_left_frame hNRL (hNR.tensor hNL) h0 kcupsP).trans
      (DEq.besideU (hNR.tensor hNL) h0 ecups kcupsP kcups)
  have e9 : DEq Dt X ws (.tensor capP IR2) [] (besideU I0 cap (.tensor IP2 IQd)) [] :=
    ((deq_tensor_right_frame hR2 h0 hR2 kcapP).trans (DEq.besideU h0 hR2 ecap kcapP kcap)).trans
      (deq_besideU_units h0 h0 hR2 (hP2.tensor hQd) kcap)
  have e8 : DEq Dt X ws (.tensor IQp (.tensor J IPp)) kJ (besideU IQ J IQd) kJ := deq_besideU_units hQp hQ hPp hQd kJ'
  -- the left side
  have eL : DEq Dt X ws (besideU INR (.comp (.tensor inL IQ) (.comp CL (.tensor IQ adL))) IPp) (kLi ++ (kCL ++ kLa)) (layChain (besideU INR inL (.tensor IQ IQd), kLi) [(besideU INR CL IQd, kCL), (besideU (.tensor INR IQ) adL IQd, kLa)])
      (kLi ++ (kCL ++ kLa)) := by
    have f1 := deq_frame_comp hNR hPp hNR hPp hNR hPp (kinL.tensor_unit hQ) (kCL'.comp (kadL.unit_tensor hQ))
    have f2 := deq_frame_comp hNR hPp hNR hQd hNR hQd kCL' (kadL.unit_tensor hQ)
    have f3 : DEq Dt X ws (besideU INR (.tensor inL IQ) IPp) kLi (besideU INR inL (.tensor IQ IQd)) kLi :=
      (DEq.besideU hNR hPp (deq_tensor_right_frame hQ h0 hQ kinL) (kinL.tensor_unit hQ) (kinL.wb h0 hQ)).trans
        (deq_frame_frame hNR hPp h0 hQ (hNR.of_eq (List.append_nil _).symm) (hQ.tensor hQd) kinL)
    have f4 : DEq Dt X ws (besideU INR (.tensor IQ adL) IQd) kLa (besideU (.tensor INR IQ) adL IQd) kLa :=
      (DEq.besideU hNR hQd (deq_tensor_left_frame hQ hQ h0 kadL) (kadL.unit_tensor hQ) (kadL.wb hQ h0)).trans
        (deq_frame_frame hNR hQd hQ h0 (hNR.tensor hQ) (hQd.of_eq (List.nil_append _).symm) kadL)
    have f24 := f2.trans (deq_comp (DEq.refl _ kCL) f4 k3 k3)
    exact f1.trans (deq_comp f3 f24 ((kinL.tensor_unit hQ).wb hNR hPp) k2)
  -- the right side
  have eR : DEq Dt X ws (besideU I0 (.comp (.tensor inR IQ) (.comp CR (.tensor IQ adR))) (.tensor IMLt IPp)) (kRi ++ (kCR ++ kRa)) (layChain (besideU I0 inR (.tensor IQ (.tensor IML IQd)), kRi) [(besideU I0 CR (.tensor IML IQd), kCR), (besideU IQ adR (.tensor IML IQd), kRa)])
      (kRi ++ (kCR ++ kRa)) := by
    have f1 := deq_frame_comp h0 hJ h0 hJ h0 hJ (kinR.tensor_unit hQ) (kCR'.comp (kadR.unit_tensor hQ))
    have f2 := deq_frame_comp h0 hJ h0 (hML.tensor hQd) h0 (hML.tensor hQd) kCR' (kadR.unit_tensor hQ)
    have f3 : DEq Dt X ws (besideU I0 (.tensor inR IQ) (.tensor IMLt IPp)) kRi (besideU I0 inR (.tensor IQ (.tensor IML IQd))) kRi :=
      (DEq.besideU h0 hJ (deq_tensor_right_frame hQ h0 hQ kinR) (kinR.tensor_unit hQ) (kinR.wb h0 hQ)).trans
        (deq_frame_frame h0 hJ h0 hQ h0 (hQ.tensor (hML.tensor hQd)) kinR)
    have f4 : DEq Dt X ws (besideU I0 (.tensor IQ adR) (.tensor IML IQd)) kRa (besideU IQ adR (.tensor IML IQd)) kRa :=
      (DEq.besideU h0 (hML.tensor hQd) (deq_tensor_left_frame hQ hQ h0 kadR) (kadR.unit_tensor hQ)
        (kadR.wb hQ h0)).trans (deq_frame_frame h0 (hML.tensor hQd) hQ h0 hQ
          ((hML.tensor hQd).of_eq (List.nil_append _).symm) kadR)
    have f24 := f2.trans (deq_comp (DEq.refl _ kCR) f4 k6 k6)
    exact f1.trans (deq_comp f3 f24 ((kinR.tensor_unit hQ).wb h0 hJ) k5)
  -- the two sides beside the ports
  have eG : DEq Dt X ws (.tensor (.comp (.tensor INR (.comp (.tensor inL IQ) (.comp CL (.tensor IQ adL)))) (.tensor (.comp (.tensor inR IQ) (.comp CR (.tensor IQ adR))) IMLt)) IPp) (kLi ++ (kCL ++ kLa) ++ (kRi ++ (kCR ++ kRa)))
      (layChain (besideU INR inL (.tensor IQ IQd), kLi) [(besideU INR CL IQd, kCL), (besideU (.tensor INR IQ) adL IQd, kLa), (besideU I0 inR (.tensor IQ (.tensor IML IQd)), kRi), (besideU I0 CR (.tensor IML IQd), kCR), (besideU IQ adR (.tensor IML IQd), kRa)]) (kLi ++ (kCL ++ kLa) ++ (kRi ++ (kCR ++ kRa))) := by
    have f1 := deq_tensor_right_frame hPp h0 hPp kG
    have f2 := deq_frame_comp h0 hPp h0 hPp h0 hPp (kSL.unit_tensor hNR) (kSR.tensor_unit hMLt)
    have f3 : DEq Dt X ws (besideU I0 (.tensor INR (.comp (.tensor inL IQ) (.comp CL (.tensor IQ adL)))) IPp) (kLi ++ (kCL ++ kLa)) (besideU INR (.comp (.tensor inL IQ) (.comp CL (.tensor IQ adL))) IPp)
        (kLi ++ (kCL ++ kLa)) :=
      (DEq.besideU h0 hPp (deq_tensor_left_frame hNR hNR h0 kSL) (kSL.unit_tensor hNR) (kSL.wb hNR h0)).trans
        (deq_frame_frame h0 hPp hNR h0 hNR hPp kSL)
    have f4 : DEq Dt X ws (besideU I0 (.tensor (.comp (.tensor inR IQ) (.comp CR (.tensor IQ adR))) IMLt) IPp) (kRi ++ (kCR ++ kRa)) (besideU I0 (.comp (.tensor inR IQ) (.comp CR (.tensor IQ adR))) (.tensor IMLt IPp))
        (kRi ++ (kCR ++ kRa)) :=
      (DEq.besideU h0 hPp (deq_tensor_right_frame hMLt h0 hMLt kSR) (kSR.tensor_unit hMLt) (kSR.wb h0 hMLt)).trans
        (deq_frame_frame h0 hPp h0 hMLt h0 hJ kSR)
    have f5 := deq_chain_append (Dt := Dt) (besideU INR inL (.tensor IQ IQd), kLi) [(besideU INR CL IQd, kCL), (besideU (.tensor INR IQ) adL IQd, kLa)] (besideU I0 inR (.tensor IQ (.tensor IML IQd)), kRi) [(besideU I0 CR (.tensor IML IQd), kCR), (besideU IQ adR (.tensor IML IQd), kRa)] k2 (by intro l hl; simp at hl; rcases hl with rfl | rfl <;> assumption)
    have kC2 := KOk.chain (X := X) (ws := ws) (besideU INR inL (.tensor IQ IQd), kLi) [(besideU INR CL IQd, kCL), (besideU (.tensor INR IQ) adL IQd, kLa)] k2 (by intro l hl; simp at hl; rcases hl with rfl | rfl <;> assumption)
    exact ((f1.trans f2).trans (deq_comp (f3.trans eL) (f4.trans eR) ((kSL.unit_tensor hNR).wb h0 hPp)
      (KOk.keq kC2 (by simp [layKeys])))).trans (f5.keys (by simp [layKeys]) (by simp [layKeys]))
  -- assembly
  have kC28 := KOk.chain (X := X) (ws := ws) (besideU INR inL (.tensor IQ IQd), kLi) [(besideU INR CL IQd, kCL), (besideU (.tensor INR IQ) adL IQd, kLa), (besideU I0 inR (.tensor IQ (.tensor IML IQd)), kRi), (besideU I0 CR (.tensor IML IQd), kCR), (besideU IQ adR (.tensor IML IQd), kRa)] k2 (by intro l hl; simp at hl; rcases hl with rfl | rfl | rfl | rfl | rfl <;> assumption)
  have a1 := deq_comp e8 e9 ((kJ'.tensor_unit hPp).unit_tensor hQp) k8
  have a2 := deq_chain_append (Dt := Dt) (besideU INR inL (.tensor IQ IQd), kLi) [(besideU INR CL IQd, kCL), (besideU (.tensor INR IQ) adL IQd, kLa), (besideU I0 inR (.tensor IQ (.tensor IML IQd)), kRi), (besideU I0 CR (.tensor IML IQd), kCR), (besideU IQ adR (.tensor IML IQd), kRa)] (besideU IQ J IQd, kJ) [(besideU I0 cap (.tensor IP2 IQd), ([] : List PlusVarKey))] k2 (by intro l hl; simp at hl; rcases hl with rfl | rfl | rfl | rfl | rfl <;> assumption)
  have a3 := (deq_comp eG a1 (kG.tensor_unit hPp) (KOk.keq kC28 (by simp [layKeys]))).trans
    (a2.keys (k₁ := kLi ++ (kCL ++ kLa) ++ (kRi ++ (kCR ++ kRa)) ++ (kJ ++ []))
      (k₁' := kLi ++ (kCL ++ kLa) ++ (kRi ++ (kCR ++ kRa)) ++ (kJ ++ [])) (by simp [layKeys]) (by simp [layKeys]))
  have a4 := deq_comp e1 a3 (kcupsP.unit_tensor hNRL) k1
  exact a4.keys (by simp) (by simp [layKeys])

/-- **The outer layer of the regrouping**: the disc with its wraps regrouped agrees with the regrouped disc. -/
theorem outer_deq (hP : ∀ l a, (Dt.P l a).PassLeft (Dt.R.regAlgebra Dt.laws))
    (h0 : UnitOn Dt X ws I0 []) (hNR : UnitOn Dt X ws INR NR) (hNL : UnitOn Dt X ws INL NL)
    (hNRL : UnitOn Dt X ws INRL (NR ++ NL)) (hA : UnitOn Dt X ws IA (AR ++ AL))
    (hAR : UnitOn Dt X ws IAR AR) (hAL : UnitOn Dt X ws IAL AL) (hML : UnitOn Dt X ws IML ML)
    (hMLt : UnitOn Dt X ws IMLt ML) (hQ : UnitOn Dt X ws IQ Qw) (hQp : UnitOn Dt X ws IQp Qw)
    (hQd : UnitOn Dt X ws IQd Qd) (hPp : UnitOn Dt X ws IPp Qd) (hP2 : UnitOn Dt X ws IP2 P2)
    (hRt : UnitOn Dt X ws IRt (P2 ++ Qd)) (hR2 : UnitOn Dt X ws IR2 (P2 ++ Qd))
    (winR : Words X ws inR NR AR) (winL : Words X ws inL NL AL) (wcups : Words X ws cups [] (Qw ++ Qd))
    (wCL : Words X ws CL (AL ++ Qw) (Qw ++ AL)) (wCR : Words X ws CR (AR ++ Qw) (Qw ++ AR))
    (wadL : Words X ws adL AL ML)
    (kinR : KOk X ws inR kRi) (kinL : KOk X ws inL kLi) (kcups : KOk X ws cups []) (kCL' : KOk X ws CL kCL)
    (kCR' : KOk X ws CR kCR) (kadL : KOk X ws adL kLa) (kadR : KOk X ws adR kRa) (kJ' : KOk X ws J kJ)
    (kcap : KOk X ws cap []) (kcupsP : KOk X ws cupsP []) (kcapP : KOk X ws capP [])
    (ecups : DEq Dt X ws cupsP [] cups []) (ecap : DEq Dt X ws capP [] cap [])
    (rinR : RLc Dt X ws inR kRi) (rinL : RLc Dt X ws inL kLi) (rCR : RLc Dt X ws CR kCR)
    (lcups : LCc Dt X ws cups []) (ucups : UTc Dt X ws cups) (linL : LCc Dt X ws inL kLi) (uinL : UTc Dt X ws inL)
    (lCL : LCc Dt X ws CL kCL) (uCL : UTc Dt X ws CL) (ladL : LCc Dt X ws adL kLa) (uadL : UTc Dt X ws adL) :
    DEq Dt X ws
      (.comp (.comp (.tensor inR INL) (.comp (.tensor IAR inL)
        (.comp (.tensor IA cups) (.comp (.tensor (.comp (.tensor IAR CL) (.tensor CR IAL)) IQd)
          (.tensor IQ (.tensor (.comp (.tensor IAR adL) (.comp (.tensor adR IML) J)) IQd))))))
        (.tensor I0 (.tensor cap IRt)))
      (kRi ++ kLi ++ kCL ++ kCR ++ kLa ++ kRa ++ kJ)
      (.comp (.tensor INRL cupsP) (.comp (.tensor (.comp (.tensor INR (.comp (.tensor inL IQ) (.comp CL (.tensor IQ adL)))) (.tensor (.comp (.tensor inR IQ) (.comp CR (.tensor IQ adR))) IMLt)) IPp) (.comp (.tensor IQp (.tensor J IPp)) (.tensor capP IR2))))
      (kLi ++ kCL ++ kLa ++ kRi ++ kCR ++ kRa ++ kJ) :=
  ((outer_lhs_chain h0 hNL hA hAR hAL hML hQ hQd hP2 hRt kinR kinL kcups kCL' kCR' kadL kadR kJ' kcap).trans
    (outer_swaps hP h0 hNR hNL hAR hAL hML hQ hQd hP2 winR winL wcups wCL wCR wadL kinR kinL kcups kCL' kCR' kadL kadR
      kJ' kcap rinR rinL rCR lcups ucups linL uinL lCL uCL ladL uadL)).trans
    (outer_rhs_chain h0 hNR hNL hNRL hML hMLt hQ hQp hQd hPp hP2 hR2 kinR kinL kcups kCL' kCR' kadL kadR kJ' kcap
      kcupsP kcapP ecups ecap).symm

end SymPlGH.Paper.Section14Record
