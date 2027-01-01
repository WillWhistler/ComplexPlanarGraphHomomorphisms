module

public import SymPlGH.Even.Direct.Route.RouteTransportGates
public import SymPlGH.Evaluation.Odd.Record.PortStripRows
public import SymPlGH.Evaluation.Odd.Record.StripDirections

/-!
# The support of the bent transports at the typed datum of the route

For Lemma 14.37: at an outer right block, the column of a bent strip is nonzero exactly when the column of the child
at the block matched by the block map of the letter is nonzero, and the same holds for the whole word with its block
map;
a transport is a word subdivision whose letters are read at the running current, with the dual of the travelling word
bent out. Read at the lifts (Lemma 14.24).

The bent transport of a state through a typed word is the nested word subdivision whose far and dual letters are read
at the state before each letter (`PortNest.nestStrip` on the gates `trGate` of the states). Its probe row at an output
column is nonzero exactly when the far and the dual slot agree on every letter and the probe row of the child at the
forced block of the column is nonzero (`routeBentStrip_prow_ne_zero_iff`): the rule of the nested subdivisions with
letters read at the port, at the range condition and the kill of the transport gates (`routeTrGate_hB`), the gates
having the top label `1` (`topLabel_trGate`, their cups being forced, `forced_stateCupG`) and the far lines meeting
every block on the right since they meet every block on the left (`MoritaLines.leftOf_single_total`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Matrix

section States

variable {L : ExactFieldPresentation} [StarRing L.K] {T : ReplayTable L.K} {κ : RouteKeyData (K := L.K)}
  {dimOf : ℕ → ℕ} {V : Type} [Fintype V] [DecidableEq V]
  (TD : EvenDatumCore L.K L.complexEmbedding (typedNames V κ.names) (typedDimOf dimOf))
  {C₀ : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} (H : RouteCoupons κ (T := T) C₀)
  (s : Letter → Equiv.Perm V) (hTC : TypedCouponsOf TD s C₀) (f : ℂ → L.K) (conj : L.K →+* L.K)
  {cur : ℕ → Prop} {m₀ : ℕ} (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)
  (hfT : ∀ z ∈ TD.complexData.entries, L.complexEmbedding (f z) = z)
  (hc : ∀ x, L.complexEmbedding (conj x) = starRingEnd ℂ (L.complexEmbedding x)) (laws : (TD.datum f conj).Laws)
  (hcs : ∀ m, cur m → s (canonLetter κ.names (m, false)) = 1)
  (hct : ∀ x m, cur m → cur (routeTr κ x m)) (hm₀ : cur m₀)

/-- **The cups of the gates of the states are forced**: they are cup coupons of the far letters. -/
theorem forced_stateCupG (N : ℕ) (y : Letter) :
    Forced (TD.datum f conj) laws (stateCupG TD s f conj (cur := cur) (m₀ := m₀) mate N y) :=
  transfer_sigma (fun _ _ e => Forced (TD.datum f conj) laws e) (sigma_stateCupG TD s f conj mate N y).symm
    (forced_datumCupE laws _)

include hfT hc hcs hct hm₀ in
/-- **At the bent transports of the states, a probe row is nonzero exactly when the probe row of the
child at the matched
block is nonzero** (Lemma 14.37): at a word of typed letters whose untyped letters
are canonical letters of letters of the class `TQ`, the probe row of the bent transport of a state at an output column
is nonzero exactly when the far and the dual slot agree on every letter and the probe row of the child at the forced
block of the column is nonzero. The letter transports of the letters of `TQ` at every state are natural for every
code, with the code form of the reader square of their letter, and their complex matrices are coisometries; the far
and dual letters are lines and the far letters meet every block on the left. -/
theorem routeBentStrip_prow_ne_zero_iff {M : MoritaLines (TD.datum f conj) laws} {hsize : ∀ c, 0 < M.size c}
    (ML : MultLines M hsize) (TQ : Letter → Prop)
    (natT : ∀ x, TQ x → ∀ M, TD.CodeNatural (stateTpIdx TD H s hTC cur m₀ x M))
    (codeT : ∀ x, TQ x → ∀ M
      (hin : (TD.couponWords (stateTpIdx TD H s hTC cur m₀ x M)).1.map TD.lo =
        [stateLo TD s M x, stateCl TD s cur m₀ M])
      (hout : (TD.couponWords (stateTpIdx TD H s hTC cur m₀ x M)).2.map TD.lo =
        [stateCl TD s cur m₀ (stateTr κ s cur m₀ x M), stateLo TD s M x]),
      TD.LetterCode (stateLo TD s M x) (stateCl TD s cur m₀ M) (stateCl TD s cur m₀ (stateTr κ s cur m₀ x M))
        (TD.transportMatrix (stateTpIdx TD H s hTC cur m₀ x M) hin hout))
    (unitT : ∀ x, TQ x → ∀ M
      (hin : (TD.couponWords (stateTpIdx TD H s hTC cur m₀ x M)).1.map TD.lo =
        [stateLo TD s M x, stateCl TD s cur m₀ M])
      (hout : (TD.couponWords (stateTpIdx TD H s hTC cur m₀ x M)).2.map TD.lo =
        [stateCl TD s cur m₀ (stateTr κ s cur m₀ x M), stateLo TD s M x]),
      TD.transportMatrix (stateTpIdx TD H s hTC cur m₀ x M) hin hout *
        (TD.transportMatrix (stateTpIdx TD H s hTC cur m₀ x M) hin hout)ᴴ = 1)
    (hfar : ∀ a, (∃ x, TQ x ∧ untypeL a = canonLetter κ.names x) → ∀ Q,
      M.isLine (stateLoT TD s (stateTrT κ s cur m₀ a Q) (dualLetter a)))
    (hdual : ∀ a, (∃ x, TQ x ∧ untypeL a = canonLetter κ.names x) → ∀ Q, M.isLine (stateLoT TD s Q a))
    (hrow : ∀ a, (∃ x, TQ x ∧ untypeL a = canonLetter κ.names x) → ∀ Q
      (i : Fin ((TD.datum f conj).readerCount (stateLoT TD s (stateTrT κ s cur m₀ a Q) (dualLetter a))))
      (c : Fin M.blocks), ∃ c', 0 < M.mult (stateLoT TD s (stateTrT κ s cur m₀ a Q) (dualLetter a)) i c c')
    {Y : List (Fin (TD.datum f conj).letters)} (sC : SelWord (TD.datum f conj)) (eC : sC.letters = Y)
    (hlC : ∀ x ∈ sC, M.isLine x.1) :
    ∀ (W : List Letter), (∀ a ∈ W, ∃ x, TQ x ∧ untypeL a = canonLetter κ.names x) → ∀ (Q : ℕ)
      (C : SymPlGH.Evaluation.Odd.Record.Expr (TD.datum f conj).signature
        [stateCl TD s cur m₀ (innerPort (stateTrT κ s cur m₀) W Q)] Y)
      (ℓC : SymPlGH.Evaluation.Odd.Record.Expr.Labels (TD.datum f conj).Perms (TD.datum f conj).readerCount C),
      (TD.datum f conj).topLabel C ℓC = 1 →
      ∀ (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (TD.datum f conj).Perms (TD.datum f conj).readerCount
        (PortNest.nestStrip (fun a Q => stateLoT TD s (stateTrT κ s cur m₀ a Q) (dualLetter a))
          (fun a Q => stateLoT TD s Q a) (stateTrT κ s cur m₀)
          (trGate (stateLoT TD s) (stateCl TD s cur m₀) (stateTrT κ s cur m₀) (stateTpT TD H s hTC f conj cur m₀)
            (stateTpT_input TD H s hTC f conj hcs hm₀) (stateTpT_output TD H s hTC f conj hcs hct hm₀)
            (stateCupG TD s f conj (cur := cur) (m₀ := m₀) mate)) W Q C)),
      (TD.datum f conj).ConsistentNode laws
        (PortNest.nestStrip (fun a Q => stateLoT TD s (stateTrT κ s cur m₀ a Q) (dualLetter a))
          (fun a Q => stateLoT TD s Q a) (stateTrT κ s cur m₀)
          (trGate (stateLoT TD s) (stateCl TD s cur m₀) (stateTrT κ s cur m₀) (stateTpT TD H s hTC f conj cur m₀)
            (stateTpT_input TD H s hTC f conj hcs hm₀) (stateTpT_output TD H s hTC f conj hcs hct hm₀)
            (stateCupG TD s f conj (cur := cur) (m₀ := m₀) mate)) W Q C) ℓ →
      PortNest.nestCLab (portW := fun Q => [stateCl TD s cur m₀ Q]) (G := (TD.datum f conj).Perms)
          (readers := (TD.datum f conj).readerCount)
          (fun a Q => stateLoT TD s (stateTrT κ s cur m₀ a Q) (dualLetter a))
          (fun a Q => stateLoT TD s Q a) (stateTrT κ s cur m₀)
          (trGate (stateLoT TD s) (stateCl TD s cur m₀) (stateTrT κ s cur m₀) (stateTpT TD H s hTC f conj cur m₀)
            (stateTpT_input TD H s hTC f conj hcs hm₀) (stateTpT_output TD H s hTC f conj hcs hct hm₀)
            (stateCupG TD s f conj (cur := cur) (m₀ := m₀) mate)) W Q C ℓ = ℓC →
      ∀ (fs ds : List (Σ a : Fin (TD.datum f conj).letters, Fin ((TD.datum f conj).readerCount a)))
        (hfs : fs.map Sigma.fst =
          PortNest.lettersAt (stateTrT κ s cur m₀) (fun a Q => stateLoT TD s (stateTrT κ s cur m₀ a Q) (dualLetter a))
            W Q)
        (hds : ds.map Sigma.fst = PortNest.lettersAt (stateTrT κ s cur m₀) (fun a Q => stateLoT TD s Q a) W Q)
        (h : (TD.datum f conj).Perms) (c : Fin M.blocks),
      ML.prow (PortNest.nestStrip (fun a Q => stateLoT TD s (stateTrT κ s cur m₀ a Q) (dualLetter a))
          (fun a Q => stateLoT TD s Q a) (stateTrT κ s cur m₀)
          (trGate (stateLoT TD s) (stateCl TD s cur m₀) (stateTrT κ s cur m₀) (stateTpT TD H s hTC f conj cur m₀)
            (stateTpT_input TD H s hTC f conj hcs hm₀) (stateTpT_output TD H s hTC f conj hcs hct hm₀)
            (stateCupG TD s f conj (cur := cur) (m₀ := m₀) mate)) W Q C) ℓ h (stripSel fs ds sC)
          (PortNest.letters_stripSel (fun a Q => stateLoT TD s (stateTrT κ s cur m₀ a Q) (dualLetter a))
            (fun a Q => stateLoT TD s Q a) (stateTrT κ s cur m₀) W Q fs ds sC Y hfs hds eC) c ≠ 0 ↔
        (∀ x ∈ List.zip fs ds, x.1.2.val = x.2.2.val) ∧
          ∃ b, forcedBlock M ds c = some b ∧ ML.prow C ℓC 1 sC eC b ≠ 0 :=
  PortNest.prow_nestStrip_ne_zero_iff ML (fun a Q => stateLoT TD s (stateTrT κ s cur m₀ a Q) (dualLetter a))
    (fun a Q => stateLoT TD s Q a) (stateTrT κ s cur m₀)
    (trGate (stateLoT TD s) (stateCl TD s cur m₀) (stateTrT κ s cur m₀) (stateTpT TD H s hTC f conj cur m₀)
      (stateTpT_input TD H s hTC f conj hcs hm₀) (stateTpT_output TD H s hTC f conj hcs hct hm₀)
      (stateCupG TD s f conj (cur := cur) (m₀ := m₀) mate))
    (A := fun a => ∃ x, TQ x ∧ untypeL a = canonLetter κ.names x)
    (fun a ha Q ℓg hcn => topLabel_trGate (forced_stateCupG TD s f conj mate laws)
      (stateTp_laws TD H s hTC f conj hfT hc laws hcs hct hm₀ TQ natT codeT unitT a ha Q).1 ℓg hcn)
    hfar hdual (fun a ha Q i c₁ => M.leftOf_single_total (hfar a ha Q) i (hrow a ha Q i) c₁) sC eC hlC 1
    (fun x y => x.2.val = y.2.val)
    (routeTrGate_hB TD H s hTC f conj mate hfT hc laws hcs hct hm₀ ML TQ natT codeT unitT hfar hdual hrow)

end States

end SymPlGH.Record.Direct
