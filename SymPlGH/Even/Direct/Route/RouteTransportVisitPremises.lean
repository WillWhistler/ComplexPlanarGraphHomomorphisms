module

public import SymPlGH.Even.Direct.Route.RouteTransportRowsVisit
public import SymPlGH.Even.Direct.Route.RouteHandleBanks
public import SymPlGH.Even.Direct.Route.RouteTableLines
public import SymPlGH.Even.Direct.RouteStrip.RouteStripOracleKey
public import SymPlGH.Even.Direct.Route.RouteGateCover
public import SymPlGH.Even.Direct.Route.RouteLeafTablesTD
public import SymPlGH.Even.Direct.Route.RouteTransportRows

/-!
# The premises of the rows of the bent strip of a transport visit of the route

Section 14 and Lemmas 14.36 and 14.37 (the finite bank of directions and the tables of the letters), at the lifts of
the letters (Lemma 14.24).

The rows of the bent strip of a transport visit of the route (`routeTransportRows_visit`) ask for laws of the states and
for tables. Over a typed datum, the cups of the steps of a transport of line letters are line expressions
(`lineExpr_stateCupG_trSteps`) and the entries of the gates represent their local matrices under a cover of the local
representatives (`routeGateE_rep_of_cover`). At the typed datum of the route:

* the letter transports of the travelling letters at the states are natural (`routeTransportRows_natural`, from the
  natural transports of the old letters, `routeTD_natural_stateTp`);
* the entry of the gate of a transport represents its local matrix at every consistent labelling when the local
  representatives of the probe tables contain the local matrices of the gates (`routeTransportRows_hgateE`, by
  `routeGateE_cover`), and the entry of the identity of a selected letter represents its probe row when some entry does
  (`routeTransportRows_hidE`);
* the levels of the word subdivision of a transport have their banks when the probe rows at short inputs lie in the
  lines of the probe tables (`routeTransportRows_hSB`, `stripBank_transport_of_bank`);
* the transport through the travelling word of a transport entry and the cups of its steps are line expressions
  (`routeTransportRows_lines`): the typed image of the entry is a line expression (`routeTableSide_transport_lineL`),
  equal with its words to the transport read of the states (`routeTransportNodeT`);
* the port word of the key of a transport is the typed source port word of the entry at its left lift, and the input
  oracle value at the visit is a reference to the key, when the oracle value has the shape of the walk
  (`routeTransport_key_of_shape`);
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen
  SymPlGH.Statement SymPlGH.Evaluation.Odd.Record.EvenProg SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
open PlanarCounting.Statement (ExactFieldPresentation)

section States

variable {L : ExactFieldPresentation} [StarRing L.K] {T : ReplayTable L.K} {κ : RouteKeyData (K := L.K)}
  {dimOf : ℕ → ℕ} {V : Type} [Fintype V] [DecidableEq V]
  (TD : EvenDatumCore L.K L.complexEmbedding (typedNames V κ.names) (typedDimOf dimOf))
  {C₀ : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} (H : RouteCoupons κ (T := T) C₀)
  (s : Letter → Equiv.Perm V) (hTC : TypedCouponsOf TD s C₀) (f : ℂ → L.K) (conj : L.K →+* L.K)
  {cur : ℕ → Prop} {m₀ : ℕ} (hcs : ∀ m, cur m → s (canonLetter κ.names (m, false)) = 1)
  (hct : ∀ x m, cur m → cur (routeTr κ x m)) (hm₀ : cur m₀) (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)

/-- **The cups of the steps of a transport of line letters are line expressions** (Section 14 and Lemma 14.37): when the
transport through a word is a line expression and the lines are closed under the dual, the letter before every state
of a step is an input letter of the transport, a line, and the cup of a line letter is a line expression. -/
theorem lineExpr_stateCupG_trSteps {laws : (TD.datum f conj).Laws} {Mo : MoritaLines (TD.datum f conj) laws}
    (hd : ∀ j, Mo.isLine j → Mo.isLine ((TD.datum f conj).dual j)) (Y : Word) (N : ℕ)
    (hlF : LineExpr Mo (transportFoldS (stateLoT TD s) (stateCl TD s cur m₀) (stateTrT κ s cur m₀)
      (stateTpT TD H s hTC f conj cur m₀) (stateTpT_input TD H s hTC f conj hcs hm₀)
      (stateTpT_output TD H s hTC f conj hcs hct hm₀) Y N)) :
    ∀ st ∈ trSteps (stateTrT κ s cur m₀) Y N,
      LineExpr Mo (stateCupG TD s f conj (cur := cur) (m₀ := m₀) mate st.1 st.2) := by
  have hio := LineExpr.letters hlF
  intro st hst
  have hmap : (trSteps (stateTrT κ s cur m₀) Y N).map (fun st => stateLoT TD s st.1 st.2) =
      (foldWord (stateLoT TD s) (stateTrT κ s cur m₀) Y N).reverse := by
    rw [trSteps, PortNest.lettersAt_map, reverse_foldWord]
    rfl
  have hmem : stateLoT TD s st.1 st.2 ∈ foldWord (stateLoT TD s) (stateTrT κ s cur m₀) Y N := by
    rw [← List.mem_reverse, ← hmap]
    exact List.mem_map_of_mem hst
  exact (lineExpr_castTarget _ _).mpr ((lineExpr_letterCupOf_of_dual TD.lo (TD.lo_dual_datum (f := f) (conj := conj))
    hd _ (hio.1 _ (List.mem_append_left _ hmem))).2)

/-- **The entries of the gates of the transports of the states represent their local matrices** (Lemma 14.37): when the
local representatives of the probe tables contain the local matrices of the gates, at every typed
letter whose untyped letter is the canonical letter of a letter with natural transports (`routeGateE_cover`, the letter
cups being forced, `forced_letterCupOf`; `lentryOfSig_rep`). -/
theorem routeGateE_rep_of_cover {laws : (TD.datum f conj).Laws} {Mo : MoritaLines (TD.datum f conj) laws}
    {hsize : ∀ b, 0 < Mo.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (ML : MultLines Mo hsize)
    (Pt : ProbeTables Mo hsize Λ val) (LB : LedgerOps Λ)
    (hcovG : ∀ E, (∃ i, routeGateFam TD H s hTC f conj mate hcs hct hm₀ i = E) →
      ∀ (ℓ : Expr.Labels (TD.datum f conj).Perms (TD.datum f conj).readerCount E.2.2) (h : (TD.datum f conj).Perms),
        ∃ a, Pt.lrep a = ML.lmat E.2.2 ℓ h ∧ Pt.lout a = E.2.1)
    {Q : Letter → Prop}
    (natural : ∀ x, Q x → ∀ M, (TD.datum f conj).NaturalCoupon laws (stateTp TD H s hTC f conj cur m₀ x M)) :
    ∀ (y : Letter), (∃ x, Q x ∧ untypeL y = canonLetter κ.names x) → ∀ (M' : ℕ) (h : (TD.datum f conj).Perms)
      (ℓg : Expr.Labels (TD.datum f conj).Perms (TD.datum f conj).readerCount
        (trGate (stateLoT TD s) (stateCl TD s cur m₀) (stateTrT κ s cur m₀) (stateTpT TD H s hTC f conj cur m₀)
          (stateTpT_input TD H s hTC f conj hcs hm₀) (stateTpT_output TD H s hTC f conj hcs hct hm₀)
          (stateCupG TD s f conj mate) y M')),
      (TD.datum f conj).ConsistentNode laws
        (trGate (stateLoT TD s) (stateCl TD s cur m₀) (stateTrT κ s cur m₀) (stateTpT TD H s hTC f conj cur m₀)
          (stateTpT_input TD H s hTC f conj hcs hm₀) (stateTpT_output TD H s hTC f conj hcs hct hm₀)
          (stateCupG TD s f conj mate) y M') ℓg →
      Pt.LRepresents (routeGateE TD H s hTC f conj mate hcs hct hm₀ ML Pt LB y M' h)
        ([stateLoT TD s (stateTrT κ s cur m₀ y M') (dualLetter y)] ++
          ([stateCl TD s cur m₀ (stateTrT κ s cur m₀ y M')] ++ [stateLoT TD s M' y]))
        (ML.lmat (trGate (stateLoT TD s) (stateCl TD s cur m₀) (stateTrT κ s cur m₀)
          (stateTpT TD H s hTC f conj cur m₀) (stateTpT_input TD H s hTC f conj hcs hm₀)
          (stateTpT_output TD H s hTC f conj hcs hct hm₀) (stateCupG TD s f conj mate) y M') ℓg h) :=
  fun y hy M' h ℓg hc => lentryOfSig_rep ML Pt LB.wt _ h
    (routeGateE_cover TD H s hTC f conj mate hcs hct hm₀ ML Pt hcovG
      (forced_letterCupOf (R := TD.datum f conj) laws TD.lo (TD.lo_dual_datum (f := f) (conj := conj))) natural y hy
      M' h) ℓg hc

end States

section Route

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (NB)

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option hygiene false in
/-- The typing of the route. -/
local notation "𝐑" => routeTyping X
set_option hygiene false in
/-- The section of the field of the letters of the route. -/
local notation "𝐟" => rangeSection (routeLetters X).K
set_option hygiene false in
/-- The conjugation of the field of the letters of the route. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
set_option hygiene false in
/-- The untyped datum of the route. -/
local notation "𝐓₀" => (routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)
set_option hygiene false in
/-- The coupons of the route. -/
local notation "𝐇" => routeCouponsAt X (routeTyping X)
set_option hygiene false in
/-- The key data of the route. -/
local notation "𝛋" => routeKeyData X (routeTyping X)

/-- **The letter transports of the travelling letters at the states of the route are natural**
(Section 14 and Lemma 14.24): a typed letter whose untyped letter is the canonical letter of an old
letter is transported by the transport of
the old letter (`natural_stateTpT`), natural for every code (`routeTD_natural_stateTp`). -/
theorem routeTransportRows_natural : ∀ x, (RouteTransportQ X) x → ∀ M,
    ((routeTD X 𝐑).datum 𝐟 𝐜).NaturalCoupon (routeTD_laws X 𝐑)
      (stateTpT (routeTD X 𝐑) 𝐇 (routePerm X) (routeTypedCouponsOf X 𝐑) 𝐟 𝐜 (RouteCurTD X) (routeM₀ X) x M) :=
  natural_stateTpT (routeTD X 𝐑) 𝐇 (routePerm X) (routeTypedCouponsOf X 𝐑) 𝐟 𝐜
    (fun x hx M => routeTD_natural_stateTp X 𝐑 (routeTD_rangeSection X 𝐑) (routeTD_laws X 𝐑) (routeM₀_mem X) x hx M)

variable {Λ : Type} [CommGroup Λ] {val : Λ →* (routeLetters X).K.Kˣ}
  (Pt : ProbeTables (routeML X) (routeML_size_pos X) Λ val) (LB : LedgerOps Λ)

/-- **The entries of the gates of the transports of the route represent their local matrices** (Lemma 14.37; the premise
`hgateE` of `routeTransportRows_visit` at the gates `routeGateET`): when the local representatives
of the probe tables contain the local matrices of the gates of the transports at every labelling and twist, the gate
at a travelling letter is forced (the letter transports are natural, the letter cups forced), so one entry represents
its local matrix at its consistent labelling (`routeGateE_cover`, `lentryOfSig_rep`). -/
theorem routeTransportRows_hgateE
    (hcovG : ∀ E, (∃ i, (routeGateFam (routeTD X 𝐑) 𝐇 (routePerm X) (routeTypedCouponsOf X 𝐑) 𝐟 𝐜
      (tablePerm_dual D DL DR C X.fixed X.finite) (routeCur_perm X 𝐑) (routeCur_tr X 𝐑) (routeM₀_mem X)) i = E) →
      ∀ (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (routeTDatum X).Perms (routeTDatum X).readerCount E.2.2)
        (h : (routeTDatum X).Perms), ∃ a, Pt.lrep a = (routeMLs X).lmat E.2.2 ℓ h ∧ Pt.lout a = E.2.1) :
    ∀ (y : Letter), (RouteTransportQ X) y → ∀ (M' : ℕ) (h : ((routeTD X 𝐑).datum 𝐟 𝐜).Perms)
        (ℓg : SymPlGH.Evaluation.Odd.Record.Expr.Labels ((routeTD X 𝐑).datum 𝐟 𝐜).Perms ((routeTD X 𝐑).datum 𝐟
            𝐜).readerCount
          (trGate (stateLoT (routeTD X 𝐑) (routePerm X)) (stateCl (routeTD X 𝐑) (routePerm X) (RouteCurTD X) (routeM₀
              X)) (stateTrT 𝛋 (routePerm X) (RouteCurTD X) (routeM₀ X)) (stateTpT (routeTD X 𝐑) 𝐇 (routePerm X)
              (routeTypedCouponsOf X 𝐑) 𝐟 𝐜 (RouteCurTD X) (routeM₀ X))
            (stateTpT_input (routeTD X 𝐑) 𝐇 (routePerm X) (routeTypedCouponsOf X 𝐑) 𝐟 𝐜 (routeCur_perm X 𝐑)
                (routeM₀_mem X)) (stateTpT_output (routeTD X 𝐑) 𝐇 (routePerm X) (routeTypedCouponsOf X 𝐑) 𝐟 𝐜
                (routeCur_perm X 𝐑) (routeCur_tr X 𝐑) (routeM₀_mem X))
            (stateCupG (routeTD X 𝐑) (routePerm X) 𝐟 𝐜 (tablePerm_dual D DL DR C X.fixed X.finite)) y M')),
        ((routeTD X 𝐑).datum 𝐟 𝐜).ConsistentNode (routeTD_laws X 𝐑)
          (trGate (stateLoT (routeTD X 𝐑) (routePerm X)) (stateCl (routeTD X 𝐑) (routePerm X) (RouteCurTD X) (routeM₀
              X)) (stateTrT 𝛋 (routePerm X) (RouteCurTD X) (routeM₀ X)) (stateTpT (routeTD X 𝐑) 𝐇 (routePerm X)
              (routeTypedCouponsOf X 𝐑) 𝐟 𝐜 (RouteCurTD X) (routeM₀ X))
            (stateTpT_input (routeTD X 𝐑) 𝐇 (routePerm X) (routeTypedCouponsOf X 𝐑) 𝐟 𝐜 (routeCur_perm X 𝐑)
                (routeM₀_mem X)) (stateTpT_output (routeTD X 𝐑) 𝐇 (routePerm X) (routeTypedCouponsOf X 𝐑) 𝐟 𝐜
                (routeCur_perm X 𝐑) (routeCur_tr X 𝐑) (routeM₀_mem X))
            (stateCupG (routeTD X 𝐑) (routePerm X) 𝐟 𝐜 (tablePerm_dual D DL DR C X.fixed X.finite)) y M') ℓg →
        Pt.LRepresents (routeGateET X LB Pt y M' h)
          ([stateLoT (routeTD X 𝐑) (routePerm X) (stateTrT 𝛋 (routePerm X) (RouteCurTD X) (routeM₀ X) y M')
              (dualLetter y)] ++
            ([stateCl (routeTD X 𝐑) (routePerm X) (RouteCurTD X) (routeM₀ X) (stateTrT 𝛋 (routePerm X) (RouteCurTD X)
                (routeM₀ X) y M')] ++ [stateLoT (routeTD X 𝐑) (routePerm X) M' y]))
          ((routeMLs X).lmat (trGate (stateLoT (routeTD X 𝐑) (routePerm X)) (stateCl (routeTD X 𝐑) (routePerm X)
              (RouteCurTD X) (routeM₀ X)) (stateTrT 𝛋 (routePerm X) (RouteCurTD X) (routeM₀ X))
            (stateTpT (routeTD X 𝐑) 𝐇 (routePerm X) (routeTypedCouponsOf X 𝐑) 𝐟 𝐜 (RouteCurTD X) (routeM₀ X))
                (stateTpT_input (routeTD X 𝐑) 𝐇 (routePerm X) (routeTypedCouponsOf X 𝐑) 𝐟 𝐜 (routeCur_perm X 𝐑)
                (routeM₀_mem X))
            (stateTpT_output (routeTD X 𝐑) 𝐇 (routePerm X) (routeTypedCouponsOf X 𝐑) 𝐟 𝐜 (routeCur_perm X 𝐑)
                (routeCur_tr X 𝐑) (routeM₀_mem X)) (stateCupG (routeTD X 𝐑) (routePerm X) 𝐟 𝐜 (tablePerm_dual D DL DR
                C X.fixed X.finite)) y M') ℓg h) :=
  by
  have h := routeGateE_rep_of_cover (routeTD X 𝐑) 𝐇 (routePerm X) (routeTypedCouponsOf X 𝐑) 𝐟 𝐜 (routeCur_perm X 𝐑)
    (routeCur_tr X 𝐑) (routeM₀_mem X) (tablePerm_dual D DL DR C X.fixed X.finite) (routeMLs X) Pt LB hcovG
    (Q := fun x => x.1 ∈ (routeTable X 𝐑).oldLetters)
    (fun x hx M => routeTD_natural_stateTp X 𝐑 (routeTD_rangeSection X 𝐑) (routeTD_laws X 𝐑) (routeM₀_mem X) x hx M)
  exact h

/-- **The entries of the identities of the route represent their probe rows** (Lemma 14.37; the premise
`hidE` of `routeTransportRows_visit` at the identities `routeIdET`), when some entry represents each. -/
theorem routeTransportRows_hidE
    (hcovI : ∀ (x : Σ a : Fin (routeTDatum X).letters, Fin ((routeTDatum X).readerCount a)) (t : (routeTDatum X).Perms)
      (c : Fin (routeML X).blocks), ∃ e : Pt.Entry, Pt.Represents e ((routeMLs X).prow
        (SymPlGH.Evaluation.Odd.Record.Expr.id [x.1]) 1 t [x] rfl c)) :
    ∀ (x : Σ a : Fin ((routeTD X 𝐑).datum 𝐟 𝐜).letters, Fin (((routeTD X 𝐑).datum 𝐟 𝐜).readerCount a))
      (t : ((routeTD X 𝐑).datum 𝐟 𝐜).Perms) (c : Fin (routeML X).blocks),
      Pt.Represents (routeIdET X LB Pt x t c) ((routeMLs X).prow (SymPlGH.Evaluation.Odd.Record.Expr.id [x.1]) 1 t [x]
        rfl c) :=
  idProbeH_rep_of_represents hcovI

/-- **The levels of the word subdivisions of the transports of the route have their banks**
(Lemma 14.37; the premise `hSB`
of `routeTransportRows_visit`): `stripBank_transport_of_bank` at the probe rows of the typed
datum at input words of length at most `3` in the lines of the probe tables. -/
theorem routeTransportRows_hSB
    (hprowB : ∀ {u v : List (Fin (routeTDatum X).letters)} (e : SymPlGH.Evaluation.Odd.Record.Expr (routeTDatum
      X).signature u v) (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (routeTDatum X).Perms (routeTDatum
      X).readerCount e), u.length ≤ 3 → (routeTDatum X).ConsistentNode (routeTD_laws X (routeTyping X)) e ℓ → ∀ (h :
      (routeTDatum X).Perms) (sv : SelWord (routeTDatum X)) (ev : sv.letters = v), (∀ s ∈ sv, (routeML X).isLine s.1)
      → ∀ c : Fin (routeML X).blocks, InLinesP Pt.rep ((routeMLs X).prow e ℓ h sv ev c))
    (Y : Word) (N : ℕ) :
    PortNest.StripBank (fun y M => stateLoT (routeTD X 𝐑) (routePerm X) (stateTrT 𝛋 (routePerm X) (RouteCurTD
        X) (routeM₀ X) y M) (dualLetter y))
        (fun y M => stateLoT (routeTD X 𝐑) (routePerm X) M y) (stateTrT 𝛋 (routePerm X) (RouteCurTD X) (routeM₀ X))
            (portW := fun M => [stateCl (routeTD X 𝐑) (routePerm X) (RouteCurTD X) (routeM₀ X) M])
        (trGate (stateLoT (routeTD X 𝐑) (routePerm X)) (stateCl (routeTD X 𝐑) (routePerm X) (RouteCurTD X) (routeM₀
            X)) (stateTrT 𝛋 (routePerm X) (RouteCurTD X) (routeM₀ X)) (stateTpT (routeTD X 𝐑) 𝐇 (routePerm X)
            (routeTypedCouponsOf X 𝐑) 𝐟 𝐜 (RouteCurTD X) (routeM₀ X))
          (stateTpT_input (routeTD X 𝐑) 𝐇 (routePerm X) (routeTypedCouponsOf X 𝐑) 𝐟 𝐜 (routeCur_perm X 𝐑) (routeM₀_mem
              X)) (stateTpT_output (routeTD X 𝐑) 𝐇 (routePerm X) (routeTypedCouponsOf X 𝐑) 𝐟 𝐜 (routeCur_perm X 𝐑)
              (routeCur_tr X 𝐑) (routeM₀_mem X))
          (stateCupG (routeTD X 𝐑) (routePerm X) 𝐟 𝐜 (tablePerm_dual D DL DR C X.fixed X.finite))) (routeMLs X) Pt
        Y.reverse N
        (SymPlGH.Evaluation.Odd.Record.Expr.id [stateCl (routeTD X 𝐑) (routePerm X) (RouteCurTD X) (routeM₀ X)
          (innerPort (stateTrT 𝛋 (routePerm X) (RouteCurTD X) (routeM₀ X)) Y.reverse N)]) 1 :=
  stripBank_transport_of_bank (routeTD X 𝐑) 𝐇 (routePerm X) (routeTypedCouponsOf X 𝐑) 𝐟 𝐜 (routeCur_perm X 𝐑)
    (routeCur_tr X 𝐑) (routeM₀_mem X) (tablePerm_dual D DL DR C X.fixed X.finite) (routeMLs X) Pt hprowB Y N

/-- **The transport through the travelling word of a transport entry of the route and the cups of its steps are line
expressions** (Section 14 and Lemma 14.37; the premises `hlF`, `hcupY` of `routeTransportRows_visit`): at a key
whose port word is the typed source port word of the entry at the left lift `l`, the typed image of the entry is a line
expression (`routeTableSide_transport_lineL`) equal with its words to the transport read of the states through the
travelling word (`routeTransportNodeT`), whose first part is the transport; the letters before the states are its
input letters, lines, and the cups of a line letter are line expressions, the lines being closed under the dual. -/
theorem routeTransportRows_lines
    (I : (routeLifted (routeTD X 𝐑) 𝐟 𝐜 (routePerm X)).CouponImage (routeMat (routeDatumAt X 𝐑) 𝐟 𝐜))
    (hI : I.coupon = routeTypedCoupon (routeTypedCouponsOf X 𝐑)) (P' : DecoProgram)
    (l : Equiv.Perm (ClassVariant D DL DR C)) (i : ℕ) (fb : Bool) (wsT : WordProgram) (a b : ℕ × Bool)
    (eT : OExpr (𝐓₀).signature ((portWordAt wsT a).map (routeDatumAt X 𝐑).lo) ((portWordAt wsT b).map (routeDatumAt X
        𝐑).lo))
    (he : (routeTableSide X).table (routeTable X 𝐑).transportLabel (portWordAt wsT a) (portWordAt wsT b) = some eT)
    (hU : Expr.Untwisted (routeLifted (routeTD X 𝐑) 𝐟 𝐜 (routePerm X)).σ eT)
    (hpwT : pw (eraseDecorated P') i (!fb) = typedWordAt (routeLifted (routeTD X 𝐑) 𝐟 𝐜 (routePerm X)) (routeDatumAt X
        𝐑).lo (routeTypedLetter 𝛋.names (routePerm X)) (portWordAt wsT a) (leftLift (routeLifted (routeTD X 𝐑) 𝐟 𝐜
        (routePerm X)).σ ((portWordAt wsT a).map (routeDatumAt X 𝐑).lo) l)) :
    LineExpr (routeML X) (transportFoldS (stateLoT (routeTD X 𝐑) (routePerm X)) (stateCl (routeTD X 𝐑) (routePerm X)
        (RouteCurTD X) (routeM₀ X)) (stateTrT 𝛋 (routePerm X) (RouteCurTD X) (routeM₀ X))
        (stateTpT (routeTD X 𝐑) 𝐇 (routePerm X) (routeTypedCouponsOf X 𝐑) 𝐟 𝐜 (RouteCurTD X) (routeM₀ X))
            (stateTpT_input (routeTD X 𝐑) 𝐇 (routePerm X) (routeTypedCouponsOf X 𝐑) 𝐟 𝐜 (routeCur_perm X 𝐑)
            (routeM₀_mem X))
        (stateTpT_output (routeTD X 𝐑) 𝐇 (routePerm X) (routeTypedCouponsOf X 𝐑) 𝐟 𝐜 (routeCur_perm X 𝐑) (routeCur_tr
            X 𝐑) (routeM₀_mem X)) (pw (eraseDecorated P') i (!fb)).dropLast
          (lastCur (pw (eraseDecorated P') i (!fb)))) ∧
    ∀ st ∈ trSteps (stateTrT 𝛋 (routePerm X) (RouteCurTD X) (routeM₀ X)) (pw (eraseDecorated P') i
        (!fb)).dropLast
        (lastCur (pw (eraseDecorated P') i (!fb))),
        LineExpr (routeML X) (stateCupG (routeTD X 𝐑) (routePerm X) 𝐟 𝐜 (cur := (RouteCurTD X)) (m₀ := (routeM₀ X))
            (tablePerm_dual D DL DR C X.fixed X.finite) st.1 st.2) := by
  obtain ⟨Yt, Nt, hpwt, -, hsig, -⟩ := routeTransportNodeT X I hI wsT P' a b eT he l hU i fb hpwT
  have hYt : (pw (eraseDecorated P') i (!fb)).dropLast = Yt := by rw [hpwt, List.dropLast_concat]
  have hNt : lastCur (pw (eraseDecorated P') i (!fb)) = Nt := by rw [hpwt, lastCur_snoc]
  rw [hYt, hNt]
  have hlineT : LineExpr (routeML X) (LiftedLetters.typedImage I l eT hU) :=
    lineExpr_typedImage_of_lineL I l eT hU (routeTableSide_transport_lineL X (routePerm X) he)
  have hlF := (lineExpr_of_sigma hsig.symm hlineT).1
  have hcup := lineExpr_stateCupG_trSteps (routeTD X 𝐑) 𝐇 (routePerm X) (routeTypedCouponsOf X 𝐑) 𝐟 𝐜
    (routeCur_perm X 𝐑) (routeCur_tr X 𝐑) (routeM₀_mem X) (tablePerm_dual D DL DR C X.fixed X.finite)
    (fun j hj => routeTD_isLine_dual_of (routeML X) (routeML_isLine X) j hj) Yt Nt hlF
  exact ⟨hlF, hcup⟩

end Route

/-! ## The key of a transport at a visit -/

section Key

variable {L : ExactFieldPresentation} {R₀ R : RecordDatum L} {H : Type} [Group H] (TL : LiftedLetters R R₀.letters H)
  (lo₀ : Letter → Fin R₀.letters) (tl : Letter → H → Letter) (ws : WordProgram) (P' : DecoProgram) (trLabel : ℕ)
  (isStrip : ℕ → Bool) (Ir : ℕ → DecoSel R R.Perms)

/-- **The key of a transport at a visit of the walk** (Lemmas 14.24 and 14.37; the premises `hpwT` and `hIr` of
`routeTransportRows_visit`): at a table node of the transport label whose oracle value has the shape of the walk, the
input oracle value at the offset is a reference to a node whose port word in the other orientation is the typed source
port word at the left lift. -/
theorem routeTransport_key_of_shape {a b : ℕ × Bool} {ρ : H} {off : ℕ} {σt : DecoSel R R.Perms}
    (h : OracleShapeT TL lo₀ tl ws P' trLabel isStrip Ir (.table trLabel a b) ρ off σt) :
    ∃ i g fb, Ir off = .ref i g fb ∧ pw (eraseDecorated P') i (!fb) =
      typedWordAt TL lo₀ tl (portWordAt ws a) (leftLift TL.σ ((portWordAt ws a).map lo₀) ρ) :=
  h.2 rfl

variable {X : CompressedExpansion R₀.signature} {wsW : WordProgram} {Rv : RecordDatum L} {readers : Fin R₀.letters → ℕ}
  {d : ℕ}
  {mv : Rv.Perms → H → List (Σ a : Fin R₀.letters, Fin (readers a)) → List (Σ a : Fin R₀.letters, Fin (readers a))}

end Key

end SymPlGH.Record.Direct
