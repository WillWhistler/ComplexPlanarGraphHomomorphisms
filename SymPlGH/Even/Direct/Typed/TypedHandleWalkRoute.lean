module

public import SymPlGH.Even.Direct.Route.RouteMemoHandle
public import SymPlGH.Even.Direct.Typed.TypedHandleWalk
public import SymPlGH.Even.Direct.Route.RouteGateCover
public import SymPlGH.Even.Direct.Route.RouteTurnDiag
public import SymPlGH.Even.Direct.Route.RouteCapDiag
public import SymPlGH.Evaluation.Odd.Record.LetterTurnLines
public import SymPlGH.Evaluation.Odd.Record.LetterCupLeafOut
public import SymPlGH.Even.Direct.Even.EvenDatumPrincipal

/-!
# The word handle at the typed datum of the route at the word nodes reached by the walk

Lemmas 13.25, 14.34 and 14.37.

The word handle at the typed datum of the route represents the typed images of the word nodes the walk reaches, read
on the inputs moved at the left lifts of their input words (`memoHOS_walk_route`): `memoHOS_rep_route_out_on` with the
strips read as the table entries other than the transports, every table node the walk reaches being a transport, so
that the conditions on the other table entries hold vacuously, and `typedHandleRepOn_walk` at the condition of the
frames of the walk.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps)
open PlanarCounting.Statement (ExactFieldPresentation)

section Handle

variable {L : ExactFieldPresentation} [StarRing L.K] {T : ReplayTable L.K} {κ : RouteKeyData (K := L.K)}
  {dimOf : ℕ → ℕ} {V : Type} [Fintype V] [DecidableEq V]
  (TD : EvenDatumCore L.K L.complexEmbedding (typedNames V κ.names) (typedDimOf dimOf))
  {C₀ : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} (H : RouteCoupons κ (T := T) C₀)
  (s : Letter → Equiv.Perm V) (hTC : TypedCouponsOf TD s C₀) (f : ℂ → L.K) (conj : L.K →+* L.K)
  {cur : ℕ → Prop} {m₀ : ℕ} (hcs : ∀ m, cur m → s (canonLetter κ.names (m, false)) = 1)
  (hct : ∀ x m, cur m → cur (routeTr κ x m)) (hm₀ : cur m₀) (hcanon : ∀ m, cur m → canonName κ.names m = m)
  (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)
  (I : (routeLifted TD f conj s).CouponImage (routeMat C₀ f conj)) (hI : I.coupon = routeTypedCoupon hTC)
  {trLabel : ℕ} {rail : Letter → Bool}
  {table₀ : ℕ → (u v : Word) → Option (OExpr (C₀.datum f conj).signature (u.map C₀.lo) (v.map C₀.lo))}
  (htable : TransportTableRead (C₀.routeExpansion f conj rail table₀) (fun N => C₀.lo (N, false)) (routeTr κ)
    (H.tp f conj) (H.tp_input f conj) (H.tp_output f conj) trLabel)
  (hcurT : ∀ (u v : Word) (e : OExpr (C₀.datum f conj).signature (u.map C₀.lo) (v.map C₀.lo)),
    table₀ trLabel u v = some e → ∀ (Y : Word) (N : ℕ), u = Y ++ [(N, false)] → cur N)
  {Q : Letter → Prop}
  (hQT : ∀ (u v : Word) (e : OExpr (C₀.datum f conj).signature (u.map C₀.lo) (v.map C₀.lo)),
    table₀ trLabel u v = some e → ∀ (Y : Word) (N : ℕ), u = Y ++ [(N, false)] → ∀ y ∈ Y, Q y)
  (ws : WordProgram) {laws : (TD.datum f conj).Laws} {Mo : MoritaLines (TD.datum f conj) laws}
  {hsize : ∀ b, 0 < Mo.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {P' : DecoProgram}
  {D' : DecoReading (TD.datum f conj)} {ET : EvenTables Mo hsize Λ val}
  {couponOut : Fin (TD.datum f conj).signature.coupons → (TD.datum f conj).Perms → SelWord (TD.datum f conj) →
    SelWord (TD.datum f conj)}
  {carries : Fin (TD.datum f conj).signature.coupons → Bool} {d : ℕ} (code : (TD.datum f conj).Perms ↪ Fin d)
  (hr : ∀ a, (TD.datum f conj).readerCount a ≤ d)

include hcs hct hm₀ hcanon mate hI htable hcurT hQT in
/-- **The word handle at the typed datum of the route represents the typed images of the word nodes reached by the
walk** (Lemmas 13.25, 14.34 and 14.37), read on the inputs moved by the labels at the left
lifts of their input words (`mv`), at the condition `CC` of the frames of the walk: `memoHOS_rep_route_out_on` with the
strips the table entries other than the transports (`typedHandleRepOn_walk`), under its tables of the gates and laws
of the letters of the typed datum, when at every word node the walk reaches the oracle value of a word node other than
a cap has its typed letters and its shape (`hQ`), a table entry is a transport (`hL`), a read cap is off the rails
(`hnr`) and its oracle value has its shape (`hcap`), and the moved input is the oracle word of a read cap or transport
(`hin`). -/
theorem memoHOS_walk_route
    {hF' : ∀ a, Forced (TD.datum f conj) laws
      (letterCapOf (R := TD.datum f conj) TD.lo (TD.lo_dual_datum (f := f) (conj := conj)) a)}
    {leaf : ∀ {u v : List (Fin (TD.datum f conj).letters)} (e : OExpr (TD.datum f conj).signature u v),
      Expr.Labels (TD.datum f conj).Perms (TD.datum f conj).readerCount e → (TD.datum f conj).Perms →
        SelWord (TD.datum f conj) → Fin Mo.blocks → ET.Entry}
    {letterH : Letter → (TD.datum f conj).Perms → (decoAlg P' D').Sel → Fin Mo.blocks → ET.Entry} (W : WordLines Mo)
    (ML : MultLines Mo hsize)
    (couponLetters : ∀ k g (su : SelWord (TD.datum f conj)), su.letters = (TD.datum f conj).signature.input k →
      (couponOut k g su).letters = (TD.datum f conj).signature.output k)
    (couponSel : CouponSelL laws couponOut carries Mo.isLine)
    (hFcup : ∀ a, Forced (TD.datum f conj) laws
      (letterCupOf (R := TD.datum f conj) TD.lo (TD.lo_dual_datum (f := f) (conj := conj)) a))
    (cups : ∀ a, MapRep (TD.datum f conj).letterDim (TD.datum f conj).signatureMat
      (letterCupOf (R := TD.datum f conj) TD.lo (TD.lo_dual_datum (f := f) (conj := conj)) a) (cupRep 1))
    (hsel : ∀ a, Expr.SelNodes carries
      (letterCapOf (R := TD.datum f conj) TD.lo (TD.lo_dual_datum (f := f) (conj := conj)) a))
    (caps : ∀ a, MapRep (TD.datum f conj).letterDim (TD.datum f conj).signatureMat
      (letterCapOf (R := TD.datum f conj) TD.lo (TD.lo_dual_datum (f := f) (conj := conj)) a) (capRep 1))
    (hbank : ∀ {u v : List (Fin (TD.datum f conj).letters)} (e : OExpr (TD.datum f conj).signature u v)
      (ℓ : Expr.Labels (TD.datum f conj).Perms (TD.datum f conj).readerCount e) (h : (TD.datum f conj).Perms)
      (su sv : SelWord (TD.datum f conj)) (eu : su.letters = u) (ev : sv.letters = v) (c : Fin Mo.blocks),
      (TD.datum f conj).ConsistentNode laws e ℓ → KeepsSel laws couponOut e → LineExpr Mo e →
      sv = outSel couponOut e ℓ (SelWord.move h su) → InLines ET.rep (W.fullRowOf hsize e ℓ h su sv eu ev c))
    (hleaf : ∀ {u v : List (Fin (TD.datum f conj).letters)} (e : OExpr (TD.datum f conj).signature u v)
      (ℓ : Expr.Labels (TD.datum f conj).Perms (TD.datum f conj).readerCount e) (h : (TD.datum f conj).Perms)
      (su sv : SelWord (TD.datum f conj)) (eu : su.letters = u) (ev : sv.letters = v) (c : Fin Mo.blocks),
      e.IsLeaf carries → (TD.datum f conj).ConsistentNode laws e ℓ → LineExpr Mo e →
      sv = outSel couponOut e ℓ (SelWord.move h su) →
      ET.Represents (leaf e ℓ h su c) (W.fullRowOf hsize e ℓ h su sv eu ev c))
    (hletter : ∀ a, ReadCupRep (laws := laws) (hsize := hsize) TD.lo
      (letterCupOf (R := TD.datum f conj) TD.lo (TD.lo_dual_datum (f := f) (conj := conj))) (decoAlg P' D') ET
      couponOut (letterH a) W [a])
    (natural : ∀ x, Q x → ∀ M, (TD.datum f conj).NaturalCoupon laws (stateTp TD H s hTC f conj cur m₀ x M))
    (keeps : TransportKeepsS couponOut (stateLo TD s) (stateCl TD s cur m₀) (stateTp TD H s hTC f conj cur m₀))
    (hletterT : ∀ a (p : ℕ → ℕ), p 0 ≠ p 1 → readCapT laws TD.lo
      (letterCapOf (R := TD.datum f conj) TD.lo (TD.lo_dual_datum (f := f) (conj := conj))) hF' [a] p = 0)
    (hcupL : ∀ a : Letter, Mo.isLine (TD.lo a) →
      LineExpr Mo (letterCupOf (R := TD.datum f conj) TD.lo (TD.lo_dual_datum (f := f) (conj := conj)) (dualLetter a)))
    (hcapL : ∀ a : Letter, Mo.isLine (TD.lo a) →
      LineExpr Mo (letterCapOf (R := TD.datum f conj) TD.lo (TD.lo_dual_datum (f := f) (conj := conj)) (dualLetter a)))
    {Pt : ProbeTables Mo hsize Λ val} {Rd : ReadTables Pt ET}
    {gateE : Letter → ℕ → (TD.datum f conj).Perms → Pt.LEntry}
    {idE : (Σ a : Fin (TD.datum f conj).letters, Fin ((TD.datum f conj).readerCount a)) → (TD.datum f conj).Perms →
      Fin Mo.blocks → Pt.Entry}
    (hgateE : ∀ (y : Letter), (∃ x, Q x ∧ untypeL y = canonLetter κ.names x) → ∀ (M' : ℕ)
      (h : (TD.datum f conj).Perms)
      (ℓg : Expr.Labels (TD.datum f conj).Perms (TD.datum f conj).readerCount
        (trGate (stateLoT TD s) (stateCl TD s cur m₀) (stateTrT κ s cur m₀) (stateTpT TD H s hTC f conj cur m₀)
          (stateTpT_input TD H s hTC f conj hcs hm₀) (stateTpT_output TD H s hTC f conj hcs hct hm₀)
          (stateCupG TD s f conj mate) y M')),
      (TD.datum f conj).ConsistentNode laws
        (trGate (stateLoT TD s) (stateCl TD s cur m₀) (stateTrT κ s cur m₀) (stateTpT TD H s hTC f conj cur m₀)
          (stateTpT_input TD H s hTC f conj hcs hm₀) (stateTpT_output TD H s hTC f conj hcs hct hm₀)
          (stateCupG TD s f conj mate) y M') ℓg →
      Pt.LRepresents (gateE y M' h)
        ([stateLoT TD s (stateTrT κ s cur m₀ y M') (dualLetter y)] ++
          ([stateCl TD s cur m₀ (stateTrT κ s cur m₀ y M')] ++ [stateLoT TD s M' y]))
        (ML.lmat (trGate (stateLoT TD s) (stateCl TD s cur m₀) (stateTrT κ s cur m₀)
          (stateTpT TD H s hTC f conj cur m₀) (stateTpT_input TD H s hTC f conj hcs hm₀)
          (stateTpT_output TD H s hTC f conj hcs hct hm₀) (stateCupG TD s f conj mate) y M') ℓg h))
    (hidE : ∀ (x : Σ a : Fin (TD.datum f conj).letters, Fin ((TD.datum f conj).readerCount a))
      (t : (TD.datum f conj).Perms) (c : Fin Mo.blocks),
      Pt.Represents (idE x t c) (ML.prow (SymPlGH.Evaluation.Odd.Record.Expr.id [x.1]) 1 t [x] rfl c))
    (hreadT : ∀ (x : Σ a : Fin (TD.datum f conj).letters, Fin ((TD.datum f conj).readerCount a)) (c' : Fin Mo.blocks)
      (r : Fin Pt.n), InLines ET.rep (Mo.readRow hsize [x] rfl c' (Pt.rep r)))
    (hSB : ∀ (Y : Word) (N : ℕ), PortNest.StripBank (fun y M => stateLoT TD s (stateTrT κ s cur m₀ y M) (dualLetter y))
      (fun y M => stateLoT TD s M y) (stateTrT κ s cur m₀) (portW := fun M => [stateCl TD s cur m₀ M])
      (trGate (stateLoT TD s) (stateCl TD s cur m₀) (stateTrT κ s cur m₀) (stateTpT TD H s hTC f conj cur m₀)
        (stateTpT_input TD H s hTC f conj hcs hm₀) (stateTpT_output TD H s hTC f conj hcs hct hm₀)
        (stateCupG TD s f conj mate)) ML Pt Y.reverse N
      (SymPlGH.Evaluation.Odd.Record.Expr.id [stateCl TD s cur m₀ (innerPort (stateTrT κ s cur m₀) Y.reverse N)]) 1)
    (hDs : ∀ (g : (TD.datum f conj).Perms) (t : DecoLetter),
      ((D'.selOf g (DecoLetter.dual t)).2 : ℕ) = (D'.selOf g t).2)
    (hDlo : ∀ x, D'.lo x = TD.lo x)
    (Or Ir : ℕ → DecoSel (TD.datum f conj) (TD.datum f conj).Perms) {Sel : Type}
    (CC : CExpr (C₀.datum f conj).signature → List (Fin d) → ℕ → Equiv.Perm V → (TD.datum f conj).Perms →
      Equiv.Perm V → Sel → Prop)
    (mv : (TD.datum f conj).Perms → Equiv.Perm V → Sel → DecoSel (TD.datum f conj) (TD.datum f conj).Perms)
    (inProgram : CExpr (C₀.datum f conj).signature → Equiv.Perm V)
    (hQ : ∀ c y off ρ h t σ, IsWordNode c → CC c y off ρ h t σ → (∀ q, c ≠ .cap q) →
      TurnLettersT (R₀ := C₀.datum f conj) (routeLifted TD f conj s) C₀.lo (routeTypedLetter κ.names s) ws TD.lo P' D'
          c ρ (Or off) ∧
        OracleShapeT (R₀ := C₀.datum f conj) (routeLifted TD f conj s) C₀.lo (routeTypedLetter κ.names s) ws P'
          trLabel (fun _ => false) Ir c ρ off (Or off))
    (hL : ∀ c y off ρ h t σ, IsWordNode c → CC c y off ρ h t σ → TDLeafOK trLabel c)
    (hnr : ∀ q y off ρ h t σ, CC (.cap q) y off ρ h t σ → ∀ a ∈ portWordAt ws q, rail a = false)
    (hcap : ∀ q y off ρ h t σ, CC (.cap q) y off ρ h t σ → railWord rail (portWordAt ws q) = false →
      OracleShapeT (R₀ := C₀.datum f conj) (routeLifted TD f conj s) C₀.lo (routeTypedLetter κ.names s) ws P'
        trLabel (fun _ => false) Ir (.cap q) ρ off (Or off))
    (hin : ∀ c y off ρ h t σ, IsWordNode c → CC c y off ρ h t σ →
      InputCT (R₀ := C₀.datum f conj) P' D' trLabel Or Ir c off 1 (mv h (permLift (inProgram c) ρ) σ)) :
    TypedHandleRepOn (R₀ := C₀.datum f conj) laws (routeLifted TD f conj s) I C₀.lo
      (C₀.lo_dual_datum (f := f) (conj := conj)) table₀ ws P' D' ET couponOut hr code W Or
      (fun c ρ off => IsWordNode c ∧ ∃ y h t σ, CC c y off ρ h t σ)
      (fun c ρ off g τ => IsWordNode c ∧ ∃ y h t σ, CC c y off ρ h t σ ∧ g = 1 ∧ τ = mv h (permLift (inProgram c) ρ) σ)
      (memoHOS (R₀ := C₀.datum f conj) laws (routeLifted TD f conj s) I C₀.lo table₀ ws TD.lo
        (TD.lo_dual_datum (f := f) (conj := conj)) hF' P' D' ET couponOut carries leaf letterH (stateCl TD s cur m₀)
        (stateTrT κ s cur m₀) trLabel hr Pt Rd gateE idE Or Ir) :=
  typedHandleRepOn_walk CC mv inProgram
    (memoHOS_rep_route_out_on TD H s hTC f conj hcs hct hm₀ hcanon mate I hI htable hcurT hQT ws code hr W ML
      couponLetters couponSel hFcup cups hsel caps hbank hleaf hletter (fun l => decide (l ≠ trLabel))
      (fun _ hl hs => (of_decide_eq_false hs hl).elim) (fun _ hl hs => (of_decide_eq_false hs hl).elim) natural keeps
      hletterT hcupL hcapL hgateE hidE hreadT hSB hDs hDlo Or Ir)
    hDlo hQ hL rail hnr hcap hin

include hcs hct hm₀ hcanon mate hI htable hcurT hQT in
/-- **The word handle at the typed datum of the route represents the typed images of the word nodes reached by the
walk** (Lemmas 13.25, 14.34 and 14.37), read on the inputs moved by the labels at the left
lifts of their input words (`mv`), at the condition `CC` of the frames of the walk: `memoHOS_rep_route_out_on` with the
strips the table entries other than the transports (`typedHandleRepOn_walk`), under its tables of the gates and laws
of the letters of the typed datum, when at every word node the walk reaches the oracle value of a word node other than
a cap has its typed letters and its shape (`hQ`), a table entry is a transport (`hL`), a read cap is off the rails
(`hnr`) and its oracle value has its shape (`hcap`), and the moved input is the oracle word of a read cap or transport
(`hin`); the gates and the identities read off probe tables `Pt` whose local representatives contain the local
matrices of the gates of the transports (`hcovG`, `routeGateE_cover`) and represent the probe rows of the identities
(`hcovI`, `idProbeH_rep_of_represents`). -/
theorem memoHOS_walk_cover
    {hF' : ∀ a, Forced (TD.datum f conj) laws
      (letterCapOf (R := TD.datum f conj) TD.lo (TD.lo_dual_datum (f := f) (conj := conj)) a)}
    {leaf : ∀ {u v : List (Fin (TD.datum f conj).letters)} (e : OExpr (TD.datum f conj).signature u v),
      Expr.Labels (TD.datum f conj).Perms (TD.datum f conj).readerCount e → (TD.datum f conj).Perms →
        SelWord (TD.datum f conj) → Fin Mo.blocks → ET.Entry}
    {letterH : Letter → (TD.datum f conj).Perms → (decoAlg P' D').Sel → Fin Mo.blocks → ET.Entry} (W : WordLines Mo)
    (ML : MultLines Mo hsize)
    (couponLetters : ∀ k g (su : SelWord (TD.datum f conj)), su.letters = (TD.datum f conj).signature.input k →
      (couponOut k g su).letters = (TD.datum f conj).signature.output k)
    (couponSel : CouponSelL laws couponOut carries Mo.isLine)
    (hFcup : ∀ a, Forced (TD.datum f conj) laws
      (letterCupOf (R := TD.datum f conj) TD.lo (TD.lo_dual_datum (f := f) (conj := conj)) a))
    (cups : ∀ a, MapRep (TD.datum f conj).letterDim (TD.datum f conj).signatureMat
      (letterCupOf (R := TD.datum f conj) TD.lo (TD.lo_dual_datum (f := f) (conj := conj)) a) (cupRep 1))
    (hsel : ∀ a, Expr.SelNodes carries
      (letterCapOf (R := TD.datum f conj) TD.lo (TD.lo_dual_datum (f := f) (conj := conj)) a))
    (caps : ∀ a, MapRep (TD.datum f conj).letterDim (TD.datum f conj).signatureMat
      (letterCapOf (R := TD.datum f conj) TD.lo (TD.lo_dual_datum (f := f) (conj := conj)) a) (capRep 1))
    (hbank : ∀ {u v : List (Fin (TD.datum f conj).letters)} (e : OExpr (TD.datum f conj).signature u v)
      (ℓ : Expr.Labels (TD.datum f conj).Perms (TD.datum f conj).readerCount e) (h : (TD.datum f conj).Perms)
      (su sv : SelWord (TD.datum f conj)) (eu : su.letters = u) (ev : sv.letters = v) (c : Fin Mo.blocks),
      (TD.datum f conj).ConsistentNode laws e ℓ → KeepsSel laws couponOut e → LineExpr Mo e →
      sv = outSel couponOut e ℓ (SelWord.move h su) → InLines ET.rep (W.fullRowOf hsize e ℓ h su sv eu ev c))
    (hleaf : ∀ {u v : List (Fin (TD.datum f conj).letters)} (e : OExpr (TD.datum f conj).signature u v)
      (ℓ : Expr.Labels (TD.datum f conj).Perms (TD.datum f conj).readerCount e) (h : (TD.datum f conj).Perms)
      (su sv : SelWord (TD.datum f conj)) (eu : su.letters = u) (ev : sv.letters = v) (c : Fin Mo.blocks),
      e.IsLeaf carries → (TD.datum f conj).ConsistentNode laws e ℓ → LineExpr Mo e →
      sv = outSel couponOut e ℓ (SelWord.move h su) →
      ET.Represents (leaf e ℓ h su c) (W.fullRowOf hsize e ℓ h su sv eu ev c))
    (hletter : ∀ a, ReadCupRep (laws := laws) (hsize := hsize) TD.lo
      (letterCupOf (R := TD.datum f conj) TD.lo (TD.lo_dual_datum (f := f) (conj := conj))) (decoAlg P' D') ET
      couponOut (letterH a) W [a])
    (natural : ∀ x, Q x → ∀ M, (TD.datum f conj).NaturalCoupon laws (stateTp TD H s hTC f conj cur m₀ x M))
    (keeps : TransportKeepsS couponOut (stateLo TD s) (stateCl TD s cur m₀) (stateTp TD H s hTC f conj cur m₀))
    (hletterT : ∀ a (p : ℕ → ℕ), p 0 ≠ p 1 → readCapT laws TD.lo
      (letterCapOf (R := TD.datum f conj) TD.lo (TD.lo_dual_datum (f := f) (conj := conj))) hF' [a] p = 0)
    (hcupL : ∀ a : Letter, Mo.isLine (TD.lo a) →
      LineExpr Mo (letterCupOf (R := TD.datum f conj) TD.lo (TD.lo_dual_datum (f := f) (conj := conj)) (dualLetter a)))
    (hcapL : ∀ a : Letter, Mo.isLine (TD.lo a) →
      LineExpr Mo (letterCapOf (R := TD.datum f conj) TD.lo (TD.lo_dual_datum (f := f) (conj := conj)) (dualLetter a)))
    (Pt : ProbeTables Mo hsize Λ val) {Rd : ReadTables Pt ET} (LB : LedgerOps Λ)
    (hcovG : ∀ E, (∃ i, routeGateFam TD H s hTC f conj mate hcs hct hm₀ i = E) →
      ∀ (ℓ : Expr.Labels (TD.datum f conj).Perms (TD.datum f conj).readerCount E.2.2) (h : (TD.datum f conj).Perms),
        ∃ a, Pt.lrep a = ML.lmat E.2.2 ℓ h ∧ Pt.lout a = E.2.1)
    (hcovI : ∀ (x : Σ a : Fin (TD.datum f conj).letters, Fin ((TD.datum f conj).readerCount a))
      (t : (TD.datum f conj).Perms) (c : Fin Mo.blocks),
      ∃ e : Pt.Entry, Pt.Represents e (ML.prow (SymPlGH.Evaluation.Odd.Record.Expr.id [x.1]) 1 t [x] rfl c))
    (hreadT : ∀ (x : Σ a : Fin (TD.datum f conj).letters, Fin ((TD.datum f conj).readerCount a)) (c' : Fin Mo.blocks)
      (r : Fin Pt.n), InLines ET.rep (Mo.readRow hsize [x] rfl c' (Pt.rep r)))
    (hSB : ∀ (Y : Word) (N : ℕ), PortNest.StripBank (fun y M => stateLoT TD s (stateTrT κ s cur m₀ y M) (dualLetter y))
      (fun y M => stateLoT TD s M y) (stateTrT κ s cur m₀) (portW := fun M => [stateCl TD s cur m₀ M])
      (trGate (stateLoT TD s) (stateCl TD s cur m₀) (stateTrT κ s cur m₀) (stateTpT TD H s hTC f conj cur m₀)
        (stateTpT_input TD H s hTC f conj hcs hm₀) (stateTpT_output TD H s hTC f conj hcs hct hm₀)
        (stateCupG TD s f conj mate)) ML Pt Y.reverse N
      (SymPlGH.Evaluation.Odd.Record.Expr.id [stateCl TD s cur m₀ (innerPort (stateTrT κ s cur m₀) Y.reverse N)]) 1)
    (hDs : ∀ (g : (TD.datum f conj).Perms) (t : DecoLetter),
      ((D'.selOf g (DecoLetter.dual t)).2 : ℕ) = (D'.selOf g t).2)
    (hDlo : ∀ x, D'.lo x = TD.lo x)
    (Or Ir : ℕ → DecoSel (TD.datum f conj) (TD.datum f conj).Perms) {Sel : Type}
    (CC : CExpr (C₀.datum f conj).signature → List (Fin d) → ℕ → Equiv.Perm V → (TD.datum f conj).Perms →
      Equiv.Perm V → Sel → Prop)
    (mv : (TD.datum f conj).Perms → Equiv.Perm V → Sel → DecoSel (TD.datum f conj) (TD.datum f conj).Perms)
    (inProgram : CExpr (C₀.datum f conj).signature → Equiv.Perm V)
    (hQ : ∀ c y off ρ h t σ, IsWordNode c → CC c y off ρ h t σ → (∀ q, c ≠ .cap q) →
      TurnLettersT (R₀ := C₀.datum f conj) (routeLifted TD f conj s) C₀.lo (routeTypedLetter κ.names s) ws TD.lo P' D'
          c ρ (Or off) ∧
        OracleShapeT (R₀ := C₀.datum f conj) (routeLifted TD f conj s) C₀.lo (routeTypedLetter κ.names s) ws P'
          trLabel (fun _ => false) Ir c ρ off (Or off))
    (hL : ∀ c y off ρ h t σ, IsWordNode c → CC c y off ρ h t σ → TDLeafOK trLabel c)
    (hnr : ∀ q y off ρ h t σ, CC (.cap q) y off ρ h t σ → ∀ a ∈ portWordAt ws q, rail a = false)
    (hcap : ∀ q y off ρ h t σ, CC (.cap q) y off ρ h t σ → railWord rail (portWordAt ws q) = false →
      OracleShapeT (R₀ := C₀.datum f conj) (routeLifted TD f conj s) C₀.lo (routeTypedLetter κ.names s) ws P'
        trLabel (fun _ => false) Ir (.cap q) ρ off (Or off))
    (hin : ∀ c y off ρ h t σ, IsWordNode c → CC c y off ρ h t σ →
      InputCT (R₀ := C₀.datum f conj) P' D' trLabel Or Ir c off 1 (mv h (permLift (inProgram c) ρ) σ)) :
    TypedHandleRepOn (R₀ := C₀.datum f conj) laws (routeLifted TD f conj s) I C₀.lo
      (C₀.lo_dual_datum (f := f) (conj := conj)) table₀ ws P' D' ET couponOut hr code W Or
      (fun c ρ off => IsWordNode c ∧ ∃ y h t σ, CC c y off ρ h t σ)
      (fun c ρ off g τ => IsWordNode c ∧ ∃ y h t σ, CC c y off ρ h t σ ∧ g = 1 ∧ τ = mv h (permLift (inProgram c) ρ) σ)
      (memoHOS (R₀ := C₀.datum f conj) laws (routeLifted TD f conj s) I C₀.lo table₀ ws TD.lo
        (TD.lo_dual_datum (f := f) (conj := conj)) hF' P' D' ET couponOut carries leaf letterH (stateCl TD s cur m₀)
        (stateTrT κ s cur m₀) trLabel hr Pt Rd (routeGateE TD H s hTC f conj mate hcs hct hm₀ ML Pt LB)
        (idProbeH ML Pt LB.wt) Or Ir) :=
  memoHOS_walk_route TD H s hTC f conj hcs hct hm₀ hcanon mate I hI htable hcurT hQT ws code hr W ML couponLetters
    couponSel hFcup cups hsel caps hbank hleaf hletter natural keeps hletterT hcupL hcapL
    (fun y hy M h ℓg hc => lentryOfSig_rep ML Pt LB.wt _ h
      (routeGateE_cover TD H s hTC f conj mate hcs hct hm₀ ML Pt hcovG hFcup natural y hy M h) ℓg hc)
    (idProbeH_rep_of_represents hcovI) hreadT hSB hDs hDlo Or Ir CC mv inProgram hQ hL hnr hcap hin

include hcs hct hm₀ hcanon mate hI htable hcurT hQT in
/-- **The word handle at the typed datum of the route represents the typed images of the word nodes reached by the
walk, at the laws of the letters of the datum** (Lemmas 13.25, 14.23, 14.34 and 14.37;
`memoHOS_walk_cover`): the cups and caps of the letters of the typed datum are forced with the genuine values
(`forced_letterCupOf`, `mapRep_letterCupOf`, `mapRep_letterCapOf`, from the range section `hf`), the read caps of the
letters vanish off the diagonal (`readCapT_letter_route`), the caps of the letters carry (`hcarry`), the cups and
caps of the duals of line letters are line expressions when the duals of line letters are lines (`hdL`), the read
cups of the letters are read by the leaves of their cup coupons (`letterCupH`, `letterCupH_rep_out`; the cups of
line letters carry no position, `hcarryC`), and the reading `D'` reads dual letters at the slots of the letters (`hD`,
`selOf_dual_val`). -/
theorem memoHOS_walk_datum
    (hf : ∀ z ∈ TD.complexData.entries, L.complexEmbedding (f z) = z)
    (hc : ∀ x, L.complexEmbedding (conj x) = starRingEnd ℂ (L.complexEmbedding x))
    {hF' : ∀ a, Forced (TD.datum f conj) laws
      (letterCapOf (R := TD.datum f conj) TD.lo (TD.lo_dual_datum (f := f) (conj := conj)) a)}
    {leaf : ∀ {u v : List (Fin (TD.datum f conj).letters)} (e : OExpr (TD.datum f conj).signature u v),
      Expr.Labels (TD.datum f conj).Perms (TD.datum f conj).readerCount e → (TD.datum f conj).Perms →
        SelWord (TD.datum f conj) → Fin Mo.blocks → ET.Entry}
    (W : WordLines Mo)
    (ML : MultLines Mo hsize)
    (couponLetters : ∀ k g (su : SelWord (TD.datum f conj)), su.letters = (TD.datum f conj).signature.input k →
      (couponOut k g su).letters = (TD.datum f conj).signature.output k)
    (couponSel : CouponSelL laws couponOut carries Mo.isLine)
    (hcarry : ∀ b, carries (datumCap (TD.datum f conj) b) = true)
    (hcarryC : ∀ b, Mo.isLine b → carries (datumCup (TD.datum f conj) b) = false)
    (hdL : ∀ b, Mo.isLine b → Mo.isLine ((TD.datum f conj).dual b))
    (hbank : ∀ {u v : List (Fin (TD.datum f conj).letters)} (e : OExpr (TD.datum f conj).signature u v)
      (ℓ : Expr.Labels (TD.datum f conj).Perms (TD.datum f conj).readerCount e) (h : (TD.datum f conj).Perms)
      (su sv : SelWord (TD.datum f conj)) (eu : su.letters = u) (ev : sv.letters = v) (c : Fin Mo.blocks),
      (TD.datum f conj).ConsistentNode laws e ℓ → KeepsSel laws couponOut e → LineExpr Mo e →
      sv = outSel couponOut e ℓ (SelWord.move h su) → InLines ET.rep (W.fullRowOf hsize e ℓ h su sv eu ev c))
    (hleaf : ∀ {u v : List (Fin (TD.datum f conj).letters)} (e : OExpr (TD.datum f conj).signature u v)
      (ℓ : Expr.Labels (TD.datum f conj).Perms (TD.datum f conj).readerCount e) (h : (TD.datum f conj).Perms)
      (su sv : SelWord (TD.datum f conj)) (eu : su.letters = u) (ev : sv.letters = v) (c : Fin Mo.blocks),
      e.IsLeaf carries → (TD.datum f conj).ConsistentNode laws e ℓ → LineExpr Mo e →
      sv = outSel couponOut e ℓ (SelWord.move h su) →
      ET.Represents (leaf e ℓ h su c) (W.fullRowOf hsize e ℓ h su sv eu ev c))
    (natural : ∀ x, Q x → ∀ M, (TD.datum f conj).NaturalCoupon laws (stateTp TD H s hTC f conj cur m₀ x M))
    (keeps : TransportKeepsS couponOut (stateLo TD s) (stateCl TD s cur m₀) (stateTp TD H s hTC f conj cur m₀))
    (Pt : ProbeTables Mo hsize Λ val) {Rd : ReadTables Pt ET} (LB : LedgerOps Λ)
    (hcovG : ∀ E, (∃ i, routeGateFam TD H s hTC f conj mate hcs hct hm₀ i = E) →
      ∀ (ℓ : Expr.Labels (TD.datum f conj).Perms (TD.datum f conj).readerCount E.2.2) (h : (TD.datum f conj).Perms),
        ∃ a, Pt.lrep a = ML.lmat E.2.2 ℓ h ∧ Pt.lout a = E.2.1)
    (hcovI : ∀ (x : Σ a : Fin (TD.datum f conj).letters, Fin ((TD.datum f conj).readerCount a))
      (t : (TD.datum f conj).Perms) (c : Fin Mo.blocks),
      ∃ e : Pt.Entry, Pt.Represents e (ML.prow (SymPlGH.Evaluation.Odd.Record.Expr.id [x.1]) 1 t [x] rfl c))
    (hreadT : ∀ (x : Σ a : Fin (TD.datum f conj).letters, Fin ((TD.datum f conj).readerCount a)) (c' : Fin Mo.blocks)
      (r : Fin Pt.n), InLines ET.rep (Mo.readRow hsize [x] rfl c' (Pt.rep r)))
    (hSB : ∀ (Y : Word) (N : ℕ), PortNest.StripBank (fun y M => stateLoT TD s (stateTrT κ s cur m₀ y M) (dualLetter y))
      (fun y M => stateLoT TD s M y) (stateTrT κ s cur m₀) (portW := fun M => [stateCl TD s cur m₀ M])
      (trGate (stateLoT TD s) (stateCl TD s cur m₀) (stateTrT κ s cur m₀) (stateTpT TD H s hTC f conj cur m₀)
        (stateTpT_input TD H s hTC f conj hcs hm₀) (stateTpT_output TD H s hTC f conj hcs hct hm₀)
        (stateCupG TD s f conj mate)) ML Pt Y.reverse N
      (SymPlGH.Evaluation.Odd.Record.Expr.id [stateCl TD s cur m₀ (innerPort (stateTrT κ s cur m₀) Y.reverse N)]) 1)
    (hD : DualStarts D')
    (hDlo : ∀ x, D'.lo x = TD.lo x)
    (Or Ir : ℕ → DecoSel (TD.datum f conj) (TD.datum f conj).Perms) {Sel : Type}
    (CC : CExpr (C₀.datum f conj).signature → List (Fin d) → ℕ → Equiv.Perm V → (TD.datum f conj).Perms →
      Equiv.Perm V → Sel → Prop)
    (mv : (TD.datum f conj).Perms → Equiv.Perm V → Sel → DecoSel (TD.datum f conj) (TD.datum f conj).Perms)
    (inProgram : CExpr (C₀.datum f conj).signature → Equiv.Perm V)
    (hQ : ∀ c y off ρ h t σ, IsWordNode c → CC c y off ρ h t σ → (∀ q, c ≠ .cap q) →
      TurnLettersT (R₀ := C₀.datum f conj) (routeLifted TD f conj s) C₀.lo (routeTypedLetter κ.names s) ws TD.lo P' D'
          c ρ (Or off) ∧
        OracleShapeT (R₀ := C₀.datum f conj) (routeLifted TD f conj s) C₀.lo (routeTypedLetter κ.names s) ws P'
          trLabel (fun _ => false) Ir c ρ off (Or off))
    (hL : ∀ c y off ρ h t σ, IsWordNode c → CC c y off ρ h t σ → TDLeafOK trLabel c)
    (hnr : ∀ q y off ρ h t σ, CC (.cap q) y off ρ h t σ → ∀ a ∈ portWordAt ws q, rail a = false)
    (hcap : ∀ q y off ρ h t σ, CC (.cap q) y off ρ h t σ → railWord rail (portWordAt ws q) = false →
      OracleShapeT (R₀ := C₀.datum f conj) (routeLifted TD f conj s) C₀.lo (routeTypedLetter κ.names s) ws P'
        trLabel (fun _ => false) Ir (.cap q) ρ off (Or off))
    (hin : ∀ c y off ρ h t σ, IsWordNode c → CC c y off ρ h t σ →
      InputCT (R₀ := C₀.datum f conj) P' D' trLabel Or Ir c off 1 (mv h (permLift (inProgram c) ρ) σ)) :
    TypedHandleRepOn (R₀ := C₀.datum f conj) laws (routeLifted TD f conj s) I C₀.lo
      (C₀.lo_dual_datum (f := f) (conj := conj)) table₀ ws P' D' ET couponOut hr code W Or
      (fun c ρ off => IsWordNode c ∧ ∃ y h t σ, CC c y off ρ h t σ)
      (fun c ρ off g τ => IsWordNode c ∧ ∃ y h t σ, CC c y off ρ h t σ ∧ g = 1 ∧ τ = mv h (permLift (inProgram c) ρ) σ)
      (memoHOS (R₀ := C₀.datum f conj) laws (routeLifted TD f conj s) I C₀.lo table₀ ws TD.lo
        (TD.lo_dual_datum (f := f) (conj := conj)) hF' P' D' ET couponOut carries leaf
        (letterCupH TD.lo (decoAlg P' D') ET leaf) (stateCl TD s cur m₀)
        (stateTrT κ s cur m₀) trLabel hr Pt Rd (routeGateE TD H s hTC f conj mate hcs hct hm₀ ML Pt LB)
        (idProbeH ML Pt LB.wt) Or Ir) :=
  memoHOS_walk_cover TD H s hTC f conj hcs hct hm₀ hcanon mate I hI htable hcurT hQT ws code hr W ML couponLetters
    couponSel (forced_letterCupOf (R := TD.datum f conj) laws TD.lo (TD.lo_dual_datum (f := f) (conj := conj)))
    (mapRep_letterCupOf (R := TD.datum f conj) TD.lo (TD.lo_dual_datum (f := f) (conj := conj)) (TD.cupsGenuine hf))
    (selNodes_letterCapOf (R := TD.datum f conj) TD.lo (TD.lo_dual_datum (f := f) (conj := conj)) hcarry)
    (mapRep_letterCapOf (R := TD.datum f conj) TD.lo (TD.lo_dual_datum (f := f) (conj := conj)) (TD.capsGenuine hf))
    hbank hleaf (letterCupH_rep_out W couponLetters hcarryC (TD.cupsGenuine hf) hleaf) natural keeps
    (TD.readCapT_letter_route hf hc laws)
    (fun a ha => (lineExpr_letterCupOf_of_dual (M := Mo) TD.lo (TD.lo_dual_datum (f := f) (conj := conj)) hdL a ha).2)
    (fun a ha => (lineExpr_letterCapOf_of_dual (M := Mo) TD.lo (TD.lo_dual_datum (f := f) (conj := conj)) hdL a ha).2)
    Pt LB hcovG hcovI hreadT hSB (selOf_dual_val hD) hDlo Or Ir CC mv inProgram hQ hL hnr hcap hin

end Handle

end SymPlGH.Record.Direct
