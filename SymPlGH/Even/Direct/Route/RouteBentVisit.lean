module

public import SymPlGH.Even.Direct.Route.RouteBentFrame

/-!
# The rows of the bent strip of a transport visit at its frames

Lemmas 14.36 and 14.37, at the lifts of the letters
(Lemma 14.24). At a transport visit of the walk at the lifts, the strip entries are
the probe entries of the bent transport on the frames of the visit read by the programs of the untyped walk, and the
selected input and output of the transport are the selected words at the lifts of the visit
(`transportStripRows_route_visit`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen
  SymPlGH.Statement SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.Expr (selReadsLabelsOn)

section Visit

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (NB)

variable {L : ExactFieldPresentation} [StarRing L.K] {T : ReplayTable L.K} {κ : RouteKeyData (K := L.K)}
  {dimOf : ℕ → ℕ} {V : Type} [Fintype V] [DecidableEq V]
  (TD : EvenDatumCore L.K L.complexEmbedding (typedNames V κ.names) (typedDimOf dimOf))
  {C₀ : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} (H : RouteCoupons κ (T := T) C₀)
  (s : Letter → Equiv.Perm V) (hTC : TypedCouponsOf TD s C₀) (f : ℂ → L.K) (conj : L.K →+* L.K)
  {cur : ℕ → Prop} {m₀ : ℕ} (hcs : ∀ m, cur m → s (canonLetter κ.names (m, false)) = 1)
  (hct : ∀ x m, cur m → cur (routeTr κ x m)) (hm₀ : cur m₀) (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)
  (I : (routeLifted TD f conj s).CouponImage (routeMat C₀ f conj)) (hI : I.coupon = routeTypedCoupon hTC)
  (laws : (TD.datum f conj).Laws) {q : ℕ} (CL : RecordCodeLegs (TD.datum f conj) laws q)
  (A : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K)
  (act : Equiv.Perm V → (TD.datum f conj).Perms → (TD.datum f conj).Perms)
  (readers : Fin (2 * κ.names.length) → ℕ)
  (hreaders : ∀ l a, (TD.datum f conj).readerCount ((routeLifted TD f conj s).lo l a) = readers a)
  {d : ℕ} (code : (TD.datum f conj).Perms ↪ Fin d) (hr : ∀ a, readers a ≤ d)
  (K : LoopCaps (TD.datum f conj) laws (routeLifted TD f conj s) (routeSignatureM C₀ f conj) (routeMatM C₀ f conj) A)
  {M : MoritaLines (TD.datum f conj) laws} {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)
  {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (P : ProbeTables M hsize Λ val) {N : ℕ}
  (D : (Fin N → Fin q) → Prop) (op : Fin q → Fin q → Fin q → Fin q)
  (un : Fin (TD.datum f conj).letters → Fin (2 * κ.names.length))
  (hun : ∀ x, (TD.datum f conj).readerCount x = readers (un x))
  (hunlo : ∀ l a, un ((routeLifted TD f conj s).lo l a) = a)
  (ET : EvenTables M hsize Λ val) (LB : LedgerOps Λ) (Gl : List ℕ) (dl : ℕ)
  (clP : Program ℕ (Fin (TD.datum f conj).letters) NB (finBitEncoding (TD.datum f conj).letters))
  (trProgram : Program (Letter × ℕ) ℕ (prodBitEncoding letterBits NB) NB)
  (gateEP : Program (Letter × ℕ × (TD.datum f conj).Perms) P.LEntry
    (prodBitEncoding letterBits (prodBitEncoding NB permsBits)) (plBits P LB))
  (idEP : Program ((Σ a : Fin (TD.datum f conj).letters, Fin ((TD.datum f conj).readerCount a)) ×
    (TD.datum f conj).Perms × Fin M.blocks) P.Entry
    (prodBitEncoding slotBits (prodBitEncoding permsBits (finBitEncoding M.blocks))) (peBits P LB))
  (s₀ : Σ a : Fin (TD.datum f conj).letters, Fin ((TD.datum f conj).readerCount a)) (WG WI : ℕ)

  (P' : DecoProgram) (Dr : (Fin N → Fin q) → DecoReading (TD.datum f conj)) {R₀ : RecordDatum L} {H' : Type}
  [Group H'] [Fintype H'] [DecidableEq H'] (T' : LiftedLetters (TD.datum f conj) R₀.letters H')
  {readers' : Fin R₀.letters → ℕ} (hreaders' : ∀ l a, (TD.datum f conj).readerCount (T'.lo l a) = readers' a)
  (un' : Fin (TD.datum f conj).letters → Fin R₀.letters)
  (hun' : ∀ x, (TD.datum f conj).readerCount x = readers' (un' x))
  (act' : H' → (TD.datum f conj).Perms → (TD.datum f conj).Perms) (hunlo' : ∀ l a, un' (T'.lo l a) = a)
  (hS' : T'.ActsOnSorts readers' hreaders' act')
  (hcons' : ∀ z (a : ℕ) (mm : (TD.datum f conj).Perms) (b : Bool),
    SelWord.letters (DecoSel.den P' (Dr z) (.ref a mm b)) =
      T'.word ((SelWord.letters (DecoSel.den P' (Dr z) (.ref a mm b))).map un') (refLift T' un' P' (Dr z) a b))

include hI hunlo hunlo' in
/-- **The rows of the bent strip of a transport visit of the walk at the lifts** (Lemmas 14.36 and 14.37
at the lifts; Lemma 14.24): `transportStripRows_route_deco` at the frames of the visit read by
the programs of the untyped walk (`wBridgeProgram` at the token of the port of the key, `wTrTokProgram`). At every tuple the frame
holds the environment `e z` at the lifts with the base of the decorated program `P'` and its reading `Dr z`, the
oracle values `Or z`, `Ir z` at the offset of the visit, the decorated input word of the key being a reference
(`hIr`), and the bounded read selecting one letter `m z` (`hslot`). The visit has its input `vσ z`, a typed term at
the lifts which is its oracle word at the twist `1` (`hin`: the condition `InputW` of the walk at the label of the
frame, absorbed in the input by `VisitAt`), of the untyped letters `u₁` typed from `l₁`; its output is that of the
output handle at the lifts at the table node, of the untyped letters `u₂` typed from `l₂`. The selected input and
output are then the selected words at the lifts of the walk (`den_ref_eq_selWord`, `den_tdHoutL_tr`), whose codes
combine (`hpu`, `hpv`: the forms of `routeVisit_posCodeIn`, `routeVisit_posCodeOut`). -/
def transportStripRows_route_visit
    (hA : TwistLaws (TD.datum f conj) A act) (hact1 : ∀ g, act 1 g = g)
    (hmal : IsMalTsev op) (hcanon : ∀ m, cur m → canonName κ.names m = m) (Y₀ : Word) {N₀ : ℕ} (hN₀ : cur N₀)
    (l : Equiv.Perm V) (i : ℕ) (fb : Bool)
    (hpw : pw (eraseDecorated P') i (!fb) = typedWordAt (routeLifted TD f conj s) C₀.lo (routeTypedLetter κ.names s)
      (Y₀ ++ [(N₀, false)]) (leftLift (routeLifted TD f conj s).σ ((Y₀ ++ [(N₀, false)]).map C₀.lo) l))
    {Q' : Letter → Prop} {E : Σ u v, OExpr (TD.datum f conj).signature u v}
    (hT : TransportNodeT TD.lo (TD.lo_dual_datum (f := f) (conj := conj)) P' (stateLoT TD s) (stateCl TD s cur m₀)
      (stateTrT κ s cur m₀) (stateTpT TD H s hTC f conj cur m₀) (stateTpT_input TD H s hTC f conj hcs hm₀)
      (stateTpT_output TD H s hTC f conj hcs hct hm₀) (stateCapG TD s f conj (cur := cur) (m₀ := m₀) mate) Q' i (!fb)
      E)
    (hFcup : ∀ N y, Forced (TD.datum f conj) laws (stateCupG TD s f conj (cur := cur) (m₀ := m₀) mate N y))
    {Q : Letter → Prop} (natural : ∀ x, Q x → ∀ M, (TD.datum f conj).NaturalCoupon laws
      (stateTpT TD H s hTC f conj cur m₀ x M))
    (hY : ∀ y ∈ (pw (eraseDecorated P') i (!fb)).dropLast, Q y)
    {gateE : Letter → ℕ → (TD.datum f conj).Perms → P.LEntry}
    {idE : (Σ a : Fin (TD.datum f conj).letters, Fin ((TD.datum f conj).readerCount a)) →
      (TD.datum f conj).Perms → Fin M.blocks → P.Entry}
    (hgateE : ∀ (y : Letter), Q y → ∀ (M' : ℕ) (h : (TD.datum f conj).Perms)
      (ℓg : SymPlGH.Evaluation.Odd.Record.Expr.Labels (TD.datum f conj).Perms (TD.datum f conj).readerCount
        (trGate (stateLoT TD s) (stateCl TD s cur m₀) (stateTrT κ s cur m₀) (stateTpT TD H s hTC f conj cur m₀)
          (stateTpT_input TD H s hTC f conj hcs hm₀) (stateTpT_output TD H s hTC f conj hcs hct hm₀)
          (stateCupG TD s f conj mate) y M')),
      (TD.datum f conj).ConsistentNode laws
        (trGate (stateLoT TD s) (stateCl TD s cur m₀) (stateTrT κ s cur m₀) (stateTpT TD H s hTC f conj cur m₀)
          (stateTpT_input TD H s hTC f conj hcs hm₀) (stateTpT_output TD H s hTC f conj hcs hct hm₀)
          (stateCupG TD s f conj mate) y M') ℓg →
      P.LRepresents (gateE y M' h)
        ([stateLoT TD s (stateTrT κ s cur m₀ y M') (dualLetter y)] ++
          ([stateCl TD s cur m₀ (stateTrT κ s cur m₀ y M')] ++ [stateLoT TD s M' y]))
        (ML.lmat (trGate (stateLoT TD s) (stateCl TD s cur m₀) (stateTrT κ s cur m₀)
          (stateTpT TD H s hTC f conj cur m₀) (stateTpT_input TD H s hTC f conj hcs hm₀)
          (stateTpT_output TD H s hTC f conj hcs hct hm₀) (stateCupG TD s f conj mate) y M') ℓg h))
    (hidE : ∀ (x : Σ a : Fin (TD.datum f conj).letters, Fin ((TD.datum f conj).readerCount a))
      (t : (TD.datum f conj).Perms) (c : Fin M.blocks),
      P.Represents (idE x t c) (ML.prow (SymPlGH.Evaluation.Odd.Record.Expr.id [x.1]) 1 t [x] rfl c))
    (hlF : LineExpr M (transportFoldS (stateLoT TD s) (stateCl TD s cur m₀) (stateTrT κ s cur m₀)
      (stateTpT TD H s hTC f conj cur m₀) (stateTpT_input TD H s hTC f conj hcs hm₀)
      (stateTpT_output TD H s hTC f conj hcs hct hm₀) (pw (eraseDecorated P') i (!fb)).dropLast
        (lastCur (pw (eraseDecorated P') i (!fb)))))
    (hcupY : ∀ st ∈ trSteps (stateTrT κ s cur m₀) (pw (eraseDecorated P') i (!fb)).dropLast
      (lastCur (pw (eraseDecorated P') i (!fb))),
      LineExpr M (stateCupG TD s f conj (cur := cur) (m₀ := m₀) mate st.1 st.2))
    (hSB : PortNest.StripBank (fun y M => stateLoT TD s (stateTrT κ s cur m₀ y M) (dualLetter y))
      (fun y M => stateLoT TD s M y) (stateTrT κ s cur m₀) (portW := fun M => [stateCl TD s cur m₀ M])
      (trGate (stateLoT TD s) (stateCl TD s cur m₀) (stateTrT κ s cur m₀) (stateTpT TD H s hTC f conj cur m₀)
        (stateTpT_input TD H s hTC f conj hcs hm₀) (stateTpT_output TD H s hTC f conj hcs hct hm₀)
        (stateCupG TD s f conj mate)) ML P ((pw (eraseDecorated P') i (!fb)).dropLast).reverse
          (lastCur (pw (eraseDecorated P') i (!fb)))
      (SymPlGH.Evaluation.Odd.Record.Expr.id [stateCl TD s cur m₀
        (innerPort (stateTrT κ s cur m₀) ((pw (eraseDecorated P') i (!fb)).dropLast).reverse
          (lastCur (pw (eraseDecorated P') i (!fb))))]) 1)
    (hDs : ∀ z g t, (((Dr z).selOf g (DecoLetter.dual t)).2 : ℕ) = ((Dr z).selOf g t).2)
    (hDlo : ∀ z x, (Dr z).lo x = TD.lo x)
    (g : (Fin N → Fin q) → (TD.datum f conj).Perms)
    (m : (Fin N → Fin q) → Σ a : Fin (TD.datum f conj).letters, Fin ((TD.datum f conj).readerCount a))
    (e : (Fin N → Fin q) → WEnvL ET Gl R₀ H' dl) (tk pk yk off : (Fin N → Fin q) → ℕ)
    (st : (Fin N → Fin q) → LiftSt H' (TD.datum f conj).Perms)
    (xs : (Fin N → Fin q) → List (Tok (TD.datum f conj) × (H' × H')))
    (Or Ir : (Fin N → Fin q) → ℕ → DecoSel (TD.datum f conj) (TD.datum f conj).Perms)
    (trLabel : ℕ) (hIr : ∀ z, Ir z (off z) = .ref i (g z) fb)
    (lens : (Fin N → Fin q) → List ℕ) (vals : (Fin N → Fin q) → List (TD.datum f conj).Perms)
    (Ks : (Fin N → Fin q) → ℕ)
    (hctx : ∀ z, (e z).2.2.1.1.1 = (P', lens z, vals z)) (hFits : ∀ z, DCtx.Fits (P', lens z, vals z) (Dr z))
    (hsl : ∀ z j, (e z).2.2.1.1.2.1.getD j emptySlots = wordSlots (Ks z) (Dr z) (P'.word j)) (hks : ∀ z, 1 ≤ Ks z)
    (hrl : ∀ z, (e z).2.2.1.2.length = P'.length)
    (hnodes : ∀ z j, j < P'.length →
      ntAt (e z).2.2.1.1.2.2.1 j = sumTab Gl (wordSum (stateTrT κ s cur m₀) (Dr z) (P'.word j)))
    (hturns : ∀ z, otAt (e z).2.2.2.2.1 (off z) = (Or z (off z)).tokens)
    (hinputs : ∀ z, otAt (e z).2.2.2.2.2 (off z) = (Ir z (off z)).tokens) (hOr : ∀ z, NoDupRef (Or z (off z)))
    (hG : ∀ a N, N ∈ Gl → stateTrT κ s cur m₀ a N ∈ Gl)
    (hlast : ∀ a, a < P'.length → ∀ b, lastCur (pw (eraseDecorated P') a b) ∈ Gl)
    (hcl : ∀ N, N ∈ Gl → clP.run N = stateCl TD s cur m₀ N) (hcl0 : clP.run 0 = stateCl TD s cur m₀ 0)
    (htrP : ∀ a N, trProgram.run (a, N) = stateTrT κ s cur m₀ a N)
    (hgate : ∀ a N h, gateEP.run (a, N, h) = gateE a N h) (hid : ∀ s t c, idEP.run (s, t, c) = idE s t c)
    (hGw : ∀ a N h, P.plw LB.wt (gateE a N h) ≤ WG) (hIw : ∀ s t c, P.pew LB.wt (idE s t c) ≤ WI)
    (hrd : ∀ a, (TD.datum f conj).readerCount a ≤ dl)
    (hslot : ∀ z, slotSel (stateCl TD s cur m₀ (trW (stateTrT κ s cur m₀) (pw (eraseDecorated P') i (!fb)).dropLast
        (lastCur (pw (eraseDecorated P') i (!fb)))))
      (selTurns hrd (DecoSel.den P' (Dr z) (Or z (off z)))) = [m z])
    {hq : (TD.datum f conj).slotWidth ≤ q} (hCL : CL = RecordCodeLegs.ofSlots _ hq laws)
    (hD : PreservesRelation op D)
    {S' : CouponSignature R₀.letters} (hpos : ∀ a, 0 < readers' a)
    (hmul : ∀ t a b, act' t (a * b) = act' t a * act' t b)
    (vσ : (z : Fin N → Fin q) → (liftSelTyped T' readers' hreaders' un' hun' act' P' (Dr z) hunlo' hS' (hcons' z)).Sel)
    (s₁ t₁ : ℕ × Bool)
    (hin : ∀ z, D z → InputCT (R₀ := R₀) P' (Dr z) trLabel (Or z) (Ir z) (.table trLabel s₁ t₁) (off z) 1 (vσ z).1)
    (u₁ : List (Fin R₀.letters)) (l₁ : H')
    (tu : (Fin N → Fin q) → TSel readers')
    (htu : ∀ z, D z → (liftSelTyped T' readers' hreaders' un' hun' act' P' (Dr z)
      hunlo' hS' (hcons' z)).den (vσ z) = tu z)
    (hletU : ∀ z, D z → TSel.letters (tu z) = u₁)
    (hletT : ∀ z, D z → SelWord.letters (DecoSel.den P' (Dr z) (vσ z).1) = T'.word u₁ l₁)
    (hpu : ∀ z₁ z₂ z₃, D z₁ → D z₂ → D z₃ → ∀ j,
      posCode hq (T'.word u₁ l₁) (T'.posOfReads hreaders' u₁ l₁ (selReadsLabelsOn (S := S') u₁
        (TSel.orFirst hpos u₁ (tu fun x => op (z₁ x) (z₂ x) (z₃ x))) (TSel.letters_orFirst hpos u₁ _))) j =
        op (posCode hq (T'.word u₁ l₁) (T'.posOfReads hreaders' u₁ l₁ (selReadsLabelsOn (S := S') u₁
              (TSel.orFirst hpos u₁ (tu z₁)) (TSel.letters_orFirst hpos u₁ _))) j)
          (posCode hq (T'.word u₁ l₁) (T'.posOfReads hreaders' u₁ l₁ (selReadsLabelsOn (S := S') u₁
              (TSel.orFirst hpos u₁ (tu z₂)) (TSel.letters_orFirst hpos u₁ _))) j)
          (posCode hq (T'.word u₁ l₁) (T'.posOfReads hreaders' u₁ l₁ (selReadsLabelsOn (S := S') u₁
              (TSel.orFirst hpos u₁ (tu z₃)) (TSel.letters_orFirst hpos u₁ _))) j))
    {mat' : ∀ k, Matrix (WordIdx T'.dim (R₀.signature.output k)) (WordIdx T'.dim (R₀.signature.input k)) L.K}
    (I' : T'.CouponImage mat') (lo₀ : Letter → Fin R₀.letters)
    (table₀ : ℕ → (u v : Word) → Option (OExpr R₀.signature (u.map lo₀) (v.map lo₀))) (ws : WordProgram)
    (couponOut' : Fin (TD.datum f conj).signature.coupons → (TD.datum f conj).Perms → SelWord (TD.datum f conj) →
      SelWord (TD.datum f conj))
    (couponOutL : H' → Fin R₀.signature.coupons → (TD.datum f conj).Perms → TSel readers' → TSel readers')
    (code' : (TD.datum f conj).Perms ↪ Fin dl) (yo : (Fin N → Fin q) → List (Fin dl)) (ρo lo : H')
    (u₂ : List (Fin R₀.letters)) (l₂ : H')
    (tw : (Fin N → Fin q) → TSel readers')
    (htw : ∀ z, D z → (liftSelTyped T' readers' hreaders' un' hun' act' P' (Dr z)
      hunlo' hS' (hcons' z)).den (tdHoutL (laws := laws) T' readers' hreaders' un' hun' act' P' (Dr z) hunlo' hS'
      (hcons' z) I' lo₀ table₀ ws couponOut' (stateCl TD s cur m₀) (stateTrT κ s cur m₀) trLabel hrd couponOutL
      code' (Or z) (Ir z) (.table trLabel s₁ t₁) (yo z) (off z) ρo
      ((liftSelTyped T' readers' hreaders' un' hun' act' P' (Dr z) hunlo' hS' (hcons' z)).move 1 lo (vσ z))) = tw z)
    (hletV : ∀ z, D z → TSel.letters (tw z) = u₂)
    (hletO : ∀ z, D z →
      SelWord.letters (m z :: (DecoSel.den P' (Dr z) (.ref i (g z) fb)).dropLast) = T'.word u₂ l₂)
    (hpv : ∀ z₁ z₂ z₃, D z₁ → D z₂ → D z₃ → ∀ j,
      posCode hq (T'.word u₂ l₂) (T'.posOfReads hreaders' u₂ l₂ (selReadsLabelsOn (S := S') u₂
        (TSel.orFirst hpos u₂ (tw fun x => op (z₁ x) (z₂ x) (z₃ x))) (TSel.letters_orFirst hpos u₂ _))) j =
        op (posCode hq (T'.word u₂ l₂) (T'.posOfReads hreaders' u₂ l₂ (selReadsLabelsOn (S := S') u₂
              (TSel.orFirst hpos u₂ (tw z₁)) (TSel.letters_orFirst hpos u₂ _))) j)
          (posCode hq (T'.word u₂ l₂) (T'.posOfReads hreaders' u₂ l₂ (selReadsLabelsOn (S := S') u₂
              (TSel.orFirst hpos u₂ (tw z₂)) (TSel.letters_orFirst hpos u₂ _))) j)
          (posCode hq (T'.word u₂ l₂) (T'.posOfReads hreaders' u₂ l₂ (selReadsLabelsOn (S := S') u₂
              (TSel.orFirst hpos u₂ (tw z₃)) (TSel.letters_orFirst hpos u₂ _))) j)) :
    TransportStripRows TD f conj s laws CL C₀ A act readers hreaders code hr K ML P D op l
      (fun col => (routeLifted TD f conj s).Reached M l col)
      (fun col z => (tbStripEntryP ET LB Gl dl P clP trProgram gateEP idEP s₀ WG WI col).run
        ((wBridgeProgram ET LB Gl R₀ dl (wTrTokProgram ET LB Gl R₀ dl trLabel)).run (e z, (tk z, pk z, yk z, off z, st z, xs z))))
      (fun col z => ML.prow (routeStripNest TD H s hTC f conj hcs hct hm₀ mate (pw (eraseDecorated P') i (!fb)).dropLast
          (lastCur (pw (eraseDecorated P') i (!fb))))
        (routeStripLab TD H s hTC f conj hcs hct hm₀ mate _ _
          (forced_routeStripNest TD H s hTC f conj hcs hct hm₀ mate hFcup natural _ _ hY)) 1
        ((DecoSel.den P' (Dr z) (.ref i (g z) (!fb))).tail ++ m z :: (DecoSel.den P' (Dr z) (.ref i (g z) fb)).dropLast)
        (letters_stripSel_route TD H s hTC f conj hcs hct hm₀ mate P' i fb (Dr z) hT (hDs z) (hDlo z) (g z) (m z)
          (fst_of_slotSel_eq (hslot z))) col) :=
  transportStripRows_route_deco TD H s hTC f conj hcs hct hm₀ mate I hI laws CL A act readers hreaders code hr K ML P
    D op un hun hunlo ET LB Gl dl clP trProgram gateEP idEP s₀ WG WI hA hact1 hmal hcanon Y₀ hN₀ l P' i fb hpw hT hFcup
    natural hY hgateE hidE hlF hcupY hSB Dr hDs hDlo g m (fun z => fst_of_slotSel_eq (hslot z))
    (fun z => (wBridgeProgram ET LB Gl R₀ dl (wTrTokProgram ET LB Gl R₀ dl trLabel)).run
      (e z, (tk z, pk z, yk z, off z, st z, xs z))) lens vals Ks
    (fun z => by rw [wBridgeProgram_run]; exact hctx z) hFits (fun z j => by rw [wBridgeProgram_run]; exact hsl z j) hks
    (fun z j hj => by rw [wBridgeProgram_run]; exact hnodes z j hj) hG hlast htrP hgate hid hGw hIw
    (fun z => tbKeyProgram_wBridge ET LB Gl R₀ dl trLabel (Ir z) (e z) (tk z) (pk z) (yk z) (off z) (st z) (xs z)
      (hinputs z) (hIr z))
    (fun z => (tbMP_wBridge ET LB Gl R₀ dl clP s₀ trLabel hrd (Or z) (Ir z) (e z) (tk z) (pk z) (yk z) (off z) (st z)
      (xs z) (hctx z) (hFits z) (hsl z) (hks z) (hrl z) (hnodes z) (hturns z) (hinputs z) (hOr z) hG hlast hcl hcl0
      (hIr z)).trans (hslot z))
    hCL hD T' hreaders' hpos u₁ l₁ tu hpu
    (fun z hz => by
      rw [TSel.orFirst_of_letters hpos (hletU z hz), ← htu z hz]
      exact den_ref_eq_selWord T' readers' hreaders' un' hun' act' P' (Dr z) hunlo' hS' (hcons' z) trLabel (Or z)
        (Ir z) s₁ t₁ (off z) (vσ z) (hin z hz) (hIr z) u₁ l₁ (hletT z hz))
    u₂ l₂ tw hpv
    (fun z hz => by
      rw [TSel.orFirst_of_letters hpos (hletV z hz), ← htw z hz, den_tdHoutL_tr T' readers' hreaders' un' hun' act' P'
        (Dr z) hunlo' hS' (hcons' z) I' lo₀ table₀ ws
        couponOut' (stateCl TD s cur m₀) (stateTrT κ s cur m₀) trLabel hrd couponOutL code' hmul (Or z) (Ir z) s₁ t₁
        (yo z) (off z) ρo lo (vσ z) (hin z hz) (hIr z) (m z) (hslot z)]
      exact (selWord_untypeSel T' readers' hreaders' un' hun' hunlo' _ u₂ l₂ (hletO z hz)).symm)

end Visit

end SymPlGH.Record.Direct
