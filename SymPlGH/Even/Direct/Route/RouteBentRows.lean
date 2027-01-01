module

public import SymPlGH.Even.Direct.Route.RouteBentReads

/-!
# The rows of the bent strip of a transport visit of the walk

For Lemma 14.37: a transport with its current arguments read at two bounded ends
is the bent strip of its travelling word, read off at the old current, and the probe rows of the enlarged
disks; for Lemma 14.36, with Section 12; read in the labelled frame of Lemma 14.24.

At a transport entry of the route whose port word is the typed word of `Y N` at its left lift, the bent strip of the
transport node at the typed datum (`routeStripNest`, the nested subdivision of the states through the typed travelling
word) is the typed image of the bent strip of the route (`sigma_typedImage_routeBent_key`). It is forced
(`forced_routeStripNest`), so it has a consistent labelling (`routeStripLab`). At strip selections made of a selected
word of the dual travelling word followed by a selected output, the strip entries, the entries of the bent strip that
the bent transport reads off (`bentStripE`), represent its probe rows (`represents_bentStripE`), the strip selections
are of line letters, and the legs of the reader layer of the output commute when the strip selections are, on the
domain, the mirrors of the travelling parts of selected inputs followed by selected outputs whose codes combine
(`routeBent_hreads_mirSel`). So every field of `TransportStripRows` holds at the lift of the visit
(`transportStripRows_route`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen
  SymPlGH.Statement
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.Expr (selReadsLabelsOn)

section Rows

variable {L : ExactFieldPresentation} [StarRing L.K] {T : ReplayTable L.K} {κ : RouteKeyData (K := L.K)}
  {dimOf : ℕ → ℕ} {V : Type} [Fintype V] [DecidableEq V]
  (TD : EvenDatumCore L.K L.complexEmbedding (typedNames V κ.names) (typedDimOf dimOf))
  {C₀ : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} (H : RouteCoupons κ (T := T) C₀)
  (s : Letter → Equiv.Perm V) (hTC : TypedCouponsOf TD s C₀) (f : ℂ → L.K) (conj : L.K →+* L.K)
  {cur : ℕ → Prop} {m₀ : ℕ} (hcs : ∀ m, cur m → s (canonLetter κ.names (m, false)) = 1)
  (hct : ∀ x m, cur m → cur (routeTr κ x m)) (hm₀ : cur m₀) (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)

/-- **The bent strip of a transport node at the typed datum**: the nested subdivision of the states through a typed
travelling word `Y` of the current `N`. -/
def routeStripNest (Y : Word) (N : ℕ) :
    OExpr (TD.datum f conj).signature [stateCl TD s cur m₀ N]
      (PortNest.stripOut (fun y M => stateLoT TD s (stateTrT κ s cur m₀ y M) (dualLetter y))
        (fun y M => stateLoT TD s M y) (stateTrT κ s cur m₀) Y.reverse N
        [stateCl TD s cur m₀ (innerPort (stateTrT κ s cur m₀) Y.reverse N)]) :=
  trNest (R := TD.datum f conj) (stateLoT TD s) (stateCl TD s cur m₀) (stateTrT κ s cur m₀)
    (stateTpT TD H s hTC f conj cur m₀) (stateTpT_input TD H s hTC f conj hcs hm₀)
    (stateTpT_output TD H s hTC f conj hcs hct hm₀) (stateCupG TD s f conj mate) Y N

/-- **The bent strip of a transport node is forced** when the cups of the letters are and the letter transports at the
letters of the travelling word, which satisfy `Q`, are natural. -/
theorem forced_routeStripNest {laws : (TD.datum f conj).Laws}
    (hFcup : ∀ N y, Forced (TD.datum f conj) laws (stateCupG TD s f conj (cur := cur) (m₀ := m₀) mate N y))
    {Q : Letter → Prop} (natural : ∀ x, Q x → ∀ M, (TD.datum f conj).NaturalCoupon laws
      (stateTpT TD H s hTC f conj cur m₀ x M))
    (Y : Word) (N : ℕ) (hY : ∀ y ∈ Y, Q y) :
    Forced (TD.datum f conj) laws (routeStripNest TD H s hTC f conj hcs hct hm₀ mate Y N) := by
  unfold routeStripNest trNest
  exact forced_portNest (laws := laws) (portW := fun M => [stateCl TD s cur m₀ M]) (gate := trGate (stateLoT TD s) (stateCl TD s cur m₀) (stateTrT κ s cur m₀)
      (stateTpT TD H s hTC f conj cur m₀) (stateTpT_input TD H s hTC f conj hcs hm₀)
      (stateTpT_output TD H s hTC f conj hcs hct hm₀) (stateCupG TD s f conj mate)) (Q := Q)
    (fun y hy M => forced_trGate hFcup (natural y hy M)) Y.reverse (fun y hy => hY y (List.mem_reverse.mp hy))
    N (SymPlGH.Evaluation.Odd.Record.Expr.id [stateCl TD s cur m₀ (innerPort (stateTrT κ s cur m₀) Y.reverse N)])
    trivial

/-- **A consistent labelling of the bent strip of a transport node**, when it is forced. -/
def routeStripLab {laws : (TD.datum f conj).Laws} (Y : Word) (N : ℕ)
    (hF : Forced (TD.datum f conj) laws (routeStripNest TD H s hTC f conj hcs hct hm₀ mate Y N)) :
    SymPlGH.Evaluation.Odd.Record.Expr.Labels (TD.datum f conj).Perms (TD.datum f conj).readerCount
      (routeStripNest TD H s hTC f conj hcs hct hm₀ mate Y N) :=
  Classical.choose (exists_consistent_forced _ hF)

/-- A forced strip nest gives a consistent node. -/
theorem consistent_routeStripLab {laws : (TD.datum f conj).Laws} (Y : Word) (N : ℕ)
    (hF : Forced (TD.datum f conj) laws (routeStripNest TD H s hTC f conj hcs hct hm₀ mate Y N)) :
    (TD.datum f conj).ConsistentNode laws (routeStripNest TD H s hTC f conj hcs hct hm₀ mate Y N)
      (routeStripLab TD H s hTC f conj hcs hct hm₀ mate Y N hF) :=
  Classical.choose_spec (exists_consistent_forced _ hF)

variable (I : (routeLifted TD f conj s).CouponImage (routeMat C₀ f conj)) (hI : I.coupon = routeTypedCoupon hTC)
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

include hI hunlo in
/-- **The rows of the bent strip of a transport visit of the walk** (Lemmas 14.36 and 14.37 at the lifts;
Lemma 14.24): `TransportStripRows` at the lift `l` of the visit and its reached columns, the node the
bent strip of the route in the signature with mirrors, at a transport entry whose port word is the typed word of
`Y₀ N₀` at its left lift (`hpw`), the typed travelling word `Y` and the current `Nt` of the port word.

The rows are the probe rows of the bent strip of the transport node at the typed datum (`routeStripNest`, forced: the
cups of the letters are forced and the letter transports at the letters of `Y`, which satisfy `Q`, are natural) at
its consistent labelling `routeStripLab`, the twist `1` and the strip selections `ν z ++ sv z`: a selected word of the
dual travelling word followed by a selected output. The strip entries are the entries of the bent strip that the bent
transport reads off (`hentL`), under the specifications of the gate and identity entries and the bank of the levels of
the nested subdivision, the letter transport fold and the cups of its steps being of line letters. On the slot legs the
legs of the reader layer commute when the strip selections are, on the domain preserved by the operation, the mirrors
on `Y` of the travelling parts of selected inputs `su z` followed by selected outputs `sw z` (`hident`) whose codes
combine; the twist at the unit lift acts as the identity. -/
def transportStripRows_route (hA : TwistLaws (TD.datum f conj) A act) (hact1 : ∀ g, act 1 g = g)
    (hmal : IsMalTsev op) (hcanon : ∀ m, cur m → canonName κ.names m = m) (Y₀ : Word) {N₀ : ℕ} (hN₀ : cur N₀)
    (l : Equiv.Perm V) (P' : DecoProgram) (i : ℕ) (fb : Bool)
    (hpw : pw (eraseDecorated P') i (!fb) = typedWordAt (routeLifted TD f conj s) C₀.lo (routeTypedLetter κ.names s)
      (Y₀ ++ [(N₀, false)]) (leftLift (routeLifted TD f conj s).σ ((Y₀ ++ [(N₀, false)]).map C₀.lo) l))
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
      (lastCur (pw (eraseDecorated P') i (!fb))), LineExpr M (stateCupG TD s f conj (cur := cur) (m₀ := m₀) mate st.1 st.2))
    (hSB : PortNest.StripBank (fun y M => stateLoT TD s (stateTrT κ s cur m₀ y M) (dualLetter y))
      (fun y M => stateLoT TD s M y) (stateTrT κ s cur m₀) (portW := fun M => [stateCl TD s cur m₀ M])
      (trGate (stateLoT TD s) (stateCl TD s cur m₀) (stateTrT κ s cur m₀) (stateTpT TD H s hTC f conj cur m₀)
        (stateTpT_input TD H s hTC f conj hcs hm₀) (stateTpT_output TD H s hTC f conj hcs hct hm₀)
        (stateCupG TD s f conj mate)) ML P ((pw (eraseDecorated P') i (!fb)).dropLast).reverse
      (lastCur (pw (eraseDecorated P') i (!fb)))
      (SymPlGH.Evaluation.Odd.Record.Expr.id [stateCl TD s cur m₀
        (innerPort (stateTrT κ s cur m₀) ((pw (eraseDecorated P') i (!fb)).dropLast).reverse
          (lastCur (pw (eraseDecorated P') i (!fb))))]) 1)
    (ν sv : (Fin N → Fin q) → SelWord (TD.datum f conj))
    (hνl : ∀ z, (ν z).letters = foldDual (stateLoT TD s) (stateTrT κ s cur m₀) (pw (eraseDecorated P') i (!fb)).dropLast
      (lastCur (pw (eraseDecorated P') i (!fb))))
    (ev : ∀ z, (sv z).letters = stateCl TD s cur m₀ (trW (stateTrT κ s cur m₀) (pw (eraseDecorated P') i (!fb)).dropLast
        (lastCur (pw (eraseDecorated P') i (!fb)))) ::
      foldWord (stateLoT TD s) (stateTrT κ s cur m₀) (pw (eraseDecorated P') i (!fb)).dropLast
        (lastCur (pw (eraseDecorated P') i (!fb))))
    (hsel : ∀ z, SelWord.letters (ν z ++ sv z) = PortNest.stripOut
      (fun y M => stateLoT TD s (stateTrT κ s cur m₀ y M) (dualLetter y)) (fun y M => stateLoT TD s M y)
      (stateTrT κ s cur m₀) ((pw (eraseDecorated P') i (!fb)).dropLast).reverse
      (lastCur (pw (eraseDecorated P') i (!fb)))
      [stateCl TD s cur m₀ (innerPort (stateTrT κ s cur m₀) ((pw (eraseDecorated P') i (!fb)).dropLast).reverse
        (lastCur (pw (eraseDecorated P') i (!fb))))])
    (ent : Fin M.blocks → (Fin N → Fin q) → P.Entry)
    (hentL : ∀ col z, (routeLifted TD f conj s).Reached M l col → D z →
      ent col z = bentStripE (stateTrT κ s cur m₀) P gateE idE (pw (eraseDecorated P') i (!fb)).dropLast
        (lastCur (pw (eraseDecorated P') i (!fb))) (ν z ++ sv z) col)
    {hq : (TD.datum f conj).slotWidth ≤ q} (hCL : CL = RecordCodeLegs.ofSlots _ hq laws)
    (hD : PreservesRelation op D) (su sw : (Fin N → Fin q) → SelWord (TD.datum f conj))
    (hYt : ∀ z, SelWord.letters ((su z).take (pw (eraseDecorated P') i (!fb)).dropLast.length) =
      (pw (eraseDecorated P') i (!fb)).dropLast.map TD.lo)
    (hsortY : ∀ y ∈ (pw (eraseDecorated P') i (!fb)).dropLast,
      (TD.datum f conj).letterSort (TD.lo (dualLetter y)) = (TD.datum f conj).letterSort (TD.lo y))
    (hcu : SlotsCombine hq op D su) (hcw : SlotsCombine hq op D sw)
    (hident : ∀ z, D z → ν z ++ sv z = mirSel TD.lo (pw (eraseDecorated P') i (!fb)).dropLast
      ((su z).take (pw (eraseDecorated P') i (!fb)).dropLast.length) ++ sw z) :
    TransportStripRows TD f conj s laws CL C₀ A act readers hreaders code hr K ML P D op l
      (fun col => (routeLifted TD f conj s).Reached M l col) ent
      (fun col z => ML.prow (routeStripNest TD H s hTC f conj hcs hct hm₀ mate (pw (eraseDecorated P') i (!fb)).dropLast
          (lastCur (pw (eraseDecorated P') i (!fb))))
        (routeStripLab TD H s hTC f conj hcs hct hm₀ mate _ _
          (forced_routeStripNest TD H s hTC f conj hcs hct hm₀ mate hFcup natural _ _ hY)) 1 (ν z ++ sv z) (hsel z)
        col) :=
  transportStripRows_of_key TD H s f conj hcs hct mate I laws CL A act readers hreaders code hr K ML P D op un hun
    hunlo hA hact1 hmal Y₀ hN₀ l (routeStripNest TD H s hTC f conj hcs hct hm₀ mate _ _)
    (sigma_typedImage_routeBent_key TD H s hTC f conj hcs hct hm₀ mate I hI hcanon Y₀ N₀ hN₀ l
      (untwisted_routeBent TD H s f conj hcs hct mate Y₀ hN₀) P' i fb hpw)
    (forced_routeStripNest TD H s hTC f conj hcs hct hm₀ mate hFcup natural _ _ hY)
    (routeStripLab TD H s hTC f conj hcs hct hm₀ mate _ _
      (forced_routeStripNest TD H s hTC f conj hcs hct hm₀ mate hFcup natural _ _ hY))
    (consistent_routeStripLab TD H s hTC f conj hcs hct hm₀ mate _ _ _)
    (fun z => ν z ++ sv z) hsel ent
    (fun col z hcol hz => by
      rw [hentL col z hcol hz]
      exact represents_bentStripE P ML hFcup natural hgateE hidE _ _ hY hlF hcupY hSB (ν z) (sv z) (hνl z) (ev z)
        (hsel z) _ (consistent_routeStripLab TD H s hTC f conj hcs hct hm₀ mate _ _ _) col)
    (fun z _ x hx => by
      have hio := LineExpr.letters hlF
      rcases List.mem_append.mp hx with hx | hx
      · have hm : x.1 ∈ (ν z).letters := List.mem_map_of_mem (f := Sigma.fst) hx
        rw [hνl z] at hm
        exact isLine_foldDual _ _ hcupY _ hm
      · have hm : x.1 ∈ (sv z).letters := List.mem_map_of_mem (f := Sigma.fst) hx
        rw [ev z] at hm
        exact hio.2 _ hm)
    (routeBent_hreads_mirSel TD H s f conj hcs hct mate I laws CL A readers hreaders code hr D op un hun hunlo hCL hD
      Y₀ hN₀ l (sigma_typedImage_routeBent_key TD H s hTC f conj hcs hct hm₀ mate I hI hcanon Y₀ N₀ hN₀ l
        (untwisted_routeBent TD H s f conj hcs hct mate Y₀ hN₀) P' i fb hpw)
      (fun z => ν z ++ sv z) hsel TD.lo _ su sw hYt hsortY hcu hcw hident)

end Rows

end SymPlGH.Record.Direct
