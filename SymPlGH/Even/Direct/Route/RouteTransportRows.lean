module

public import SymPlGH.Evaluation.Odd.Record.Row.RowWordTransportDirs
public import SymPlGH.Evaluation.Odd.Record.StripDirections
public import SymPlGH.Even.Direct.Route.RouteMemoHandle
public import SymPlGH.Even.Direct.Route.RouteHandleInst
public import SymPlGH.Even.Direct.Route.RouteDualLines

@[expose] public section

attribute [local simp] Function.swap

/-!
# The supports of the transports of the walk of the route

Lemma 14.36 (the case of a box of the fixed list over the bent strip, with the direction classes of the
child) and Lemma 14.37 (the probe rows and the read-off tables), read at the lifts of the route (Lemma 14.24).

At a transport node of the walk of the route, the expansion is the transport entry of the table, whose typed image at
the right lift of the node is the transport read of the states through the typed travelling word of its key
(`sigma_routeTransportRead`, `transportNodeT_route`), the cap of the typed word against its dual word being the genuine
cap of its dual word. The probe rows of its bent strip at the tuples (`transportStripRow`) are the probe rows of the
nested subdivision at the mirror of the typed travelling part of the input followed by the typed output, which spell
its output word (`transportStrip_words`, `transportStrip_letters`). The support of
the node at a column reached at its lift is the union over the slots of the old current and the representatives of the
bank of the tuples at which the input has the old current at the slot, the direction of the bent strip at the column
(`ProbeTables.stripDir` at the reached columns) is the representative, and the read table sends the typed old current
and the representative to a line (`routeTransport_suppAt_iff`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (Letter Word dualLetter OExpr trW foldWord foldDual)

section StripRows

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b}
  {lo : ℕ → Letter → Fin R.letters} {cl : ℕ → Fin R.letters} {tr : Letter → ℕ → ℕ}
  {tp : Letter → ℕ → Fin R.signature.coupons}
  {tin : ∀ x M, R.signature.input (tp x M) = [lo M x, cl M]}
  {tout : ∀ x M, R.signature.output (tp x M) = [cl (tr x M), lo M x]}
  {cupG : ∀ (N : ℕ) (y : Letter), OExpr R.signature [] [lo (tr y N) (dualLetter y), lo N y]}

open Classical in
/-- **The probe rows of the bent strip of a transport at a family of selected words** (Lemma 14.37): at a
column and a tuple, the probe row of the nested subdivision of `Y` and the current `N` at the mirror over `lo'` of the
travelling part of the selected input followed by the selected output, zero when these do not spell its output word. -/
def transportStripRow (ML : MultLines M hsize) (lo' : Letter → Fin R.letters) (Y : Word) (N : ℕ)
    (ℓ₀ : Expr.Labels R.Perms R.readerCount (trNest lo cl tr tp tin tout cupG Y N)) {Z : Type}
    (su sv : Z → SelWord R) (col : Fin M.blocks) (z : Z) : M.PRow :=
  if h : SelWord.letters (mirSel lo' Y ((su z).take Y.length) ++ sv z) =
      PortNest.stripOut (fun y M => lo (tr y M) (dualLetter y)) (fun y M => lo M y) tr Y.reverse N
        [cl (innerPort tr Y.reverse N)] then
    ML.prow (trNest lo cl tr tp tin tout cupG Y N) ℓ₀ 1 (mirSel lo' Y ((su z).take Y.length) ++ sv z) h col
  else 0

/-- At a tuple whose selected words spell the output word of the nested subdivision, the probe row of the bent strip is
the probe row of the nested subdivision. -/
theorem transportStripRow_of (ML : MultLines M hsize) (lo' : Letter → Fin R.letters) (Y : Word) (N : ℕ)
    (ℓ₀ : Expr.Labels R.Perms R.readerCount (trNest lo cl tr tp tin tout cupG Y N)) {Z : Type}
    (su sv : Z → SelWord R) (col : Fin M.blocks) (z : Z)
    (h : SelWord.letters (mirSel lo' Y ((su z).take Y.length) ++ sv z) =
      PortNest.stripOut (fun y M => lo (tr y M) (dualLetter y)) (fun y M => lo M y) tr Y.reverse N
        [cl (innerPort tr Y.reverse N)]) :
    transportStripRow ML lo' Y N ℓ₀ su sv col z =
      ML.prow (trNest lo cl tr tp tin tout cupG Y N) ℓ₀ 1 (mirSel lo' Y ((su z).take Y.length) ++ sv z) h col := by
  classical
  unfold transportStripRow
  rw [dite_eq_left h]

/-- Two lists with equal images have equal lengths. -/
theorem length_eq_of_maps_eq {α β γ : Type} {g : γ → β} {f : α → β} {l' : List γ} {l : List α}
    (h : l'.map g = l.map f) : l'.length = l.length := by
  simpa using congrArg List.length h

/-- The image of a prefix of a list whose image is that of a concatenation. -/
theorem map_take_of_map_eq {α β γ : Type} {g : γ → β} {f : α → β} {l' : List γ} {l₁ l₂ : List α}
    (h : l'.map g = (l₁ ++ l₂).map f) : (l'.take l₁.length).map g = l₁.map f := by
  rw [List.map_take, h, List.map_append, List.take_left' (List.length_map _)]

/-- The letter of a selected word at the position after a prefix whose letters are the image of a word followed by one
letter is the image of that letter. -/
theorem fst_eq_of_letters_eq {α : Type} {n : ℕ} {readers : Fin n → ℕ} {tw : TSel readers} {f : α → Fin n}
    {w : List α} {x : α} (h : TSel.letters tw = (w ++ [x]).map f) {a : Fin n} {i : Fin (readers a)}
    (hx : tw[w.length]? = some ⟨a, i⟩) : a = f x := by
  have h1 := congrArg (fun l => l[w.length]?) h
  simp only [TSel.letters, List.getElem?_map, hx, Option.map_some, List.map_append, List.map_cons,
    List.map_nil] at h1
  rw [List.getElem?_append_right (by simp)] at h1
  simpa using h1

/-- A selected word whose letters are the image of a word followed by one letter has that image at the position after
the word, at some slot. -/
theorem exists_slot_of_letters_eq {α : Type} {n : ℕ} {readers : Fin n → ℕ} {tw : TSel readers} {f : α → Fin n}
    {w : List α} {x : α} (h : TSel.letters tw = (w ++ [x]).map f) :
    ∃ i : Fin (readers (f x)), tw[w.length]? = some ⟨f x, i⟩ := by
  have hlen : w.length < tw.length := by
    have h1 := length_eq_of_maps_eq h
    rw [List.length_append, List.length_singleton] at h1
    omega
  obtain ⟨⟨a, i⟩, hx⟩ : ∃ y, tw[w.length]? = some y := ⟨_, List.getElem?_eq_getElem hlen⟩
  obtain rfl := fst_eq_of_letters_eq h hx
  exact ⟨i, hx⟩

/-- The suffix of a typed selected word after `k` letters, when the selected word has one letter after them. -/
theorem selWord_drop_single {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H) (readers : Fin n → ℕ)
    (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) (tu : TSel readers) (l : H) (k : ℕ)
    (w : List (Fin n)) (a : Fin n) (i : Fin (readers a)) (hd : tu.drop k = [⟨a, i⟩])
    (ht : TSel.letters (tu.take k) = w) :
    (T.selWord readers hreaders tu l).drop k = [⟨T.lo (wordPerm T.σ w * l) a, finCongr (hreaders _ a).symm i⟩] := by
  rw [LiftedLetters.drop_selWord, hd, ht]
  rfl

/-- Line expressions equal with their words. -/
theorem lineExpr_of_sigma {u v u' v' : List (Fin R.letters)} {e : OExpr R.signature u v}
    {e' : OExpr R.signature u' v'} (hE : (⟨u, v, e⟩ : Σ u v, OExpr R.signature u v) = ⟨u', v', e'⟩)
    (h : LineExpr M e) : LineExpr M e' := by
  cases hE
  exact h

end StripRows

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Route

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
  {ET : EvenTables Mo hsize Λ val}
  {couponOut : Fin (TD.datum f conj).signature.coupons → (TD.datum f conj).Perms → SelWord (TD.datum f conj) →
    SelWord (TD.datum f conj)} {d : ℕ} (code : (TD.datum f conj).Perms ↪ Fin d)
  (hr : ∀ a, (TD.datum f conj).readerCount a ≤ d)

include hcs hct hm₀ hcanon mate hI htable hcurT hQT in
/-- **The words of the bent strip of a transport node of the route** (Lemmas 14.24 and 14.37): at a
table node of the transport label whose key has the typed source port word, with the typed image a line expression,
a consistent labelling agreeing with the turns, and the output at the lifts of every such labelling the output `tv`:
the mirror over `TD.lo` of the travelling part of the typed selected input carries the dual word of the typed
travelling word, the typed selected output carries the new current followed by the typed travelling word, and
together they spell the output word of the nested subdivision of the bent strip. -/
theorem transportStrip_words
    (couponLetters : ∀ k g (su : SelWord (TD.datum f conj)), su.letters = (TD.datum f conj).signature.input k →
      (couponOut k g su).letters = (TD.datum f conj).signature.output k)
    (hcount : ∀ a : Letter, Mo.isLine (TD.lo a) →
      (TD.datum f conj).readerCount (TD.lo (dualLetter a)) = (TD.datum f conj).readerCount (TD.lo a))
    {readers : Fin (C₀.datum f conj).letters → ℕ}
    {hreaders : ∀ l a, (TD.datum f conj).readerCount ((routeLifted TD f conj s).lo l a) = readers a}
    {un : Fin (TD.datum f conj).letters → Fin (C₀.datum f conj).letters}
    {hun : ∀ x, (TD.datum f conj).readerCount x = readers (un x)}
    (hunlo : ∀ l a, un ((routeLifted TD f conj s).lo l a) = a)
    {A : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K}
    {act : Equiv.Perm V → (TD.datum f conj).Perms → (TD.datum f conj).Perms}
    (hrL : ∀ a, readers a ≤ d)
    (wp : CExpr (C₀.datum f conj).signature → List ℕ) (ρ : Equiv.Perm V) (p q : ℕ × Bool)
    (e : OExpr (C₀.datum f conj).signature ((portWordAt ws p).map C₀.lo) ((portWordAt ws q).map C₀.lo))
    (he : table₀ trLabel (portWordAt ws p) (portWordAt ws q) = some e)
    (hU : SymPlGH.Evaluation.Odd.Record.Expr.Untwisted (routeLifted TD f conj s).σ e) (i : ℕ) (fb : Bool)
    (hpw : pw (eraseDecorated P') i (!fb) = typedWordAt (routeLifted TD f conj s) C₀.lo (routeTypedLetter κ.names s)
      (portWordAt ws p) (leftLift (routeLifted TD f conj s).σ ((portWordAt ws p).map C₀.lo) ρ))
    (hlineT : LineExpr Mo (LiftedLetters.typedImage I ρ e hU))
    (τ : List (Fin d)) (tu tv : TSel readers)
    (hlet : TSel.letters tu = (portWordAt ws p).map C₀.lo)
    (hlab : ∃ ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (TD.datum f conj).Perms readers e,
      (TD.datum f conj).LiftConsistentNode laws (routeLifted TD f conj s).dim (routeLifted TD f conj s).σ
        ((routeLifted TD f conj s).passage laws) (routeMat C₀ f conj) A act readers ρ e ℓ ∧
      Agrees code hrL e ℓ (wordCoords ws (C₀.routeExpansion f conj rail table₀) wp (.table trLabel p q)) τ)
    (hout : ∀ ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (TD.datum f conj).Perms readers e,
      (TD.datum f conj).LiftConsistentNode laws (routeLifted TD f conj s).dim (routeLifted TD f conj s).σ
        ((routeLifted TD f conj s).passage laws) (routeMat C₀ f conj) A act readers ρ e ℓ →
      Agrees code hrL e ℓ (wordCoords ws (C₀.routeExpansion f conj rail table₀) wp (.table trLabel p q)) τ →
      (routeLifted TD f conj s).outSelL readers hreaders
        (couponOutLOf (routeLifted TD f conj s) readers hreaders un hun I couponOut) ρ e ℓ
        ((routeLifted TD f conj s).moveSel readers hreaders 1
          (leftLift (routeLifted TD f conj s).σ ((portWordAt ws p).map C₀.lo) ρ) tu) = tv) :
    SelWord.letters (mirSel TD.lo (pw (eraseDecorated P') i (!fb)).dropLast
        (((routeLifted TD f conj s).selWord readers hreaders tu
          (leftLift (routeLifted TD f conj s).σ ((portWordAt ws p).map C₀.lo) ρ)).take
            (pw (eraseDecorated P') i (!fb)).dropLast.length)) =
        foldDual (stateLoT TD s) (stateTrT κ s cur m₀) (pw (eraseDecorated P') i (!fb)).dropLast
          (lastCur (pw (eraseDecorated P') i (!fb))) ∧
      SelWord.letters ((routeLifted TD f conj s).selWord readers hreaders tv
        (leftLift (routeLifted TD f conj s).σ ((portWordAt ws q).map C₀.lo) ρ)) =
        stateCl TD s cur m₀ (trW (stateTrT κ s cur m₀) (pw (eraseDecorated P') i (!fb)).dropLast
          (lastCur (pw (eraseDecorated P') i (!fb)))) ::
          foldWord (stateLoT TD s) (stateTrT κ s cur m₀) (pw (eraseDecorated P') i (!fb)).dropLast
            (lastCur (pw (eraseDecorated P') i (!fb))) ∧
      SelWord.letters (mirSel TD.lo (pw (eraseDecorated P') i (!fb)).dropLast
        (((routeLifted TD f conj s).selWord readers hreaders tu
          (leftLift (routeLifted TD f conj s).σ ((portWordAt ws p).map C₀.lo) ρ)).take
            (pw (eraseDecorated P') i (!fb)).dropLast.length) ++
        (routeLifted TD f conj s).selWord readers hreaders tv
          (leftLift (routeLifted TD f conj s).σ ((portWordAt ws q).map C₀.lo) ρ)) =
        PortNest.stripOut (fun y M => stateLoT TD s (stateTrT κ s cur m₀ y M) (dualLetter y))
          (fun y M => stateLoT TD s M y) (stateTrT κ s cur m₀) (pw (eraseDecorated P') i (!fb)).dropLast.reverse
          (lastCur (pw (eraseDecorated P') i (!fb)))
          [stateCl TD s cur m₀ (innerPort (stateTrT κ s cur m₀) (pw (eraseDecorated P') i (!fb)).dropLast.reverse
            (lastCur (pw (eraseDecorated P') i (!fb))))] := by
  classical
  -- the transport node of the key at the typed datum
  obtain ⟨Yt, Nt, hpwt, hYQ, hsig, hcapE⟩ := transportNodeT_route TD H s hTC f conj hcs hct hm₀ hcanon I hI mate
    htable hcurT hQT ws P' p q e he ρ hU i fb hpw
  have hYt : (pw (eraseDecorated P') i (!fb)).dropLast = Yt := by rw [hpwt, List.dropLast_concat]
  have hNt : lastCur (pw (eraseDecorated P') i (!fb)) = Nt := by rw [hpwt, lastCur_snoc]
  subst hYt hNt
  -- the words of the cap: the typed word and its dual word over `TD.lo`
  have hw : (WordNode.dualWord (WordNode.dualWord (pw (eraseDecorated P') i (!fb)).dropLast) ++
      WordNode.dualWord (pw (eraseDecorated P') i (!fb)).dropLast).map TD.lo =
      foldWord (stateLoT TD s) (stateTrT κ s cur m₀) (pw (eraseDecorated P') i (!fb)).dropLast
          (lastCur (pw (eraseDecorated P') i (!fb))) ++
        foldDual (stateLoT TD s) (stateTrT κ s cur m₀) (pw (eraseDecorated P') i (!fb)).dropLast
          (lastCur (pw (eraseDecorated P') i (!fb))) :=
    congrArg Sigma.fst hcapE
  rw [dualWord_dualWord, List.map_append] at hw
  obtain ⟨hwY, hwD⟩ := List.append_inj hw (by
    rw [List.length_map, length_foldWord (stateLoT TD s) (stateTrT κ s cur m₀) _ _])
  -- the typed words of the input and the output
  have hu : (routeLifted TD f conj s).word ((portWordAt ws p).map C₀.lo)
      (leftLift (routeLifted TD f conj s).σ ((portWordAt ws p).map C₀.lo) ρ) =
      foldWord (stateLoT TD s) (stateTrT κ s cur m₀) (pw (eraseDecorated P') i (!fb)).dropLast
        (lastCur (pw (eraseDecorated P') i (!fb))) ++
        [stateCl TD s cur m₀ (lastCur (pw (eraseDecorated P') i (!fb)))] :=
    (congrArg Sigma.fst hsig).symm
  have hv : (routeLifted TD f conj s).word ((portWordAt ws q).map C₀.lo)
      (leftLift (routeLifted TD f conj s).σ ((portWordAt ws q).map C₀.lo) ρ) =
      stateCl TD s cur m₀ (trW (stateTrT κ s cur m₀) (pw (eraseDecorated P') i (!fb)).dropLast
          (lastCur (pw (eraseDecorated P') i (!fb)))) ::
        foldWord (stateLoT TD s) (stateTrT κ s cur m₀) (pw (eraseDecorated P') i (!fb)).dropLast
          (lastCur (pw (eraseDecorated P') i (!fb))) :=
    (congrArg (fun x : Σ u v, OExpr (TD.datum f conj).signature u v => x.2.1) hsig).symm
  have hcl := letters_couponOutLOf (S := (C₀.datum f conj).signature) (routeLifted TD f conj s) readers hreaders un
    hun I couponOut hunlo couponLetters
  have ev₀ : TSel.letters tv = (portWordAt ws q).map C₀.lo := by
    obtain ⟨ℓ, hc, hτ⟩ := hlab
    rw [← hout ℓ hc hτ]
    exact (routeLifted TD f conj s).letters_outSelL hcl ρ e ℓ _
      (((routeLifted TD f conj s).letters_moveSel readers hreaders _ _ _).trans hlet)
  have eu₁ := ((routeLifted TD f conj s).letters_selWord readers hreaders tu _ hlet).trans hu
  have ev₁ := ((routeLifted TD f conj s).letters_selWord readers hreaders tv _ ev₀).trans hv
  -- the lines
  have hlR := lineExpr_of_sigma hsig.symm hlineT
  have hlF := hlR.1
  have hio := LineExpr.letters hlF
  have hcount' : ∀ y ∈ (pw (eraseDecorated P') i (!fb)).dropLast,
      (TD.datum f conj).readerCount (TD.lo (dualLetter y)) = (TD.datum f conj).readerCount (TD.lo y) := by
    intro y hy
    have hmem := (congrArg (fun l => TD.lo y ∈ l) hwY).mp (List.mem_map_of_mem hy)
    exact hcount y (hio.1 _ (List.mem_append_left _ hmem))
  have hfl : (foldWord (stateLoT TD s) (stateTrT κ s cur m₀) (pw (eraseDecorated P') i (!fb)).dropLast
      (lastCur (pw (eraseDecorated P') i (!fb)))).length = (pw (eraseDecorated P') i (!fb)).dropLast.length :=
    length_foldWord _ _ _ _
  -- the mirror of the typed travelling part and the output
  have hYtL : SelWord.letters (((routeLifted TD f conj s).selWord readers hreaders tu
      (leftLift (routeLifted TD f conj s).σ ((portWordAt ws p).map C₀.lo) ρ)).take
        (pw (eraseDecorated P') i (!fb)).dropLast.length) = (pw (eraseDecorated P') i (!fb)).dropLast.map TD.lo := by
    rw [SelWord.letters_take, eu₁]
    exact (List.take_left' hfl).trans hwY.symm
  have hνl := (letters_mirSel _ hcount' _ hYtL).trans hwD
  have eνs : SelWord.letters (mirSel TD.lo (pw (eraseDecorated P') i (!fb)).dropLast
      (((routeLifted TD f conj s).selWord readers hreaders tu
        (leftLift (routeLifted TD f conj s).σ ((portWordAt ws p).map C₀.lo) ρ)).take
          (pw (eraseDecorated P') i (!fb)).dropLast.length) ++
      (routeLifted TD f conj s).selWord readers hreaders tv
        (leftLift (routeLifted TD f conj s).σ ((portWordAt ws q).map C₀.lo) ρ)) =
      PortNest.stripOut (fun y M => stateLoT TD s (stateTrT κ s cur m₀ y M) (dualLetter y))
        (fun y M => stateLoT TD s M y) (stateTrT κ s cur m₀) (pw (eraseDecorated P') i (!fb)).dropLast.reverse
        (lastCur (pw (eraseDecorated P') i (!fb)))
        [stateCl TD s cur m₀ (innerPort (stateTrT κ s cur m₀) (pw (eraseDecorated P') i (!fb)).dropLast.reverse
          (lastCur (pw (eraseDecorated P') i (!fb))))] := by
    rw [SelWord.letters_append, hνl, ev₁]
    exact (trNest_words (R := TD.datum f conj) (stateLoT TD s) (stateCl TD s cur m₀) (stateTrT κ s cur m₀) _
      _).symm
  exact ⟨hνl, ev₁, eνs⟩

include hcs hct hm₀ hcanon mate hI htable hcurT hQT in
/-- **The strip selection of the bent strip of a transport node of the route spells its output word** (Lemma 14.37): the
mirror over `TD.lo` of the travelling part of a selected input at the typed selected input, followed by
a selected output at the typed selected output, under the hypotheses of `transportStrip_words`. -/
theorem transportStrip_letters
    (couponLetters : ∀ k g (su : SelWord (TD.datum f conj)), su.letters = (TD.datum f conj).signature.input k →
      (couponOut k g su).letters = (TD.datum f conj).signature.output k)
    (hcount : ∀ a : Letter, Mo.isLine (TD.lo a) →
      (TD.datum f conj).readerCount (TD.lo (dualLetter a)) = (TD.datum f conj).readerCount (TD.lo a))
    {readers : Fin (C₀.datum f conj).letters → ℕ}
    {hreaders : ∀ l a, (TD.datum f conj).readerCount ((routeLifted TD f conj s).lo l a) = readers a}
    {un : Fin (TD.datum f conj).letters → Fin (C₀.datum f conj).letters}
    {hun : ∀ x, (TD.datum f conj).readerCount x = readers (un x)}
    (hunlo : ∀ l a, un ((routeLifted TD f conj s).lo l a) = a)
    {A : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K}
    {act : Equiv.Perm V → (TD.datum f conj).Perms → (TD.datum f conj).Perms}
    (hrL : ∀ a, readers a ≤ d)
    (wp : CExpr (C₀.datum f conj).signature → List ℕ) (ρ : Equiv.Perm V) (p q : ℕ × Bool)
    (e : OExpr (C₀.datum f conj).signature ((portWordAt ws p).map C₀.lo) ((portWordAt ws q).map C₀.lo))
    (he : table₀ trLabel (portWordAt ws p) (portWordAt ws q) = some e)
    (hU : SymPlGH.Evaluation.Odd.Record.Expr.Untwisted (routeLifted TD f conj s).σ e) (i : ℕ) (fb : Bool)
    (hpw : pw (eraseDecorated P') i (!fb) = typedWordAt (routeLifted TD f conj s) C₀.lo (routeTypedLetter κ.names s)
      (portWordAt ws p) (leftLift (routeLifted TD f conj s).σ ((portWordAt ws p).map C₀.lo) ρ))
    (hlineT : LineExpr Mo (LiftedLetters.typedImage I ρ e hU))
    (τ : List (Fin d)) (tu tv : TSel readers)
    (hlet : TSel.letters tu = (portWordAt ws p).map C₀.lo)
    (hlab : ∃ ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (TD.datum f conj).Perms readers e,
      (TD.datum f conj).LiftConsistentNode laws (routeLifted TD f conj s).dim (routeLifted TD f conj s).σ
        ((routeLifted TD f conj s).passage laws) (routeMat C₀ f conj) A act readers ρ e ℓ ∧
      Agrees code hrL e ℓ (wordCoords ws (C₀.routeExpansion f conj rail table₀) wp (.table trLabel p q)) τ)
    (hout : ∀ ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (TD.datum f conj).Perms readers e,
      (TD.datum f conj).LiftConsistentNode laws (routeLifted TD f conj s).dim (routeLifted TD f conj s).σ
        ((routeLifted TD f conj s).passage laws) (routeMat C₀ f conj) A act readers ρ e ℓ →
      Agrees code hrL e ℓ (wordCoords ws (C₀.routeExpansion f conj rail table₀) wp (.table trLabel p q)) τ →
      (routeLifted TD f conj s).outSelL readers hreaders
        (couponOutLOf (routeLifted TD f conj s) readers hreaders un hun I couponOut) ρ e ℓ
        ((routeLifted TD f conj s).moveSel readers hreaders 1
          (leftLift (routeLifted TD f conj s).σ ((portWordAt ws p).map C₀.lo) ρ) tu) = tv)
    {Z : Type} (su sv : Z → SelWord (TD.datum f conj)) (z : Z)
    (hsu : su z = (routeLifted TD f conj s).selWord readers hreaders tu
      (leftLift (routeLifted TD f conj s).σ ((portWordAt ws p).map C₀.lo) ρ))
    (hsv : sv z = (routeLifted TD f conj s).selWord readers hreaders tv
      (leftLift (routeLifted TD f conj s).σ ((portWordAt ws q).map C₀.lo) ρ)) :
    SelWord.letters (mirSel TD.lo (pw (eraseDecorated P') i (!fb)).dropLast
        ((su z).take (pw (eraseDecorated P') i (!fb)).dropLast.length) ++ sv z) =
      PortNest.stripOut (fun y M => stateLoT TD s (stateTrT κ s cur m₀ y M) (dualLetter y))
        (fun y M => stateLoT TD s M y) (stateTrT κ s cur m₀) (pw (eraseDecorated P') i (!fb)).dropLast.reverse
        (lastCur (pw (eraseDecorated P') i (!fb)))
        [stateCl TD s cur m₀ (innerPort (stateTrT κ s cur m₀) (pw (eraseDecorated P') i (!fb)).dropLast.reverse
          (lastCur (pw (eraseDecorated P') i (!fb))))] := by
  rw [hsu, hsv]
  exact (transportStrip_words TD H s hTC f conj hcs hct hm₀ hcanon mate I hI htable hcurT hQT ws code couponLetters
    hcount hunlo hrL wp ρ p q e he hU i fb hpw hlineT τ tu tv hlet hlab hout).2.2

include hcs hct hm₀ hcanon mate hI htable hcurT hQT in
/-- **The row of a transport node of the route at a column and a tuple**
(Lemmas 14.24, 14.36 and 14.37): at a table node
of the transport label whose key has the typed source port word, at a column reached at
its lift, the row does not vanish exactly when the direction of the bent strip of the typed travelling word at the
column is a representative that the read table sends, at the typed old current, to a line: the laws of the letters of
the typed datum, the transposed lines of the duals, the read caps of the letters and the tables of the gates of the
route, the typed image a line expression, a consistent labelling agreeing with the turns, and the output at the lifts
of every such labelling the output `tv`. -/
theorem routeTransport_rowNZ_iff
    {hF' : ∀ a, Forced (TD.datum f conj) laws
      (letterCapOf (R := TD.datum f conj) TD.lo (TD.lo_dual_datum (f := f) (conj := conj)) a)}
    (W : WordLines Mo) (ML : MultLines Mo hsize)
    (couponLetters : ∀ k g (su : SelWord (TD.datum f conj)), su.letters = (TD.datum f conj).signature.input k →
      (couponOut k g su).letters = (TD.datum f conj).signature.output k)
    (hFcup : ∀ a, Forced (TD.datum f conj) laws
      (letterCupOf (R := TD.datum f conj) TD.lo (TD.lo_dual_datum (f := f) (conj := conj)) a))
    (cups : ∀ a, MapRep (TD.datum f conj).letterDim (TD.datum f conj).signatureMat
      (letterCupOf (R := TD.datum f conj) TD.lo (TD.lo_dual_datum (f := f) (conj := conj)) a) (cupRep 1))
    (caps : ∀ a, MapRep (TD.datum f conj).letterDim (TD.datum f conj).signatureMat
      (letterCapOf (R := TD.datum f conj) TD.lo (TD.lo_dual_datum (f := f) (conj := conj)) a) (capRep 1))
    (natural : ∀ x, Q x → ∀ M, (TD.datum f conj).NaturalCoupon laws (stateTp TD H s hTC f conj cur m₀ x M))
    (hletterT : ∀ a (p : ℕ → ℕ), p 0 ≠ p 1 → readCapT laws TD.lo
      (letterCapOf (R := TD.datum f conj) TD.lo (TD.lo_dual_datum (f := f) (conj := conj))) hF' [a] p = 0)
    (hcupL : ∀ a : Letter, Mo.isLine (TD.lo a) →
      LineExpr Mo (letterCupOf (R := TD.datum f conj) TD.lo (TD.lo_dual_datum (f := f) (conj := conj)) (dualLetter a)))
    (hcount : ∀ a : Letter, Mo.isLine (TD.lo a) →
      (TD.datum f conj).readerCount (TD.lo (dualLetter a)) = (TD.datum f conj).readerCount (TD.lo a))
    (hDLm : Mo.DualLines) (hcap1 : ∀ a, W.CapVecRows [a])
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
    (hred : SymPlGH.Evaluation.Odd.Record.ReducedFamily L.K Pt.rep)
    {readers : Fin (C₀.datum f conj).letters → ℕ}
    {hreaders : ∀ l a, (TD.datum f conj).readerCount ((routeLifted TD f conj s).lo l a) = readers a}
    {un : Fin (TD.datum f conj).letters → Fin (C₀.datum f conj).letters}
    {hun : ∀ x, (TD.datum f conj).readerCount x = readers (un x)}
    (hunlo : ∀ l a, un ((routeLifted TD f conj s).lo l a) = a)
    {A : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K}
    {act : Equiv.Perm V → (TD.datum f conj).Perms → (TD.datum f conj).Perms}
    (hA : TwistLaws (TD.datum f conj) A act) (hact : ∀ g, act 1 g = g) (hrL : ∀ a, readers a ≤ d)
    (wp : CExpr (C₀.datum f conj).signature → List ℕ) (ρ : Equiv.Perm V) (p q : ℕ × Bool)
    (e : OExpr (C₀.datum f conj).signature ((portWordAt ws p).map C₀.lo) ((portWordAt ws q).map C₀.lo))
    (he : table₀ trLabel (portWordAt ws p) (portWordAt ws q) = some e)
    (hU : SymPlGH.Evaluation.Odd.Record.Expr.Untwisted (routeLifted TD f conj s).σ e) (i : ℕ) (fb : Bool)
    (hpw : pw (eraseDecorated P') i (!fb) = typedWordAt (routeLifted TD f conj s) C₀.lo (routeTypedLetter κ.names s)
      (portWordAt ws p) (leftLift (routeLifted TD f conj s).σ ((portWordAt ws p).map C₀.lo) ρ))
    (Y₀ : Word) (N₀ : ℕ) (hp : portWordAt ws p = Y₀ ++ [(N₀, false)])
    (hlineT : LineExpr Mo (LiftedLetters.typedImage I ρ e hU))
    (y τ : List (Fin d)) (tu tv : TSel readers) (hy : y = [])
    (hlet : TSel.letters tu = (portWordAt ws p).map C₀.lo)
    (hlab : ∃ ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (TD.datum f conj).Perms readers e,
      (TD.datum f conj).LiftConsistentNode laws (routeLifted TD f conj s).dim (routeLifted TD f conj s).σ
        ((routeLifted TD f conj s).passage laws) (routeMat C₀ f conj) A act readers ρ e ℓ ∧
      Agrees code hrL e ℓ (wordCoords ws (C₀.routeExpansion f conj rail table₀) wp (.table trLabel p q)) τ)
    (hout : ∀ ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (TD.datum f conj).Perms readers e,
      (TD.datum f conj).LiftConsistentNode laws (routeLifted TD f conj s).dim (routeLifted TD f conj s).σ
        ((routeLifted TD f conj s).passage laws) (routeMat C₀ f conj) A act readers ρ e ℓ →
      Agrees code hrL e ℓ (wordCoords ws (C₀.routeExpansion f conj rail table₀) wp (.table trLabel p q)) τ →
      (routeLifted TD f conj s).outSelL readers hreaders
        (couponOutLOf (routeLifted TD f conj s) readers hreaders un hun I couponOut) ρ e ℓ
        ((routeLifted TD f conj s).moveSel readers hreaders 1
          (leftLift (routeLifted TD f conj s).σ ((portWordAt ws p).map C₀.lo) ρ) tu) = tv)
    (ℓ₀ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (TD.datum f conj).Perms (TD.datum f conj).readerCount
      (trNest (stateLoT TD s) (stateCl TD s cur m₀) (stateTrT κ s cur m₀) (stateTpT TD H s hTC f conj cur m₀)
        (stateTpT_input TD H s hTC f conj hcs hm₀) (stateTpT_output TD H s hTC f conj hcs hct hm₀)
        (stateCupG TD s f conj mate) (pw (eraseDecorated P') i (!fb)).dropLast
        (lastCur (pw (eraseDecorated P') i (!fb)))))
    (hc₀ : (TD.datum f conj).ConsistentNode laws
      (trNest (stateLoT TD s) (stateCl TD s cur m₀) (stateTrT κ s cur m₀) (stateTpT TD H s hTC f conj cur m₀)
        (stateTpT_input TD H s hTC f conj hcs hm₀) (stateTpT_output TD H s hTC f conj hcs hct hm₀)
        (stateCupG TD s f conj mate) (pw (eraseDecorated P') i (!fb)).dropLast
        (lastCur (pw (eraseDecorated P') i (!fb)))) ℓ₀)
    (sN : Fin (readers (C₀.lo (N₀, false)))) (hsN : tu[Y₀.length]? = some ⟨C₀.lo (N₀, false), sN⟩)
    {Z : Type} (su sv : Z → SelWord (TD.datum f conj)) (z : Z)
    (hsu : su z = (routeLifted TD f conj s).selWord readers hreaders tu
      (leftLift (routeLifted TD f conj s).σ ((portWordAt ws p).map C₀.lo) ρ))
    (hsv : sv z = (routeLifted TD f conj s).selWord readers hreaders tv
      (leftLift (routeLifted TD f conj s).σ ((portWordAt ws q).map C₀.lo) ρ))
    (col : Fin Mo.blocks) :
    rowNZ W (routeLifted TD f conj s) readers hreaders (routeMat C₀ f conj) A act
        (couponOutLOf (routeLifted TD f conj s) readers hreaders un hun I couponOut) hsize code hrL
        (C₀.routeExpansion f conj rail table₀) ws wp ρ (.table trLabel p q) y τ tu col ↔
      ∃ r : Fin Pt.n, Pt.dirOf (transportStripRow ML TD.lo (pw (eraseDecorated P') i (!fb)).dropLast
          (lastCur (pw (eraseDecorated P') i (!fb))) ℓ₀ su sv col z) = r.castSucc ∧
        ∃ μ, Rd.rd ⟨(routeLifted TD f conj s).lo (wordPerm (routeLifted TD f conj s).σ (Y₀.map C₀.lo) *
            leftLift (routeLifted TD f conj s).σ ((portWordAt ws p).map C₀.lo) ρ) (C₀.lo (N₀, false)),
          finCongr (hreaders _ _).symm sN⟩ col r = some (some μ) := by
  classical
  -- the words of the bent strip
  obtain ⟨hνl, ev₁, eνs⟩ := transportStrip_words TD H s hTC f conj hcs hct hm₀ hcanon mate I hI htable hcurT hQT ws
    code couponLetters hcount hunlo hrL wp ρ p q e he hU i fb hpw hlineT τ tu tv hlet hlab hout
  -- the transport node of the key at the typed datum
  obtain ⟨Yt, Nt, hpwt, hYQ, hsig, hcapE⟩ := transportNodeT_route TD H s hTC f conj hcs hct hm₀ hcanon I hI mate
    htable hcurT hQT ws P' p q e he ρ hU i fb hpw
  have hYt : (pw (eraseDecorated P') i (!fb)).dropLast = Yt := by rw [hpwt, List.dropLast_concat]
  have hNt : lastCur (pw (eraseDecorated P') i (!fb)) = Nt := by rw [hpwt, lastCur_snoc]
  subst hYt hNt
  -- the laws of the transports, cups and caps at the states
  have hfar := stateLoT_far TD s (cur := cur) (m₀ := m₀) mate
  have hFcup' := forced_cupAtCur (stateLoT_eq TD s) hfar hFcup
  have hFcap' := forced_capAtCur (stateLoT_eq TD s) hfar hF'
  have cups' := mapRep_cupAtCur (stateLoT_eq TD s) hfar cups
  have caps' := mapRep_capAtCur (stateLoT_eq TD s) hfar caps
  have hcapT' := pieceCapT_capAtCur (stateLoT_eq TD s) hfar hF' caps hletterT
  have natural' := natural_stateTpT TD H s hTC f conj natural
  have hdual' : ∀ (y : Letter) (M : ℕ), (TD.datum f conj).letterDim
      (stateLoT TD s (stateTrT κ s cur m₀ y M) (dualLetter y)) = (TD.datum f conj).letterDim (stateLoT TD s M y) :=
    fun y N => by
      rw [stateLoT_far TD s mate, stateLoT_eq TD s, TD.datum_letterDim, TD.datum_letterDim, TD.lo_dual, TD.dim_dual]
  have hDL' : Mo.DualLinesAt TD.lo := hDLm.dual_lines_at TD.lo fun a => TD.lo_dual_datum (f := f) (conj := conj) a
  -- the read caps of the words of the typed datum
  have h1 : ∀ x, W.ReadCapRows hsize couponOut TD.lo
      (letterCapOf (R := TD.datum f conj) TD.lo (TD.lo_dual_datum (f := f) (conj := conj))) [x] := by
    intro x ℓ hc su eu ev hl c
    rw [W.readCapRow_ne_zero_iff hsize couponLetters TD.lo _ hF' caps [x] ℓ hc su eu ev c]
    refine and_congr Iff.rfl ?_
    exact hcap1 (TD.lo x) _ (congrArg (fun a => [a, TD.lo x]) (TD.lo_dual_datum (f := f) (conj := conj) x)) su eu
      hl c
  have hrc := W.readCapRows_of_letters hsize couponLetters hF' caps hDL' h1
    (WordNode.dualWord (pw (eraseDecorated P') i (!fb)).dropLast)
  -- the words of the cap: the typed word and its dual word over `TD.lo`
  have hw : (WordNode.dualWord (WordNode.dualWord (pw (eraseDecorated P') i (!fb)).dropLast) ++
      WordNode.dualWord (pw (eraseDecorated P') i (!fb)).dropLast).map TD.lo =
      foldWord (stateLoT TD s) (stateTrT κ s cur m₀) (pw (eraseDecorated P') i (!fb)).dropLast
          (lastCur (pw (eraseDecorated P') i (!fb))) ++
        foldDual (stateLoT TD s) (stateTrT κ s cur m₀) (pw (eraseDecorated P') i (!fb)).dropLast
          (lastCur (pw (eraseDecorated P') i (!fb))) :=
    congrArg Sigma.fst hcapE
  rw [dualWord_dualWord, List.map_append] at hw
  obtain ⟨hwY, -⟩ := List.append_inj hw (by
    rw [List.length_map, length_foldWord (stateLoT TD s) (stateTrT κ s cur m₀) _ _])
  -- the typed words of the input and the output
  have hu : (routeLifted TD f conj s).word ((portWordAt ws p).map C₀.lo)
      (leftLift (routeLifted TD f conj s).σ ((portWordAt ws p).map C₀.lo) ρ) =
      foldWord (stateLoT TD s) (stateTrT κ s cur m₀) (pw (eraseDecorated P') i (!fb)).dropLast
        (lastCur (pw (eraseDecorated P') i (!fb))) ++
        [stateCl TD s cur m₀ (lastCur (pw (eraseDecorated P') i (!fb)))] :=
    (congrArg Sigma.fst hsig).symm
  have hcl := letters_couponOutLOf (S := (C₀.datum f conj).signature) (routeLifted TD f conj s) readers hreaders un
    hun I couponOut hunlo couponLetters
  have eu₁ := ((routeLifted TD f conj s).letters_selWord readers hreaders tu _ hlet).trans hu
  -- the lines
  have hlR := lineExpr_of_sigma hsig.symm hlineT
  have hlF := hlR.1
  have hio := LineExpr.letters hlF
  have hcount' : ∀ y ∈ (pw (eraseDecorated P') i (!fb)).dropLast,
      (TD.datum f conj).readerCount (TD.lo (dualLetter y)) = (TD.datum f conj).readerCount (TD.lo y) := by
    intro y hy
    have hmem := (congrArg (fun l => TD.lo y ∈ l) hwY).mp (List.mem_map_of_mem hy)
    exact hcount y (hio.1 _ (List.mem_append_left _ hmem))
  have hcupY : ∀ st ∈ trSteps (stateTrT κ s cur m₀) (pw (eraseDecorated P') i (!fb)).dropLast
      (lastCur (pw (eraseDecorated P') i (!fb))),
      LineExpr Mo (stateCupG TD s f conj (cur := cur) (m₀ := m₀) mate st.1 st.2) := by
    intro st hst
    have hmap : (trSteps (stateTrT κ s cur m₀) (pw (eraseDecorated P') i (!fb)).dropLast
        (lastCur (pw (eraseDecorated P') i (!fb)))).map (fun st => stateLoT TD s st.1 st.2) =
        (foldWord (stateLoT TD s) (stateTrT κ s cur m₀) (pw (eraseDecorated P') i (!fb)).dropLast
          (lastCur (pw (eraseDecorated P') i (!fb)))).reverse := by
      rw [trSteps, PortNest.lettersAt_map, reverse_foldWord]
      rfl
    have hmem : stateLoT TD s st.1 st.2 ∈ foldWord (stateLoT TD s) (stateTrT κ s cur m₀)
        (pw (eraseDecorated P') i (!fb)).dropLast (lastCur (pw (eraseDecorated P') i (!fb))) := by
      rw [← List.mem_reverse, ← hmap]
      exact List.mem_map_of_mem hst
    exact (lineExpr_castTarget _ _).mpr (hcupL (stateLetT κ s st.1 st.2) (hio.1 _ (List.mem_append_left _ hmem)))
  -- the output relation of the typed image
  have hsel : ∀ ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (TD.datum f conj).Perms readers e,
      (TD.datum f conj).LiftConsistentNode laws (routeLifted TD f conj s).dim (routeLifted TD f conj s).σ
        ((routeLifted TD f conj s).passage laws) (routeMat C₀ f conj) A act readers ρ e ℓ →
      Agrees code hrL e ℓ (wordCoords ws (C₀.routeExpansion f conj rail table₀) wp (.table trLabel p q)) τ →
      (routeLifted TD f conj s).selWord readers hreaders tv
          (leftLift (routeLifted TD f conj s).σ ((portWordAt ws q).map C₀.lo) ρ) =
        outSel couponOut (LiftedLetters.typedImage I ρ e hU)
          (LiftedLetters.typedLabel I readers hreaders ρ e hU ℓ)
          ((routeLifted TD f conj s).selWord readers hreaders
            ((routeLifted TD f conj s).moveSel readers hreaders 1
              (leftLift (routeLifted TD f conj s).σ ((portWordAt ws p).map C₀.lo) ρ) tu)
            (leftLift (routeLifted TD f conj s).σ ((portWordAt ws p).map C₀.lo) ρ)) := by
    intro ℓ hc hτ
    rw [← hout ℓ hc hτ]
    exact selWord_outSelL_couponOutLOf (R₀ := C₀.datum f conj) (routeLifted TD f conj s) readers hreaders un hun
      hunlo I couponOut couponLetters ρ e hU ℓ _
      (((routeLifted TD f conj s).letters_moveSel readers hreaders _ _ _).trans hlet)
  -- the typed old current
  have hlenY : ((pw (eraseDecorated P') i (!fb)).dropLast).length = Y₀.length := by
    rw [List.length_dropLast, hpw, length_typedWordAt, hp]
    simp
  have hlet' := hlet
  rw [hp] at hlet'
  have htulen : tu.length = Y₀.length + 1 := by
    have h1 : tu.length = (Y₀ ++ [(N₀, false)]).length := length_eq_of_maps_eq hlet'
    rw [List.length_append, List.length_singleton] at h1
    exact h1
  have htd : tu.drop Y₀.length = [⟨C₀.lo (N₀, false), sN⟩] := by
    rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le (by omega)]
    rw [List.getElem?_eq_getElem (by omega)] at hsN
    rw [Option.some.inj hsN]
  have htt : TSel.letters (tu.take Y₀.length) = Y₀.map C₀.lo := map_take_of_map_eq hlet'
  have hs : ((routeLifted TD f conj s).selWord readers hreaders tu
      (leftLift (routeLifted TD f conj s).σ ((portWordAt ws p).map C₀.lo) ρ)).drop
        (pw (eraseDecorated P') i (!fb)).dropLast.length =
      [⟨(routeLifted TD f conj s).lo (wordPerm (routeLifted TD f conj s).σ (Y₀.map C₀.lo) *
          leftLift (routeLifted TD f conj s).σ ((portWordAt ws p).map C₀.lo) ρ) (C₀.lo (N₀, false)),
        finCongr (hreaders _ _).symm sN⟩] := by
    rw [hlenY]
    exact selWord_drop_single (routeLifted TD f conj s) readers hreaders tu _ Y₀.length _ _ sN htd htt
  have hfl : (foldWord (stateLoT TD s) (stateTrT κ s cur m₀) (pw (eraseDecorated P') i (!fb)).dropLast
      (lastCur (pw (eraseDecorated P') i (!fb)))).length = (pw (eraseDecorated P') i (!fb)).dropLast.length :=
    length_foldWord _ _ _ _
  have es : SelWord.letters [⟨(routeLifted TD f conj s).lo (wordPerm (routeLifted TD f conj s).σ (Y₀.map C₀.lo) *
      leftLift (routeLifted TD f conj s).σ ((portWordAt ws p).map C₀.lo) ρ) (C₀.lo (N₀, false)),
        finCongr (hreaders _ _).symm sN⟩] = [stateCl TD s cur m₀ (lastCur (pw (eraseDecorated P') i (!fb)))] := by
    rw [← hs, SelWord.letters_drop, eu₁]
    exact List.drop_left' hfl
  have hsel' : mirSel TD.lo (pw (eraseDecorated P') i (!fb)).dropLast
      ((su z).take (pw (eraseDecorated P') i (!fb)).dropLast.length) ++ sv z =
      mirSel TD.lo (pw (eraseDecorated P') i (!fb)).dropLast
        (((routeLifted TD f conj s).selWord readers hreaders tu
          (leftLift (routeLifted TD f conj s).σ ((portWordAt ws p).map C₀.lo) ρ)).take
            (pw (eraseDecorated P') i (!fb)).dropLast.length) ++
        (routeLifted TD f conj s).selWord readers hreaders tv
          (leftLift (routeLifted TD f conj s).σ ((portWordAt ws q).map C₀.lo) ρ) := by
    rw [hsu, hsv]
  have eνs' := transportStrip_letters TD H s hTC f conj hcs hct hm₀ hcanon mate I hI htable hcurT hQT ws code
    couponLetters hcount hunlo hrL wp ρ p q e he hU i fb hpw hlineT τ tu tv hlet hlab hout su sv z hsu hsv
  have hstrip := (transportStripRow_of ML TD.lo (pw (eraseDecorated P') i (!fb)).dropLast
    (lastCur (pw (eraseDecorated P') i (!fb))) ℓ₀ su sv col z eνs').trans
      (MultLines.prow_sv_congr ML _ ℓ₀ 1 hsel' (ev' := eνs) col)
  exact rowNZ_transport_dir_iff W (routeLifted TD f conj s) readers hreaders (routeMat C₀ f conj) A act
    (couponOutLOf (routeLifted TD f conj s) readers hreaders un hun I couponOut) hsize code hrL
    (C₀.routeExpansion f conj rail table₀) ws wp (cupG := stateCupG TD s f conj mate)
    (capG := stateCapG TD s f conj mate) Rd ML hA hact hcl I ρ trLabel p q e he hU couponLetters hFcup' hFcap'
    natural' cups' caps' hcapT' hdual' hDL' _ _ hYQ hcount' hlF hcupY hrc hcapE hsig.symm y τ tu tv hy hlet hlab
    hout hsel _ hs es eνs ℓ₀ hc₀ col _
    (fun r => by rw [hstrip]; exact Pt.dirOf_eq_castSucc_iff hred _ r)
    (inLinesP_prow_trNest Pt ML hFcup' natural' hgateE hidE _ _ hYQ hlF hcupY (hSB _ _) _ _ hνl ev₁ eνs ℓ₀ hc₀ col)
    (hreadT _ col)


set_option maxHeartbeats 230000 in
include hcs hct hm₀ hcanon mate hI htable hcurT hQT in
/-- **The support of a transport node of the walk of the route at a column** (Lemma 14.36, the case
of a box of the fixed
list over the bent
strip; Lemmas 14.24 and 14.37): at a visit of the walk at a table node of the transport label whose
key has the typed source port word, the support at a column is the set of the tuples of the domain at which the column
is reached at the lift of the node, the input has the old current at a slot `sN`, the direction of the bent strip at the
column (`ProbeTables.stripDir` at the columns reached at the lift) is a representative `r`, and the read table sends
the typed old current at `sN` and `r` to a line. The laws of the letters of the typed datum and the tables of the gates
are those of `routeTransport_rowNZ_iff`; the transposed lines of the duals and the read caps of the letters come from
the zigzags of the letters of the route (`routeDualLines`, `routeCapVecRows`). -/
theorem routeTransport_suppAt_iff
    {hF' : ∀ a, Forced (TD.datum f conj) laws
      (letterCapOf (R := TD.datum f conj) TD.lo (TD.lo_dual_datum (f := f) (conj := conj)) a)}
    (W : WordLines Mo) (ML : MultLines Mo hsize)
    (couponLetters : ∀ k g (su : SelWord (TD.datum f conj)), su.letters = (TD.datum f conj).signature.input k →
      (couponOut k g su).letters = (TD.datum f conj).signature.output k)
    (hFcup : ∀ a, Forced (TD.datum f conj) laws
      (letterCupOf (R := TD.datum f conj) TD.lo (TD.lo_dual_datum (f := f) (conj := conj)) a))
    (cups : ∀ a, MapRep (TD.datum f conj).letterDim (TD.datum f conj).signatureMat
      (letterCupOf (R := TD.datum f conj) TD.lo (TD.lo_dual_datum (f := f) (conj := conj)) a) (cupRep 1))
    (caps : ∀ a, MapRep (TD.datum f conj).letterDim (TD.datum f conj).signatureMat
      (letterCapOf (R := TD.datum f conj) TD.lo (TD.lo_dual_datum (f := f) (conj := conj)) a) (capRep 1))
    (natural : ∀ x, Q x → ∀ M, (TD.datum f conj).NaturalCoupon laws (stateTp TD H s hTC f conj cur m₀ x M))
    (hletterT : ∀ a (p : ℕ → ℕ), p 0 ≠ p 1 → readCapT laws TD.lo
      (letterCapOf (R := TD.datum f conj) TD.lo (TD.lo_dual_datum (f := f) (conj := conj))) hF' [a] p = 0)
    (hcupL : ∀ a : Letter, Mo.isLine (TD.lo a) →
      LineExpr Mo (letterCupOf (R := TD.datum f conj) TD.lo (TD.lo_dual_datum (f := f) (conj := conj)) (dualLetter a)))
    (hcount : ∀ a : Letter, Mo.isLine (TD.lo a) →
      (TD.datum f conj).readerCount (TD.lo (dualLetter a)) = (TD.datum f conj).readerCount (TD.lo a))
    (hf : ∀ z ∈ TD.complexData.entries, L.complexEmbedding (f z) = z)
    (hc : ∀ x, L.complexEmbedding (conj x) = starRingEnd ℂ (L.complexEmbedding x))
    (hpos : ∀ a, 0 < (TD.datum f conj).readerCount a)
    (hrow : ∀ x, Mo.isLine x → ∀ (j : Fin ((TD.datum f conj).readerCount x)) (c : Fin Mo.blocks),
      ∃ c', 0 < Mo.mult x j c c')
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
    (hred : SymPlGH.Evaluation.Odd.Record.ReducedFamily L.K Pt.rep)
    {readers : Fin (C₀.datum f conj).letters → ℕ}
    {hreaders : ∀ l a, (TD.datum f conj).readerCount ((routeLifted TD f conj s).lo l a) = readers a}
    {un : Fin (TD.datum f conj).letters → Fin (C₀.datum f conj).letters}
    {hun : ∀ x, (TD.datum f conj).readerCount x = readers (un x)}
    (hunlo : ∀ l a, un ((routeLifted TD f conj s).lo l a) = a)
    {A : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K}
    {act : Equiv.Perm V → (TD.datum f conj).Perms → (TD.datum f conj).Perms}
    (hA : TwistLaws (TD.datum f conj) A act) (hact : ∀ g, act 1 g = g) (hrL : ∀ a, readers a ≤ d)
    (wp : CExpr (C₀.datum f conj).signature → List ℕ)
    (Asel : SelAlg (TD.datum f conj)) {Nz qz : ℕ} (O : (Fin Nz → Fin qz) → ℕ → Asel.Sel)
    (AL : (Fin Nz → Fin qz) → LiftSelAlg (C₀.datum f conj).letters readers (TD.datum f conj).Perms (Equiv.Perm V)
      ((routeLifted TD f conj s).moveSel readers hreaders))
    (HoutL : (z : Fin Nz → Fin qz) → CExpr (C₀.datum f conj).signature → List (Fin d) → ℕ → Equiv.Perm V →
      (AL z).Sel → (AL z).Sel)
    (D : (Fin Nz → Fin qz) → Prop) (p q : ℕ × Bool)
    (e : OExpr (C₀.datum f conj).signature ((portWordAt ws p).map C₀.lo) ((portWordAt ws q).map C₀.lo))
    (he : table₀ trLabel (portWordAt ws p) (portWordAt ws q) = some e)
    (hU : SymPlGH.Evaluation.Odd.Record.Expr.Untwisted (routeLifted TD f conj s).σ e)
    (Y₀ : Word) (N₀ : ℕ) (hp : portWordAt ws p = Y₀ ++ [(N₀, false)]) :
    ∀ (v : RowVisit (C₀.datum f conj).signature (Equiv.Perm V) (Fin Nz → Fin qz) (fun z => (AL z).Sel) d),
      v.node = .table trLabel p q →
      ∀ (i : ℕ) (fb : Bool), pw (eraseDecorated P') i (!fb) = typedWordAt (routeLifted TD f conj s) C₀.lo
        (routeTypedLetter κ.names s) (portWordAt ws p)
        (leftLift (routeLifted TD f conj s).σ ((portWordAt ws p).map C₀.lo) v.ρ) →
      LineExpr Mo (LiftedLetters.typedImage I v.ρ e hU) →
      (∀ z, D z → v.y z = []) →
      (∀ z, D z → TSel.letters ((AL z).den (v.σ z)) = (portWordAt ws p).map C₀.lo) →
      (∀ z, D z → ∃ ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (TD.datum f conj).Perms readers e,
        (TD.datum f conj).LiftConsistentNode laws (routeLifted TD f conj s).dim (routeLifted TD f conj s).σ
          ((routeLifted TD f conj s).passage laws) (routeMat C₀ f conj) A act readers v.ρ e ℓ ∧
        Agrees code hrL e ℓ (wordCoords ws (C₀.routeExpansion f conj rail table₀) wp (.table trLabel p q))
          (oracleTurns hr Asel (O z) v.node v.off)) →
      (∀ z, D z → ∀ ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (TD.datum f conj).Perms readers e,
        (TD.datum f conj).LiftConsistentNode laws (routeLifted TD f conj s).dim (routeLifted TD f conj s).σ
          ((routeLifted TD f conj s).passage laws) (routeMat C₀ f conj) A act readers v.ρ e ℓ →
        Agrees code hrL e ℓ (wordCoords ws (C₀.routeExpansion f conj rail table₀) wp (.table trLabel p q))
          (oracleTurns hr Asel (O z) v.node v.off) →
        (AL z).den (HoutL z v.node (v.y z) v.off v.ρ (v.σ z)) =
          (routeLifted TD f conj s).outSelL readers hreaders
            (couponOutLOf (routeLifted TD f conj s) readers hreaders un hun I couponOut) v.ρ e ℓ
            ((AL z).den (v.σ z))) →
      ∀ (ℓ₀ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (TD.datum f conj).Perms (TD.datum f conj).readerCount
        (trNest (stateLoT TD s) (stateCl TD s cur m₀) (stateTrT κ s cur m₀) (stateTpT TD H s hTC f conj cur m₀)
          (stateTpT_input TD H s hTC f conj hcs hm₀) (stateTpT_output TD H s hTC f conj hcs hct hm₀)
          (stateCupG TD s f conj mate) (pw (eraseDecorated P') i (!fb)).dropLast
          (lastCur (pw (eraseDecorated P') i (!fb))))),
      (TD.datum f conj).ConsistentNode laws
        (trNest (stateLoT TD s) (stateCl TD s cur m₀) (stateTrT κ s cur m₀) (stateTpT TD H s hTC f conj cur m₀)
          (stateTpT_input TD H s hTC f conj hcs hm₀) (stateTpT_output TD H s hTC f conj hcs hct hm₀)
          (stateCupG TD s f conj mate) (pw (eraseDecorated P') i (!fb)).dropLast
          (lastCur (pw (eraseDecorated P') i (!fb)))) ℓ₀ →
      ∀ (col : Fin Mo.blocks) (z : Fin Nz → Fin qz),
      v.suppAt W (routeLifted TD f conj s) readers hreaders (routeMat C₀ f conj) A act
          (couponOutLOf (routeLifted TD f conj s) readers hreaders un hun I couponOut) hsize code hr hrL
          (C₀.routeExpansion f conj rail table₀) ws wp Asel O AL D col z ↔
        D z ∧ (routeLifted TD f conj s).Reached Mo v.ρ col ∧
          ∃ (sN : Fin (readers (C₀.lo (N₀, false)))) (r : Fin Pt.n),
            ((AL z).den (v.σ z))[Y₀.length]? = some ⟨C₀.lo (N₀, false), sN⟩ ∧
            Pt.stripDir (fun c => (routeLifted TD f conj s).Reached Mo v.ρ c)
              (transportStripRow ML TD.lo (pw (eraseDecorated P') i (!fb)).dropLast
                (lastCur (pw (eraseDecorated P') i (!fb))) ℓ₀
                (fun z => (routeLifted TD f conj s).selWord readers hreaders ((AL z).den (v.σ z))
                  (leftLift (routeLifted TD f conj s).σ ((portWordAt ws p).map C₀.lo) v.ρ))
                (fun z => (routeLifted TD f conj s).selWord readers hreaders
                  ((AL z).den (HoutL z v.node (v.y z) v.off v.ρ (v.σ z)))
                  (leftLift (routeLifted TD f conj s).σ ((portWordAt ws q).map C₀.lo) v.ρ))) col z = r.castSucc ∧
            ∃ μ, Rd.rd ⟨(routeLifted TD f conj s).lo (wordPerm (routeLifted TD f conj s).σ (Y₀.map C₀.lo) *
                leftLift (routeLifted TD f conj s).σ ((portWordAt ws p).map C₀.lo) v.ρ) (C₀.lo (N₀, false)),
              finCongr (hreaders _ _).symm sN⟩ col r = some (some μ) := by
  intro v
  cases v with
  | mk node off ρ y σ =>
  intro hn
  subst hn
  intro i fb hpw hlineT hy hlet hlab hout ℓ₀ hc₀ col z
  have hDLm := routeDualLines TD hf hc laws W hpos hrow
  have hcap1 := routeCapVecRows TD hf hc laws W hpos
  have key := fun (hz : D z) (sN : Fin (readers (C₀.lo (N₀, false))))
      (hsN : ((AL z).den (σ z))[Y₀.length]? = some ⟨C₀.lo (N₀, false), sN⟩) =>
    routeTransport_rowNZ_iff TD H s hTC f conj hcs hct hm₀ hcanon mate I hI htable hcurT hQT ws code W ML
      couponLetters hFcup cups caps natural hletterT hcupL hcount hDLm hcap1 (Rd := Rd) hgateE hidE hreadT hSB hred
      hunlo hA
      hact hrL wp ρ p q e he hU i fb hpw Y₀ N₀ hp hlineT (y z) _ _ _ (hy z hz) (hlet z hz) (hlab z hz)
      (fun ℓ hcℓ hτ => (congrArg (fun tw => (routeLifted TD f conj s).outSelL readers hreaders
        (couponOutLOf (routeLifted TD f conj s) readers hreaders un hun I couponOut) ρ e ℓ tw)
          ((routeLifted TD f conj s).moveSel_one readers hreaders _ _)).trans (hout z hz ℓ hcℓ hτ).symm)
      ℓ₀ hc₀ sN hsN
      (fun z => (routeLifted TD f conj s).selWord readers hreaders ((AL z).den (σ z))
        (leftLift (routeLifted TD f conj s).σ ((portWordAt ws p).map C₀.lo) ρ))
      (fun z => (routeLifted TD f conj s).selWord readers hreaders
        ((AL z).den (HoutL z (.table trLabel p q) (y z) off ρ (σ z)))
        (leftLift (routeLifted TD f conj s).σ ((portWordAt ws q).map C₀.lo) ρ)) z rfl rfl col
  unfold RowVisit.suppAt RowVisit.supp
  constructor
  · rintro ⟨hRc, hz, hrowNZ⟩
    have hlz := hlet z hz
    rw [hp] at hlz
    obtain ⟨sN, hx⟩ := exists_slot_of_letters_eq hlz
    obtain ⟨r, hr, μ, hμ⟩ := (key hz sN hx).mp hrowNZ
    refine ⟨hz, hRc, sN, r, hx, ?_, μ, hμ⟩
    rw [Pt.stripDir_of_ok _ _ hRc z]
    exact hr
  · rintro ⟨hz, hRc, sN, r, hsN, hr, μ, hμ⟩
    refine ⟨hRc, hz, (key hz sN hsN).mpr ⟨r, ?_, μ, hμ⟩⟩
    rw [Pt.stripDir_of_ok _ _ hRc z] at hr
    exact hr

end Route

end SymPlGH.Record.Direct
