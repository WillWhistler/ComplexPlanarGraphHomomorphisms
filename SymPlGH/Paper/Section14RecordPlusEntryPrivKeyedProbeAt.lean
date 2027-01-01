module

public import SymPlGH.Even.Direct.RouteEntry.RouteEntryHPCore
public import SymPlGH.Paper.Section14RecordPlusEntryPrivProbeHypsBound
public import SymPlGH.Paper.Section14RecordPlusEntryPrivHPSupport

/-!
# The hypotheses of the probe evaluator at the lifts for the island cores of the route at a second coupon matrix

Lemma 14.43. Let `mat'` be a coupon matrix of the untyped
signature of the route each of whose coupons is that of the route or zero, and let the probe tables `P` contain, at
`mat'`, the local matrices of the closure and local entries of the table with the kept leaves, of the gates (at labels
`gl'` consistent at every lift) and of the identities of the ports of length at most `K₀ ≤ keyK`, represent the probe
rows of the leaves and of the identities of one selected letter, and hold a bank of the probe rows at the input words
of length at most `K₀ + 2`. Then the hypotheses of the probe evaluator at the lifts at `mat'` and at the bound `K₀`
hold for the keyed handles of the walk of the route at `mat'` in the form read by the island cores
(`RouteIslandC.keptProbeHypsL_coreAt`, at the permutations of the ports of the whole expansion): the uniqueness of the admitted labellings and the top labels of the leaves pass
from the matrix of the route to `mat'` (`liftConsistentNode_of_keptOrZero`), the hypotheses for the handles of the
tables hold at one instance (`probeHypsL_islands_of_representsK`), and they pass to the keyed handles as in
`keptProbeHypsL_keyedSplit` and `keptProbeHypsL_core` (`ProbeHypsL.toRouteDecoSplitK`, the handles of the gates and of
the identities read at the bound `keyK`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion OExpr portWordAt castTarget WordProgram Word DecoProgram
  DecoLetter DecoNode Letter untypeSel refLift moveTyped den_moveTyped stripVal)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

section RouteK

variable {R₀ : RecordDatum L} {H : Type} [Group H] [Fintype H] (T : LiftedLetters R R₀.letters H)
  (readers : Fin R₀.letters → ℕ) (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)
  (un : Fin R.letters → Fin R₀.letters) (hun : ∀ x, R.readerCount x = readers (un x))
  (act : H → R.Perms → R.Perms) (PD : DecoProgram) (D : DecoReading R)

variable {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {ML : MultLines M hsize}

/-- **The hypotheses of the probe evaluator at the lifts for the keyed and decorated handles, the handles of the gates
and of the identities at a bound `KH`, at the strip values of
the typed oracle**: as
`ProbeHypsL.toRouteDeco`, when the oracle value at every strip coupon is the strip value (`stripVal`) of a node of the
decorated program and a second reference, the node carrying the travelling word of the coupon (`hQs`), the second
reference the genuine dual of the node when the node is nonempty (`hQd`), with the far and dual letters of the word
(`hQl`). -/
theorem ProbeHypsL.toRouteDecoSplitK {d : ℕ} {code : R.Perms ↪ Fin d} {hr : ∀ a, R.readerCount a ≤ d}
    {hrL : ∀ a, readers a ≤ d} {inProgram outP : CExpr R₀.signature → H} {ws : WordProgram}
    {wp : CExpr R₀.signature → List ℕ} {AL : LiftSelAlg R₀.letters readers R.Perms H (T.moveSel readers hreaders)}
    {P : ProbeTables M hsize Λ val} {X : CompressedExpansion R₀.signature} {O : ℕ → (decoAlg PD D).Sel}
    {Q : CExpr R₀.signature → (decoAlg PD D).Sel → Prop} {closeL localL stripL : ℕ → Bool}
    {isLeafP : CExpr R₀.signature → Bool} {K KH : ℕ}
    {wt : Λ → ℕ} {couponOutL : H → Fin R₀.signature.coupons → R.Perms → TSel readers → TSel readers}
    {far dualL : Fin R₀.letters → Fin R₀.letters}
    {nextPort : Fin R₀.letters → List (Fin R₀.letters) → List (Fin R₀.letters)}
    {gate : ∀ (a : Fin R₀.letters) (Q' : List (Fin R₀.letters)),
      Expr R₀.signature Q' ([far a] ++ (nextPort a Q' ++ [dualL a]))}
    {gl : ∀ a Q', Expr.Labels R.Perms readers (gate a Q')}
    {stripOf : ℕ → Word → Word → Option (List (Fin R₀.letters))}
    (HP : ProbeHypsL code hr hrL outP ws wp (decoAlg PD D) T.σ AL P (isLocalC closeL localL) (isStripC stripL)
      isLeafP
      (localHL code hr hrL ws wp (decoAlg PD D) X O Q (T.consTL laws mat A act readers) P wt T.σ
        (fun w l => T.word w l) (T.lmatTL laws mat A readers hreaders ML))
      (stripSHL code act inProgram outP ws X AL P T.σ far dualL nextPort stripOf
        (gateHL T mat A readers hreaders ML P far dualL nextPort gate gl KH wt)
        (idProbeHL T mat A readers hreaders ML P wt) (idLHL T mat A readers hreaders ML P KH wt))
      (leafHL code hr hrL ws wp (decoAlg PD D) X O Q (T.consTL laws mat A act readers) P wt AL
        (T.prowTL laws mat A readers hreaders ML)) X O Q K (T.consTL laws mat A act readers)
      (T.outSelL readers hreaders couponOutL) (fun w l => T.word w l) (fun tw l => T.selWord readers hreaders tw l)
      (T.prowTL laws mat A readers hreaders ML) (T.lmatTL laws mat A readers hreaders ML))
    (KT : ℕ) (hleafK : ∀ c, isLeafP c = true → LeafTie ws c → ∀ {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → WordCoordsLe wp KT c)
    (wl : Letter → Fin R₀.letters)
    (hQs : ∀ l s t σ, stripL l = true → Q (.table l s t) σ → ∃ (j j' : ℕ) (b b' : Bool) (g g' : R.Perms),
      σ = stripVal (PD.len j) j g b j' g' b' ∧
        stripOf l (portWordAt ws s) (portWordAt ws t) = some (stripWord PD wl j b))
    (hQd : ∀ l s t σ, stripL l = true → Q (.table l s t) σ → ∀ (j j' : ℕ) (b b' : Bool) (g g' : R.Perms),
      σ = stripVal (PD.len j) j g b j' g' b' → PD.len j ≠ 0 → j' = j ∧ b' = !b)
    (hQl : ∀ l s t W σ e, stripL l = true → X.table l (portWordAt ws s) (portWordAt ws t) = some e →
      stripOf l (portWordAt ws s) (portWordAt ws t) = some W → Q (.table l s t) σ →
        TSel.letters (((decoAlg PD D).den σ).map (untypeLetter readers un hun)) = W.map far ++ (W.map dualL).reverse)
    (hS : T.ActsOnSorts readers hreaders act)
    (hcons : ∀ (a : ℕ) (m : R.Perms) (b : Bool), SelWord.letters (DecoSel.den PD D (.ref a m b)) =
      T.word ((SelWord.letters (DecoSel.den PD D (.ref a m b))).map un) (refLift T un PD D a b))
    (couponLetters : ∀ ρ k g (tu : TSel readers), tu.letters = R₀.signature.input k →
      (couponOutL ρ k g tu).letters = R₀.signature.output k)
    (portOK : List (Fin R₀.letters) → List (Fin R₀.letters) → Prop)
    (hport : ∀ a W Q', portOK (a :: W) Q' → portOK W (nextPort a Q') ∧ (nextPort a Q').length = Q'.length)
    (hX : ∀ l us vs e, stripL l = true → X.table l us vs = some e → ∃ W, stripOf l us vs = some W ∧
      ∃ hv : W.map far ++ (innerPort nextPort W (us.map X.letterOf) ++ (W.map dualL).reverse) = vs.map X.letterOf,
        e = castTarget hv (readFold far dualL nextPort gate W (us.map X.letterOf)))
    (hportX : ∀ l us vs e W, stripL l = true → X.table l us vs = some e → stripOf l us vs = some W →
      portOK W (us.map X.letterOf))
    (hwb : ∀ c : CExpr R₀.signature, IsWordNode c → ∀ {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → ∀ p ∈ wp c, p < Expr.arity E.2.2)
    (hwp : ∀ l s t e, X.table l (portWordAt ws s) (portWordAt ws t) = some e → wp (.table l s t) = readSlots e)
    (hgR : ∀ a Q', readSlots (gate a Q') = [])
    (hinP : ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → inProgram c = wordPerm T.σ E.1)
    (houtP : ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → outP c = wordPerm T.σ E.2.1)
    (htop : ∀ c : CExpr R₀.signature, IsLeafC c → (∀ k, c ≠ .occ k) → ∀ {E : Σ u v, OExpr R₀.signature u v}
      {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) → ∀ (ρ : H) (ℓ : Expr.Labels R.Perms readers E.2.2),
        R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ E.2.2 ℓ → Expr.top E.2.2 ℓ = 1)
    (hact1 : ∀ t, act t 1 = 1) :
    ProbeHypsL code hr hrL outP ws wp (decoAlg PD D) T.σ AL P (isLocalC closeL localL) (isStripC stripL)
      isLeafP
      (localHKL code hr hrL ws wp (decoAlg PD D) P X O wt (T.consTL laws mat A act readers) T.σ
        (fun w l => T.word w l) (T.lmatTL laws mat A readers hreaders ML))
      (stripSHDL code act inProgram outP ws X AL P PD D O T.σ far dualL nextPort wl (untypeLetter readers un hun)
        (untypeLetter readers un hun) (refLift T un PD D)
        (gateHL T mat A readers hreaders ML P far dualL nextPort gate gl KH wt)
        (idProbeHL T mat A readers hreaders ML P wt) (idLHL T mat A readers hreaders ML P KH wt))
      (leafHKL code hr hrL ws wp (decoAlg PD D) P X O wt (T.consTL laws mat A act readers) AL
        (T.prowTL laws mat A readers hreaders ML) KT) X O Q K (T.consTL laws mat A act readers)
      (T.outSelL readers hreaders couponOutL) (fun w l => T.word w l) (fun tw l => T.selWord readers hreaders tw l)
      (T.prowTL laws mat A readers hreaders ML) (T.lmatTL laws mat A readers hreaders ML) :=
  (HP.toKeyedHandles hleafK).toDecoSplit hQs portOK hport gate hX hportX houtP
    (stripSel_of_oracleLSplit T readers hreaders mat A act couponOutL PD D (untypeLetter readers un hun)
      (refLift T un PD D) code hr hrL ws X wp O Q inProgram outP couponLetters far dualL nextPort gate stripOf stripL
      portOK hport hX hportX hwb hwp hgR (fun _ => rfl) hQl hQd
      (moveSel_untype_node T readers hreaders un hun act PD D hS hcons) hinP houtP htop hact1)

end RouteK

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Decision.Spaces
open PlanarCounting.Statement (ExactFieldPresentation)

section Route

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ} {V : Type} [Fintype V]
  [DecidableEq V] {L : ExactFieldPresentation} [StarRing L.K]
  {C : EvenDatumCore K' e names dimOf} {TD : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)}
  {f : ℂ → L.K} {conj : L.K →+* L.K} {s : Letter → Equiv.Perm V} {laws : (TD.datum f conj).Laws}
  {B : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K}
  {M : MoritaLines (TD.datum f conj) laws} {rail : Letter → Bool}
  {table : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo))}
  {T : ReplayTable L.K} {NT : NodeTables (C.datum f conj).signature} {states : Set MacroState}

namespace RouteIslandC

variable (D : RouteIslandC C TD f conj s laws B M rail table T NT states) (railT : Letter → Bool)

set_option quotPrecheck false in
/-- The expansion of the route with the leaf entries kept on the words of the leaves. -/
local notation "XK" => C.routeExpansion f conj railT D.keptTable
set_option quotPrecheck false in
/-- The expansion of the route over the whole table. -/
local notation "XT" => C.routeExpansion f conj railT table
set_option quotPrecheck false in
/-- The lifted letters of the route. -/
local notation "TL" => routeLifted TD f conj s
set_option quotPrecheck false in
/-- The read cups of the letters of the route. -/
local notation "CUP" => letterCupOf (R := C.datum f conj) C.lo (C.lo_dual_datum (f := f) (conj := conj))
set_option quotPrecheck false in
/-- The readers of the letters of the untyped datum. -/
local notation "RD" => (C.datum f conj).readerCount

variable {act : Equiv.Perm V → (TD.datum f conj).Perms → (TD.datum f conj).Perms} (hact1 : ∀ t, act t 1 = 1)
  {hreaders : ∀ l (a : Fin (C.datum f conj).letters),
    (TD.datum f conj).readerCount ((routeLifted TD f conj s).lo l a) = (C.datum f conj).readerCount a}
  {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)

set_option maxHeartbeats 4000000 in
include hact1 in
/-- **The hypotheses of the probe evaluator at the lifts for the island cores of the route at a second coupon matrix**: at a coupon
matrix `mat'` whose coupons are those of the route or zero, from probe tables containing at `mat'` the local matrices
of the closure and local entries, of the gates at the labels `gl'` and of the identities of the ports of length at
most `K₀ ≤ keyK`, representing the probe rows of the leaves and of the identities of one letter and holding a bank of
the probe rows at the input words of length at most `K₀ + 2`, the keyed handles of the walk at `mat'` satisfy the
hypotheses of the probe evaluator at the lifts at `mat'` and the bound `K₀`, at the permutations of the ports of the
whole expansion (`inPC_congr`, `outPC_congr`). -/
theorem keptProbeHypsL_coreAt
    (mat' : ∀ k, Matrix (WordIdx (TL).dim ((C.datum f conj).signature.output k))
      (WordIdx (TL).dim ((C.datum f conj).signature.input k)) L.K)
    (hk0 : ∀ k, mat' k = routeMat C f conj k ∨ mat' k = 0)
    (hA : TwistLaws (TD.datum f conj) B act) (hT : TwistsLetters B (TL) laws)
    (hR : TwistsReaders B (TL) (RD) hreaders)
    (un : Fin (TD.datum f conj).letters → Fin (C.datum f conj).letters)
    (hun : ∀ x, (TD.datum f conj).readerCount x = (RD) (un x)) (PD : DecoProgram)
    (DT : DecoReading (TD.datum f conj)) {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
    (P : ProbeTables M hsize Λ val) (wt : Λ → ℕ) (K₀ : ℕ) (hK₀ : K₀ ≤ D.keyK railT)
    (hout₀ : ∀ l us vs e', (D.closeL l || D.localL l) = true → (XK).table l us vs = some e' → vs.length ≤ K₀)
    {d : ℕ} (code : (TD.datum f conj).Perms ↪ Fin d) (hr : ∀ a, (TD.datum f conj).readerCount a ≤ d)
    (hrL : ∀ a, (RD) a ≤ d) (ws : WordProgram)
    (AL : LiftSelAlg (C.datum f conj).letters (RD) (TD.datum f conj).Perms (Equiv.Perm V)
      ((TL).moveSel (RD) hreaders)) (O : ℕ → (decoAlg PD DT).Sel)
    (Q₀ : CExpr (C.datum f conj).signature → (decoAlg PD DT).Sel → Prop)
    (couponOutL : Equiv.Perm V → Fin (C.datum f conj).signature.coupons → (TD.datum f conj).Perms →
      TSel (RD) → TSel (RD))
    (couponLetters : ∀ ρ k g (tu : TSel (RD)), tu.letters = (C.datum f conj).signature.input k →
      (couponOutL ρ k g tu).letters = (C.datum f conj).signature.output k)
    (htop : ∀ c : CExpr (C.datum f conj).signature, IsLeafC c → (∀ k, c ≠ .occ k) →
      ∀ {E : Σ u v, OExpr (C.datum f conj).signature u v} {ps : List ℕ},
      CExpr.expandVars (XT) ws c = some (E, ps) → ∀ (ρ : Equiv.Perm V)
      (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (TD.datum f conj).Perms (RD) E.2.2),
        (TD.datum f conj).LiftConsistentNode laws (TL).dim (TL).σ ((TL).passage laws) (routeMat C f conj) B act
          (RD) ρ E.2.2 ℓ → SymPlGH.Evaluation.Odd.Record.Expr.top E.2.2 ℓ = 1)
    (hSF : ∀ c : CExpr (C.datum f conj).signature, IsWordNode c →
      ∀ {E : Σ u v, OExpr (C.datum f conj).signature u v} {ps : List ℕ},
        CExpr.expandVars (XT) ws c = some (E, ps) →
          (TL).SlotsFixL laws (routeMat C f conj) B act (RD) code hrL E.2.2)
    (hS : (TL).ActsOnSorts (RD) hreaders act)
    (hcons : ∀ (a : ℕ) (m : (TD.datum f conj).Perms) (b : Bool), SelWord.letters (DecoSel.den PD DT (.ref a m b)) =
      (TL).word ((SelWord.letters (DecoSel.den PD DT (.ref a m b))).map un) (refLift (TL) un PD DT a b))
    (hdual : ∀ t : DecoLetter, D.good (un (DT.lo t.1)) →
      un (DT.lo (DecoLetter.dual t).1) = D.dualL (un (DT.lo t.1)))
    (gl' : ∀ a Q', SymPlGH.Evaluation.Odd.Record.Expr.Labels (TD.datum f conj).Perms (RD) (D.gate a Q'))
    (hgate' : ∀ ρ a Q' ℓg, (TD.datum f conj).LiftConsistentNode laws (TL).dim (TL).σ ((TL).passage laws) mat' B act
      (RD) ρ (D.gate a Q') ℓg → (TL).unitL laws mat' B (RD) hreaders ρ (D.gate a Q') ℓg =
        (TL).unitL laws mat' B (RD) hreaders ρ (D.gate a Q') (gl' a Q'))
    (hgl' : ∀ ρ a Q', (TD.datum f conj).LiftConsistentNode laws (TL).dim (TL).σ ((TL).passage laws) mat' B act (RD) ρ
      (D.gate a Q') (gl' a Q'))
    (htop' : ∀ ρ a Q' ℓg, (TD.datum f conj).LiftConsistentNode laws (TL).dim (TL).σ ((TL).passage laws) mat' B act
      (RD) ρ (D.gate a Q') ℓg → SymPlGH.Evaluation.Odd.Record.Expr.top (D.gate a Q') ℓg = 1)
    (hcovL : ∀ l us vs e', (D.closeL l || D.localL l) = true → (XK).table l us vs = some e' →
      ∀ (ρ : Equiv.Perm V) (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (TD.datum f conj).Perms (RD) e')
        (h : (TD.datum f conj).Perms) (s' : Equiv.Perm V),
        ∃ a, P.lrep a = ML.lmatM ((TL).typedVal laws mat' B (RD) hreaders
            (leftLift (TL).σ (us.map (XK).letterOf) ρ * s') ρ e' ℓ h s') ∧
          P.lout a = (TL).word (vs.map (XK).letterOf) (leftLift (TL).σ (vs.map (XK).letterOf) ρ))
    (hcovF : ∀ c : CExpr (C.datum f conj).signature, isLeafC D.leafL c = true → LeafTie ws c →
      ∀ {E : Σ u v, OExpr (C.datum f conj).signature u v} {ps : List ℕ}, CExpr.expandVars (XK) ws c = some (E, ps) →
        ∀ (ρ : Equiv.Perm V) (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (TD.datum f conj).Perms (RD) E.2.2)
        (h : (TD.datum f conj).Perms) (s' : Equiv.Perm V)
        (svw : List (Σ a : Fin (C.datum f conj).letters, Fin ((RD) a))) (ev : svw.map Sigma.fst = E.2.1)
        (col : Fin M.blocks),
        ∃ x : P.Entry, P.Represents x ((TL).prowTL laws mat' B (RD) hreaders ML ρ E.2.2 ℓ h s' svw ev col))
    (hcovG : ∀ a Q' ρ h s', Q'.length ≤ K₀ → ∃ a' : Fin P.nL,
      P.lrep a' = ML.lmatM ((TL).typedVal laws mat' B (RD) hreaders (leftLift (TL).σ Q' ρ * s') ρ (D.gate a Q')
        (gl' a Q') h s') ∧
        P.lout a' = (TL).word ([D.far a] ++ (D.nextPort a Q' ++ [D.dualL a]))
          (leftLift (TL).σ ([D.far a] ++ (D.nextPort a Q' ++ [D.dualL a])) ρ))
    (hcovId : ∀ Q' ρ h s', Q'.length ≤ K₀ → ∃ a : Fin P.nL,
      P.lrep a = ML.lmatM ((TL).typedVal laws mat' B (RD) hreaders (leftLift (TL).σ Q' ρ * s') ρ
        (SymPlGH.Evaluation.Odd.Record.Expr.id Q') 1 h s') ∧ P.lout a = (TL).word Q' (leftLift (TL).σ Q' ρ))
    (hcovI : ∀ (x : Σ a : Fin (C.datum f conj).letters, Fin ((RD) a)) (t : (TD.datum f conj).Perms)
      (g ρ : Equiv.Perm V) (c : Fin M.blocks), ∃ e₁ : P.Entry, P.Represents e₁
        (ML.mrow ((TL).typedVal laws mat' B (RD) hreaders (leftLift (TL).σ [x.1] ρ * g) ρ
          (SymPlGH.Evaluation.Odd.Record.Expr.id [x.1]) 1 t g)
          ((TL).selWord (RD) hreaders [x] (leftLift (TL).σ [x.1] ρ)) ((TL).letters_selWord (RD) hreaders [x] _ rfl) c))
    (hbank : ∀ (ρ : Equiv.Perm V) {u v : List (Fin (C.datum f conj).letters)}
      (e₁ : SymPlGH.Evaluation.Odd.Record.Expr (C.datum f conj).signature u v)
      (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (TD.datum f conj).Perms (RD) e₁),
      u.length ≤ K₀ + 2 → ∀ (h : (TD.datum f conj).Perms) (s' : Equiv.Perm V) (sv : SelWord (TD.datum f conj))
      (ev : sv.letters = (TL).word v (leftLift (TL).σ v ρ)), (∀ x ∈ sv, M.isLine x.1) → ∀ c : Fin M.blocks,
        InLinesP P.rep (ML.mrow ((TL).typedVal laws mat' B (RD) hreaders (leftLift (TL).σ u ρ * s') ρ e₁ ℓ h s') sv
          ev c)) :
    ProbeHypsL code hr hrL (EvenProg.outPC (TL) (XT) ws) ws (turnCoords (XK) CUP ws) (decoAlg PD DT) (TL).σ AL P
      (isLocalC D.closeL D.localL) (isStripC D.stripL) (isLeafC D.leafL)
      (localHKL code hr hrL ws (turnCoords (XK) CUP ws) (decoAlg PD DT) P (XK) O wt
        ((TL).consTL laws mat' B act (RD)) (TL).σ (fun w l => (TL).word w l)
        ((TL).lmatTL laws mat' B (RD) hreaders ML))
      (stripSHKL code act (EvenProg.inPC (TL) (XT) ws) (EvenProg.outPC (TL) (XT) ws) ws (XK) AL P PD DT O (TL).σ
        D.far D.dualL (nextCapL D.nextPort (D.keyK railT)) (fun x => un (DT.lo x))
        (untypeLetter (RD) un hun) (untypeLetter (RD) un hun) (refLift (TL) un PD DT)
        (gateHL (TL) mat' B (RD) hreaders ML P D.far D.dualL D.nextPort D.gate gl' (D.keyK railT) wt)
        (idProbeHL (TL) mat' B (RD) hreaders ML P wt)
        (idLHL (TL) mat' B (RD) hreaders ML P (D.keyK railT) wt) (D.keyK railT))
      (leafHKL code hr hrL ws (turnCoords (XK) CUP ws) (decoAlg PD DT) P (XK) O wt
        ((TL).consTL laws mat' B act (RD)) AL
        ((TL).prowTL laws mat' B (RD) hreaders ML) (D.turnKR railT))
      (XK) O (fun c σ => Q₀ c σ ∧ StripRefAt ws PD (fun x => un (DT.lo x)) D.stripL D.stripOf c σ)
      K₀ ((TL).consTL laws mat' B act (RD)) ((TL).outSelL (RD) hreaders couponOutL)
      (fun w l => (TL).word w l) (fun tw l => (TL).selWord (RD) hreaders tw l)
      ((TL).prowTL laws mat' B (RD) hreaders ML)
      ((TL).lmatTL laws mat' B (RD) hreaders ML) := by
  have hKZ := fun ρ {u v : List (Fin (C.datum f conj).letters)}
      (e₁ : SymPlGH.Evaluation.Odd.Record.Expr (C.datum f conj).signature u v) ℓ =>
    (TD.datum f conj).liftConsistentNode_of_keptOrZero laws (TL).dim (TL).σ ((TL).passage laws) (routeMat C f conj)
      mat' B act (RD) hk0 ρ e₁ ℓ
  have hinP : ∀ (c : CExpr (C.datum f conj).signature) {E : Σ u v, OExpr (C.datum f conj).signature u v}
      {ps : List ℕ}, CExpr.expandVars (XK) ws c = some (E, ps) → EvenProg.inPC (TL) (XK) ws c = wordPerm (TL).σ E.1 :=
    fun c _ _ hE => inPC_eq_wordPerm (TL) (XK) ws c hE
  have houtP : ∀ (c : CExpr (C.datum f conj).signature) {E : Σ u v, OExpr (C.datum f conj).signature u v}
      {ps : List ℕ}, CExpr.expandVars (XK) ws c = some (E, ps) →
        EvenProg.outPC (TL) (XK) ws c = wordPerm (TL).σ E.2.1 :=
    fun c _ _ hE => outPC_eq_wordPerm (TL) (XK) ws c hE
  have htopK : ∀ c : CExpr (C.datum f conj).signature, IsLeafC c → (∀ k, c ≠ .occ k) →
      ∀ {E : Σ u v, OExpr (C.datum f conj).signature u v} {ps : List ℕ},
      CExpr.expandVars (XK) ws c = some (E, ps) → ∀ (ρ : Equiv.Perm V)
      (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (TD.datum f conj).Perms (RD) E.2.2),
        (TD.datum f conj).LiftConsistentNode laws (TL).dim (TL).σ ((TL).passage laws) mat' B act
          (RD) ρ E.2.2 ℓ → SymPlGH.Evaluation.Odd.Record.Expr.top E.2.2 ℓ = 1 :=
    fun c hc hne _ _ hE ρ ℓ hcl => htop c hc hne (D.expandVars_kept_leaf railT ws c hc hE) ρ ℓ (hKZ ρ _ ℓ hcl)
  have H0 := probeHypsL_islands_of_representsK ML hA hT hR code hr hrL (EvenProg.inPC (TL) (XK) ws)
    (EvenProg.outPC (TL) (XK) ws) ws (turnCoords (XK) CUP ws) (decoAlg PD DT) AL P (XK) O
    (fun c σ => Q₀ c σ ∧ StripRefAt ws PD (fun x => un (DT.lo x)) D.stripL D.stripOf c σ) D.closeL D.localL
    D.stripL (isLeafC D.leafL) K₀ (D.keyK railT) hK₀ wt couponOutL couponLetters D.far D.dualL D.nextPort D.gate gl'
    D.stripOf D.LegOK D.hport_route hinP houtP htopK (D.keptWP_lt railT ws) hout₀ (D.hX_route railT)
    (D.hportX_route railT) hgate' hgl' htop'
    (fun l s₀ t _ ρ y off _ _ hE ℓ ℓ' h₁ h₂ => D.keptAdmits_unique railT code hr hrL ws (turnCoords (XK) CUP ws)
      (D.keptWP_wordNode railT ws) hSF (decoAlg PD DT) O _ (.table l s₀ t) hE ρ y off ℓ ℓ'
      ⟨hKZ ρ _ ℓ h₁.1, h₁.2⟩ ⟨hKZ ρ _ ℓ' h₂.1, h₂.2⟩)
    hcovL hcovF
    (fun c _ ρ y off _ _ hE ℓ ℓ' h₁ h₂ => D.keptAdmits_unique railT code hr hrL ws (turnCoords (XK) CUP ws)
      (D.keptWP_wordNode railT ws) hSF (decoAlg PD DT) O _ c hE ρ y off ℓ ℓ'
      ⟨hKZ ρ _ ℓ h₁.1, h₁.2⟩ ⟨hKZ ρ _ ℓ' h₂.1, h₂.2⟩)
    hcovG hcovId hcovI hbank
  have H1 := ProbeHypsL.toRouteDecoSplitK (HP := H0) (stripL := D.stripL) (stripOf := D.stripOf)
    (Q := fun c σ => Q₀ c σ ∧ StripRefAt ws PD (fun x => un (DT.lo x)) D.stripL D.stripOf c σ) (TL) (RD) hreaders un
    hun act PD DT (D.turnKR railT)
    (fun c hc htie _ _ hE => D.wordCoordsLe_turnKR railT ws c hc htie hE) (fun x => un (DT.lo x))
    (stripRefAt_hQs ws PD (fun x => un (DT.lo x)) D.stripL D.stripOf Q₀)
    (stripRefAt_hQd ws PD (fun x => un (DT.lo x)) D.stripL D.stripOf Q₀)
    (hQl_of_stripVal PD DT un hun ws (XK) D.stripL D.stripOf D.far D.dualL D.good D.gateLaws.far_good hdual
      (fun l s₀ t W e' hl he hW => (D.hportX_route railT l _ _ e' W hl he hW).2)
      (fun c σ => Q₀ c σ ∧ StripRefAt ws PD (fun x => un (DT.lo x)) D.stripL D.stripOf c σ)
      (fun _ _ _ _ hl hq => hq.2 hl))
    hS hcons couponLetters D.LegOK D.hport_route (D.hX_route railT) (D.hportX_route railT) (D.keptWP_lt railT ws)
    (fun l s₀ t e' he => D.keptWP_table railT ws l s₀ t e' he)
    (fun a Q' => readSlots_of_forcedBy _ (D.gateForced a Q')) hinP houtP htopK hact1
  have H2 := H1.toKeyedAtTP (stripOf := D.stripOf) (np₁ := nextCapL D.nextPort (D.keyK railT))
    (KQ := D.keyK railT)
    (fun l s t σ hl hQ => by
      obtain ⟨j, j', b, b', g, g', hσ, hW⟩ := stripRefAt_hQs ws PD (fun x => un (DT.lo x)) D.stripL D.stripOf Q₀
        l s t σ hl hQ
      exact ⟨j, j', b, b', g, g', Or.inr hσ, hW⟩) hK₀
    (fun W Q' => D.LegOK W Q' ∧ Q'.length ≤ D.keyK railT)
    (by
      rintro a W Q' ⟨hl, hQ⟩
      have h := D.hport_route a W Q' hl
      have hn : (D.nextPort a Q').length ≤ D.keyK railT := by rw [h.2]; exact hQ
      have e₁ := nextCapL_of_le D.nextPort hQ hn
      rw [e₁]
      exact ⟨rfl, h.1, hn⟩)
    (by
      intro l s₀ t W e₀ hl he hW
      have h := D.hportX_route railT l _ _ e₀ W hl he hW
      exact ⟨h, (D.K_leg _ h.1).trans (le_max_left _ _)⟩)
  rw [inPC_congr ws (TL) (X := XT) (X' := XK) rfl, outPC_congr ws (TL) (X := XT) (X' := XK) rfl]
  exact H2

end RouteIslandC

end Route

end SymPlGH.Record.Direct
