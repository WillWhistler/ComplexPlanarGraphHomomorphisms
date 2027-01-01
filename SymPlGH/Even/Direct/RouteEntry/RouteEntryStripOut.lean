module

public import SymPlGH.Even.Direct.RouteStrip.RouteStripOracleNil
public import SymPlGH.Even.Direct.TD.TDGateMid
public import SymPlGH.Even.Direct.RouteCore.Notation

/-!
# The strip outputs of the island cores of the route at the conditions of the walk

Lemma 14.37, at the lifts of the letters (Section 14).

At every strip table of the expression of an entry the typed oracle over the table split by the kinds of the word
nodes is the strip value of a node of the program (`wordNodesFit_stripValOracle`). With the strip oracle of the walk,
the pair of halves reading the far and dual words of the strip word, the first half of its length, the strip value has
the length of the strip word, and the program of the strips computes the output of the typed image of the strip entry
kept on the oracle value at every selected input of the typed leg (`RouteIslandC.stripOP_run_route`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps Tok WEnvL NoDupRef)

/-! ## The strip values at the strip nodes -/

section Oracle

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (hreaders₀ : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  (P : DecoProgram)

end Oracle

/-! ## The strips of the island cores of the route at the conditions of the walk -/

section Route

variable {V : Type} [Fintype V] [DecidableEq V] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ} {L : ExactFieldPresentation} [StarRing L.K]
  {C : EvenDatumCore K' e names dimOf} {TD : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)}
  {f : ℂ → L.K} {conj : L.K →+* L.K} {s : Letter → Equiv.Perm V} {laws : (TD.datum f conj).Laws}
  {B : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K}
  {M : MoritaLines (TD.datum f conj) laws} {rail : Letter → Bool}
  {table : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo))}
  {T : ReplayTable L.K} {NT : NodeTables (C.datum f conj).signature} {states : Set MacroState}
  {Mt : MoritaLines (TD.datum f conj) laws} {hsize : ∀ b, 0 < Mt.size b} {Λ : Type} [CommGroup Λ]
  {val : Λ →* L.Kˣ} (Tb : EvenTables Mt hsize Λ val) (LB : LedgerOps Λ) (Gl : List ℕ) (d : ℕ)

namespace RouteIslandC

variable (D : RouteIslandC C TD f conj s laws B M rail table T NT states)
  (I : (routeLifted TD f conj s).CouponImage (routeMat C f conj))
  (couponOut : Fin (TD.datum f conj).signature.coupons → (TD.datum f conj).Perms → SelWord (TD.datum f conj) →
    SelWord (TD.datum f conj))
  (couponLetters : ∀ k g (su : SelWord (TD.datum f conj)), su.letters = (TD.datum f conj).signature.input k →
    (couponOut k g su).letters = (TD.datum f conj).signature.output k)
  (readers : Fin (C.datum f conj).letters → ℕ)
  (hreaders : ∀ l a, (TD.datum f conj).readerCount ((routeLifted TD f conj s).lo l a) = readers a)
  (un : Fin (TD.datum f conj).letters → Fin (C.datum f conj).letters)
  (hun : ∀ x, (TD.datum f conj).readerCount x = readers (un x))
  (hunlo : ∀ l a, un ((routeLifted TD f conj s).lo l a) = a) (KI : ℕ)

include couponLetters hunlo in
/-- **The program of the strips at a strip of the route from the conditions of the walk at the strip node**
(Lemma 14.37; the hypothesis `hstripOT` of the data of an entry at a tuple):
`stripOP_run_sel` with the oracle value read as a strip value of two nodes of the typed program at the length of the
first (`hSV`, the reading by reference; `tdOracleL_normTurns_stripVal` at the split table) and as a pair of halves
with the letters of the far and dual words of the strip word, the first half of its length (`hSO`, the strip oracle
of the walk). -/
theorem stripOP_run_route (hgm : D.GateMid I couponOut readers hreaders un hun) (hKI : D.K ≤ KI)
    (hr : ∀ a, (TD.datum f conj).readerCount a ≤ d) {PT : DecoProgram}
    {DT : DecoReading (TD.datum f conj)} {lens : List ℕ} {vals : List (TD.datum f conj).Perms} {Ks : ℕ}
    (Or : ℕ → DecoSel (TD.datum f conj) (TD.datum f conj).Perms) (en : WEnvL Tb Gl (C.datum f conj) (Equiv.Perm V) d)
    (hctx : en.2.2.1.1.1 = (PT, lens, vals)) (hfits : EvenProg.DCtx.Fits (PT, lens, vals) DT)
    (hsl : ∀ j, en.2.2.1.1.2.1.getD j EvenProg.emptySlots = EvenProg.wordSlots Ks DT (PT.word j)) (hks : 1 ≤ Ks)
    (htab : TabReads (routeLifted TD f conj s) un PT DT en.2.1.2) {ws : WordProgram} {l : ℕ} {a b : ℕ × Bool}
    (hl : D.stripL l = true)
    {e₀ : OExpr (C.datum f conj).signature ((portWordAt ws a).map C.lo) ((portWordAt ws b).map C.lo)}
    (he₀ : table l (portWordAt ws a) (portWordAt ws b) = some e₀) (hU : Expr.Untwisted (routeLifted TD f conj s).σ e₀)
    {W : List (Fin (C.datum f conj).letters)} (hW : D.stripOf l (portWordAt ws a) (portWordAt ws b) = some W)
    (t p yv off : ℕ) (hturns : EvenProg.otAt en.2.2.2.2.1 off = (Or off).tokens)
    {j j' : ℕ} {g g' : (TD.datum f conj).Perms} {bb bb' : Bool}
    (hSV : Or off = stripVal (PT.len j) j g bb j' g' bb') (ρ t' : Equiv.Perm V)
    (hSO : ∃ x z, Or off = .cat x z ∧ SelWord.letters (DecoSel.den PT DT (.cat x z)) =
      ((routeLifted TD f conj s).word W ρ).map D.tdFar ++ (((routeLifted TD f conj s).word W ρ).map D.tdDual).reverse ∧
      DecoSel.len PT x = W.length)
    {ℓ : Expr.Labels (TD.datum f conj).Perms (TD.datum f conj).readerCount (LiftedLetters.typedImage I ρ e₀ hU)}
    (hℓ : slotLabels (laws := laws) (LiftedLetters.typedImage I ρ e₀ hU) (selTurns hr (DecoSel.den PT DT (Or off))) =
      some ℓ)
    (σ : DecoSel (TD.datum f conj) (TD.datum f conj).Perms) (hσ : NoDupRef σ)
    (hin : SelWord.letters (DecoSel.den PT DT σ) =
      (routeLifted TD f conj s).word ((portWordAt ws a).map C.lo) ρ) :
    (stripOP (R₀ := C.datum f conj) Tb LB Gl d (routeLifted TD f conj s) readers hreaders un hun KI).run
        (en, (t, p, yv, off, (ρ, 1, t'), encTyped (routeLifted TD f conj s) un en.2.1.2 σ)) =
      encTyped (routeLifted TD f conj s) un en.2.1.2 (kfOutST (R₀ := C.datum f conj) laws (routeLifted TD f conj s) PT
        DT I C.lo table couponOut l (portWordAt ws a) (portWordAt ws b) ρ (selTurns hr (DecoSel.den PT DT (Or off)))
        (Or off) σ) := by
  obtain ⟨x, z, hxz, hlet, hlx⟩ := hSO
  have htot : DecoSel.len PT x + DecoSel.len PT z = W.length + W.length := by
    have h := congrArg List.length hlet
    simp only [SelWord.letters, List.length_map, List.length_append, List.length_reverse] at h
    rw [← DecoSel.len_eq PT DT] at h
    have hw : ((routeLifted TD f conj s).word W ρ).length = W.length := LiftedLetters.length_word _ _ _
    rw [hw] at h
    exact h
  rw [hSV] at hxz
  have hjj : PT.len j = W.length ∧ PT.len j' = W.length := by
    by_cases h0 : PT.len j = 0
    · simp only [stripVal, h0, ↓reduceIte, DecoSel.cat.injEq] at hxz
      rw [← hxz.1, ← hxz.2] at htot
      rw [← hxz.1] at hlx
      have hW0 : W.length = 0 := hlx.symm
      have h' : PT.len j + (PT.len j' + 0) = W.length + W.length := by
        have := htot
        simp only [DecoSel.len, List.length_nil, zero_add] at this ⊢
        omega
      constructor <;> omega
    · simp only [stripVal, h0, ↓reduceIte, DecoSel.cat.injEq] at hxz
      rw [← hxz.1, ← hxz.2] at htot
      rw [← hxz.1] at hlx
      have h1 : PT.len j = W.length := by
        have := hlx
        simp only [DecoSel.len, List.length_nil, add_zero] at this
        exact this
      have h' : PT.len j + PT.len j' = W.length + W.length := by
        have := htot
        simp only [DecoSel.len, List.length_nil, add_zero] at this
        exact this
      exact ⟨h1, by omega⟩
  have hSW : Or off = stripVal W.length j g bb j' g' bb' := by rw [hSV, hjj.1]
  refine D.stripOP_run_sel Tb LB Gl d I couponOut couponLetters readers hreaders un hun hunlo KI hgm hKI hr Or en hctx
    hfits hsl hks htab hl he₀ hU hW t p yv off hturns hSW hjj.1 hjj.2 ρ t'
    (by rw [hSV]; exact hxz ▸ hlet) hℓ σ hσ hin

end RouteIslandC

end Route

/-! ## At the data of the island cores of the route -/

section RouteData

open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]


open scoped Notation.TDX
set_option hygiene false in
local notation "fX" => rangeSection (routeLetters X).K
set_option hygiene false in
local notation "cX" => starRingEnd (routeLetters X).K.K
set_option hygiene false in
local notation "CX" => routeDatumAt X (routeTyping X)
set_option hygiene false in
local notation "sX" => tablePerm D DL DR C X.fixed X.finite

variable
  {laws : ((routeTD X (routeTyping X)).datum (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K)).Laws}
  {B : Equiv.Perm (ClassVariant D DL DR C) →
    Matrix ((routeTD X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).Reg ((routeTD X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).Reg (routeLetters X).K.K}
  (hB1 : B 1 = 1)
  (M : MoritaLines ((routeTD X (routeTyping X)).datum (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K)) laws)
  (hlineOld : ∀ l (a : Fin (2 * (routeKeyData X (routeTyping X)).names.length)),
    coreGood (routeTable X (routeTyping X)) a →
      lineTest M ((routeLifted (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K) (tablePerm D DL DR C X.fixed X.finite)).lo l a) = true)
  {ι : Type} (final : ι → MacroState) {decoder : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ}
  {rail : Letter → Bool} {tl : ℕ}
  (hwf : ∀ x, ∀ v ∈ (final x).1.2.2, ∀ r, v.1 = .inr r → r.Within (final x).1.1.length)
  (typed : ∀ x, (final x).RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
  (shapes : ∀ x, RouteOwnerShapes (routeTable X (routeTyping X))
    ((routeTableInputs X).tableFoldedExtraction X.fixed X.finite (route_fd X) (routeTyping X) rfl)
    (routeTableSide X).NT.listOne decoder tsrc rail tl (final x))
  (I : (routeLifted (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K) (tablePerm D DL DR C X.fixed X.finite)).CouponImage
      (routeMat (routeDatumAt X (routeTyping X)) (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K)))
  (readers : Fin (2 * (routeKeyData X (routeTyping X)).names.length) → ℕ)
  (hreaders : ∀ l a, ((routeTD X (routeTyping X)).datum (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K)).readerCount ((routeLifted (routeTD X (routeTyping X))
      (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
        (tablePerm D DL DR C X.fixed X.finite)).lo l a) = readers a)
  (un : Fin (2 * (typedNames (ClassVariant D DL DR C) (routeKeyData X (routeTyping X)).names).length) →
    Fin (2 * (routeKeyData X (routeTyping X)).names.length))
  (hun : ∀ x, ((routeTD X (routeTyping X)).datum (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K)).readerCount x = readers (un x))
  (hpos : ∀ a, 0 < ((routeTD X (routeTyping X)).datum (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K)).readerCount a)
  (hunlo : ∀ l a, un ((routeLifted (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K) (tablePerm D DL DR C X.fixed X.finite)).lo l a) = a)
  {Mt : MoritaLines ((TDX).datum fX cX) laws} {hsize : ∀ b, 0 < Mt.size b} {Λ : Type} [CommGroup Λ]
  {val : Λ →* (routeLetters X).K.Kˣ} (Tb : EvenTables Mt hsize Λ val) (LB : LedgerOps Λ) (Gl : List ℕ) (d : ℕ)
  (KI : ℕ)

set_option hygiene false in
local notation "DX" => routeIslandCReplayOld X hB1 M hlineOld final hwf typed shapes

include hunlo in
/-- **The program of the strips at a strip of the island cores of the route** (Lemma 14.37; the hypothesis
`hstripOT` of the data of an entry at a tuple): `RouteIslandC.stripOP_run_route` at the
data of the island cores of the route and the coupon outputs by kind, under their gate law
(`routeIslandCReplayOld_gateMid`). -/
theorem routeStripOP_run (hKI : (DX).K ≤ KI)
    (hr : ∀ a, ((TDX).datum fX cX).readerCount a ≤ d) {PT : DecoProgram}
    {DT : DecoReading ((TDX).datum fX cX)} {lens : List ℕ} {vals : List ((TDX).datum fX cX).Perms} {Ks : ℕ}
    (Or : ℕ → DecoSel ((TDX).datum fX cX) ((TDX).datum fX cX).Perms)
    (en : WEnvL Tb Gl ((CX).datum fX cX) (Equiv.Perm (ClassVariant D DL DR C)) d)
    (hctx : en.2.2.1.1.1 = (PT, lens, vals)) (hfits : EvenProg.DCtx.Fits (PT, lens, vals) DT)
    (hsl : ∀ j, en.2.2.1.1.2.1.getD j EvenProg.emptySlots = EvenProg.wordSlots Ks DT (PT.word j)) (hks : 1 ≤ Ks)
    (htab : TabReads (routeLifted (TDX) fX cX sX) un PT DT en.2.1.2) {ws : WordProgram} {l : ℕ} {a b : ℕ × Bool}
    (hl : (DX).stripL l = true)
    {e₀ : OExpr ((CX).datum fX cX).signature ((portWordAt ws a).map (CX).lo) ((portWordAt ws b).map (CX).lo)}
    (he₀ : (routeTableSide X).table l (portWordAt ws a) (portWordAt ws b) = some e₀)
    (hU : Expr.Untwisted (routeLifted (TDX) fX cX sX).σ e₀)
    {W : List (Fin ((CX).datum fX cX).letters)} (hW : (DX).stripOf l (portWordAt ws a) (portWordAt ws b) = some W)
    (t p yv off : ℕ) (hturns : EvenProg.otAt en.2.2.2.2.1 off = (Or off).tokens)
    {j j' : ℕ} {g g' : ((TDX).datum fX cX).Perms} {bb bb' : Bool}
    (hSV : Or off = stripVal (PT.len j) j g bb j' g' bb') (ρ t' : Equiv.Perm (ClassVariant D DL DR C))
    (hSO : ∃ x z, Or off = .cat x z ∧ SelWord.letters (DecoSel.den PT DT (.cat x z)) =
      ((routeLifted (TDX) fX cX sX).word W ρ).map (DX).tdFar ++
        (((routeLifted (TDX) fX cX sX).word W ρ).map (DX).tdDual).reverse ∧ DecoSel.len PT x = W.length)
    {ℓ : Expr.Labels ((TDX).datum fX cX).Perms ((TDX).datum fX cX).readerCount (LiftedLetters.typedImage I ρ e₀ hU)}
    (hℓ : slotLabels (laws := laws) (LiftedLetters.typedImage I ρ e₀ hU) (selTurns hr (DecoSel.den PT DT (Or off))) =
      some ℓ)
    (σ : DecoSel ((TDX).datum fX cX) ((TDX).datum fX cX).Perms) (hσ : NoDupRef σ)
    (hin : SelWord.letters (DecoSel.den PT DT σ) =
      (routeLifted (TDX) fX cX sX).word ((portWordAt ws a).map (CX).lo) ρ) :
    (stripOP (R₀ := (CX).datum fX cX) Tb LB Gl d (routeLifted (TDX) fX cX sX) readers hreaders un hun KI).run
        (en, (t, p, yv, off, (ρ, 1, t'), encTyped (routeLifted (TDX) fX cX sX) un en.2.1.2 σ)) =
      encTyped (routeLifted (TDX) fX cX sX) un en.2.1.2 (kfOutST (R₀ := (CX).datum fX cX) laws
        (routeLifted (TDX) fX cX sX) PT DT I (CX).lo (routeTableSide X).table (kindCouponOut ((TDX).datum fX cX) hpos) l
        (portWordAt ws a) (portWordAt ws b) ρ (selTurns hr (DecoSel.den PT DT (Or off))) (Or off) σ) :=
  (DX).stripOP_run_route Tb LB Gl d I (kindCouponOut ((TDX).datum fX cX) hpos)
    (fun _ _ su h => letters_kindOutSel _ hpos _ _ su h) readers hreaders un hun hunlo KI
    (routeIslandCReplayOld_gateMid X hB1 M hlineOld final hwf typed shapes I readers hreaders un hun hpos hunlo) hKI
    hr Or en hctx hfits hsl hks htab hl he₀ hU hW t p yv off hturns hSV ρ t' hSO hℓ σ hσ hin

end RouteData

end SymPlGH.Record.Direct
