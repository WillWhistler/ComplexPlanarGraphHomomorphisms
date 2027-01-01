module

public import SymPlGH.Even.Direct.Route.RouteTermSegFacts

/-!
# The facts of the word nodes of the walk of a text from the facts of its term segment

The proof of Lemma 14.36, with Lemma 14.37, at the typed datum (Lemma 14.24).

At a nonempty domain every word node of the term segment has its facts, with combining reader layers of its input and
output terms (`RouteTermSegFacts.nodes`): `routeTermNodes_reads_ne` at the facts `Fc` of the word nodes and the root.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen SymPlGH.Statement
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps Tok WEnvL wenvLBits WFrame wgFrBits LiftSt liftStBits colBits
  SmallToks ntok WRes wgRsBits NoDupRef)

section RoutePres

attribute [local instance] Classical.propDecidable

variable {V : Type} [Fintype V] [DecidableEq V] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)) {L : ExactFieldPresentation} (f : ℂ → L.K)
  (conj : L.K →+* L.K) (s : Letter → Equiv.Perm V) (laws : (C.datum f conj).Laws) {q : ℕ}
  (C₀ : EvenDatumCore K' e names dimOf)
  (A : Equiv.Perm V → Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K)
  (act : Equiv.Perm V → (C.datum f conj).Perms → (C.datum f conj).Perms)
  (readers : Fin (C₀.datum f conj).letters → ℕ)
  (hreaders : ∀ l a, (C.datum f conj).readerCount ((routeLiftedU C f conj s C₀).lo l a) = readers a)
  (hq : (C.datum f conj).slotWidth ≤ q) {d : ℕ} (code : (C.datum f conj).Perms ↪ Fin d)
  (hrd : ∀ a, (C.datum f conj).readerCount a ≤ d) (hrL : ∀ a, readers a ≤ d)
  (M : MoritaLines (C.datum f conj) laws)
  (τ : Equiv.Perm V → Equiv.Perm (Σ t, Fin ((C.datum f conj).slots t)))
  (X : CompressedExpansion (C₀.datum f conj).signature) (Asel : SymPlGH.Evaluation.Odd.Record.SelAlg (C.datum f conj))
  (Φ : Finset (C.datum f conj).sorts) (words : List GroupWordNode) (op : Fin q → Fin q → Fin q → Fin q)
  (hop : TwistOperation ((C.datum f conj).sortFrame hq Φ) op)
  (couponOutL : Equiv.Perm V → Fin (C₀.datum f conj).signature.coupons → (C.datum f conj).Perms → TSel readers →
    TSel readers)
  (carries : Fin (C₀.datum f conj).signature.coupons → Bool) (island : CExpr (C₀.datum f conj).signature → Bool)
  {Context : Type} (arity : Context → ℕ)
  (RW : Context → RouteWalkAt C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop
    couponOutL carries island)
  (harity : ∀ x, arity x = ∑ j, LiftedLetters.textWidth (routeLiftedU C f conj s C₀) laws hq (RW x).e₀
    (CExpr.selectOf X (RW x).ws (RW x).hE) j)

set_option hygiene false in
/-- The cast of a context. -/
local notation "𝕔" x => routeCast C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop
  couponOutL carries island arity RW harity x
set_option hygiene false in
/-- The selection algebras at the cast tuples of a context. -/
local notation "𝔸" x => routeAL C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop
  couponOutL carries island arity RW harity x
set_option hygiene false in
/-- The output handles at the cast tuples of a context. -/
local notation "ℍ" x => routeHoutL C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop
  couponOutL carries island arity RW harity x
set_option hygiene false in
/-- The domain at the cast tuples of a context. -/
local notation "𝔇" x => RouteD C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop
  couponOutL carries island arity RW harity x
set_option hygiene false in
/-- The root at the cast tuples of a context. -/
local notation "ℝ" x => routeWalkRoot C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op
  hop couponOutL carries island arity RW harity x

variable {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {lawsT : (C.datum f conj).Laws}
  {MT : MoritaLines (C.datum f conj) lawsT} {hsizeT : ∀ b, 0 < MT.size b} (Tb : EvenTables MT hsizeT Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (un : Fin (C.datum f conj).letters → Fin (C₀.datum f conj).letters)
  (hun : ∀ x, (C.datum f conj).readerCount x = readers (un x))
  (leafRP leafOP : Program (WEnvL Tb Gl (C₀.datum f conj) (Equiv.Perm V) d ×
      WFrame (LiftSt (Equiv.Perm V) (C.datum f conj).Perms)
        (List (Tok (C.datum f conj) × (Equiv.Perm V × Equiv.Perm V))))
    (WRes (Fin MT.blocks → Tb.Entry) (List (Tok (C.datum f conj) × (Equiv.Perm V × Equiv.Perm V))))
    (prodBitEncoding (wenvLBits Tb LB Gl (C₀.datum f conj) (Equiv.Perm V) d)
      (wgFrBits (liftStBits (C.datum f conj) (Equiv.Perm V)) (aToksBits (C.datum f conj) (Equiv.Perm V))))
    (wgRsBits (aToksBits (C.datum f conj) (Equiv.Perm V)) Tb LB))
  (islandColP : Program (WEnvL Tb Gl (C₀.datum f conj) (Equiv.Perm V) d ×
      (WFrame (LiftSt (Equiv.Perm V) (C.datum f conj).Perms)
        (List (Tok (C.datum f conj) × (Equiv.Perm V × Equiv.Perm V))) ×
      List (Tok (C.datum f conj) × (Equiv.Perm V × Equiv.Perm V)))) (Fin MT.blocks → Tb.Entry)
    (prodBitEncoding (wenvLBits Tb LB Gl (C₀.datum f conj) (Equiv.Perm V) d)
      (prodBitEncoding (wgFrBits (liftStBits (C.datum f conj) (Equiv.Perm V))
        (aToksBits (C.datum f conj) (Equiv.Perm V))) (aToksBits (C.datum f conj) (Equiv.Perm V)))) (colBits Tb LB))
  (islandTokProgram : Program (List CToken) Bool (listBitEncoding ctokenBits) BB) (bits : BitEncoding Context)
  (envInP : Program (Context × List (Fin d))
    (((CExpr (C₀.datum f conj).signature × DecoProgram) × List (Fin d)) × EvenProg.TDBase Tb Gl)
    (prodBitEncoding bits (listBitEncoding (finBitEncoding d)))
    (EvenProg.envLInBits Tb LB Gl (R₀ := C₀.datum f conj) (d := d)))
  (letterP : Program (ℕ × Bool) ℕ PB NB) (letter_run : ∀ x, letterP.run x = (X.letterOf x).val) {d₀ : ℕ}
  (code₀ : (C₀.datum f conj).Perms ↪ Fin d₀) (Cw ew : ℕ)

variable (hunlo : ∀ l a, un ((routeLiftedU C f conj s C₀).lo l a) = a)
  (hS : (routeLiftedU C f conj s C₀).ActsOnSorts readers hreaders act)

set_option hygiene false in
/-- The selection algebras of the walk of the text at a context are those of the walk at the typed datum. -/
local notation "𝕙" x => funext (RouteLegTD.hAL (TD x))

variable (tl : Letter → Equiv.Perm V → Letter) (loT : Letter → Fin (C.datum f conj).letters)
  (hcount : ∀ a, (C₀.datum f conj).readerCount (un a) = (C.datum f conj).readerCount a)
  (hτ : SlotTwist (routeLiftedU C f conj s C₀) A act readers hreaders τ)
  (st : Context → ℕ × ℕ → Equiv.Perm V × Fin (C₀.datum f conj).letters) (tw : Context → ℕ → Equiv.Perm V)
  (Γ : Context → Subgroup ((C.datum f conj).Perms ⋊[actHom hτ.act hτ.mul] Equiv.Perm V))
  (hop' : TwistOperation ((C.datum f conj).sortFrame hq Finset.univ) op)
  (pv : (x : Context) → RouteTuples C f conj s laws C₀ hq X (RW x).ws (RW x).hE → ℕ →
    (C.datum f conj).Perms ⋊[actHom hτ.act hτ.mul] Equiv.Perm V)
  (hlo : ∀ y l, loT (tl y l) = (routeLiftedU C f conj s C₀).lo l (X.letterOf y))
  (hdual : ∀ y l, tl (dualLetter y) ((routeLiftedU C f conj s C₀).σ (X.letterOf y) * l) = dualLetter (tl y l))
  (hmate : ∀ y, (routeLiftedU C f conj s C₀).σ (X.letterOf (dualLetter y)) =
    ((routeLiftedU C f conj s C₀).σ (X.letterOf y))⁻¹)
  (hinj : Function.Injective ((C.datum f conj).sortFrame hq Finset.univ).label)


variable (TD : ∀ x, RouteLegTD C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop
    couponOutL carries island RW Tb LB Gl un hun leafRP leafOP islandColP islandTokProgram bits envInP letterP letter_run
    code₀ Cw ew hunlo hS hτ x)
  (htl : ∀ x, (TD x).tl = tl) (hloT : ∀ x, (TD x).loT = loT)
  (hvals : ∀ x z, (TD x).vals z = fun h => (pv x z h).left)

set_option hygiene false in
/-- The typed terms of the walk of the text at a context. -/
local notation "𝒯" x => routeTermAlg C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop
  couponOutL carries island arity RW harity Tb LB Gl un hun leafRP leafOP islandColP islandTokProgram bits envInP letterP
  letter_run code₀ Cw ew hunlo hS tl loT hcount hτ st tw Γ hop' pv hlo hdual hmate hinj TD x

set_option hygiene false in
/-- The selection algebras of the walk of the text at the cast tuples are those of the typed terms. -/
local notation "𝕒" x => routeAL_termAlg C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op
  hop couponOutL carries island arity RW harity Tb LB Gl un hun leafRP leafOP islandColP islandTokProgram bits envInP letterP
  letter_run code₀ Cw ew hunlo hS tl loT hcount hτ st tw Γ hop' pv hlo hdual hmate hinj TD htl hloT hvals x

set_option hygiene false in
/-- The representation of the selected words at the cast tuples. -/
local notation "𝔸𝕋" x:max z:max => ((𝒯 x)).A z

set_option hygiene false in
/-- The root of the walk of the text read at the typed terms. -/
local notation "ℝ𝕋" x:max => (ℝ x).recastAL (𝕒 x)

set_option hygiene false in
/-- The typed program of a context. -/
local notation "ℙ𝕋" x:max => typedDecoProgram (routeLiftedU C f conj s C₀) X.letterOf tl (TD x).P₀

set_option hygiene false in
/-- The typed reading of a cast tuple. -/
local notation "𝔻𝕋" x:max a:max => tdReading ((TD x).D₀ ((𝕔 x) a)) loT un hcount (fun h => (pv x ((𝕔 x) a) h).left)
  (TD x).P₀ act (TD x).κ

set_option hygiene false in
/-- The references of the typed reading of a cast tuple have the typed words of their untyped words. -/
local notation "ℍℂ" x:max a:max => refCons_typed (routeLiftedU C f conj s C₀) un X.letterOf tl (TD x).P₀ (𝔻𝕋 x a)
  hmate hdual (tdReading_lo_typed X.letterOf tl loT (TD x).P₀ un hcount (TD x).κ ((TD x).D₀ ((𝕔 x) a))
    (fun h => (pv x ((𝕔 x) a) h).left) hlo) hunlo

set_option hygiene false in
/-- The handle at the lifts of the nodes at the oracles of a cast tuple, retyped at its output. -/
local notation "𝕋ℍ" x:max => fun a₁ c₁ y₁ o₁ ρ₁ σ₁ => rtR (routeLiftedU C f conj s C₀) readers hreaders un hun
  act (ℙ𝕋 x) (𝔻𝕋 x a₁) hunlo hS (ℍℂ x a₁) X.letterOf (TD x).P₀ ρ₁ (tdHoutLR (routeLiftedU C f conj s C₀) readers
  hreaders un hun act (ℙ𝕋 x) (𝔻𝕋 x a₁) hunlo hS (ℍℂ x a₁) I lo₀ table₀ (RW x).ws couponOut cl tr trLabel hrd couponOutL
  code X.letterOf (TD x).P₀ (laws := lawsH) stripL (Or x a₁) (Ir x a₁) c₁ y₁ o₁ ρ₁ σ₁)

set_option hygiene false in
/-- The invariant generated by the conditions at the leaves at four cast tuples. -/
local notation "𝕁" x:max zs:max => walkJ (RW x).outP (fun ρ₁ c₁ y₁ o₁ => LeafObl4 X.letterOf tl loT hτ (st x) (tw x)
  (TD x).P₀ (Γ x) hq hop' (fun w => pv x ((𝕔 x) (zs w))) (fun w => (TD x).D₀ ((𝕔 x) (zs w))) un hcount (TD x).κ hun hlo
  hdual hmate hunlo hS I lo₀ table₀ (RW x).ws couponOut cl tr trLabel hrd couponOutL code stripL (RW x).outP (X := X)
  (laws := lawsH) (fun w => Or x (zs w)) (fun w => Ir x (zs w)) ρ₁ c₁ y₁ o₁)

variable (hpos : ∀ a, 0 < readers a)

variable (yP : Program (Context × List (Fin q)) (Context × List (Fin d))
    (prodBitEncoding bits (listBitEncoding (finBitEncoding q)))
    (prodBitEncoding bits (listBitEncoding (finBitEncoding d))))
  (hyP : ∀ x a, (𝔇 x) a → yP.run (x, List.ofFn a) = (x, List.ofFn ((RW x).cz ((𝕔 x) a))))
  (tabP : Program Context (List (Equiv.Perm V × Equiv.Perm V)) bits (liftTableBits (Equiv.Perm V)))
  (htabP : ∀ x, tabP.run x = wordPermTable (routeLiftedU C f conj s C₀) X (RW x).ws)

set_option hygiene false in
/-- The program of the data of a word node at the walk at the typed datum. -/
local notation "𝕍" => termVisP Tb LB Gl (C₀.datum f conj) (Equiv.Perm V) d (routeLiftedU C f conj s C₀) readers hreaders
  un hun act leafRP leafOP islandColP islandTokProgram carries bits envInP X letterP letter_run code code₀ (moveRtProgram
    (routeLiftedU C f conj s C₀) readers hreaders un hun act) yP Cw ew


variable {r : ℕ} (dflt : Fin r)

variable (lensP : Program Context (List ℕ) bits (listBitEncoding NB))
  (rangeTP : Program Context (List ℕ) bits (listBitEncoding NB))
  (wordP : Program (Context × ℕ) Bool (prodBitEncoding bits NB) BB)
  (z0P : Program Context (List (Fin q)) bits (listBitEncoding (finBitEncoding q)))
  (slotVal : (Σ a : Fin (C.datum f conj).letters, Fin ((C.datum f conj).readerCount a)) → Fin r)
  (memLabProgram : Program (Context × (((ℕ × Bool) × (Equiv.Perm V)) × ((C.datum f conj).Perms × (Equiv.Perm V)))) (Fin r)
    (prodBitEncoding bits (memDataBits (C.datum f conj) (Equiv.Perm V))) (finBitEncoding r))

variable (htab : ∀ x z, TabReads (routeLiftedU C f conj s C₀) un (typedDecoProgram (routeLiftedU C f conj s C₀)
    X.letterOf tl (TD x).P₀)
    (tdReading ((TD x).D₀ ((𝕔 x) z)) loT un hcount (fun h => (pv x ((𝕔 x) z) h).left) (TD x).P₀ act (TD x).κ) (tabP.run
        x))
  (hlens : ∀ x a, (lensP.run x).getD a 0 = (typedDecoProgram (routeLiftedU C f conj s C₀) X.letterOf tl (TD x).P₀).len
      a)
  (hr : ∀ x, rangeTP.run x = List.range (rangeTP.run x).length)
  (z₀ : (x : Context) → Fin (arity x) → Fin q) (hz0 : ∀ x, z0P.run x = List.ofFn (z₀ x))
  (hD0 : ∀ x z, (𝔇 x) z → (𝔇 x) (z₀ x))

variable (pairVal : (C.datum f conj).Perms ⋊[actHom hτ.act hτ.mul] (Equiv.Perm V) → Fin r) (gs : List ((C.datum f
    conj).Perms ⋊[actHom hτ.act hτ.mul] (Equiv.Perm V)))
  (W K FL RS : LabelSegment bits q r arity)
  (hmemP : ∀ x d, memLabProgram.run (x, d) = memLabOf X.letterOf tl loT hτ (st x) (tw x) (TD x).P₀ (Γ x) gs pairVal d)

variable {lawsV : (C.datum f conj).Laws} {MV : MoritaLines (C.datum f conj) lawsV}
  (hlineE : ∀ x p, p < (rangeTP.run x).length → wordP.run (x, p) = true → ∀ nd : TermNodeData arity x,
    TermNodeFacts X.letterOf tl loT hτ un hcount hun arity st tw (fun x => (TD x).P₀) Γ hq hop' (fun x a => pv x ((𝕔 x)
        a)) (fun x a => (TD x).D₀ ((𝕔 x) a)) (fun x => (TD x).κ) (fun x => 𝔇 x) 𝕍 tabP x p nd →
      ∀ a ∈ nd.E.1 ++ nd.E.2.1, ∀ l, MV.isLine ((routeLiftedU C f conj s C₀).lo l a))

variable (hgs : ∀ g, g ∈ gs) (hslot : Function.Injective slotVal) (hpair : Function.Injective pairVal)
  (hrc : ∀ a, 0 < (C.datum f conj).readerCount a)

set_option quotPrecheck false in
/-- The segment of the terms. -/
local notation "TS" => termSegment (routeLiftedU C f conj s C₀) readers hreaders un hun slotVal arity rangeTP wordP 𝕍
    z0P tabP lensP
    memLabProgram
  (gs.map pairVal) dflt

set_option quotPrecheck false in
/-- The segments after the island cores. -/
local notation "FS" => FL.append ((TS).append RS)


variable (hwordP : ∀ x, (∃ z, (𝔇 x) z) → ∀ p, wordP.run (x, p) = (tdWordTokP Tb LB Gl (C₀.datum f conj) (Equiv.Perm V) d
    (routeLiftedU C f conj s C₀) readers hreaders un hun act leafRP leafOP islandColP islandTokProgram carries bits envInP X
    letterP letter_run code code₀ (moveRtProgram (routeLiftedU C f conj s C₀) readers hreaders un hun act) Cw ew).run ((x,
      List.ofFn ((RW x).cz ((𝕔 x) (z₀ x)))), p))



set_option quotPrecheck false in
/-- The entries of the terms of the word nodes. -/
local notation "ES" x:max => termEntries (fun x => (rangeTP.run x).length) (fun x p => wordP.run (x, p))
  (fun x p => termPbAt (routeLiftedU C f conj s C₀) un 𝕍 tabP lensP x (z0P.run x) p)
  (fun x => (kTermProgram arity W K FL).run x) x

set_option quotPrecheck false in
/-- The word of an entry at a tuple. -/
local notation "TW" x:max => termWordOf (ES x) (ℙ𝕋 x) (fun z => 𝔻𝕋 x z) (fun g => g.left)
  (slotOfLab slotVal hrc (labelsLab W K (FS) x) (labelsRds W K (FS) x))

include hyP htabP hpos hD0 hrc hwordP in
/-- **The word nodes of the term segment have their facts with combining reader layers** (proof of
Lemma 14.36; Lemmas 14.24 and 14.37): at an input whose domain has a point, every word token read by
`wordP` has a node with its facts
(`TermNodeFacts`) whose input and output terms combine their reader layers on the domain (`ReadsCombine`);
`routeTermNodes_reads_ne` at the facts `Fc` of the word nodes and of the root. -/
theorem RouteTermSegFacts.nodes (Fc : RouteTermSegFacts (C := C) (f := f) (conj := conj) (s := s) (laws := laws) (C₀
      := C₀) (A := A) (act := act) (readers := readers) (hreaders := hreaders) (hq := hq) (code := code) (hrd := hrd)
      (hrL := hrL) (M := M) (τ := τ) (X := X) (Asel := Asel) (Φ := Φ) (words := words) (op := op) (hop := hop)
      (couponOutL := couponOutL) (carries := carries) (island := island) (arity := arity) (RW := RW) (harity := harity)
      (Tb := Tb) (LB := LB) (Gl := Gl) (un := un) (hun := hun) (leafRP := leafRP) (leafOP := leafOP) (islandColP :=
      islandColP) (islandTokProgram := islandTokProgram) (bits := bits) (envInP := envInP) (letterP := letterP) (letter_run :=
      letter_run) (code₀ := code₀) (Cw := Cw) (ew := ew) (hunlo := hunlo) (hS := hS) (tl := tl) (loT := loT) (hcount :=
      hcount) (hτ := hτ) (st := st) (tw := tw) (Γ := Γ) (hop' := hop') (pv := pv) (hlo := hlo) (hdual := hdual) (hmate
      := hmate) (TD := TD) (htl := htl) (hloT := hloT) (hvals := hvals) (tabP := tabP)) :
    ∀ x, (∃ z, (𝔇 x) z) → ∀ p, p < (rangeTP.run x).length → wordP.run (x, p) = true → ∃ nd : TermNodeData arity x,
      TermNodeFacts (lo := X.letterOf) (tl := tl) (loT := loT) (hτ := hτ) (untyped := un) (hcount := hcount)
        (hun := hun) (arity := arity) (st := st) (tw := tw) (P := fun x => (TD x).P₀) (Γ := Γ) (hq := hq) (hop := hop')
        (pv := fun x a => pv x ((𝕔 x) a)) (D₀ := fun x a => (TD x).D₀ ((𝕔 x) a)) (κ := fun x => (TD x).κ)
        (𝔻 := fun x => 𝔇 x) (visP := 𝕍) (tabP := tabP) x p nd ∧
      ReadsCombine (routeLiftedU C f conj s C₀) Fc.S hreaders hpos hq op (𝔇 x) (fun z => untypeSel readers un hun
          (DecoSel.den (typedDecoProgram (routeLiftedU C f conj s C₀) X.letterOf tl (TD x).P₀)
            (tdReading ((TD x).D₀ ((𝕔 x) z)) loT un hcount (fun h => (pv x ((𝕔 x) z) h).left) (TD x).P₀ act (TD x).κ)
            (nd.σin z))) nd.E.1 (leftLift (routeLiftedU C f conj s C₀).σ nd.E.1 nd.ρ) ∧
        ReadsCombine (routeLiftedU C f conj s C₀) Fc.S hreaders hpos hq op (𝔇 x) (fun z => untypeSel readers un hun
          (DecoSel.den (typedDecoProgram (routeLiftedU C f conj s C₀) X.letterOf tl (TD x).P₀)
            (tdReading ((TD x).D₀ ((𝕔 x) z)) loT un hcount (fun h => (pv x ((𝕔 x) z) h).left) (TD x).P₀ act (TD x).κ)
            (nd.σout z))) nd.E.2.1 (leftLift (routeLiftedU C f conj s C₀).σ nd.E.2.1 nd.ρ) :=
  routeTermNodes_reads_ne (hsd := Fc.hsd) (hκ := Fc.hκ) (hleafU := Fc.hleafU)
      (mat := Fc.mat) (I := Fc.I) (lo₀ := Fc.lo₀) (table₀ := Fc.table₀) (couponOut := Fc.couponOut) (cl := Fc.cl) (tr :=
      Fc.tr) (trLabel := Fc.trLabel) (stripL := Fc.stripL) (lawsH := Fc.lawsH) (Or := Fc.Or) (Ir := Fc.Ir) (hO := Fc.hO)
      (couponLetters := Fc.couponLetters) (hcl := Fc.hcl) (hcU := Fc.hcU) (hc_l := Fc.hc_l) (hΓ := Fc.hΓ) (hpvr :=
      Fc.hpvr) (hpv4 := Fc.hpv4) (hJ₀ := Fc.hJ₀) (hO₀ := Fc.hO₀) (hH := Fc.hH) (hΦall := Fc.hΦall) (hτΦ := Fc.hτΦ)
      (hact1 := Fc.hact1) (S := Fc.S) (hyP := hyP) (htabP := htabP) (hpos := hpos) (hD0 := hD0) (hrc := hrc)
      (hwordP := hwordP) (rangeTP := rangeTP) (TD := TD) (htl := htl) (hloT := hloT) (hvals := hvals)
        (hinj := Fc.hinj) (yP := yP) (tabP := tabP) (wordP := wordP) (z₀ := z₀) (C := C) (f := f) (conj := conj)
          (s := s) (laws := laws) (C₀ := C₀) (A := A) (act := act)
        (readers := readers) (hreaders := hreaders) (hq := hq) (code := code) (hrd := hrd) (hrL := hrL) (M := M)
        (τ := τ) (X := X) (Asel := Asel) (Φ := Φ) (words := words) (op := op) (hop := hop) (couponOutL := couponOutL)
        (carries := carries) (island := island) (arity := arity) (RW := RW) (harity := harity) (Tb := Tb) (LB := LB)
        (Gl := Gl) (un := un) (hun := hun) (leafRP := leafRP) (leafOP := leafOP) (islandColP := islandColP)
        (islandTokProgram := islandTokProgram) (bits := bits) (envInP := envInP) (letterP := letterP) (letter_run := letter_run)
        (code₀ := code₀) (Cw := Cw) (ew := ew) (hunlo := hunlo) (hS := hS) (tl := tl) (loT := loT) (hcount := hcount)
        (hτ := hτ) (st := st) (tw := tw) (Γ := Γ) (hop' := hop') (pv := pv) (hlo := hlo) (hdual := hdual)
        (hmate := hmate)

end RoutePres

end SymPlGH.Record.Direct
