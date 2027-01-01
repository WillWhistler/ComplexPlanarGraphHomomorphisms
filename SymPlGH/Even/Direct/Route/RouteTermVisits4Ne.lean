module

public import SymPlGH.Even.Direct.Route.RouteTermVisits4
public import SymPlGH.Even.Direct.LabelSegmentAgree
public import SymPlGH.Even.Direct.TermSegmentProgs

/-!
# The term tables of the walk of a text of the route at the contexts with a nonempty domain

Lemma 14.36, at the typed datum, read in the labelled frame of Lemmas 14.24 and 14.37.

A domain of the fold may be empty. The word tokens are read at the codes of a reference tuple, which lies in every
nonempty domain, and only at the contexts whose domain has a point. At such a context the tables of the input and of
the output of a leaf reached from the root of the walk in the fold are those of `routeTermTab_visit_in_td` and
`routeTermTab_visit_out_td`, read on the contexts with a nonempty domain (`routeTermTab_visit_in_ne`,
`routeTermTab_visit_out_ne`): the programs are read at the underlying context and the segments of the labels are
restricted to these contexts, so the fold at a context is the fold there.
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

section Route4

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
/-- The walk at the typed datum at every context. -/
local notation "𝕋𝔇" => ∀ x, RouteLegTD C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op
  hop couponOutL carries island RW Tb LB Gl un hun leafRP leafOP islandColP islandTokProgram bits envInP letterP letter_run
  code₀ Cw ew hunlo hS hτ x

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


variable (TD : 𝕋𝔇) (htl : ∀ x, (TD x).tl = tl) (hloT : ∀ x, (TD x).loT = loT)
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
  (hsd : ∀ y, (C.datum f conj).letterSort (loT (dualLetter y)) = (C.datum f conj).letterSort (loT y))
  (hκ : ∀ x i u, TypesNode (routeLiftedU C f conj s C₀) X.letterOf (st x) (tw x) (TD x).P₀ i u →
    TypesNode (routeLiftedU C f conj s C₀) X.letterOf (st x) (tw x) (TD x).P₀ i ((TD x).κ i))
  (hleafU : ∀ x (c : CExpr (C₀.datum f conj).signature), IsLeafC c → (∀ k, c ≠ .occ k) →
    ∀ {E : Σ u v, OExpr (C₀.datum f conj).signature u v} {qs : List ℕ}, CExpr.expandVars X (RW x).ws c = some (E, qs) →
      wordPerm (routeLiftedU C f conj s C₀).σ E.1 = wordPerm (routeLiftedU C f conj s C₀).σ E.2.1)

/-! ## The term tables at the handle at the lifts of the nodes -/

variable (codesP : Program (Context × List (Fin q)) (List (Fin d))
    (prodBitEncoding bits (listBitEncoding (finBitEncoding q))) (listBitEncoding (finBitEncoding d)))
  (hyP : ∀ x a, (𝔇 x) a → (termYP codesP).run (x, List.ofFn a) = (x, List.ofFn ((RW x).cz ((𝕔 x) a))))
  (tabP : Program Context (List (Equiv.Perm V × Equiv.Perm V)) bits (liftTableBits (Equiv.Perm V)))
  (htabP : ∀ x, tabP.run x = wordPermTable (routeLiftedU C f conj s C₀) X (RW x).ws)

set_option hygiene false in
/-- The program of the data of a word node at the walk at the typed datum. -/
local notation "𝕍" => termVisP Tb LB Gl (C₀.datum f conj) (Equiv.Perm V) d (routeLiftedU C f conj s C₀) readers hreaders
  un hun act leafRP leafOP islandColP islandTokProgram carries bits envInP X letterP letter_run code code₀ (moveRtProgram
    (routeLiftedU C f conj s C₀) readers hreaders un hun act) (termYP codesP) Cw ew

set_option hygiene false in
/-- The contexts with a nonempty domain. -/
local notation "ℙr" => fun x => ∃ z, (𝔇 x) z

set_option hygiene false in
/-- The program of the data of a word node read on the contexts with a nonempty domain. -/
local notation "𝕍ʳ" => termVisP Tb LB Gl (C₀.datum f conj) (Equiv.Perm V) d (routeLiftedU C f conj s C₀) readers
  hreaders
  un hun act leafRP leafOP islandColP islandTokProgram carries (BitEncoding.restrict bits ℙr) envInP.restrictFirstInput X
    letterP letter_run code code₀ (moveRtProgram
    (routeLiftedU C f conj s C₀) readers hreaders un hun act) (termYP codesP.restrictFirstInput) Cw ew


variable {r : ℕ}

variable (lensP : Program Context (List ℕ) bits (listBitEncoding NB))
  (rangeTP : Program Context (List ℕ) bits (listBitEncoding NB))
  (wordP : Program (Context × ℕ) Bool (prodBitEncoding bits NB) BB)
  (z0P : Program Context (List (Fin q)) bits (listBitEncoding (finBitEncoding q)))
  (slotVal : (Σ a : Fin (C.datum f conj).letters, Fin ((C.datum f conj).readerCount a)) → Fin r)
  (memLabProgram : Program (Context × (((ℕ × Bool) × (Equiv.Perm V)) × ((C.datum f conj).Perms × (Equiv.Perm V)))) (Fin r)
    (prodBitEncoding bits (memDataBits (C.datum f conj) (Equiv.Perm V))) (finBitEncoding r))
  (refVals : List (Fin r)) (dflt : Fin r)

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
  (hsortE : ∀ x p, p < (rangeTP.run x).length → wordP.run (x, p) = true → ∀ nd : TermNodeData arity x,
    TermNodeFacts X.letterOf tl loT hτ un hcount hun arity st tw (fun x => (TD x).P₀) Γ hq hop' (fun x a => pv x ((𝕔 x)
        a)) (fun x a => (TD x).D₀ ((𝕔 x) a)) (fun x => (TD x).κ) (fun x => 𝔇 x) 𝕍 tabP x p nd →
      (∀ r ∈ (nd.σin (z₀ x)).refs,
          TabNodeSorts (routeLiftedU C f conj s C₀) X.letterOf (st x) (TD x).P₀ (addrNode (Equiv.Perm V) r.1)) ∧
        ∀ r ∈ (nd.σout (z₀ x)).refs,
          TabNodeSorts (routeLiftedU C f conj s C₀) X.letterOf (st x) (TD x).P₀ (addrNode (Equiv.Perm V) r.1))

variable (hgs : ∀ g, g ∈ gs) (hslot : Function.Injective slotVal) (hpair : Function.Injective pairVal)
  (hrc : ∀ a, 0 < (C.datum f conj).readerCount a)

variable (VC : WordClasses (routeLiftedU C f conj s C₀) MV) (reached : (Equiv.Perm V) → Fin MV.blocks → Prop) (ok :
    (Equiv.Perm V) → Fin MV.blocks → Bool)
  (hok : ∀ l c, ok l c = true → reached l c) (hvis : ∀ l c, reached l c → (VC.classOf l c).isSome)
  (hrep : ∀ K', ok (VC.rep K').1 (VC.rep K').2 = true) {nH nG : ℕ} (eH : (Equiv.Perm V) ≃ Fin nH)
  (eG : (C.datum f conj).Perms ⋊[actHom hτ.act hτ.mul] (Equiv.Perm V) ≃ Fin nG)
  (L0 B : Context → ℕ) (pre : Context → FoldDefs r)
  (hB : ∀ x, (fibreDefs id (labelsRds W K
      (FL.append ((termSegment (routeLiftedU C f conj s C₀) readers hreaders un hun slotVal arity rangeTP wordP 𝕍 z0P
          tabP
        lensP memLabProgram (gs.map pairVal) dflt).append RS)) x)).length ≤ B x)
  (hL0 : ∀ x, L0 x + (typedDecoProgram (routeLiftedU C f conj s C₀) X.letterOf tl (TD x).P₀).length *
      tabWidth VC nH nG ≤ B x)
  (hpre : ∀ x j (hj : j < (termDefs VC eH eG (L0 x) (B x) ok (labelsRds W K
      (FL.append ((termSegment (routeLiftedU C f conj s C₀) readers hreaders un hun slotVal arity rangeTP wordP 𝕍 z0P
          tabP
        lensP memLabProgram (gs.map pairVal) dflt).append RS)) x) gs slotVal pairVal
      (termEntries (fun x => (rangeTP.run x).length) (fun x p => wordP.run (x, p))
        (fun x p => termPbAt (routeLiftedU C f conj s C₀) un 𝕍 tabP lensP x (z0P.run x) p)
            (fun x => (kTermProgram arity W K FL).run x) x)).length),
    ∃ h' : B x + j < (pre x).length, (pre x)[B x + j] =
      (termDefs VC eH eG (L0 x) (B x) ok (labelsRds W K
        (FL.append ((termSegment (routeLiftedU C f conj s C₀) readers hreaders un hun slotVal arity rangeTP wordP 𝕍 z0P
            tabP
          lensP memLabProgram (gs.map pairVal) dflt).append RS)) x) gs slotVal pairVal
        (termEntries (fun x => (rangeTP.run x).length) (fun x p => wordP.run (x, p))
          (fun x p => termPbAt (routeLiftedU C f conj s C₀) un 𝕍 tabP lensP x (z0P.run x) p) (fun x => (kTermProgram arity W K
              FL).run x) x))[j])
  (hrel0 : ∀ x, ∀ j < (fibreDefs id (labelsRds W K
      (FL.append ((termSegment (routeLiftedU C f conj s C₀) readers hreaders un hun slotVal arity rangeTP wordP 𝕍 z0P
          tabP
        lensP memLabProgram (gs.map pairVal) dflt).append RS)) x)).length,
    FoldRel (𝔇 x) (fun _ _ => False) (labelsLab W K
      (FL.append ((termSegment (routeLiftedU C f conj s C₀) readers hreaders un hun slotVal arity rangeTP wordP 𝕍 z0P
          tabP
        lensP memLabProgram (gs.map pairVal) dflt).append RS)) x) (pre x) j =
      FoldRel (𝔇 x) (fun _ _ => False) (labelsLab W K
        (FL.append ((termSegment (routeLiftedU C f conj s C₀) readers hreaders un hun slotVal arity rangeTP wordP 𝕍 z0P
            tabP
          lensP memLabProgram (gs.map pairVal) dflt).append RS)) x)
        (fibreDefs id (labelsRds W K
          (FL.append ((termSegment (routeLiftedU C f conj s C₀) readers hreaders un hun slotVal arity rangeTP wordP 𝕍
              z0P tabP
            lensP memLabProgram (gs.map pairVal) dflt).append RS)) x)) j)
  (hrelT : ∀ x, ∀ i < (typedDecoProgram (routeLiftedU C f conj s C₀) X.letterOf tl (TD x).P₀).length, ∀ b l m c Kc,
    FoldRel (𝔇 x) (fun _ _ => False) (labelsLab W K
      (FL.append ((termSegment (routeLiftedU C f conj s C₀) readers hreaders un hun slotVal arity rangeTP wordP 𝕍 z0P
          tabP
        lensP memLabProgram (gs.map pairVal) dflt).append RS)) x) (pre x)
      (tabIdx VC eH eG (L0 x) i b l m c Kc) = fun z =>
      typedTabOk (routeLiftedU C f conj s C₀) X.letterOf (st x) (tw x) (TD x).P₀ (Γ x) reached i b l m c = true ∧
        wordTab VC (typedDecoProgram (routeLiftedU C f conj s C₀) X.letterOf tl (TD x).P₀)
          (fun z => tdReading ((TD x).D₀ ((𝕔 x) z)) loT un hcount (fun h => (pv x ((𝕔 x) z) h).left) (TD x).P₀ act (TD
              x).κ) (𝔇 x)
          (tabNodeLift (routeLiftedU C f conj s C₀).σ (fun y => un (loT y)) (typedDecoProgram (routeLiftedU C f conj s
              C₀) X.letterOf tl (TD x).P₀)) i b l m.left c Kc z)

set_option quotPrecheck false in
/-- The segment of the terms. -/
local notation "TS" => termSegment (routeLiftedU C f conj s C₀) readers hreaders un hun slotVal arity rangeTP wordP 𝕍
    z0P tabP lensP
    memLabProgram
  (gs.map pairVal) dflt

set_option quotPrecheck false in
/-- The segments after the island cores. -/
local notation "FS" => FL.append ((TS).append RS)


set_option quotPrecheck false in
/-- The segment of the terms on the contexts with a nonempty domain. -/
local notation "TSʳ" => termSegment (routeLiftedU C f conj s C₀) readers hreaders un hun slotVal
  (fun x : {x // ℙr x} => arity x.1) rangeTP.restrictInput wordP.restrictFirstInput 𝕍ʳ z0P.restrictInput
  tabP.restrictInput lensP.restrictInput memLabProgram.restrictFirstInput (gs.map pairVal) dflt

set_option quotPrecheck false in
/-- The segments after the island cores on the contexts with a nonempty domain. -/
local notation "FSʳ" => (FL.restrictCtx ℙr).append ((TSʳ).append (RS.restrictCtx ℙr))

variable (hwordP : ∀ x, (∃ z, (𝔇 x) z) → ∀ p, wordP.run (x, p) = (tdWordTokP Tb LB Gl (C₀.datum f conj) (Equiv.Perm V) d
    (routeLiftedU C f conj s C₀) readers hreaders un hun act leafRP leafOP islandColP islandTokProgram carries bits envInP X
    letterP letter_run code code₀ (moveRtProgram (routeLiftedU C f conj s C₀) readers hreaders un hun act) Cw ew).run ((x,
      List.ofFn ((RW x).cz ((𝕔 x) (z₀ x)))), p))


include TD hD0 hwordP in
/-- **The word tokens hold at the token of the root of every leaf reached from the root of the walk of the text, at a
context whose domain has a point** (Lemma 14.36): read at the codes of the reference tuple, which lies in the domain
(`hD0`), the program of the word tokens is true at the root token of every leaf reached from the root of the walk at
the typed datum (`tdWordTokP_leaf_alg`, at the frames of that walk at the reference tuple), and the leaf is reached
there on the tuples of the text (`RowVisitsAt.exists_comap`) at the selection algebras of the typed datum
(`RowVisitsAt.recastAL`). -/
theorem routeTerm_leafTok {x : Context} (hne : ∃ z, (𝔇 x) z)
    {v : RowVisit (C₀.datum f conj).signature (Equiv.Perm V) (Fin (arity x) → Fin q) (fun z => ((𝔸 x) z).Sel) d}
    {q' : ℕ} (hv : RowVisitsAt code act (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x) (ℍ x) carries island (ℝ x) v q')
    (hleaf : IsLeafC v.node) : wordP.run (x, EvenProg.rootAt q' v.node) = true := by
  obtain ⟨z₁, hz₁⟩ := hne
  have F := (TD x).frames ((𝕔 x) (z₀ x)) (hD0 x z₁ hz₁)
  obtain ⟨v₁, hv₁, rfl⟩ := RowVisitsAt.exists_comap (AL := (RW x).AL) (HoutL := (RW x).HoutL) (v₀ := (RW x).root)
    (𝕔 x) hv
  have h₂ := RowVisitsAt.recastAL (𝕙 x) (TD x).hHoutL (TD x).hinP (TD x).houtP (TD x).hws hv₁
  have hT := tdWordTokP_leaf_alg Tb LB Gl (C₀.datum f conj) (Equiv.Perm V) d
    (routeLiftedU C f conj s C₀) readers hreaders un hun act leafRP leafOP islandColP islandTokProgram carries bits envInP X
    letterP letter_run code code₀ (moveRtProgram (routeLiftedU C f conj s C₀) readers hreaders un hun act)
    (fun z => liftSelReliftTD X.letterOf (TD x).tl (TD x).loT hτ (TD x).P₀ ((TD x).D₀ z) un (TD x).hcount
      ((TD x).vals z) (TD x).κ hun hunlo (TD x).hlo (TD x).hdual (TD x).hmate hS) (fun _ σ => σ.1)
    (fun _ => rfl) F.K0 F.K1 Cw ew x _ _ _ _ F.henv F.hy F.e
    F.he ((𝕔 x) (z₀ x)) (TD x).HoutL F.HL island F.hisl F.C F.C' F.lv F.ops F.so F.hfl F.hCw F.hew F.hLW F.hJB F.hKn
    F.hact1 F.hact' F.hmv₀ F.hone ((RW x).root.recastAL (𝕙 x)) rfl (TD x).hoff₀ rfl rfl (RowVisit.recastAL_lit (𝕙 x) _
      _ ((TD x).hσ₀ _)) h₂ hleaf
  rw [hwordP x ⟨z₁, hz₁⟩]
  exact hT

include TD htl hloT hvals hpos hsd hκ hleafU in
/-- **The input of a node reached from the root of the walk of the text has the letters of its input word** at every
tuple of the domain (`routeTerm_let` at the facts of the walk at four tuples, `routeTerm_P4`, read at the walk of the
text through the selection algebras of the typed terms). -/
theorem routeTerm_letW
    {mat : ∀ k, Matrix (WordIdx (routeLiftedU C f conj s C₀).dim ((C₀.datum f conj).signature.output k))
      (WordIdx (routeLiftedU C f conj s C₀).dim ((C₀.datum f conj).signature.input k)) L.K}
    (I : (routeLiftedU C f conj s C₀).CouponImage mat) (lo₀ : Letter → Fin (C₀.datum f conj).letters)
    (table₀ : ℕ → (u v : Word) → Option (OExpr (C₀.datum f conj).signature (u.map lo₀) (v.map lo₀)))
    (couponOut : Fin (C.datum f conj).signature.coupons → (C.datum f conj).Perms → SelWord (C.datum f conj) →
      SelWord (C.datum f conj))
    (cl : ℕ → Fin (C.datum f conj).letters) (tr : Letter → ℕ → ℕ) (trLabel : ℕ) (stripL : ℕ → Bool)
    (lawsH : (C.datum f conj).Laws)
    (Or Ir : (x : Context) → (Fin (arity x) → Fin q) → ℕ → DecoSel (C.datum f conj) (C.datum f conj).Perms)
    (hO : ∀ x z off, NoDupRef (Or x z off))
    (couponLetters : ∀ ρ k g (tu : TSel readers), tu.letters = (C₀.datum f conj).signature.input k →
      (couponOutL ρ k g tu).letters = (C₀.datum f conj).signature.output k)
    (hcl : ∀ (Y : Word) (N : ℕ), (routeLiftedU C f conj s C₀).σ (un (cl (trW tr Y N))) = 1)
    (hcU : ∀ k g (su : SelWord (C.datum f conj)), su.letters.map un = ((C.datum f conj).signature.input k).map un →
      (couponOut k g su).letters.map un = ((C.datum f conj).signature.output k).map un)
    (hc_l : ∀ k g g' (su su' : SelWord (C.datum f conj)), su.letters = su'.letters →
      su.letters.map un = ((C.datum f conj).signature.input k).map un →
        (couponOut k g su).letters = (couponOut k g' su').letters)
    (hΓ : ∀ x (zs : Fin 4 → Fin (arity x) → Fin q), (∀ w, (𝔇 x) (zs w)) →
      (∀ i, zs 3 i = op (zs 0 i) (zs 1 i) (zs 2 i)) → ∀ w h, pv x ((𝕔 x) (zs w)) h ∈ Γ x)
    (hpvr : ∀ x (zs : Fin 4 → Fin (arity x) → Fin q), (∀ w, (𝔇 x) (zs w)) →
      (∀ i, zs 3 i = op (zs 0 i) (zs 1 i) (zs 2 i)) → ∀ w h, (pv x ((𝕔 x) (zs w)) h).right = tw x h)
    (hpv4 : ∀ x (zs : Fin 4 → Fin (arity x) → Fin q), (∀ w, (𝔇 x) (zs w)) →
      (∀ i, zs 3 i = op (zs 0 i) (zs 1 i) (zs 2 i)) → ∀ h, Comm4 hτ hq hop' fun w => pv x ((𝕔 x) (zs w)) h)
    (hJ₀ : ∀ x (zs : Fin 4 → Fin (arity x) → Fin q), (∀ w, (𝔇 x) (zs w)) →
      (∀ i, zs 3 i = op (zs 0 i) (zs 1 i) (zs 2 i)) →
      (𝕁 x zs) (ℝ𝕋 x).ρ (ℝ𝕋 x).node (fun w => (ℝ𝕋 x).y (zs w)) (ℝ𝕋 x).off)
    (hO₀ : ∀ x (zs : Fin 4 → Fin (arity x) → Fin q), (∀ w, (𝔇 x) (zs w)) →
      (∀ i, zs 3 i = op (zs 0 i) (zs 1 i) (zs 2 i)) →
      OccPairs4 hτ (Γ x) hq hop' code (RW x).inProgram (RW x).outP (ℝ𝕋 x).node (fun w => (ℝ𝕋 x).y (zs w)) (ℝ𝕋 x).ρ)
    (hH : ∀ x, HEq (ℍ x) (𝕋ℍ x))
    {x : Context}
    {v : RowVisit (C₀.datum f conj).signature (Equiv.Perm V) (Fin (arity x) → Fin q) (fun z => ((𝔸 x) z).Sel) d}
    {q' : ℕ} (hv : RowVisitsAt code act (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x) (ℍ x) carries island (ℝ x) v q')
    {E : Σ u v, OExpr (C₀.datum f conj).signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars X (RW x).ws v.node = some (E, ps)) (z : Fin (arity x) → Fin q) (hz : (𝔇 x) z) :
    TSel.letters (((𝔸 x) z).den (v.σ z)) = E.1 := by
  have h := routeTerm_let C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop
    couponOutL carries island arity RW harity Tb LB Gl un hun leafRP leafOP islandColP islandTokProgram bits envInP letterP
    letter_run code₀ Cw ew hunlo hS tl loT hcount hτ st tw Γ hop' pv hlo hdual hmate hinj TD htl hloT hvals
    (fun x => 𝕋ℍ x) (fun x zs => 𝕁 x zs) (routeTerm_P4 (C := C) (f := f) (conj := conj) (s := s) (laws := laws) (C₀ :=
      C₀)
        (A := A) (act := act) (readers := readers) (hreaders := hreaders) (hq := hq) (code := code) (hrd := hrd) (hrL :=
            hrL) (M := M) (τ := τ) (X := X) (Asel := Asel) (Φ := Φ) (words := words) (op := op) (hop := hop) (couponOutL
                := couponOutL) (carries := carries) (island := island) (arity := arity) (RW := RW) (harity := harity)
                    (Tb := Tb) (LB := LB) (Gl := Gl) (un := un) (hun := hun) (leafRP := leafRP) (leafOP := leafOP)
                        (islandColP := islandColP) (islandTokProgram := islandTokProgram) (bits := bits) (envInP := envInP) (letterP
                            := letterP) (letter_run := letter_run) (code₀ := code₀) (Cw := Cw) (ew := ew) (hunlo :=
                                hunlo) (hS := hS) (tl := tl) (loT := loT) (hcount := hcount) (hτ := hτ) (st := st) (tw
                                    := tw) (Γ := Γ) (hop' := hop') (pv := pv) (hlo := hlo) (hdual := hdual) (hmate :=
                                        hmate) (hinj := hinj) (TD := TD) (htl := htl) (hloT := hloT) (hvals := hvals)
                                            (hpos := hpos) (hsd := hsd) (hκ := hκ) (hleafU := hleafU) (I := I) (lo₀ :=
                                                lo₀) (table₀ := table₀) (couponOut := couponOut) (cl := cl) (tr := tr)
                                                    (trLabel := trLabel) (stripL := stripL) (lawsH := lawsH) (Or := Or)
                                                        (Ir := Ir) (hO := hO) (couponLetters := couponLetters) (hcl :=
                                                            hcl) (hcU := hcU) (hc_l := hc_l) (hΓ := hΓ) (hpvr := hpvr)
                                                                (hpv4 := hpv4) (hJ₀ := hJ₀) (hO₀ := hO₀)) x (v.recastAL
                                                                  (𝕒 x)) q'
    (RowVisitsAt.recastAL (𝕒 x) (hH x) rfl rfl rfl hv) hE z hz
  rw [RowVisit.den_recastAL] at h
  exact h

set_option maxHeartbeats 1100000 in
set_option maxRecDepth 4096 in
include hyP htabP hpos hsd hκ hleafU htab hlens hr hz0 hD0 hmemP hlineE hsortE hgs hslot hpair hrc hok hvis hrep hB hL0
  hpre hrel0 hrelT hwordP in
/-- **The table of the input of a leaf reached from the root of the walk of the text, at a context whose domain has a
point** (Lemma 14.36): `routeTermTab_visit_in_td` on the contexts with a nonempty domain, the programs read at the
underlying context (`Program.restrictInput`, `Program.restrictFirstInput`) and the segments restricted to them
(`LabelSegment.restrictCtx`); the reference tuple lies in every nonempty domain (`hD0`) and the word tokens are read
at the reference tuple only where the domain has a point (`hwordP`). -/
theorem routeTermTab_visit_in_ne
    {mat : ∀ k, Matrix (WordIdx (routeLiftedU C f conj s C₀).dim ((C₀.datum f conj).signature.output k))
      (WordIdx (routeLiftedU C f conj s C₀).dim ((C₀.datum f conj).signature.input k)) L.K}
    (I : (routeLiftedU C f conj s C₀).CouponImage mat) (lo₀ : Letter → Fin (C₀.datum f conj).letters)
    (table₀ : ℕ → (u v : Word) → Option (OExpr (C₀.datum f conj).signature (u.map lo₀) (v.map lo₀)))
    (couponOut : Fin (C.datum f conj).signature.coupons → (C.datum f conj).Perms → SelWord (C.datum f conj) →
      SelWord (C.datum f conj))
    (cl : ℕ → Fin (C.datum f conj).letters) (tr : Letter → ℕ → ℕ) (trLabel : ℕ) (stripL : ℕ → Bool)
    (lawsH : (C.datum f conj).Laws)
    (Or Ir : (x : Context) → (Fin (arity x) → Fin q) → ℕ → DecoSel (C.datum f conj) (C.datum f conj).Perms)
    (hO : ∀ x z off, NoDupRef (Or x z off))
    (couponLetters : ∀ ρ k g (tu : TSel readers), tu.letters = (C₀.datum f conj).signature.input k →
      (couponOutL ρ k g tu).letters = (C₀.datum f conj).signature.output k)
    (hcl : ∀ (Y : Word) (N : ℕ), (routeLiftedU C f conj s C₀).σ (un (cl (trW tr Y N))) = 1)
    (hcU : ∀ k g (su : SelWord (C.datum f conj)), su.letters.map un = ((C.datum f conj).signature.input k).map un →
      (couponOut k g su).letters.map un = ((C.datum f conj).signature.output k).map un)
    (hc_l : ∀ k g g' (su su' : SelWord (C.datum f conj)), su.letters = su'.letters →
      su.letters.map un = ((C.datum f conj).signature.input k).map un →
        (couponOut k g su).letters = (couponOut k g' su').letters)
    (hΓ : ∀ x (zs : Fin 4 → Fin (arity x) → Fin q), (∀ w, (𝔇 x) (zs w)) →
      (∀ i, zs 3 i = op (zs 0 i) (zs 1 i) (zs 2 i)) → ∀ w h, pv x ((𝕔 x) (zs w)) h ∈ Γ x)
    (hpvr : ∀ x (zs : Fin 4 → Fin (arity x) → Fin q), (∀ w, (𝔇 x) (zs w)) →
      (∀ i, zs 3 i = op (zs 0 i) (zs 1 i) (zs 2 i)) → ∀ w h, (pv x ((𝕔 x) (zs w)) h).right = tw x h)
    (hpv4 : ∀ x (zs : Fin 4 → Fin (arity x) → Fin q), (∀ w, (𝔇 x) (zs w)) →
      (∀ i, zs 3 i = op (zs 0 i) (zs 1 i) (zs 2 i)) → ∀ h, Comm4 hτ hq hop' fun w => pv x ((𝕔 x) (zs w)) h)
    (hJ₀ : ∀ x (zs : Fin 4 → Fin (arity x) → Fin q), (∀ w, (𝔇 x) (zs w)) →
      (∀ i, zs 3 i = op (zs 0 i) (zs 1 i) (zs 2 i)) →
      (𝕁 x zs) (ℝ𝕋 x).ρ (ℝ𝕋 x).node (fun w => (ℝ𝕋 x).y (zs w)) (ℝ𝕋 x).off)
    (hO₀ : ∀ x (zs : Fin 4 → Fin (arity x) → Fin q), (∀ w, (𝔇 x) (zs w)) →
      (∀ i, zs 3 i = op (zs 0 i) (zs 1 i) (zs 2 i)) →
      OccPairs4 hτ (Γ x) hq hop' code (RW x).inProgram (RW x).outP (ℝ𝕋 x).node (fun w => (ℝ𝕋 x).y (zs w)) (ℝ𝕋 x).ρ)
    (hH : ∀ x, HEq (ℍ x) (𝕋ℍ x))
    {x : Context} (hne : ∃ z, (𝔇 x) z) {v : RowVisit (C₀.datum f conj).signature (Equiv.Perm V) (Fin (arity x) → Fin q)
      (fun z => ((𝔸 x) z).Sel) d} {q' : ℕ}
    (hv : RowVisitsAt code act (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x) (ℍ x) carries island (ℝ x) v q')
    (hleaf : IsLeafC v.node) {E : Σ u v, OExpr (C₀.datum f conj).signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars X (RW x).ws v.node = some (E, ps))
    (hp : EvenProg.rootAt q' v.node < (rangeTP.run x).length) (hw : wordP.run (x, EvenProg.rootAt q' v.node) = true)
    (hdl : ∀ y, (∀ l, MV.isLine ((routeLiftedU C f conj s C₀).lo l (X.letterOf y))) →
      ∀ l, MV.isLine ((routeLiftedU C f conj s C₀).lo l (X.letterOf (dualLetter y))))
    (c : Fin MV.blocks) (Kc : Fin VC.classes) (z : Fin (arity x) → Fin q) :
    FoldRel (𝔇 x) (fun _ _ => False) (labelsLab W K (FS) x) (pre x)
        (termIdx VC (B x) ((termInProgram rangeTP wordP (termPbProgram (routeLiftedU C f conj s C₀) un 𝕍 z0P tabP lensP)).run
          (x, EvenProg.rootAt q' v.node)) c Kc) z ↔
      ok v.ρ c = true ∧ (𝔇 x) z ∧
        (MV.leftOf ((routeLiftedU C f conj s C₀).selWord readers hreaders (((𝔸 x) z).den (v.σ z))
          (leftLift (routeLiftedU C f conj s C₀).σ E.1 v.ρ)) c).bind
          (VC.classOf (leftLift (routeLiftedU C f conj s C₀).σ E.1 v.ρ)) = some Kc :=
  by
  have hvisE : ∀ (x' : {x // ℙr x}) l p, (𝕍ʳ).run ((x', l), p) = (𝕍).run ((x'.1, l), p) := fun _ _ _ => by
    rw [termVisProgram_run, termVisProgram_run, termYP_run, termYP_run]; rfl
  have hpbF : (fun (x' : {x // ℙr x}) (p : ℕ) => termPbAt (routeLiftedU C f conj s C₀) un 𝕍ʳ tabP.restrictInput
      lensP.restrictInput x' (z0P.restrictInput.run x') p) =
      fun x' p => termPbAt (routeLiftedU C f conj s C₀) un 𝕍 tabP lensP x'.1 (z0P.run x'.1) p := by
    funext x' p
    simp only [termPbAt, hvisE, Program.restrictInput_run]
  have hpbP : (fun (x' : {x // ℙr x}) (p : ℕ) => (termPbProgram (routeLiftedU C f conj s C₀) un 𝕍ʳ z0P.restrictInput
      tabP.restrictInput lensP.restrictInput).run (x', p)) =
      fun x' p => (termPbProgram (routeLiftedU C f conj s C₀) un 𝕍 z0P tabP lensP).run (x'.1, p) := by
    funext x' p
    simp only [termPbProgram_run, termPbAt, hvisE, Program.restrictInput_run]
  have hAg : (FS).Agree Subtype.val (FSʳ) := (restrictCtx_agree FL ℙr).append
    ((termSegment_agree (T := routeLiftedU C f conj s C₀) (readers := readers) (hreaders := hreaders) (un := un)
      (hun := hun) (slotVal := slotVal) (arity := arity) (f := Subtype.val) (rangeTP := rangeTP) (wordP := wordP)
      (visP := 𝕍) (z0P := z0P) (tabP := tabP) (lensP := lensP) (memLabProgram := memLabProgram)
      (rangeTP' := rangeTP.restrictInput) (wordP' := wordP.restrictFirstInput) (visP' := 𝕍ʳ)
      (z0P' := z0P.restrictInput) (tabP' := tabP.restrictInput) (lensP' := lensP.restrictInput)
      (memLabP' := memLabProgram.restrictFirstInput) (refVals := gs.map pairVal) (dflt := dflt) (hr := hr)
      (hr' := fun x => hr x.1) (hrange := fun _ => rfl) (hword := fun _ _ => rfl) (hvis := fun x l p => by rw [hvisE])
      (hz := fun _ => rfl) (htab := fun _ => rfl) (hlens := fun _ => rfl) (hmem := fun _ _ => rfl)).append
      (restrictCtx_agree RS ℙr))
  have hRds : ∀ x' : {x // ℙr x}, labelsRds (W.restrictCtx ℙr) (K.restrictCtx ℙr) (FSʳ) x' = labelsRds W K (FS) x'.1 :=
    labelsRds_agree (restrictCtx_agree W ℙr) (restrictCtx_agree K ℙr) hAg
  have hLab : ∀ x' : {x // ℙr x}, labelsLab (W.restrictCtx ℙr) (K.restrictCtx ℙr) (FSʳ) x' = labelsLab W K (FS) x'.1 :=
    fun x' => funext fun ℓ => funext fun a => labelsLab_agree (restrictCtx_agree W ℙr) (restrictCtx_agree K ℙr) hAg x'
      ℓ a
  have h := routeTermTab_visit_in_td (C := C) (f := f) (conj := conj) (s := s) (laws := laws) (C₀ := C₀) (A := A)
    (act := act)
    (readers := readers) (hreaders := hreaders) (hq := hq) (code := code) (hrd := hrd) (hrL := hrL) (M := M) (τ := τ)
    (X := X) (Asel := Asel) (Φ := Φ) (words := words) (op := op) (hop := hop) (couponOutL := couponOutL)
    (carries := carries) (island := island) (arity := fun x : {x // ℙr x} => arity x.1) (RW := fun x => RW x.1)
    (harity := fun x => harity x.1) (Tb := Tb) (LB := LB) (Gl := Gl) (un := un) (hun := hun) (leafRP := leafRP)
    (leafOP := leafOP) (islandColP := islandColP) (islandTokProgram := islandTokProgram) (bits := BitEncoding.restrict bits ℙr)
    (envInP := envInP.restrictFirstInput) (letterP := letterP) (letter_run := letter_run) (code₀ := code₀) (Cw := Cw)
    (ew := ew) (hunlo := hunlo) (hS := hS) (tl := tl) (loT := loT) (hcount := hcount) (hτ := hτ)
    (st := fun x => st x.1) (tw := fun x => tw x.1) (Γ := fun x => Γ x.1) (hop' := hop') (pv := fun x => pv x.1)
    (hlo := hlo) (hdual := hdual) (hmate := hmate) (hinj := hinj) (TD := fun x => { TD x.1 with
      frames := fun z hz => { (TD x.1).frames z hz with } })
    (htl := fun x => htl x.1) (hloT := fun x => hloT x.1) (hvals := fun x => hvals x.1)
    (yP := termYP codesP.restrictFirstInput)
    (hyP := fun x a ha => by
      have h := congrArg Prod.snd (hyP x.1 a ha)
      exact Prod.ext rfl h) (tabP := tabP.restrictInput)
    (htabP := fun x => htabP x.1) (hpos := hpos) (hsd := hsd) (hκ := fun x => hκ x.1)
    (hleafU := fun x => hleafU x.1) (lensP := lensP.restrictInput) (rangeTP := rangeTP.restrictInput)
    (wordP := wordP.restrictFirstInput) (z0P := z0P.restrictInput) (slotVal := slotVal)
    (memLabProgram := memLabProgram.restrictFirstInput) (dflt := dflt) (htab := fun x => htab x.1) (hlens := fun x => hlens x.1)
    (hr := fun x => hr x.1) (z₀ := fun x => z₀ x.1) (hz0 := fun x => hz0 x.1)
    (hD0 := fun x => hD0 x.1 _ x.2.choose_spec) (pairVal := pairVal) (gs := gs) (W := W.restrictCtx ℙr)
    (K := K.restrictCtx ℙr) (FL := FL.restrictCtx ℙr) (RS := RS.restrictCtx ℙr) (hmemP := fun x => hmemP x.1)
    (hlineE := fun x p hp hw nd hf => hlineE x.1 p hp hw ⟨nd.ρ, nd.E, nd.σin, nd.σout⟩
      ⟨hf.vis, hf.noDupIn, hf.noDupOut, hf.letIn, hf.letOut, hf.parIn, hf.parOut⟩)
    (hsortE := fun x p hp hw nd hf => hsortE x.1 p hp hw ⟨nd.ρ, nd.E, nd.σin, nd.σout⟩
      ⟨hf.vis, hf.noDupIn, hf.noDupOut, hf.letIn, hf.letOut, hf.parIn, hf.parOut⟩)
    (hgs := hgs) (hslot := hslot) (hpair := hpair)
    (hrc := hrc) (VC := VC) (reached := reached) (ok := ok) (hok := hok) (hvis := hvis) (hrep := hrep) (eH := eH)
    (eG := eG) (L0 := fun x => L0 x.1) (B := fun x => B x.1) (pre := fun x => pre x.1)
    (hB := fun x => by rw [hRds x]; exact hB x.1)
    (hL0 := fun x => hL0 x.1)
    (hpre := fun x j => by
      revert j
      rw [hRds x, hpbF]
      exact hpre x.1)
    (hrel0 := fun x => by rw [hLab x, hRds x]; exact hrel0 x.1)

    (hrelT := fun x => by rw [hLab x]; exact hrelT x.1)
    (hwordP := fun x => hwordP x.1 x.2) (I := I) (lo₀ := lo₀) (table₀ := table₀)
    (couponOut := couponOut) (cl := cl) (tr := tr) (trLabel := trLabel) (stripL := stripL) (lawsH := lawsH)
    (Or := fun x => Or x.1) (Ir := fun x => Ir x.1) (hO := fun x => hO x.1) (couponLetters := couponLetters)
    (hcl := hcl) (hcU := hcU) (hc_l := hc_l) (hΓ := fun x => hΓ x.1) (hpvr := fun x => hpvr x.1)
    (hpv4 := fun x => hpv4 x.1) (hJ₀ := fun x => hJ₀ x.1) (hO₀ := fun x => hO₀ x.1) (hH := fun x => hH x.1)
    (x := ⟨x, hne⟩) (v := v) (q' := q') (hv := hv) (hleaf := hleaf) (hE := hE) (hp := hp) (hw := hw) (hdl := hdl)
    (c := c) (Kc := Kc) (z := z)
  have hIO : (termInProgram rangeTP.restrictInput wordP.restrictFirstInput (termPbProgram (routeLiftedU C f conj s C₀) un 𝕍ʳ
      z0P.restrictInput tabP.restrictInput lensP.restrictInput)).run (⟨x, hne⟩, EvenProg.rootAt q' v.node) =
      (termInProgram rangeTP wordP (termPbProgram (routeLiftedU C f conj s C₀) un 𝕍 z0P tabP lensP)).run
        (x, EvenProg.rootAt q' v.node) := by
    rw [termInProgram_run rangeTP.restrictInput wordP.restrictFirstInput _ (kTermProgram (fun x : {x // ℙr x} => arity x.1)
      (W.restrictCtx ℙr) (K.restrictCtx ℙr) (FL.restrictCtx ℙr)) (fun x => hr x.1) ⟨x, hne⟩ hp.le,
      termInProgram_run rangeTP wordP _ (kTermProgram arity W K FL) hr x hp.le]
    rw [hpbP]
    simp only [termPbProgram_run, termPbAt, hvisE, Program.restrictInput_run, Program.restrictFirstInput_run]
    rfl
  rw [hLab ⟨x, hne⟩, hIO] at h
  exact h

set_option maxHeartbeats 1100000 in
set_option maxRecDepth 4096 in
include hyP htabP hpos hsd hκ hleafU htab hlens hr hz0 hD0 hmemP hlineE hsortE hgs hslot hpair hrc hok hvis hrep hB hL0
  hpre hrel0 hrelT hwordP in
/-- **The table of the output of a leaf reached from the root of the walk of the text, at a context whose domain has a
point** (Lemma 14.36): `routeTermTab_visit_out_td` on the contexts with a nonempty domain, as
`routeTermTab_visit_in_ne`. -/
theorem routeTermTab_visit_out_ne
    {mat : ∀ k, Matrix (WordIdx (routeLiftedU C f conj s C₀).dim ((C₀.datum f conj).signature.output k))
      (WordIdx (routeLiftedU C f conj s C₀).dim ((C₀.datum f conj).signature.input k)) L.K}
    (I : (routeLiftedU C f conj s C₀).CouponImage mat) (lo₀ : Letter → Fin (C₀.datum f conj).letters)
    (table₀ : ℕ → (u v : Word) → Option (OExpr (C₀.datum f conj).signature (u.map lo₀) (v.map lo₀)))
    (couponOut : Fin (C.datum f conj).signature.coupons → (C.datum f conj).Perms → SelWord (C.datum f conj) →
      SelWord (C.datum f conj))
    (cl : ℕ → Fin (C.datum f conj).letters) (tr : Letter → ℕ → ℕ) (trLabel : ℕ) (stripL : ℕ → Bool)
    (lawsH : (C.datum f conj).Laws)
    (Or Ir : (x : Context) → (Fin (arity x) → Fin q) → ℕ → DecoSel (C.datum f conj) (C.datum f conj).Perms)
    (hO : ∀ x z off, NoDupRef (Or x z off))
    (couponLetters : ∀ ρ k g (tu : TSel readers), tu.letters = (C₀.datum f conj).signature.input k →
      (couponOutL ρ k g tu).letters = (C₀.datum f conj).signature.output k)
    (hcl : ∀ (Y : Word) (N : ℕ), (routeLiftedU C f conj s C₀).σ (un (cl (trW tr Y N))) = 1)
    (hcU : ∀ k g (su : SelWord (C.datum f conj)), su.letters.map un = ((C.datum f conj).signature.input k).map un →
      (couponOut k g su).letters.map un = ((C.datum f conj).signature.output k).map un)
    (hc_l : ∀ k g g' (su su' : SelWord (C.datum f conj)), su.letters = su'.letters →
      su.letters.map un = ((C.datum f conj).signature.input k).map un →
        (couponOut k g su).letters = (couponOut k g' su').letters)
    (hΓ : ∀ x (zs : Fin 4 → Fin (arity x) → Fin q), (∀ w, (𝔇 x) (zs w)) →
      (∀ i, zs 3 i = op (zs 0 i) (zs 1 i) (zs 2 i)) → ∀ w h, pv x ((𝕔 x) (zs w)) h ∈ Γ x)
    (hpvr : ∀ x (zs : Fin 4 → Fin (arity x) → Fin q), (∀ w, (𝔇 x) (zs w)) →
      (∀ i, zs 3 i = op (zs 0 i) (zs 1 i) (zs 2 i)) → ∀ w h, (pv x ((𝕔 x) (zs w)) h).right = tw x h)
    (hpv4 : ∀ x (zs : Fin 4 → Fin (arity x) → Fin q), (∀ w, (𝔇 x) (zs w)) →
      (∀ i, zs 3 i = op (zs 0 i) (zs 1 i) (zs 2 i)) → ∀ h, Comm4 hτ hq hop' fun w => pv x ((𝕔 x) (zs w)) h)
    (hJ₀ : ∀ x (zs : Fin 4 → Fin (arity x) → Fin q), (∀ w, (𝔇 x) (zs w)) →
      (∀ i, zs 3 i = op (zs 0 i) (zs 1 i) (zs 2 i)) →
      (𝕁 x zs) (ℝ𝕋 x).ρ (ℝ𝕋 x).node (fun w => (ℝ𝕋 x).y (zs w)) (ℝ𝕋 x).off)
    (hO₀ : ∀ x (zs : Fin 4 → Fin (arity x) → Fin q), (∀ w, (𝔇 x) (zs w)) →
      (∀ i, zs 3 i = op (zs 0 i) (zs 1 i) (zs 2 i)) →
      OccPairs4 hτ (Γ x) hq hop' code (RW x).inProgram (RW x).outP (ℝ𝕋 x).node (fun w => (ℝ𝕋 x).y (zs w)) (ℝ𝕋 x).ρ)
    (hH : ∀ x, HEq (ℍ x) (𝕋ℍ x))
    {x : Context} (hne : ∃ z, (𝔇 x) z) {v : RowVisit (C₀.datum f conj).signature (Equiv.Perm V) (Fin (arity x) → Fin q)
      (fun z => ((𝔸 x) z).Sel) d} {q' : ℕ}
    (hv : RowVisitsAt code act (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x) (ℍ x) carries island (ℝ x) v q')
    (hleaf : IsLeafC v.node) {E : Σ u v, OExpr (C₀.datum f conj).signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars X (RW x).ws v.node = some (E, ps))
    (hp : EvenProg.rootAt q' v.node < (rangeTP.run x).length) (hw : wordP.run (x, EvenProg.rootAt q' v.node) = true)
    (hdl : ∀ y, (∀ l, MV.isLine ((routeLiftedU C f conj s C₀).lo l (X.letterOf y))) →
      ∀ l, MV.isLine ((routeLiftedU C f conj s C₀).lo l (X.letterOf (dualLetter y))))
    (c : Fin MV.blocks) (Kc : Fin VC.classes) (z : Fin (arity x) → Fin q) :
    FoldRel (𝔇 x) (fun _ _ => False) (labelsLab W K (FS) x) (pre x)
        (termIdx VC (B x) ((termOutProgram rangeTP wordP (termPbProgram (routeLiftedU C f conj s C₀) un 𝕍 z0P tabP lensP)).run
          (x, EvenProg.rootAt q' v.node)) c Kc) z ↔
      ok v.ρ c = true ∧ (𝔇 x) z ∧
        (MV.leftOf ((routeLiftedU C f conj s C₀).selWord readers hreaders (((𝔸 x) z).den ((ℍ x) z v.node (v.y z) v.off
            v.ρ (v.σ z)))
          (leftLift (routeLiftedU C f conj s C₀).σ E.2.1 v.ρ)) c).bind
          (VC.classOf (leftLift (routeLiftedU C f conj s C₀).σ E.2.1 v.ρ)) = some Kc :=
  by
  have hvisE : ∀ (x' : {x // ℙr x}) l p, (𝕍ʳ).run ((x', l), p) = (𝕍).run ((x'.1, l), p) := fun _ _ _ => by
    rw [termVisProgram_run, termVisProgram_run, termYP_run, termYP_run]; rfl
  have hpbF : (fun (x' : {x // ℙr x}) (p : ℕ) => termPbAt (routeLiftedU C f conj s C₀) un 𝕍ʳ tabP.restrictInput
      lensP.restrictInput x' (z0P.restrictInput.run x') p) =
      fun x' p => termPbAt (routeLiftedU C f conj s C₀) un 𝕍 tabP lensP x'.1 (z0P.run x'.1) p := by
    funext x' p
    simp only [termPbAt, hvisE, Program.restrictInput_run]
  have hpbP : (fun (x' : {x // ℙr x}) (p : ℕ) => (termPbProgram (routeLiftedU C f conj s C₀) un 𝕍ʳ z0P.restrictInput
      tabP.restrictInput lensP.restrictInput).run (x', p)) =
      fun x' p => (termPbProgram (routeLiftedU C f conj s C₀) un 𝕍 z0P tabP lensP).run (x'.1, p) := by
    funext x' p
    simp only [termPbProgram_run, termPbAt, hvisE, Program.restrictInput_run]
  have hAg : (FS).Agree Subtype.val (FSʳ) := (restrictCtx_agree FL ℙr).append
    ((termSegment_agree (T := routeLiftedU C f conj s C₀) (readers := readers) (hreaders := hreaders) (un := un)
      (hun := hun) (slotVal := slotVal) (arity := arity) (f := Subtype.val) (rangeTP := rangeTP) (wordP := wordP)
      (visP := 𝕍) (z0P := z0P) (tabP := tabP) (lensP := lensP) (memLabProgram := memLabProgram)
      (rangeTP' := rangeTP.restrictInput) (wordP' := wordP.restrictFirstInput) (visP' := 𝕍ʳ)
      (z0P' := z0P.restrictInput) (tabP' := tabP.restrictInput) (lensP' := lensP.restrictInput)
      (memLabP' := memLabProgram.restrictFirstInput) (refVals := gs.map pairVal) (dflt := dflt) (hr := hr)
      (hr' := fun x => hr x.1) (hrange := fun _ => rfl) (hword := fun _ _ => rfl) (hvis := fun x l p => by rw [hvisE])
      (hz := fun _ => rfl) (htab := fun _ => rfl) (hlens := fun _ => rfl) (hmem := fun _ _ => rfl)).append
      (restrictCtx_agree RS ℙr))
  have hRds : ∀ x' : {x // ℙr x}, labelsRds (W.restrictCtx ℙr) (K.restrictCtx ℙr) (FSʳ) x' = labelsRds W K (FS) x'.1 :=
    labelsRds_agree (restrictCtx_agree W ℙr) (restrictCtx_agree K ℙr) hAg
  have hLab : ∀ x' : {x // ℙr x}, labelsLab (W.restrictCtx ℙr) (K.restrictCtx ℙr) (FSʳ) x' = labelsLab W K (FS) x'.1 :=
    fun x' => funext fun ℓ => funext fun a => labelsLab_agree (restrictCtx_agree W ℙr) (restrictCtx_agree K ℙr) hAg x'
      ℓ a
  have h := routeTermTab_visit_out_td (C := C) (f := f) (conj := conj) (s := s) (laws := laws) (C₀ := C₀) (A := A)
    (act := act)
    (readers := readers) (hreaders := hreaders) (hq := hq) (code := code) (hrd := hrd) (hrL := hrL) (M := M) (τ := τ)
    (X := X) (Asel := Asel) (Φ := Φ) (words := words) (op := op) (hop := hop) (couponOutL := couponOutL)
    (carries := carries) (island := island) (arity := fun x : {x // ℙr x} => arity x.1) (RW := fun x => RW x.1)
    (harity := fun x => harity x.1) (Tb := Tb) (LB := LB) (Gl := Gl) (un := un) (hun := hun) (leafRP := leafRP)
    (leafOP := leafOP) (islandColP := islandColP) (islandTokProgram := islandTokProgram) (bits := BitEncoding.restrict bits ℙr)
    (envInP := envInP.restrictFirstInput) (letterP := letterP) (letter_run := letter_run) (code₀ := code₀) (Cw := Cw)
    (ew := ew) (hunlo := hunlo) (hS := hS) (tl := tl) (loT := loT) (hcount := hcount) (hτ := hτ)
    (st := fun x => st x.1) (tw := fun x => tw x.1) (Γ := fun x => Γ x.1) (hop' := hop') (pv := fun x => pv x.1)
    (hlo := hlo) (hdual := hdual) (hmate := hmate) (hinj := hinj) (TD := fun x => { TD x.1 with
      frames := fun z hz => { (TD x.1).frames z hz with } })
    (htl := fun x => htl x.1) (hloT := fun x => hloT x.1) (hvals := fun x => hvals x.1)
    (yP := termYP codesP.restrictFirstInput)
    (hyP := fun x a ha => by
      have h := congrArg Prod.snd (hyP x.1 a ha)
      exact Prod.ext rfl h) (tabP := tabP.restrictInput)
    (htabP := fun x => htabP x.1) (hpos := hpos) (hsd := hsd) (hκ := fun x => hκ x.1)
    (hleafU := fun x => hleafU x.1) (lensP := lensP.restrictInput) (rangeTP := rangeTP.restrictInput)
    (wordP := wordP.restrictFirstInput) (z0P := z0P.restrictInput) (slotVal := slotVal)
    (memLabProgram := memLabProgram.restrictFirstInput) (dflt := dflt) (htab := fun x => htab x.1) (hlens := fun x => hlens x.1)
    (hr := fun x => hr x.1) (z₀ := fun x => z₀ x.1) (hz0 := fun x => hz0 x.1)
    (hD0 := fun x => hD0 x.1 _ x.2.choose_spec) (pairVal := pairVal) (gs := gs) (W := W.restrictCtx ℙr)
    (K := K.restrictCtx ℙr) (FL := FL.restrictCtx ℙr) (RS := RS.restrictCtx ℙr) (hmemP := fun x => hmemP x.1)
    (hlineE := fun x p hp hw nd hf => hlineE x.1 p hp hw ⟨nd.ρ, nd.E, nd.σin, nd.σout⟩
      ⟨hf.vis, hf.noDupIn, hf.noDupOut, hf.letIn, hf.letOut, hf.parIn, hf.parOut⟩)
    (hsortE := fun x p hp hw nd hf => hsortE x.1 p hp hw ⟨nd.ρ, nd.E, nd.σin, nd.σout⟩
      ⟨hf.vis, hf.noDupIn, hf.noDupOut, hf.letIn, hf.letOut, hf.parIn, hf.parOut⟩)
    (hgs := hgs) (hslot := hslot) (hpair := hpair)
    (hrc := hrc) (VC := VC) (reached := reached) (ok := ok) (hok := hok) (hvis := hvis) (hrep := hrep) (eH := eH)
    (eG := eG) (L0 := fun x => L0 x.1) (B := fun x => B x.1) (pre := fun x => pre x.1)
    (hB := fun x => by rw [hRds x]; exact hB x.1)
    (hL0 := fun x => hL0 x.1)
    (hpre := fun x j => by
      revert j
      rw [hRds x, hpbF]
      exact hpre x.1)
    (hrel0 := fun x => by rw [hLab x, hRds x]; exact hrel0 x.1)

    (hrelT := fun x => by rw [hLab x]; exact hrelT x.1)
    (hwordP := fun x => hwordP x.1 x.2) (I := I) (lo₀ := lo₀) (table₀ := table₀)
    (couponOut := couponOut) (cl := cl) (tr := tr) (trLabel := trLabel) (stripL := stripL) (lawsH := lawsH)
    (Or := fun x => Or x.1) (Ir := fun x => Ir x.1) (hO := fun x => hO x.1) (couponLetters := couponLetters)
    (hcl := hcl) (hcU := hcU) (hc_l := hc_l) (hΓ := fun x => hΓ x.1) (hpvr := fun x => hpvr x.1)
    (hpv4 := fun x => hpv4 x.1) (hJ₀ := fun x => hJ₀ x.1) (hO₀ := fun x => hO₀ x.1) (hH := fun x => hH x.1)
    (x := ⟨x, hne⟩) (v := v) (q' := q') (hv := hv) (hleaf := hleaf) (hE := hE) (hp := hp) (hw := hw) (hdl := hdl)
    (c := c) (Kc := Kc) (z := z)
  have hIO : (termOutProgram rangeTP.restrictInput wordP.restrictFirstInput (termPbProgram (routeLiftedU C f conj s C₀) un 𝕍ʳ
      z0P.restrictInput tabP.restrictInput lensP.restrictInput)).run (⟨x, hne⟩, EvenProg.rootAt q' v.node) =
      (termOutProgram rangeTP wordP (termPbProgram (routeLiftedU C f conj s C₀) un 𝕍 z0P tabP lensP)).run
        (x, EvenProg.rootAt q' v.node) := by
    rw [termOutProgram_run rangeTP.restrictInput wordP.restrictFirstInput _ (kTermProgram (fun x : {x // ℙr x} => arity x.1)
      (W.restrictCtx ℙr) (K.restrictCtx ℙr) (FL.restrictCtx ℙr)) (fun x => hr x.1) ⟨x, hne⟩ hp.le,
      termOutProgram_run rangeTP wordP _ (kTermProgram arity W K FL) hr x hp.le]
    rw [hpbP]
    simp only [termPbProgram_run, termPbAt, hvisE, Program.restrictInput_run, Program.restrictFirstInput_run]
    rfl
  rw [hLab ⟨x, hne⟩, hIO] at h
  exact h

end Route4

end SymPlGH.Record.Direct
