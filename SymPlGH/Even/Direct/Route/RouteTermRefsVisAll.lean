module

public import SymPlGH.Even.Direct.Route.RouteTermRefsVis
public import SymPlGH.Even.Direct.Route.RouteOracleRefs

/-!
# The nodes read by the terms of a word node at every tuple of the domain

Lemmas 14.36 and 14.37, at the typed datum of Lemma 14.24.

The token of a word node read at the reference tuple is the root of a leaf reached by the walk; at every tuple of the
domain the program of the data of the word node returns the input selection and the output of that leaf, which read the
empty node or typed copies of the nodes of a set closed under the nodes read (`routeTerm_refsVis_td_at`). So the terms
of a word node refer only to those nodes at every tuple of the domain (`routeTerm_refsInVis_td`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedVariables false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen SymPlGH.Statement
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps Tok WEnvL wenvLBits WFrame wgFrBits LiftSt liftStBits colBits
  SmallToks ntok WRes wgRsBits NoDupRef)

section RouteVis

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



set_option hygiene false in
/-- The empty node and the typed copies of the nodes of the set of a context. -/
local notation "𝒬" x:max => fun j => j = 0 ∨ TypedNodeIn (Equiv.Perm V) (N x) j

include st tw Γ hop' hinj htl hloT hvals hyP htabP in
/-- **Two terms whose annotated tokens the program of the data of a word node returns at a token where the program of
the tokens of the leaves is true read only nodes of a set closed under the nodes read and containing the node `0`**
(Lemmas 14.36 and 14.37), at a context whose reference tuple lies in the domain, at any
tuple of the domain where the program of the data is read, at the handle
at the lifts of the nodes retyped at its output, when the oracle values read the empty node or typed copies of nodes of
the set: the token is the root of a leaf reached by the walk (`tdWordTokP_visit_alg`), where the program of the data
returns the input selection and the output of the leaf (`routeTerm_visW`); these read the empty node or typed copies of
nodes of the set (`RowVisitsAt.good`, `refsIn_tdHoutLR`), and the terms have their references
(`refs_eq_of_encTyped`). -/
theorem routeTerm_refsVis_td_at
    {mat : ∀ k, Matrix (WordIdx (routeLiftedU C f conj s C₀).dim ((C₀.datum f conj).signature.output k))
      (WordIdx (routeLiftedU C f conj s C₀).dim ((C₀.datum f conj).signature.input k)) L.K}
    (I : (routeLiftedU C f conj s C₀).CouponImage mat) (lo₀ : Letter → Fin (C₀.datum f conj).letters)
    (table₀ : ℕ → (u v : Word) → Option (OExpr (C₀.datum f conj).signature (u.map lo₀) (v.map lo₀)))
    (couponOut : Fin (C.datum f conj).signature.coupons → (C.datum f conj).Perms → SelWord (C.datum f conj) →
      SelWord (C.datum f conj))
    (cl : ℕ → Fin (C.datum f conj).letters) (tr : Letter → ℕ → ℕ) (trLabel : ℕ) (stripL : ℕ → Bool)
    (lawsH : (C.datum f conj).Laws)
    (Or Ir : (x : Context) → (Fin (arity x) → Fin q) → ℕ → DecoSel (C.datum f conj) (C.datum f conj).Perms)
    (N : Context → ℕ → Prop) (hN : ∀ x a c, N x a → c < a → NodeReads (TD x).P₀ a c → N x c)
    (hOr : ∀ x a off, RefsIn (𝒬 x) (Or x a off))
    (hH : ∀ x, HEq (ℍ x) (𝕋ℍ x)) (z₀ : (x : Context) → Fin (arity x) → Fin q) (x : Context) (hN0 : N x 0)
    (hD0x : (𝔇 x) (z₀ x)) (p : ℕ)
    (htok : (tdWordTokP Tb LB Gl (C₀.datum f conj) (Equiv.Perm V) d (routeLiftedU C f conj s C₀) readers hreaders un hun
      act leafRP leafOP islandColP islandTokProgram carries bits envInP X letterP letter_run code code₀
      (moveRtProgram (routeLiftedU C f conj s C₀) readers hreaders un hun act) Cw ew).run
        ((x, List.ofFn ((RW x).cz ((𝕔 x) (z₀ x)))), p) = true)
    (ρ : Equiv.Perm V) (σi σo : DecoSel (C.datum f conj) (C.datum f conj).Perms) (z : Fin (arity x) → Fin q)
    (hz : (𝔇 x) z)
    (hvis : (𝕍).run ((x, List.ofFn z), p) =
      (ρ, encTyped (routeLiftedU C f conj s C₀) un (tabP.run x) σi,
        encTyped (routeLiftedU C f conj s C₀) un (tabP.run x) σo)) :
    ∀ r (hr : r ∈ σi.refs ++ σo.refs), N x (addrNode (Equiv.Perm V) r.1) := by
  -- the token is the root of a leaf reached by the walk
  have F := (TD x).frames ((𝕔 x) (z₀ x)) hD0x
  obtain ⟨v₂, k, hv₂, hleaf, hp⟩ := tdWordTokP_visit_alg Tb LB Gl (C₀.datum f conj) (Equiv.Perm V) d
    (routeLiftedU C f conj s C₀) readers hreaders un hun act leafRP leafOP islandColP islandTokProgram carries bits envInP X
    letterP letter_run code code₀ (moveRtProgram (routeLiftedU C f conj s C₀) readers hreaders un hun act)
    (fun z => liftSelReliftTD X.letterOf (TD x).tl (TD x).loT hτ (TD x).P₀ ((TD x).D₀ z) un (TD x).hcount
      ((TD x).vals z) (TD x).κ hun hunlo (TD x).hlo (TD x).hdual (TD x).hmate hS) (fun _ σ => σ.1)
    (fun _ => rfl) F.K0 F.K1 Cw ew x _ _ _ _ F.henv F.hy F.e
    F.he ((𝕔 x) (z₀ x)) (TD x).HoutL F.HL island F.hisl F.C F.C' F.lv F.ops F.so F.hfl F.hCw F.hew F.hLW F.hJB F.hKn
    F.hact1 F.hact' F.hmv₀ F.hone ((RW x).root.recastAL (𝕙 x)) rfl (TD x).hoff₀ rfl rfl (RowVisit.recastAL_lit (𝕙 x) _
      _ ((TD x).hσ₀ _))
    htok
  have h₁ := RowVisitsAt.recastAL (𝕙 x).symm (TD x).hHoutL.symm (TD x).hinP.symm (TD x).houtP.symm (TD x).hws.symm hv₂
  rw [RowVisit.recastAL_symm] at h₁
  obtain ⟨v, q', hv, hleafv, rfl⟩ : ∃ (v : RowVisit (C₀.datum f conj).signature (Equiv.Perm V)
      (Fin (arity x) → Fin q) (fun a => (((𝒯 x)).A a).Sel) d) (q' : ℕ),
      RowVisitsAt code act (RW x).inProgram (RW x).outP (RW x).ws (fun a => ((𝒯 x)).A a) (𝕋ℍ x) carries island
        ((ℝ x).recastAL (𝕒 x)) v q' ∧ IsLeafC v.node ∧ p = EvenProg.rootAt q' v.node :=
    ⟨_, k, RowVisitsAt.recastAL (𝕒 x) (hH x) rfl rfl rfl (RowVisitsAt.comap (𝕔 x) h₁), hleaf, hp⟩
  -- there the program of the data returns the input selection and the output of the leaf
  have hvisW := routeTerm_visW C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop
    couponOutL carries island arity RW harity Tb LB Gl un hun leafRP leafOP islandColP islandTokProgram bits envInP letterP
    letter_run code₀ Cw ew hunlo hS tl loT hcount hτ st tw Γ hop' pv hlo hdual hmate hinj TD htl hloT hvals yP hyP tabP
    htabP (fun x => 𝕋ℍ x) hH x v q' hv hleafv z hz
  rw [hvis] at hvisW
  simp only [Prod.mk.injEq] at hvisW
  obtain ⟨-, hin, hout⟩ := hvisW
  -- the handle at the lifts of the nodes keeps the nodes read
  have hHN : ∀ a c y off ρ' σ, IsLeafC c → RefsIn (𝒬 x) (((𝒯 x)).tm a σ) →
      RefsIn (𝒬 x) (((𝒯 x)).tm a ((𝕋ℍ x) a c y off ρ' σ)) := fun a c y off ρ' σ _ hσ => by
    have h₂ := refsIn_tdHoutLR (T := routeLiftedU C f conj s C₀) (readers := readers)
      (hreaders := hreaders) (un := un) (hun := hun) (act := act) (PT := ℙ𝕋 x) (DT := 𝔻𝕋 x a) (hunlo := hunlo)
      (hS := hS) (hcons := ℍℂ x a) (I := I) (lo₀ := lo₀) (table₀ := table₀) (ws := (RW x).ws)
      (couponOut := couponOut) (cl := cl) (tr := tr) (trLabel := trLabel) (hr := hrd) (couponOutL := couponOutL)
      (code := code) (lo := X.letterOf) (P := (TD x).P₀) (laws := lawsH) (Sx := (𝒬 x))
      (hSc := typedNodeIn_closed (routeLiftedU C f conj s C₀) X.letterOf tl (N x) (TD x).P₀ (hN x))
      (hSr := fun l σ' h => refsIn_retypeRef_zero (T := routeLiftedU C f conj s C₀) (readers := readers)
        (hreaders := hreaders) (un := un) (hun := hun) (act := act) (PT := ℙ𝕋 x) (DT := 𝔻𝕋 x a) (lo := X.letterOf)
        (P := (TD x).P₀) (N := N x) l σ' h)
      (hact1 := act_one_of hτ.act hτ.mul) (stripL := stripL) (Or := Or x a) (Ir := Ir x a) (hOr := hOr x a) (c := c)
      (y := y) (off := off) (ρ := ρ') (σ := σ) (hσ := hσ)
    dsimp only
    show RefsIn _ (rtR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).1
    rw [rtR_val _ _ _ _ _ _ _ _ _ _ _ _ _ (act_one_of hτ.act hτ.mul)]
    exact refsIn_retypeRef_zero (T := routeLiftedU C f conj s C₀) (readers := readers) (hreaders := hreaders)
      (un := un) (hun := hun) (act := act) (PT := ℙ𝕋 x) (DT := 𝔻𝕋 x a) (lo := X.letterOf) (P := (TD x).P₀)
      (N := N x) _ _ h₂
  -- the input selections of the walk read the empty node or typed copies of nodes of the set
  have hG : ∀ a, SelClosed (((𝒯 x)).A a) (fun σ => RefsIn (𝒬 x) (((𝒯 x)).tm a σ)) :=
    fun a => selClosed_reliftTD_zero X.letterOf tl loT hτ (TD x).P₀ ((TD x).D₀ ((𝕔 x) a)) un hcount
      (fun h => (pv x ((𝕔 x) a) h).left) (TD x).κ hun hunlo hlo hdual hmate hS (N x) (hN x)
  have hroot : ∀ a, RefsIn (𝒬 x) (((𝒯 x)).tm a (((ℝ x).recastAL (𝕒 x)).σ a)) := by
    intro a
    rw [RowVisit.recastAL_lit (𝕒 x) (ℝ x) a ((TD x).hσ₀ ((𝕔 x) a))]
    trivial
  have hinv := RowVisitsAt.good (fun a σ => RefsIn (𝒬 x) (((𝒯 x)).tm a σ)) hG hHN hv hroot
  have h0 : addrNode (Equiv.Perm V) 0 = 0 := by simp [addrNode]
  intro r hr
  rw [List.mem_append, refs_eq_of_encTyped hin, refs_eq_of_encTyped hout] at hr
  have hq : r.1 = 0 ∨ TypedNodeIn (Equiv.Perm V) (N x) r.1 := by
    rcases hr with hr | hr
    · exact refsIn_mem_refs (hinv z) r hr
    · exact refsIn_mem_refs (hHN z v.node (v.y z) v.off v.ρ (v.σ z) hleafv (hinv z)) r hr
  rcases hq with h | h
  · rw [h, h0]
    exact hN0
  · exact h.2


include st tw Γ hop' hinj htl hloT hvals hyP htabP hlo hdual hmate in
/-- **Two terms whose annotated tokens the program of the data of a word node returns at a token where the program of
the tokens of the leaves is true refer only to the empty node and to typed copies of nodes of a set closed under the
nodes read and containing the node `0`** (Section 12), at every tuple of the domain where the program of the
data returns them (`routeTerm_refsVis_td_at`, `refsIn_iff_refs`). -/
theorem routeTerm_refsInVis_td
    {mat : ∀ k, Matrix (WordIdx (routeLiftedU C f conj s C₀).dim ((C₀.datum f conj).signature.output k))
      (WordIdx (routeLiftedU C f conj s C₀).dim ((C₀.datum f conj).signature.input k)) L.K}
    (I : (routeLiftedU C f conj s C₀).CouponImage mat) (lo₀ : Letter → Fin (C₀.datum f conj).letters)
    (table₀ : ℕ → (u v : Word) → Option (OExpr (C₀.datum f conj).signature (u.map lo₀) (v.map lo₀)))
    (couponOut : Fin (C.datum f conj).signature.coupons → (C.datum f conj).Perms → SelWord (C.datum f conj) →
      SelWord (C.datum f conj))
    (cl : ℕ → Fin (C.datum f conj).letters) (tr : Letter → ℕ → ℕ) (trLabel : ℕ) (stripL : ℕ → Bool)
    (lawsH : (C.datum f conj).Laws)
    (Or Ir : (x : Context) → (Fin (arity x) → Fin q) → ℕ → DecoSel (C.datum f conj) (C.datum f conj).Perms)
    (N : Context → ℕ → Prop) (hN : ∀ x a c, N x a → c < a → NodeReads (TD x).P₀ a c → N x c)
    (hOr : ∀ x a off, RefsIn (𝒬 x) (Or x a off))
    (hH : ∀ x, HEq (ℍ x) (𝕋ℍ x)) (z₀ : (x : Context) → Fin (arity x) → Fin q) (x : Context) (hN0 : N x 0)
    (hD0x : (𝔇 x) (z₀ x)) (p : ℕ)
    (htok : (tdWordTokP Tb LB Gl (C₀.datum f conj) (Equiv.Perm V) d (routeLiftedU C f conj s C₀) readers hreaders un hun
      act leafRP leafOP islandColP islandTokProgram carries bits envInP X letterP letter_run code code₀
      (moveRtProgram (routeLiftedU C f conj s C₀) readers hreaders un hun act) Cw ew).run
        ((x, List.ofFn ((RW x).cz ((𝕔 x) (z₀ x)))), p) = true)
    (ρ : Equiv.Perm V) (σi σo : (Fin (arity x) → Fin q) → DecoSel (C.datum f conj) (C.datum f conj).Perms)
    (hvis : ∀ z, (𝔇 x) z → (𝕍).run ((x, List.ofFn z), p) =
      (ρ, encTyped (routeLiftedU C f conj s C₀) un (tabP.run x) (σi z),
        encTyped (routeLiftedU C f conj s C₀) un (tabP.run x) (σo z))) :
    ∀ z, (𝔇 x) z → RefsIn (fun j => j = 0 ∨ (j ≠ 0 ∧ N x (addrNode (Equiv.Perm V) j))) (σi z) ∧
      RefsIn (fun j => j = 0 ∨ (j ≠ 0 ∧ N x (addrNode (Equiv.Perm V) j))) (σo z) := by
  intro z hz
  have h : ∀ r ∈ (σi z).refs ++ (σo z).refs, N x (addrNode (Equiv.Perm V) r.1) := fun r hr =>
    routeTerm_refsVis_td_at (st := st) (tw := tw) (Γ := Γ) (hop' := hop') (hinj := hinj) (htl := htl)
    (hlo := hlo) (hdual := hdual) (hmate := hmate) (hloT := hloT) (hvals := hvals) (hyP := hyP) (htabP := htabP)
    (I := I) (lo₀ := lo₀) (table₀ := table₀) (couponOut := couponOut) (cl := cl)
    (tr := tr) (trLabel := trLabel) (stripL := stripL) (lawsH := lawsH) (Or := Or) (Ir := Ir) (N := N) (hN := hN)
    (hOr := hOr) (hH := hH) (z₀ := z₀) (x := x) (hN0 := hN0) (hD0x := hD0x) (p := p) (htok := htok) (ρ := ρ)
    (σi := σi z) (σo := σo z) (z := z) (hz := hz) (hvis := hvis z hz)
    (r := r) (hr := hr) ..
  have hg : ∀ r : ℕ × (C.datum f conj).Perms × Bool, N x (addrNode (Equiv.Perm V) r.1) →
      r.1 = 0 ∨ (r.1 ≠ 0 ∧ N x (addrNode (Equiv.Perm V) r.1)) := fun r hr => by
    by_cases h0 : r.1 = 0
    · exact _root_.Or.inl h0
    · exact _root_.Or.inr ⟨h0, hr⟩
  refine ⟨(refsIn_iff_refs _ (σi z)).mpr fun r hr => hg r (h r (List.mem_append_left _ hr)),
    (refsIn_iff_refs _ (σo z)).mpr fun r hr => hg r (h r (List.mem_append_right _ hr))⟩

end RouteVis

end SymPlGH.Record.Direct
