module

public import SymPlGH.Even.Direct.Route.RouteTermLines
public import SymPlGH.Even.Direct.Even.EvenDatumPrincipal

/-!
# The letters of the word nodes of the walk of a text of the route are lines, on the nonempty domains

Lemmas 14.36 and 14.37, at the typed datum of Lemma 14.24.

A word node is read only at a context whose domain has a point, and the reference tuple lies in every nonempty domain.
At such a context a token where the program of the tokens of the leaves is true is the root of a leaf reached from
the root (`routeTerm_visTok_at`, read at the reference tuple of that context alone), and the letters of the
expansion of the data of every word node are lines (`routeTerm_lineE_guard`, the hypothesis `hlineE` of the term
tables), as in `routeTerm_lineE`: the reference tuple and the program of the tokens enter only at the context of the
node.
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

section Route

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

set_option hygiene false in
/-- The typed terms of the walk of the text at a context. -/
local notation "𝒯" x => routeTermAlg C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop
  couponOutL carries island arity RW harity Tb LB Gl un hun leafRP leafOP islandColP islandTokProgram bits envInP letterP
  letter_run code₀ Cw ew hunlo hS tl loT hcount hτ st tw Γ hop' pv hlo hdual hmate hinj TD x

variable (TD : 𝕋𝔇) (htl : ∀ x, (TD x).tl = tl) (hloT : ∀ x, (TD x).loT = loT)
  (hvals : ∀ x z, (TD x).vals z = fun h => (pv x z h).left)
  (yP : Program (Context × List (Fin q)) (Context × List (Fin d))
    (prodBitEncoding bits (listBitEncoding (finBitEncoding q))) (prodBitEncoding bits (listBitEncoding (finBitEncoding
        d))))
  (hyP : ∀ x a, (𝔇 x) a → yP.run (x, List.ofFn a) = (x, List.ofFn ((RW x).cz ((𝕔 x) a))))
  (tabP : Program Context (List (Equiv.Perm V × Equiv.Perm V)) bits (liftTableBits (Equiv.Perm V)))
  (htabP : ∀ x, tabP.run x = wordPermTable (routeLiftedU C f conj s C₀) X (RW x).ws)

variable {r : ℕ} (hpos : ∀ a, 0 < readers a)
  (hsd : ∀ y, (C.datum f conj).letterSort (loT (dualLetter y)) = (C.datum f conj).letterSort (loT y))
  (hκ : ∀ x i u, TypesNode (routeLiftedU C f conj s C₀) X.letterOf (st x) (tw x) (TD x).P₀ i u →
    TypesNode (routeLiftedU C f conj s C₀) X.letterOf (st x) (tw x) (TD x).P₀ i ((TD x).κ i))
  (hleafU : ∀ x (c : CExpr (C₀.datum f conj).signature), IsLeafC c → (∀ k, c ≠ .occ k) →
    ∀ {E : Σ u v, OExpr (C₀.datum f conj).signature u v} {qs : List ℕ}, CExpr.expandVars X (RW x).ws c = some (E, qs) →
      wordPerm (routeLiftedU C f conj s C₀).σ E.1 = wordPerm (routeLiftedU C f conj s C₀).σ E.2.1)

set_option hygiene false in
/-- The program of the data of a word node at the walk at the typed datum. -/
local notation "𝕍" => termVisP Tb LB Gl (C₀.datum f conj) (Equiv.Perm V) d (routeLiftedU C f conj s C₀) readers hreaders
  un hun act leafRP leafOP islandColP islandTokProgram carries bits envInP X letterP letter_run code code₀ (moveRtProgram
    (routeLiftedU C f conj s C₀) readers hreaders un hun act) yP Cw ew

set_option hygiene false in
/-- The selection algebras of the walk of the text at the cast tuples are those of the typed terms. -/
local notation "𝕒" x => routeAL_termAlg C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op
  hop couponOutL carries island arity RW harity Tb LB Gl un hun leafRP leafOP islandColP islandTokProgram bits envInP letterP
  letter_run code₀ Cw ew hunlo hS tl loT hcount hτ st tw Γ hop' pv hlo hdual hmate hinj TD htl hloT hvals x


set_option hygiene false in
/-- The root of the walk of the text read at the typed terms. -/
local notation "ℝ𝕋" x:max => (ℝ x).recastAL (𝕒 x)

include TD htl hloT hvals in
/-- **At a context whose domain holds the reference tuple, the program of the tokens of the leaves is true only at
the tokens of the roots of the leaves reached from the root** (Lemma 14.36): `routeTerm_visTok` with the reference tuple
and the program of the tokens read at that context alone. -/
theorem routeTerm_visTok_at (wordP : Program (Context × ℕ) Bool (prodBitEncoding bits NB) BB)
    (z₀ : (x : Context) → Fin (arity x) → Fin q)
    (HoutL : (x : Context) → (a : Fin (arity x) → Fin q) → CExpr (C₀.datum f conj).signature → List (Fin d) → ℕ →
      Equiv.Perm V → (((𝒯 x)).A a).Sel → (((𝒯 x)).A a).Sel)
    (hH : ∀ x, HEq (ℍ x) (HoutL x)) (x : Context) (hD0x : (𝔇 x) (z₀ x))
    (hwordPx : ∀ p, wordP.run (x, p) = (tdWordTokP Tb LB Gl (C₀.datum f conj) (Equiv.Perm V) d
      (routeLiftedU C f conj s C₀) readers hreaders un hun act leafRP leafOP islandColP islandTokProgram carries bits envInP X
      letterP letter_run code code₀ (moveRtProgram (routeLiftedU C f conj s C₀) readers hreaders un hun act) Cw ew).run ((x,
        List.ofFn ((RW x).cz ((𝕔 x) (z₀ x)))), p))
    (p : ℕ) (hw : wordP.run (x, p) = true) :
    ∃ (v : RowVisit (C₀.datum f conj).signature (Equiv.Perm V) (Fin (arity x) → Fin q)
        (fun a => (((𝒯 x)).A a).Sel) d) (q' : ℕ),
      RowVisitsAt code act (RW x).inProgram (RW x).outP (RW x).ws (fun a => ((𝒯 x)).A a) (HoutL x) carries island
        ((ℝ x).recastAL (𝕒 x)) v q' ∧ IsLeafC v.node ∧ p = EvenProg.rootAt q' v.node := by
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
    ((hwordPx p).symm.trans hw)
  have h₁ := RowVisitsAt.recastAL (𝕙 x).symm (TD x).hHoutL.symm (TD x).hinP.symm (TD x).houtP.symm (TD x).hws.symm hv₂
  rw [RowVisit.recastAL_symm] at h₁
  exact ⟨_, k, RowVisitsAt.recastAL (𝕒 x) (hH x) rfl rfl rfl (RowVisitsAt.comap (𝕔 x) h₁), hleaf, hp⟩

include htl hloT hvals hyP htabP hpos hsd hκ hleafU in
/-- **The letters of the expansion of the data of every word node of the walk of a text of the route are lines**
(Lemmas 14.36 and 14.37; the hypothesis `hlineE` of the term tables), when a word node is read only
at a context whose domain has a point (`hguard`) and the reference tuple lies in every nonempty domain (`hD0`): at
the context of the node the token is the root of a leaf reached from the root (`routeTerm_visTok_at`), the two terms
of the data are the input selection and the output of the leaf, and the letters of the expansions of the leaves of
the walk are lines, as in `routeTerm_lineE`. -/
theorem routeTerm_lineE_guard
    (HoutL : (x : Context) → (a : Fin (arity x) → Fin q) → CExpr (C₀.datum f conj).signature → List (Fin d) → ℕ →
      Equiv.Perm V → (((𝒯 x)).A a).Sel → (((𝒯 x)).A a).Sel)
    (hH : ∀ x, HEq (ℍ x) (HoutL x))
    (J : (x : Context) → (Fin 4 → Fin (arity x) → Fin q) → Equiv.Perm V → CExpr (C₀.datum f conj).signature →
      (Fin 4 → List (Fin d)) → ℕ → Prop)
    (hP4 : ∀ x (zs : Fin 4 → Fin (arity x) → Fin q), (∀ w, (𝔇 x) (zs w)) →
      (∀ i, zs 3 i = op (zs 0 i) (zs 1 i) (zs 2 i)) →
      TermWalkPar4 X.letterOf tl loT hτ un hcount hun arity st tw (fun x => (TD x).P₀) Γ hq hop'
        (fun x a => pv x ((𝕔 x) a)) (fun x a => (TD x).D₀ ((𝕔 x) a)) (fun x => (TD x).κ) code (fun x => (RW x).inProgram)
        (fun x => (RW x).outP) (X := fun _ => X) (fun x => (RW x).ws) (fun x => 𝒯 x) x zs (HoutL x) (J x zs) (ℝ𝕋 x))
    (rangeTP : Program Context (List ℕ) bits (listBitEncoding NB))
    (wordP : Program (Context × ℕ) Bool (prodBitEncoding bits NB) BB) (z₀ : (x : Context) → Fin (arity x) → Fin q)
    (hD0 : ∀ x z, (𝔇 x) z → (𝔇 x) (z₀ x))
    (hwordP : ∀ x, (∃ z, (𝔇 x) z) → ∀ p, wordP.run (x, p) = (tdWordTokP Tb LB Gl (C₀.datum f conj) (Equiv.Perm V) d
      (routeLiftedU C f conj s C₀) readers hreaders un hun act leafRP leafOP islandColP islandTokProgram carries bits envInP X
      letterP letter_run code code₀ (moveRtProgram (routeLiftedU C f conj s C₀) readers hreaders un hun act) Cw ew).run ((x,
        List.ofFn ((RW x).cz ((𝕔 x) (z₀ x)))), p))
    (hguard : ∀ x p, wordP.run (x, p) = true → ∃ z, (𝔇 x) z) :
    ∀ x p, p < (rangeTP.run x).length → wordP.run (x, p) = true → ∀ nd : TermNodeData arity x,
      TermNodeFacts X.letterOf tl loT hτ un hcount hun arity st tw (fun x => (TD x).P₀) Γ hq hop'
        (fun x a => pv x ((𝕔 x) a)) (fun x a => (TD x).D₀ ((𝕔 x) a)) (fun x => (TD x).κ) (fun x => 𝔇 x) 𝕍 tabP x p
          nd →
      ∀ a ∈ nd.E.1 ++ nd.E.2.1, ∀ l, M.isLine ((routeLiftedU C f conj s C₀).lo l a) := by
  intro x p _ hw nd hf
  obtain ⟨z₁, hz₁⟩ := hguard x p hw
  have hD0x : (𝔇 x) (z₀ x) := hD0 x z₁ hz₁
  obtain ⟨v, q', hv, hleaf, rfl⟩ := routeTerm_visTok_at C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X
    Asel Φ words op hop couponOutL carries island arity RW harity Tb LB Gl un hun leafRP leafOP islandColP islandTokProgram
    bits envInP letterP letter_run code₀ Cw ew hunlo hS tl loT hcount hτ st tw Γ hop' pv hlo hdual hmate hinj TD htl
    hloT hvals wordP z₀ HoutL hH x hD0x (hwordP x ⟨z₁, hz₁⟩) _ hw
  have hvisW : ∀ z, (𝔇 x) z → (𝕍).run ((x, List.ofFn z), EvenProg.rootAt q' v.node) =
      (v.ρ, encTyped (routeLiftedU C f conj s C₀) un (tabP.run x) (((𝒯 x)).tm z (v.σ z)),
        encTyped (routeLiftedU C f conj s C₀) un (tabP.run x)
          (((𝒯 x)).tm z (HoutL x z v.node (v.y z) v.off v.ρ (v.σ z)))) :=
    fun z hz => routeTerm_visW C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop
      couponOutL carries island arity RW harity Tb LB Gl un hun leafRP leafOP islandColP islandTokProgram bits envInP letterP
      letter_run code₀ Cw ew hunlo hS tl loT hcount hτ st tw Γ hop' pv hlo hdual hmate hinj TD htl hloT hvals yP hyP
      tabP htabP HoutL hH x v q' hv hleaf z hz
  have hvis := hvisW (z₀ x) hD0x
  rw [hf.vis (z₀ x) hD0x] at hvis
  simp only [Prod.mk.injEq] at hvis
  obtain ⟨-, hin, hout⟩ := hvis
  have h₁ := RowVisitsAt.recastAL (𝕒 x).symm (hH x).symm rfl rfl rfl hv
  rw [RowVisit.recastAL_symm] at h₁
  obtain ⟨v₁, hv₁, hv₁e⟩ := RowVisitsAt.exists_comap (𝕔 x) h₁
  have hnode : v.node = v₁.node := congrArg RowVisit.node hv₁e
  obtain ⟨E, ps, hE₁⟩ := expands_of_rowVisits code act (RW x).inProgram (RW x).outP (RW x).ws (RW x).AL (RW x).HoutL carries
    island X (RW x).root ⟨_, _, (RW x).hE⟩ v₁ hv₁.row_visits
  have hE : CExpr.expandVars X (RW x).ws v.node = some (E, ps) := by
    rw [hnode]
    exact hE₁
  have hl := (RW x).hleaf v₁ hv₁.row_visits (isEvalLeaf_of_isLeafC carries island (hnode ▸ hleaf)) hE₁
  have hF := termNodeFacts_visit (lo := X.letterOf) (tl := tl) (loT := loT) (hτ := hτ) (untyped := un)
    (hcount := hcount) (hun := hun) (arity := arity) (st := st) (tw := tw) (P := fun x => (TD x).P₀) (Γ := Γ)
    (hq := hq) (hop := hop') (pv := fun x a => pv x ((𝕔 x) a)) (D₀ := fun x a => (TD x).D₀ ((𝕔 x) a))
    (κ := fun x => (TD x).κ) (𝔻 := fun x => 𝔇 x) (visP := 𝕍) (tabP := tabP) (hlo := hlo) (hdual := hdual)
    (hmate := hmate) (hunlo := hunlo) (hpos := hpos) (hsd := hsd) (hκ := hκ) (hinj := hinj) (code := code)
    (inProgram := fun x => (RW x).inProgram) (outP := fun x => (RW x).outP) (X := fun _ => X) (ws := fun x => (RW x).ws)
    (hinP := fun x => (RW x).hinP) (houtP := fun x => (RW x).houtP) (hleafU := hleafU)
    (carries := fun _ => carries) (island := fun _ => island) (𝒜 := fun x => 𝒯 x) (x := x) (HoutL := HoutL x)
    (J := J x) (v₀ := ℝ𝕋 x)
    (hlet := fun v' q'' hv' _ _ hE' z' hz' => routeTerm_let C f conj s laws C₀ A act readers hreaders hq code hrd hrL M
      τ X Asel Φ words op hop couponOutL carries island arity RW harity Tb LB Gl un hun leafRP leafOP islandColP
      islandTokProgram bits envInP letterP letter_run code₀ Cw ew hunlo hS tl loT hcount hτ st tw Γ hop' pv hlo hdual hmate
      hinj TD htl hloT hvals HoutL J hP4 x v' q'' hv' hE' z' hz')
    (hP4 := hP4 x) (hv := hv) (hleaf := hleaf) (hE := hE) (hvisW := hvisW)
  have e1 : nd.E.1 = E.1 := by
    rw [← hf.letIn (z₀ x) hD0x, eq_of_encTyped hin]
    exact hF.letIn (z₀ x) hD0x
  have e2 : nd.E.2.1 = E.2.1 := by
    rw [← hf.letOut (z₀ x) hD0x, eq_of_encTyped hout]
    exact hF.letOut (z₀ x) hD0x
  intro a ha l
  rcases List.mem_append.mp ha with ha | ha
  · rw [e1] at ha
    exact hl.2.1 a ha l
  · rw [e2] at ha
    exact hl.2.2 a ha l

end Route

end SymPlGH.Record.Direct
