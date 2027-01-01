module

public import SymPlGH.Even.Direct.RouteWalk.RouteWalkAt
public import SymPlGH.Evaluation.Odd.Record.Row.RowVisitComap
public import SymPlGH.Evaluation.Odd.Record.Row.RowUnionBlocks

/-!
# The walk of the supports of the route on the tuples of the record

Lemma 14.36: the support witness of
the record of the text on the tuples of its variables.

The record of the text at a context is read on the tuples of the blocks of the kinds of its variables, whose number is
the number of the coordinates of the tuples of the text (`harity`). The walk of the supports at a context
(`RouteWalkAt`) is read on these tuples through the cast of their coordinates (`routeCast`, `RowVisit.comap`): its
selection algebras, output handles, oracle and domain at the cast tuples (`routeAL`, `routeHoutL`, `routeO`, `RouteD`)
and its root (`routeWalkRoot`). The fields of the fold at the nodes are those of the walk of the text at the cast
tuples: the identities at old-only compositions and tensor products (`routeSupport_comp`, `routeSupport_compO`,
`routeSupport_tens`, `routeSupport_tensO`),
the preservation of the supports and the output classes (`routeSupport_closedS`, `routeSupport_closedO`), and the
blocks of the leaves of kind F, the template of the tables of their legs (`routeSupport_leafF`), and of the identities,
the unions of the tables of the terms of their inputs (`routeSupport_identity`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen SymPlGH.Statement
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Complexity.Structured

section Walk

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

/-- **The cast of the tuples of the record to the tuples of the text** at a context. -/
def routeCast (x : Context) (z : Fin (arity x) → Fin q) : RouteTuples C f conj s laws C₀ hq X (RW x).ws (RW x).hE :=
  fun i => z (Fin.cast (harity x).symm i)

/-- The selection algebras at the cast tuples. -/
abbrev routeAL (x : Context) (z : Fin (arity x) → Fin q) :
    LiftSelAlg (C₀.datum f conj).letters readers (C.datum f conj).Perms (Equiv.Perm V)
      ((routeLiftedU C f conj s C₀).moveSel readers hreaders) :=
  (RW x).AL (routeCast C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop couponOutL
    carries island arity RW harity x z)

/-- The output handles at the cast tuples. -/
abbrev routeHoutL (x : Context) (z : Fin (arity x) → Fin q) : CExpr (C₀.datum f conj).signature → List (Fin d) → ℕ →
    Equiv.Perm V → (routeAL C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop
      couponOutL carries island arity RW harity x z).Sel →
    (routeAL C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop couponOutL carries
      island arity RW harity x z).Sel :=
  (RW x).HoutL (routeCast C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop couponOutL
    carries island arity RW harity x z)

/-- The oracle at the cast tuples. -/
abbrev routeO (x : Context) (z : Fin (arity x) → Fin q) : ℕ → Asel.Sel :=
  (RW x).O (routeCast C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop couponOutL
    carries island arity RW harity x z)

/-- The domain at the cast tuples. -/
abbrev RouteD (x : Context) (z : Fin (arity x) → Fin q) : Prop :=
  (RW x).D (routeCast C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop couponOutL
    carries island arity RW harity x z)

/-- The root of the walk at the cast tuples. -/
abbrev routeWalkRoot (x : Context) :
    RowVisit (C₀.datum f conj).signature (Equiv.Perm V) (Fin (arity x) → Fin q)
      (fun z => (routeAL C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop couponOutL
        carries island arity RW harity x z).Sel) d :=
  (RW x).root.comap (routeCast C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop
    couponOutL carries island arity RW harity x)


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
/-- The oracle at the cast tuples of a context. -/
local notation "𝕆" x => routeO C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop
  couponOutL carries island arity RW harity x
set_option hygiene false in
/-- The domain at the cast tuples of a context. -/
local notation "𝔻" x => RouteD C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop
  couponOutL carries island arity RW harity x
set_option hygiene false in
/-- The root at the cast tuples of a context. -/
local notation "ℝ" x => routeWalkRoot C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op
  hop couponOutL carries island arity RW harity x

variable (laws₀ : (C₀.datum f conj).Laws) (hpos : ∀ a, 0 < readers a)
  (hcount : ∀ x, 0 < (C.datum f conj).readerCount x) (WL : WordLines M) (hsize : ∀ b, 0 < M.size b)
  (hτ : SlotTwist (routeLiftedU C f conj s C₀) A act readers hreaders τ)
  (hΦall : ∀ x, (C.datum f conj).letterSort x ∈ Φ) (hτΦ : ∀ t x, (τ t x).1 ∈ Φ ↔ x.1 ∈ Φ)
  (couponLetters : ∀ ρ k g (tu : TSel readers), tu.letters = (C₀.datum f conj).signature.input k →
    (couponOutL ρ k g tu).letters = (C₀.datum f conj).signature.output k)
  (hact1 : ∀ t, act t 1 = 1)
  (hA : TwistLaws (C.datum f conj) A act) (hT : TwistsLetters A (routeLifted C f conj s) laws)
  (hR : TwistsReaders A (routeLifted C f conj s) readers hreaders)
  (hS : (routeLiftedU C f conj s C₀).ActsOnSorts readers hreaders act)
  (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹) (hA1 : A 1 = 1)
  (hf₀ : ∀ z ∈ C₀.complexData.entries, L.complexEmbedding (f z) = z)
  (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
  {dual : Fin (2 * names.length) → Fin (2 * names.length)} (hL : (routeLifted C f conj s).TotalLines M dual)
  {couponOutLM : Equiv.Perm V → Fin (routeSignatureM C₀ f conj).coupons → (C.datum f conj).Perms →
    TSel readers → TSel readers}
  (hco : ∀ ρ k g tu, couponOutLM ρ ((C₀.datum f conj).embedIdx k) g tu = couponOutL ρ k g tu)

set_option hygiene false in
/-- The visible classes of the reached pairs of the route. -/
local notation "𝒱" => (routeLoopCaps C C₀ f conj s laws A mate hA1 hf₀ hf).visibleReached readers hreaders M hA hT hL

include laws₀ hpos hcount hτ hΦall hτΦ couponLetters hact1 hA hT hR hS mate hA1 hf₀ hf hL hco in
/-- **The support of a composite of the walk at the cast tuples** (Lemma 14.36, the case of a
composition; the field `comp`
of the fold):
that of its first arm and of its second arm on the output of the first (`routeFields_kindO` read through the cast). -/
theorem routeSupport_comp : ∀ x v (g h : CExpr (C₀.datum f conj).signature),
    RowVisits code act (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x) (ℍ x) carries island (ℝ x) v → v.node = .comp g h →
    (island (.comp g h) || occReadNode carries g h) = false → ∀ col z,
      v.suppAt WL (routeLiftedU C f conj s C₀) readers hreaders (routeMat C₀ f conj) A act couponOutL hsize code hrd hrL
          X (RW x).ws (RW x).wp Asel (𝕆 x) (𝔸 x) (𝔻 x) col z ↔
        (𝔻 x) z ∧ (v.compL (𝔸 x) g).suppAt WL (routeLiftedU C f conj s C₀) readers hreaders (routeMat C₀ f conj) A act
            couponOutL hsize code hrd hrL X (RW x).ws (RW x).wp Asel (𝕆 x) (𝔸 x) (𝔻 x) col z ∧
          (v.compR code act (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x) (ℍ x) g h).suppAt WL (routeLiftedU C f conj s C₀)
            readers hreaders (routeMat C₀ f conj) A act couponOutL hsize code hrd hrL X (RW x).ws (RW x).wp Asel
            (𝕆 x) (𝔸 x) (𝔻 x) col z := by
  intro x v g h hv hn hi col z
  obtain ⟨v₁, hv₁, rfl⟩ := RowVisits.exists_comap (𝕔 x) hv
  exact (routeFields_kindO (C := C) (f := f) (conj := conj) (s := s) (laws := laws) (C₀ := C₀) (A := A) (act := act)
      (readers := readers) (hreaders := hreaders) (hpos := hpos) (hcount := hcount) (hq := hq) (code := code)
      (hrd := hrd) (hrL := hrL) (M := M) (WL := WL) (hsize := hsize) (hτ := hτ) (X := X) (ws := (RW x).ws)
      (wp := (RW x).wp) (Asel := Asel) (inProgram := (RW x).inProgram) (outP := (RW x).outP) (hinP := (RW x).hinP)
      (houtP := (RW x).houtP) (hE := (RW x).hE) (Φ := Φ) (π := (RW x).π) (hτπ := (RW x).hτπ) (hπ := (RW x).hπ)
      (G := (RW x).G) (hΦ := (RW x).hΦ) (words := words) (hΦall := hΦall) (hτΦ := hτΦ) (hop := hop)
      (closed := (RW x).closed) (dflt := (RW x).dflt) (D := (RW x).D) (hD := (RW x).hD) (hDt := (RW x).hDt)
      (cz := (RW x).cz) (hdec := (RW x).hdec) (AL := (RW x).AL) (HoutL := (RW x).HoutL) (couponOutL := couponOutL)
      (couponLetters := couponLetters) (O := (RW x).O) (Qo := (RW x).Qo) (Q := (RW x).Q) (hQc := (RW x).hQc)
      (hQt := (RW x).hQt) (hQ1 := (RW x).hQ1) (hcQ := (RW x).hcQ) (htQ := (RW x).htQ) (hact1 := hact1) (hwb := (RW
        x).hwb) (hout := (RW x).hout)
      (hcoup := (RW x).hcoup) (hnat := (RW x).hnat) (hunt := (RW x).hunt) (off₀ := (RW x).off₀) (σ₀ := (RW x).σ₀)
      (hQ₀ := (RW x).hQ₀) (hden₀ := (RW x).hden₀) (hfit₀ := (RW x).hfit₀) (ℓ₀ := (RW x).ℓ₀) (hℓ₀ := (RW x).hℓ₀)
      (sv := (RW x).sv) (Wm := (RW x).Wm) (lit := (RW x).lit) (refOK := (RW x).refOK) (htv := (RW x).htv)
      (hrail := (RW x).hrail) (hcover₀ := (RW x).hcover₀)
      (carries := carries) (island := island) (laws₀ := laws₀)
    hA hT hR hS mate hA1 hf₀ hf hL hco (RW x).hleaf).1 v₁ g h hv₁ hn hi col ((𝕔 x) z)

include laws₀ hpos hcount WL hsize hτ hΦall hτΦ couponLetters hact1 hR hS hco in
/-- **The output class of a composite of the walk at the cast tuples** (Lemma 14.36; the field `compO` of the fold):
that of its second arm. -/
theorem routeSupport_compO : ∀ x v (g h : CExpr (C₀.datum f conj).signature),
    RowVisits code act (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x) (ℍ x) carries island (ℝ x) v → v.node = .comp g h →
    (island (.comp g h) || occReadNode carries g h) = false → ∀ col Kc z,
      v.outCls (routeLiftedU C f conj s C₀) readers hreaders code act (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x) (ℍ x) 𝒱
          (𝔻 x) col Kc z ↔
        (𝔻 x) z ∧ (v.compR code act (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x) (ℍ x) g h).outCls
          (routeLiftedU C f conj s C₀) readers hreaders code act (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x) (ℍ x) 𝒱 (𝔻 x)
          col Kc z := by
  intro x v g h hv hn _ col Kc z
  obtain ⟨v₁, hv₁, rfl⟩ := RowVisits.exists_comap (𝕔 x) hv
  exact (routeFields_kindO (C := C) (f := f) (conj := conj) (s := s) (laws := laws) (C₀ := C₀) (A := A) (act := act)
      (readers := readers) (hreaders := hreaders) (hpos := hpos) (hcount := hcount) (hq := hq) (code := code)
      (hrd := hrd) (hrL := hrL) (M := M) (WL := WL) (hsize := hsize) (hτ := hτ) (X := X) (ws := (RW x).ws)
      (wp := (RW x).wp) (Asel := Asel) (inProgram := (RW x).inProgram) (outP := (RW x).outP) (hinP := (RW x).hinP)
      (houtP := (RW x).houtP) (hE := (RW x).hE) (Φ := Φ) (π := (RW x).π) (hτπ := (RW x).hτπ) (hπ := (RW x).hπ)
      (G := (RW x).G) (hΦ := (RW x).hΦ) (words := words) (hΦall := hΦall) (hτΦ := hτΦ) (hop := hop)
      (closed := (RW x).closed) (dflt := (RW x).dflt) (D := (RW x).D) (hD := (RW x).hD) (hDt := (RW x).hDt)
      (cz := (RW x).cz) (hdec := (RW x).hdec) (AL := (RW x).AL) (HoutL := (RW x).HoutL) (couponOutL := couponOutL)
      (couponLetters := couponLetters) (O := (RW x).O) (Qo := (RW x).Qo) (Q := (RW x).Q) (hQc := (RW x).hQc)
      (hQt := (RW x).hQt) (hQ1 := (RW x).hQ1) (hcQ := (RW x).hcQ) (htQ := (RW x).htQ) (hact1 := hact1) (hwb := (RW
        x).hwb) (hout := (RW x).hout)
      (hcoup := (RW x).hcoup) (hnat := (RW x).hnat) (hunt := (RW x).hunt) (off₀ := (RW x).off₀) (σ₀ := (RW x).σ₀)
      (hQ₀ := (RW x).hQ₀) (hden₀ := (RW x).hden₀) (hfit₀ := (RW x).hfit₀) (ℓ₀ := (RW x).ℓ₀) (hℓ₀ := (RW x).hℓ₀)
      (sv := (RW x).sv) (Wm := (RW x).Wm) (lit := (RW x).lit) (refOK := (RW x).refOK) (htv := (RW x).htv)
      (hrail := (RW x).hrail) (hcover₀ := (RW x).hcover₀)
      (carries := carries) (island := island) (laws₀ := laws₀)
    hA hT hR hS mate hA1 hf₀ hf hL hco (RW x).hleaf).2.1 v₁ g h hv₁ hn col Kc ((𝕔 x) z)

include laws₀ hpos hcount WL hsize hτ hΦall hτΦ couponLetters hact1 hR hS hco in
/-- **The support of a tensor product of the walk at the cast tuples** (Lemma 14.36, the case of a
composition; the field
`tens` of the
fold): the union over the output classes of its right arm of the supports of the right arm at the column and of the
left arm at the representative. -/
theorem routeSupport_tens : ∀ x v (g h : CExpr (C₀.datum f conj).signature),
    RowVisits code act (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x) (ℍ x) carries island (ℝ x) v → v.node = .tensor g h →
    ∀ col z,
      v.suppAt WL (routeLiftedU C f conj s C₀) readers hreaders (routeMat C₀ f conj) A act couponOutL hsize code hrd hrL
          X (RW x).ws (RW x).wp Asel (𝕆 x) (𝔸 x) (𝔻 x) col z ↔
        (𝔻 x) z ∧ ∃ Kc, (v.tensorR (RW x).ws (𝔸 x) g h).outCls (routeLiftedU C f conj s C₀) readers hreaders code act
            (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x) (ℍ x) 𝒱 (𝔻 x) col Kc z ∧
          (v.tensorR (RW x).ws (𝔸 x) g h).suppAt WL (routeLiftedU C f conj s C₀) readers hreaders (routeMat C₀ f conj)
            A act couponOutL hsize code hrd hrL X (RW x).ws (RW x).wp Asel (𝕆 x) (𝔸 x) (𝔻 x) col z ∧
          (v.tensorL code act (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x) g h).suppAt WL (routeLiftedU C f conj s C₀)
            readers hreaders (routeMat C₀ f conj) A act couponOutL hsize code hrd hrL X (RW x).ws (RW x).wp Asel
            (𝕆 x) (𝔸 x) (𝔻 x) ((𝒱).rep Kc).2 z := by
  intro x v g h hv hn col z
  obtain ⟨v₁, hv₁, rfl⟩ := RowVisits.exists_comap (𝕔 x) hv
  exact (routeFields_kindO (C := C) (f := f) (conj := conj) (s := s) (laws := laws) (C₀ := C₀) (A := A) (act := act)
      (readers := readers) (hreaders := hreaders) (hpos := hpos) (hcount := hcount) (hq := hq) (code := code)
      (hrd := hrd) (hrL := hrL) (M := M) (WL := WL) (hsize := hsize) (hτ := hτ) (X := X) (ws := (RW x).ws)
      (wp := (RW x).wp) (Asel := Asel) (inProgram := (RW x).inProgram) (outP := (RW x).outP) (hinP := (RW x).hinP)
      (houtP := (RW x).houtP) (hE := (RW x).hE) (Φ := Φ) (π := (RW x).π) (hτπ := (RW x).hτπ) (hπ := (RW x).hπ)
      (G := (RW x).G) (hΦ := (RW x).hΦ) (words := words) (hΦall := hΦall) (hτΦ := hτΦ) (hop := hop)
      (closed := (RW x).closed) (dflt := (RW x).dflt) (D := (RW x).D) (hD := (RW x).hD) (hDt := (RW x).hDt)
      (cz := (RW x).cz) (hdec := (RW x).hdec) (AL := (RW x).AL) (HoutL := (RW x).HoutL) (couponOutL := couponOutL)
      (couponLetters := couponLetters) (O := (RW x).O) (Qo := (RW x).Qo) (Q := (RW x).Q) (hQc := (RW x).hQc)
      (hQt := (RW x).hQt) (hQ1 := (RW x).hQ1) (hcQ := (RW x).hcQ) (htQ := (RW x).htQ) (hact1 := hact1) (hwb := (RW
        x).hwb) (hout := (RW x).hout)
      (hcoup := (RW x).hcoup) (hnat := (RW x).hnat) (hunt := (RW x).hunt) (off₀ := (RW x).off₀) (σ₀ := (RW x).σ₀)
      (hQ₀ := (RW x).hQ₀) (hden₀ := (RW x).hden₀) (hfit₀ := (RW x).hfit₀) (ℓ₀ := (RW x).ℓ₀) (hℓ₀ := (RW x).hℓ₀)
      (sv := (RW x).sv) (Wm := (RW x).Wm) (lit := (RW x).lit) (refOK := (RW x).refOK) (htv := (RW x).htv)
      (hrail := (RW x).hrail) (hcover₀ := (RW x).hcover₀)
      (carries := carries) (island := island) (laws₀ := laws₀)
    hA hT hR hS mate hA1 hf₀ hf hL hco (RW x).hleaf).2.2.1 v₁ g h hv₁ hn col ((𝕔 x) z)

include laws₀ hpos hcount WL hsize hτ hΦall hτΦ couponLetters hact1 hR hS hco in
/-- **The output class of a tensor product of the walk at the cast tuples** (Lemma 14.36; the field `tensO` of the
fold): the union over the output classes of its right arm of the output class of its left arm at the
representative. -/
theorem routeSupport_tensO : ∀ x v (g h : CExpr (C₀.datum f conj).signature),
    RowVisits code act (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x) (ℍ x) carries island (ℝ x) v → v.node = .tensor g h →
    ∀ col Kc z,
      v.outCls (routeLiftedU C f conj s C₀) readers hreaders code act (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x) (ℍ x) 𝒱
          (𝔻 x) col Kc z ↔
        (𝔻 x) z ∧ ∃ Kc', (v.tensorR (RW x).ws (𝔸 x) g h).outCls (routeLiftedU C f conj s C₀) readers hreaders code act
            (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x) (ℍ x) 𝒱 (𝔻 x) col Kc' z ∧
          (v.tensorL code act (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x) g h).outCls (routeLiftedU C f conj s C₀) readers
            hreaders code act (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x) (ℍ x) 𝒱 (𝔻 x) ((𝒱).rep Kc').2 Kc z := by
  intro x v g h hv hn col Kc z
  obtain ⟨v₁, hv₁, rfl⟩ := RowVisits.exists_comap (𝕔 x) hv
  exact (routeFields_kindO (C := C) (f := f) (conj := conj) (s := s) (laws := laws) (C₀ := C₀) (A := A) (act := act)
      (readers := readers) (hreaders := hreaders) (hpos := hpos) (hcount := hcount) (hq := hq) (code := code)
      (hrd := hrd) (hrL := hrL) (M := M) (WL := WL) (hsize := hsize) (hτ := hτ) (X := X) (ws := (RW x).ws)
      (wp := (RW x).wp) (Asel := Asel) (inProgram := (RW x).inProgram) (outP := (RW x).outP) (hinP := (RW x).hinP)
      (houtP := (RW x).houtP) (hE := (RW x).hE) (Φ := Φ) (π := (RW x).π) (hτπ := (RW x).hτπ) (hπ := (RW x).hπ)
      (G := (RW x).G) (hΦ := (RW x).hΦ) (words := words) (hΦall := hΦall) (hτΦ := hτΦ) (hop := hop)
      (closed := (RW x).closed) (dflt := (RW x).dflt) (D := (RW x).D) (hD := (RW x).hD) (hDt := (RW x).hDt)
      (cz := (RW x).cz) (hdec := (RW x).hdec) (AL := (RW x).AL) (HoutL := (RW x).HoutL) (couponOutL := couponOutL)
      (couponLetters := couponLetters) (O := (RW x).O) (Qo := (RW x).Qo) (Q := (RW x).Q) (hQc := (RW x).hQc)
      (hQt := (RW x).hQt) (hQ1 := (RW x).hQ1) (hcQ := (RW x).hcQ) (htQ := (RW x).htQ) (hact1 := hact1) (hwb := (RW
        x).hwb) (hout := (RW x).hout)
      (hcoup := (RW x).hcoup) (hnat := (RW x).hnat) (hunt := (RW x).hunt) (off₀ := (RW x).off₀) (σ₀ := (RW x).σ₀)
      (hQ₀ := (RW x).hQ₀) (hden₀ := (RW x).hden₀) (hfit₀ := (RW x).hfit₀) (ℓ₀ := (RW x).ℓ₀) (hℓ₀ := (RW x).hℓ₀)
      (sv := (RW x).sv) (Wm := (RW x).Wm) (lit := (RW x).lit) (refOK := (RW x).refOK) (htv := (RW x).htv)
      (hrail := (RW x).hrail) (hcover₀ := (RW x).hcover₀)
      (carries := carries) (island := island) (laws₀ := laws₀)
    hA hT hR hS mate hA1 hf₀ hf hL hco (RW x).hleaf).2.2.2 v₁ g h hv₁ hn col Kc ((𝕔 x) z)

include laws₀ hpos hcount hτ hΦall hτΦ couponLetters hact1 hA hT hR mate hA1 hf₀ hf hL hco in
/-- **The supports of the nodes of the walk at the cast tuples at the reached columns are preserved** (Lemma 14.36; the
field `closedS` of the fold): those of the walk of the text, read through the cast of the coordinates. -/
theorem routeSupport_closedS (φK : K' →+* L.K) (hφ : ∀ x, L.complexEmbedding (φK x) = e x)
    (H : TypedCouponsOf C s C₀) (hmal : IsMalTsev op)
    (hfam : ∀ m (F : (Fin m → Fin q) → L.K),
      F ∈ (twPlanarFamily (RecordCodeLegs.ofSlots (C.datum f conj) hq laws) A act).functions m →
        PreservesRelation op (fun a => F a ≠ 0)) :
    ∀ x v, RowVisits code act (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x) (ℍ x) carries island (ℝ x) v → ∀ col,
      PreservesRelation op (v.suppAt WL (routeLiftedU C f conj s C₀) readers hreaders (routeMat C₀ f conj) A act
        couponOutL hsize code hrd hrL X (RW x).ws (RW x).wp Asel (𝕆 x) (𝔸 x) (𝔻 x) col) := by
  intro x v hv col
  obtain ⟨v₁, hv₁, rfl⟩ := RowVisits.exists_comap (𝕔 x) hv
  exact preservesRelation_comp op (𝕔 x) (fun _ _ _ => rfl)
    ((RW x).closedS laws₀ hpos hcount WL hsize hτ hΦall hτΦ couponLetters hact1 hA hT hR mate hA1 hf₀ hf hL φK hφ H
      hmal hfam hco v₁ hv₁ col)

include hpos hcount hτ hΦall hτΦ couponLetters hact1 hR in
/-- **The output classes of the nodes of the walk at the cast tuples at the reached columns are preserved**, for the
visible classes of the reached pairs (Lemma 14.36; the field `closedO` of the fold). -/
theorem routeSupport_closedO (φK : K' →+* L.K) (hφ : ∀ x, L.complexEmbedding (φK x) = e x)
    (H : TypedCouponsOf C s C₀) (hmal : IsMalTsev op)
    (hfam : ∀ m (F : (Fin m → Fin q) → L.K),
      F ∈ (twPlanarFamily (RecordCodeLegs.ofSlots (C.datum f conj) hq laws) A act).functions m →
        PreservesRelation op (fun a => F a ≠ 0)) :
    ∀ x v, RowVisits code act (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x) (ℍ x) carries island (ℝ x) v → ∀ col Kc,
      PreservesRelation op (v.outCls (routeLiftedU C f conj s C₀) readers hreaders code act (RW x).inProgram (RW x).outP
        (RW x).ws (𝔸 x) (ℍ x) 𝒱 (𝔻 x) col Kc) := by
  intro x v hv col Kc
  obtain ⟨v₁, hv₁, rfl⟩ := RowVisits.exists_comap (𝕔 x) hv
  exact preservesRelation_comp op (𝕔 x) (fun _ _ _ => rfl)
    ((RW x).closedO hpos hcount hτ hΦall hτΦ couponLetters hact1 hA hT hR mate hA1 hf₀ hf hL φK hφ H hmal hfam v₁ hv₁
      col Kc)

set_option hygiene false in
/-- The labels of the legs, then the labels of the root and of the terms. -/
local notation "𝔉" => LabelSegment.append (uniformSegment markersP Vals lab queryP read) FR

include hpos hcount WL hsize hτ hΦall hτΦ couponLetters hact1 in
/-- **The block of a leaf of kind F of the walk at the cast tuples denotes its support and its output classes**
(Lemma 14.36, the case of a box of the fixed list; the field `leaves` of the fold at these leaves): its template placed
at the first fibre of its
legs is the block of the tables of its row and of its output at the word program of the text
(`placeTemplate_leafTmplF`), the support and the output classes are these tables at the legs (`routeFields_leafF`), and
the legs of the leaf are the labels of its token (`hlab`), whose fibres come first in the third segment
(`denotesAt_leafBlock_labels`). -/
theorem routeSupport_leafF {bits : BitEncoding Context} {r : ℕ}
    (markersP : Program Context (List Unit) bits (listBitEncoding unitBitEncoding)) (Vals : List (Fin r))
    (lab : (x : Context) → ℕ → (Fin (arity x) → Fin q) → Fin r)
    (queryP : Program ((Context × ℕ) × List (Fin q)) (Fin r) (labelQueryBits bits q) (finBitEncoding r))
    (read : ∀ x ℓ (a : Fin (arity x) → Fin q), queryP.run ((x, ℓ), List.ofFn a) = lab x ℓ a)
    (Wseg Kseg FR : LabelSegment bits q r arity) (VC : WordClasses (routeLiftedU C f conj s C₀) M)
    (x : Context) (rest : FoldDefs r) {B₀ : ℕ} {rel : ℕ → (Fin (arity x) → Fin q) → Prop}
    {v : RowVisit (C₀.datum f conj).signature (Equiv.Perm V) (Fin (arity x) → Fin q) (fun z => ((𝔸 x) z).Sel) d}
    {t : ℕ} (hv : RowVisitsAt code act (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x) (ℍ x) carries island (ℝ x) v t)
    (hF : (∃ k, v.node = .occ k) ∨ IsReaderBlock carries island v.node) (hd : d ≤ r)
    (hs : Fintype.card (Σ a : Fin (C₀.datum f conj).letters, Fin (readers a)) ≤ r) (By Kd : ℕ) (dl : Fin r)
    (hBy : nVars v.node ≤ By) (hKd : inLen (RW x).ws v.node ≤ Kd)
    (hlegs : EvenProg.rootAt t v.node * (By + Kd) + (By + Kd) ≤ (markersP.run x).length)
    (hlab : ∀ j < By + Kd, ∀ z, (𝔻 x) z → lab x (EvenProg.rootAt t v.node * (By + Kd) + j) z =
      legValue By r hd hs dl (v.y z) ((((𝔸 x) z).den (v.σ z)).take Kd) j)
    (hV : ∀ j < By + Kd, ∀ z, (𝔻 x) z → lab x (EvenProg.rootAt t v.node * (By + Kd) + j) z ∈ Vals)
    (hrel : ∀ j < (fibreDefs id (labelsRds Wseg Kseg 𝔉 x) ++ rest).length,
      rel j = FoldRel (𝔻 x) (fun _ _ => False) (labelsLab Wseg Kseg 𝔉 x)
        (fibreDefs id (labelsRds Wseg Kseg 𝔉 x) ++ rest) j)
    (hB₀ : (fibreDefs id (labelsRds Wseg Kseg 𝔉 x) ++ rest).length ≤ B₀)
    (hB : BlockRel M.blocks VC.classes (rel := rel) B₀
      (fun col z => v.suppAt WL (routeLiftedU C f conj s C₀) readers hreaders (routeMat C₀ f conj) A act couponOutL
        hsize code hrd hrL X (RW x).ws (RW x).wp Asel (𝕆 x) (𝔸 x) (𝔻 x) col z)
      (fun col K z => v.outCls (routeLiftedU C f conj s C₀) readers hreaders code act (RW x).inProgram (RW x).outP
        (RW x).ws (𝔸 x) (ℍ x) VC (𝔻 x) col K z)) :
    DenotesAt (𝔻 x) (labelsLab Wseg Kseg 𝔉 x) B₀
      (EvenProg.placeTemplate
        ((thirdFibreBaseProgram Wseg Kseg).run x + EvenProg.rootAt t v.node * (By + Kd) * Vals.length) 0
        (leafTmplF WL (routeLiftedU C f conj s C₀) readers hreaders (routeMat C₀ f conj) A act couponOutL hsize code hrL
          X VC By v.ρ v.node Vals (By + Kd))) rel := by
  obtain ⟨v₁, hv₁, rfl⟩ := RowVisitsAt.exists_comap (𝕔 x) hv
  obtain ⟨E, qs, hE', hS, hO⟩ := routeFields_leafF (C := C) (f := f) (conj := conj) (s := s) (laws := laws)
      (C₀ := C₀) (A := A) (act := act)
      (readers := readers) (hreaders := hreaders) (hpos := hpos) (hcount := hcount) (hq := hq) (code := code)
      (hrd := hrd) (hrL := hrL) (M := M) (WL := WL) (hsize := hsize) (hτ := hτ) (X := X) (ws := (RW x).ws)
      (wp := (RW x).wp) (Asel := Asel) (inProgram := (RW x).inProgram) (outP := (RW x).outP) (hinP := (RW x).hinP)
      (houtP := (RW x).houtP) (hE := (RW x).hE) (Φ := Φ) (π := (RW x).π) (hτπ := (RW x).hτπ) (hπ := (RW x).hπ)
      (G := (RW x).G) (hΦ := (RW x).hΦ) (words := words) (hΦall := hΦall) (hτΦ := hτΦ) (hop := hop)
      (closed := (RW x).closed) (dflt := (RW x).dflt) (D := (RW x).D) (hD := (RW x).hD) (hDt := (RW x).hDt)
      (cz := (RW x).cz) (hdec := (RW x).hdec) (AL := (RW x).AL) (HoutL := (RW x).HoutL) (couponOutL := couponOutL)
      (couponLetters := couponLetters) (O := (RW x).O) (Qo := (RW x).Qo) (Q := (RW x).Q) (hQc := (RW x).hQc)
      (hQt := (RW x).hQt) (hQ1 := (RW x).hQ1) (hact1 := hact1) (hwb := (RW x).hwb) (hout := (RW x).hout)
      (hcoup := (RW x).hcoup) (hnat := (RW x).hnat) (hunt := (RW x).hunt) (off₀ := (RW x).off₀) (σ₀ := (RW x).σ₀)
      (hQ₀ := (RW x).hQ₀) (hden₀ := (RW x).hden₀) (hfit₀ := (RW x).hfit₀) (ℓ₀ := (RW x).ℓ₀) (hℓ₀ := (RW x).hℓ₀)
      (sv := (RW x).sv) (Wm := (RW x).Wm) (lit := (RW x).lit) (refOK := (RW x).refOK) (htv := (RW x).htv)
      (hrail := (RW x).hrail) (hcover₀ := (RW x).hcover₀)
      (carries := carries) (island := island)
    (hcover := (RW x).hcover) VC v₁ hv₁.row_visits hF hd hs By Kd dl hBy hKd
  obtain ⟨hx, hw, hl⟩ := wsIndep_of_leafF [] X (fun _ => []) hF (RW x).ws (RW x).wp
  dsimp only [RowVisit.comap]
  rw [placeTemplate_leafTmplF WL (routeLiftedU C f conj s C₀) readers hreaders (routeMat C₀ f conj) A act couponOutL
    hsize code hrL X VC By v₁.ρ v₁.node Vals (By + Kd) hx hE' hw hl ((RW x).houtP v₁.node hE') _ 0]
  have hlegs' : ∀ z, (𝔻 x) z →
      (List.ofFn fun j : Fin (By + Kd) => lab x (EvenProg.rootAt t v₁.node * (By + Kd) + j) z) =
      List.ofFn fun j : Fin (By + Kd) => legValue By r hd hs dl (v₁.y ((𝕔 x) z))
        ((((RW x).AL ((𝕔 x) z)).den (v₁.σ ((𝕔 x) z))).take Kd) j :=
    fun z hz => List.ofFn_inj.mpr (funext fun j => hlab j j.isLt z hz)
  refine denotesAt_leafBlock_labels markersP Vals lab queryP read Wseg Kseg FR x (𝔻 x) rest
    (EvenProg.rootAt t v₁.node) (By + Kd) (By + Kd) hlegs hrel hB₀ hB hV (fun col z => ?_) (fun col K z => ?_)
  · refine (hS col ((𝕔 x) z)).trans (and_congr_right fun hz => ?_)
    rw [hlegs' z hz]
    exact Iff.rfl
  · refine (hO col K ((𝕔 x) z)).trans (and_congr_right fun hz => ?_)
    rw [hlegs' z hz]
    exact Iff.rfl

include hpos hcount WL hsize hτ hΦall hτΦ couponLetters hact1 hR in
/-- **The block of an identity of the walk at the cast tuples denotes its support and its output classes**
(Lemma 14.36; the field `leaves` of the fold at the identities), for the visible classes of the reached pairs: the
block of unions whose support at a column is the union over the classes of the definitions `idx col K` and whose
output class at a column and a class is the definition `idx col K` (`unionBlock`), when the relation of `idx col K`
is, on the domain, the tuples at which the selected input word of the identity carries the reached column into the
class (the tables of the term of its input, `hTT`), by the rules of the identities (`routeFields_identity`). -/
theorem routeSupport_identity {r₀ : ℕ} (x : Context) (lab : ℕ → (Fin (arity x) → Fin q) → Fin r₀)
    {v : RowVisit (C₀.datum f conj).signature (Equiv.Perm V) (Fin (arity x) → Fin q) (fun z => ((𝔸 x) z).Sel) d}
    {t : ℕ} (hv : RowVisitsAt code act (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x) (ℍ x) carries island (ℝ x) v t)
    {w : ℕ × Bool} (hn : v.node = .identity w) {B₀ : ℕ} {rel : ℕ → (Fin (arity x) → Fin q) → Prop}
    (idx : Fin M.blocks → Fin (𝒱).classes → ℕ) (hidx : ∀ col K, idx col K < B₀)
    (hTT : ∀ col K z, (𝔻 x) z → (rel (idx col K) z ↔ (routeLiftedU C f conj s C₀).Reached M v.ρ col ∧ (𝔻 x) z ∧
      (M.leftOf ((routeLiftedU C f conj s C₀).selWord readers hreaders (((𝔸 x) z).den (v.σ z))
        (leftLift (routeLiftedU C f conj s C₀).σ ((portWordAt (RW x).ws w).map X.letterOf) v.ρ)) col).bind
          ((𝒱).classOf (leftLift (routeLiftedU C f conj s C₀).σ ((portWordAt (RW x).ws w).map X.letterOf) v.ρ)) =
        some K))
    (hB : BlockRel M.blocks (𝒱).classes (rel := rel) B₀
      (fun col z => v.suppAt WL (routeLiftedU C f conj s C₀) readers hreaders (routeMat C₀ f conj) A act couponOutL
        hsize code hrd hrL X (RW x).ws (RW x).wp Asel (𝕆 x) (𝔸 x) (𝔻 x) col z)
      (fun col K z => v.outCls (routeLiftedU C f conj s C₀) readers hreaders code act (RW x).inProgram (RW x).outP
        (RW x).ws (𝔸 x) (ℍ x) 𝒱 (𝔻 x) col K z)) :
    DenotesAt (𝔻 x) lab B₀ (unionBlock M.blocks (𝒱).classes
      (fun col => (List.finRange (𝒱).classes).map fun K => (([] : List ℕ), [idx col K]))
      (fun col K => [(([] : List ℕ), [idx col K])])) rel := by
  obtain ⟨v₁, hv₁, rfl⟩ := RowVisitsAt.exists_comap (𝕔 x) hv
  have hI := routeFields_identity (C := C) (f := f) (conj := conj) (s := s) (laws := laws) (C₀ := C₀) (A := A)
      (act := act)
      (readers := readers) (hreaders := hreaders) (hpos := hpos) (hcount := hcount) (hq := hq) (code := code)
      (hrd := hrd) (hrL := hrL) (M := M) (WL := WL) (hsize := hsize) (hτ := hτ) (X := X) (ws := (RW x).ws)
      (wp := (RW x).wp) (Asel := Asel) (inProgram := (RW x).inProgram) (outP := (RW x).outP) (hinP := (RW x).hinP)
      (houtP := (RW x).houtP) (hE := (RW x).hE) (Φ := Φ) (π := (RW x).π) (hτπ := (RW x).hτπ) (hπ := (RW x).hπ)
      (G := (RW x).G) (hΦ := (RW x).hΦ) (words := words) (hΦall := hΦall) (hτΦ := hτΦ) (hop := hop)
      (closed := (RW x).closed) (dflt := (RW x).dflt) (D := (RW x).D) (hD := (RW x).hD) (hDt := (RW x).hDt)
      (cz := (RW x).cz) (hdec := (RW x).hdec) (AL := (RW x).AL) (HoutL := (RW x).HoutL) (couponOutL := couponOutL)
      (couponLetters := couponLetters) (O := (RW x).O) (Qo := (RW x).Qo) (Q := (RW x).Q) (hQc := (RW x).hQc)
      (hQt := (RW x).hQt) (hQ1 := (RW x).hQ1) (hact1 := hact1) (hwb := (RW x).hwb) (hout := (RW x).hout)
      (hcoup := (RW x).hcoup) (hnat := (RW x).hnat) (hunt := (RW x).hunt) (off₀ := (RW x).off₀) (σ₀ := (RW x).σ₀)
      (hQ₀ := (RW x).hQ₀) (hden₀ := (RW x).hden₀) (hfit₀ := (RW x).hfit₀) (ℓ₀ := (RW x).ℓ₀) (hℓ₀ := (RW x).hℓ₀)
      (sv := (RW x).sv) (Wm := (RW x).Wm) (lit := (RW x).lit) (refOK := (RW x).refOK) (htv := (RW x).htv)
      (hrail := (RW x).hrail) (hcover₀ := (RW x).hcover₀)
      (carries := carries) (island := island)
    hA hT hR mate hA1 hf₀ hf hL (RW x).hleaf v₁ hv₁.row_visits hn
  refine denotesAt_unionBlock M.blocks (𝒱).classes (fun col pc hpc => ?_) (fun col K pc hpc => ?_) hB
    (fun col z => ?_) (fun col K z => ?_)
  · obtain ⟨K, -, rfl⟩ := List.mem_map.mp hpc
    exact ⟨rfl, fun j hj => by rw [List.mem_singleton.mp hj]; exact hidx col K⟩
  · rw [List.mem_singleton.mp hpc]
    exact ⟨rfl, fun j hj => by rw [List.mem_singleton.mp hj]; exact hidx col K⟩
  · refine (hI.1 col ((𝕔 x) z)).trans (and_congr_right fun hz => ⟨fun ⟨K, hK⟩ => ⟨_,
      List.mem_map.mpr ⟨K, List.mem_finRange K, rfl⟩, fun j hj => by
        rw [List.mem_singleton.mp hj]; exact (hTT col K z hz).mpr hK⟩, fun ⟨pc, hpc, hall⟩ => ?_⟩)
    obtain ⟨K, -, rfl⟩ := List.mem_map.mp hpc
    exact ⟨K, (hTT col K z hz).mp (hall _ (List.mem_singleton_self _))⟩
  · refine (hI.2 col K ((𝕔 x) z)).trans ⟨fun h => ⟨h.2.1, _, List.mem_singleton_self _, fun j hj => by
      rw [List.mem_singleton.mp hj]; exact (hTT col K z h.2.1).mpr h⟩, fun ⟨hz, pc, hpc, hall⟩ => ?_⟩
    rw [List.mem_singleton.mp hpc] at hall
    exact (hTT col K z hz).mp (hall _ (List.mem_singleton_self _))

end Walk

end SymPlGH.Record.Direct
