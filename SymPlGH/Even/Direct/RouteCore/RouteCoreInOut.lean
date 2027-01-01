module

public import SymPlGH.Even.Direct.RouteCore.RouteCoreValues
public import SymPlGH.Evaluation.Odd.Record.Row.RowWalkFields

/-!
# The input letter and the output selected word of an island core reached by the walk of the route

Lemma 14.37 (the closure of the chart `[Nᵛ] → [Aᵛ, A]`; the external line calculation treats an island as one node),
Lemma 14.36 (at an island core the support of the enlarged root row `u_c` is read off the input letter of the core),
read in the labelled frame of Section 14.

At an island core reached by the walk of the text on the tuples of the record, the input selected word has the input
letters of the expansion of the core (`routeCoreStart_inLetters`). An island core is a leaf of the evaluator
(`isEvalLeaf_island`), so its port words are line letters at every lift (the field `hleaf` of the walk): an input slot
of the core has the input letter of its expansion and its typed letter at the left lift of the input word is a line
(`routeCoreStart_inLine`). The output selected word of the core read on its input moved by `1` is the lifted output of
the expansion at every consistent labelling agreeing with the codes of the core and with the turns of the oracle, where
the invariant of the walk holds (`RowVisit.outOL_moved_spec`), and its selected word at the left lift of the output word
is a word of line letters (`routeCoreStart_outSel`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen SymPlGH.Statement
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Complexity.Structured

section EvalLeaf

variable {n : ℕ}

/-- **An island core is a leaf of the evaluator.** -/
theorem isEvalLeaf_island {S : CouponSignature n} {carries : Fin S.coupons → Bool} {island : CExpr S → Bool}
    {cl U : CExpr S} (hI : island (.comp cl U) = true) : IsEvalLeaf carries island (.comp cl U) := by
  show (island (.comp cl U) || occReadNode carries cl U) = true
  rw [hI]
  rfl

end EvalLeaf

section CoreInOut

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
local notation "𝔻" x => RouteD C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop
  couponOutL carries island arity RW harity x
set_option hygiene false in
/-- The root at the cast tuples of a context. -/
local notation "ℝ" x => routeWalkRoot C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op
  hop couponOutL carries island arity RW harity x
set_option hygiene false in
/-- The oracle at the cast tuples of a context. -/
local notation "𝕆" x => routeO C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop
  couponOutL carries island arity RW harity x
set_option hygiene false in
/-- The lifted letters of the route. -/
local notation "𝕋" => routeLiftedU C f conj s C₀

variable (hcount : ∀ x, 0 < (C.datum f conj).readerCount x)
  (hτ : SlotTwist (routeLiftedU C f conj s C₀) A act readers hreaders τ)
  (hΦall : ∀ x, (C.datum f conj).letterSort x ∈ Φ) (hτΦ : ∀ t x, (τ t x).1 ∈ Φ ↔ x.1 ∈ Φ)
  (hpos : ∀ a, 0 < readers a)
  (couponLetters : ∀ ρ k g (tu : TSel readers), tu.letters = (C₀.datum f conj).signature.input k →
    (couponOutL ρ k g tu).letters = (C₀.datum f conj).signature.output k) (hact1 : ∀ t, act t 1 = 1)

include hcount hτ hΦall hτΦ hpos couponLetters hact1 in
/-- **The input slot of an island core reached by the walk of the text has the input letter of its expansion, a line
at the left lift of the input word** (Lemma 14.37): the letters of the input selected word are the input letters of
the expansion (`routeCoreStart_inLetters`), and the core is a leaf of the evaluator reached by the walk, whose port
words are line letters at every lift (the field `hleaf` of the walk). -/
theorem routeCoreStart_inLine (x : Context)
    {v : RowVisit (C₀.datum f conj).signature (Equiv.Perm V) (Fin (arity x) → Fin q) (fun z => ((𝔸 x) z).Sel) d}
    (hv : RowVisits code act (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x) (ℍ x) carries island (ℝ x) v)
    {cl U : CExpr (C₀.datum f conj).signature} (hn : v.node = .comp cl U) (hI : island (.comp cl U) = true)
    (inL : (Fin (arity x) → Fin q) → Σ a : Fin (C₀.datum f conj).letters, Fin (readers a))
    (hinL : ∀ a, (𝔻 x) a → ((𝔸 x) a).den (v.σ a) = [inL a]) :
    ∀ a, (𝔻 x) a → ∀ (E : Σ u v, OExpr (C₀.datum f conj).signature u v) (ps : List ℕ),
      CExpr.expandVars X (RW x).ws v.node = some (E, ps) →
        [inL a].map Sigma.fst = E.1 ∧ M.isLine ((𝕋).lo (leftLift (𝕋).σ E.1 v.ρ) (inL a).1) := by
  intro a ha E ps hE
  have hl := routeCoreStart_inLetters C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op
    hop couponOutL carries island arity RW harity hcount hτ hΦall hτΦ hpos couponLetters hact1 x hv hE a ha
  rw [hinL a ha] at hl
  refine ⟨hl, ?_⟩
  obtain ⟨v₁, hv₁, rfl⟩ := RowVisits.exists_comap (𝕔 x) hv
  have hn₁ : v₁.node = .comp cl U := hn
  have hev : IsEvalLeaf carries island v₁.node := by
    rw [hn₁]
    exact isEvalLeaf_island hI
  have hlf := ((RW x).hleaf v₁ hv₁ hev hE).2.1
  exact hlf (inL a).1 (by rw [← hl]; exact List.mem_singleton_self _) _

include hcount hτ hΦall hτΦ hpos couponLetters hact1 in
/-- **The output selected word of an island core reached by the walk of the text** (Lemmas 14.36 and 14.37): read on
its input moved by `1`, at every tuple of the domain and every consistent labelling of its expansion at its lift
agreeing with its codes and with the turns of the oracle, it is the lifted output of the expansion on its input slot
moved by `1` at the left lift of the input word (`RowVisit.outOL_moved_spec`, where the invariant of the walk
holds); its selected word at the left lift of the output word is a word of line letters, the output letters of the
expansion being lines at every lift (the field `hleaf` of the walk). -/
theorem routeCoreStart_outSel (x : Context)
    {v : RowVisit (C₀.datum f conj).signature (Equiv.Perm V) (Fin (arity x) → Fin q) (fun z => ((𝔸 x) z).Sel) d}
    (hv : RowVisits code act (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x) (ℍ x) carries island (ℝ x) v)
    {cl U : CExpr (C₀.datum f conj).signature} (hn : v.node = .comp cl U) (hI : island (.comp cl U) = true)
    (inL : (Fin (arity x) → Fin q) → Σ a : Fin (C₀.datum f conj).letters, Fin (readers a))
    (hinL : ∀ a, (𝔻 x) a → ((𝔸 x) a).den (v.σ a) = [inL a]) :
    ∀ a, (𝔻 x) a → ∀ (E : Σ u v, OExpr (C₀.datum f conj).signature u v) (ps : List ℕ),
      CExpr.expandVars X (RW x).ws v.node = some (E, ps) →
      ∀ ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (C.datum f conj).Perms readers E.2.2,
        (C.datum f conj).LiftConsistentNode laws (𝕋).dim (𝕋).σ ((𝕋).passage laws) (routeMat C₀ f conj) A act readers
          v.ρ E.2.2 ℓ →
        Agrees code hrL E.2.2 ℓ ps (v.y a) →
        Agrees code hrL E.2.2 ℓ (wordCoords (RW x).ws X (RW x).wp v.node)
          (oracleTurns hrd Asel ((𝕆 x) a) v.node v.off) →
        ((𝔸 x) a).den (outOL code act (RW x).inProgram (RW x).outP (RW x).ws ((𝔸 x) a) ((ℍ x) a) v.node (v.y a) v.off
            v.ρ (((𝔸 x) a).move 1 (permLift ((RW x).inProgram v.node) v.ρ) (v.σ a))) =
          (𝕋).outSelL readers hreaders couponOutL v.ρ E.2.2 ℓ
            ((𝕋).moveSel readers hreaders 1 (leftLift (𝕋).σ E.1 v.ρ) [inL a]) ∧
        ∀ x' ∈ (𝕋).selWord readers hreaders (((𝔸 x) a).den (outOL code act (RW x).inProgram (RW x).outP (RW x).ws ((𝔸 x) a)
            ((ℍ x) a) v.node (v.y a) v.off v.ρ (((𝔸 x) a).move 1 (permLift ((RW x).inProgram v.node) v.ρ) (v.σ a))))
            (leftLift (𝕋).σ E.2.1 v.ρ), M.isLine x'.1 := by
  intro a ha E ps hE ℓ hc hy hw
  have hl := routeCoreStart_inLetters C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op
    hop couponOutL carries island arity RW harity hcount hτ hΦall hτΦ hpos couponLetters hact1 x hv hE a ha
  rw [hinL a ha] at hl
  have heu : TSel.letters ((𝕋).moveSel readers hreaders 1 (leftLift (𝕋).σ E.1 v.ρ) [inL a]) = E.1 :=
    ((𝕋).letters_moveSel readers hreaders 1 _ _).trans hl
  have hev' := (𝕋).letters_outSelL (hreaders := hreaders) couponLetters v.ρ E.2.2 ℓ _ heu
  obtain ⟨v₁, hv₁, rfl⟩ := RowVisits.exists_comap (𝕔 x) hv
  have hn₁ : v₁.node = .comp cl U := hn
  have hev : IsEvalLeaf carries island v₁.node := by
    rw [hn₁]
    exact isEvalLeaf_island hI
  have hlf := ((RW x).hleaf v₁ hv₁ hev hE).2.2
  have htop := leafTop_eq_one (T := 𝕋) (readers := readers) (act := act) (X := X)
    (ws := (RW x).ws) (laws := laws) (mat := routeMat C₀ f conj) (A := A) hact1 (RW x).hnat
  have hσ : ((RW x).AL ((𝕔 x) a)).den (v₁.σ ((𝕔 x) a)) = [inL a] := hinL a ha
  have htu : ((RW x).AL ((𝕔 x) a)).den (((RW x).AL ((𝕔 x) a)).move 1 (permLift ((RW x).inProgram v₁.node) v₁.ρ)
      (v₁.σ ((𝕔 x) a))) = (𝕋).moveSel readers hreaders 1 (leftLift (𝕋).σ E.1 v₁.ρ) [inL a] := by
    rw [((RW x).AL ((𝕔 x) a)).den_move, (RW x).hinP v₁.node hE, hσ]
    rfl
  have hsv := RowVisit.outOL_moved_spec (T := 𝕋) (readers := readers) (hreaders := hreaders)
    (mat := routeMat C₀ f conj) (A := A) (act := act) (couponOutL := couponOutL) (code := code) (hr := hrd)
    (hrL := hrL) (X := X) (ws := (RW x).ws) (wp := (RW x).wp) (Asel := Asel) (O := (RW x).O) (AL := (RW x).AL)
    (D := (RW x).D) (inProgram := (RW x).inProgram) (outP := (RW x).outP) (HoutL := (RW x).HoutL) (carries := carries)
    (island := island) (v₀ := (RW x).root) (couponLetters := couponLetters) (hinP := (RW x).hinP)
    (houtP := (RW x).houtP) (htop := htop) (hwb := (RW x).hwb) (Q := (RW x).Q) (hQc := (RW x).hQc)
    (hQt := (RW x).hQt) (hQ1 := (RW x).hQ1) (hact1 := hact1) (hQ₀ := (RW x).hQ₀) (Qo := (RW x).Qo)
    (hout := (RW x).hout) (hfit₀ := (RW x).hfit₀) hv₁ ((𝕔 x) a) ha hE ℓ hc hy hw _ htu heu
  refine ⟨hsv, ?_⟩
  exact (congrArg (fun t => ∀ x' ∈ (𝕋).selWord readers hreaders t (leftLift (𝕋).σ E.2.1 v₁.ρ), M.isLine x'.1)
    hsv).mpr (LiftedLetters.lines_selWord (𝕋) readers hreaders hlf _ _ hev')

end CoreInOut

end SymPlGH.Record.Direct
