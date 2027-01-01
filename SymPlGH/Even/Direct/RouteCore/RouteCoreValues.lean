module

public import SymPlGH.Even.Direct.RouteCore.RouteCoreTwists
public import SymPlGH.Even.Direct.RouteCore.RouteCoreCongruence
public import SymPlGH.Even.Direct.Route.RouteLegSegment
public import SymPlGH.Even.Direct.RouteCore.RouteCoreDirs
public import SymPlGH.Evaluation.Odd.Record.Core.CoreVisitCongruence

/-!
# The codes, the turn tuples and the output selected words of the visits of the cores of the route

Lemma 14.36 (at an island core the readings at the local legs are positions and lists, whose fibres are computed as
for the positions of the letters), with Lemma 12.4.

At a node reached by the walk of the text on the tuples of the record the codes of the variables are a segment of the
codes of the root, which decode their blocks (`routeCoreStart_y_congruent`), its turn tuple is a segment of that of
the root, whose turns are legs of the labellings of the root (`routeCoreStart_turns_congruent`), and its output
selected word has letters whose position codes combine (`routeCoreStart_sv_congruent`): all label congruences on the
domain. Read through the walk of a core (`coreVisit_y_congruent`, `coreVisit_turns_congruent`,
`coreVisit_sv_congruent`) these hold at every visit reached from the second arm of an island core
(`routeCore_y_congruent`, `routeCore_turns_congruent`, `routeCore_sv_congruent`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen SymPlGH.Statement
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Complexity.Structured

section MoveOne

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n} {H : Type} [Group H]
  {readers : Fin n → ℕ} {d : ℕ} {code : R.Perms ↪ Fin d} {act : H → R.Perms → R.Perms} {inProgram outP : CExpr S → H}
  {ws : WordProgram}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  {Z : Type} {AL : Z → LiftSelAlg n readers R.Perms H mv}
  {HoutL : (z : Z) → CExpr S → List (Fin d) → ℕ → H → (AL z).Sel → (AL z).Sel}
  {carries : Fin S.coupons → Bool} {island : CExpr S → Bool}

/-- **The input selection of a reached node is kept by the move by `1` at the left lift of its input** (Section 14),
on a domain `D`: at the root; along the first arm of a composite, whose input is that of the composite; along the
second arm, where the output of the first arm keeps the re-lift (`RowVisit.CompRelift`); along the first arm of a
tensor product, whose input is moved at its left lift, when a move by `1` after a move at one lift is the first
move; and along the second arm, whose input is the rest of the input moved by `1` (`RowVisit.TensorMoves`). -/
theorem rowVisits_move_one {v₀ v : RowVisit S H Z (fun z => (AL z).Sel) d}
    (hv : RowVisits code act inProgram outP ws AL HoutL carries island v₀ v) (D : Z → Prop)
    (hinC : ∀ f g : CExpr S, inProgram (.comp f g) = inProgram f)
    (hmm : ∀ z (a : R.Perms) (l : H) (x : (AL z).Sel), (AL z).move 1 l ((AL z).move a l x) = (AL z).move a l x)
    (h0 : ∀ z, D z → (AL z).move 1 (permLift (inProgram v₀.node) v₀.ρ) (v₀.σ z) = v₀.σ z)
    (hc : ∀ w, RowVisits code act inProgram outP ws AL HoutL carries island v₀ w → ∀ f g, w.node = .comp f g → ∀ z, D z →
      w.CompRelift readers code act inProgram outP ws AL HoutL f g z)
    (ht : ∀ w, RowVisits code act inProgram outP ws AL HoutL carries island v₀ w → ∀ f g, w.node = .tensor f g →
      ∀ z, D z → w.TensorMoves readers code act inProgram outP ws AL f g z) :
    ∀ z, D z → (AL z).move 1 (permLift (inProgram v.node) v.ρ) (v.σ z) = v.σ z := by
  induction hv with
  | root => exact h0
  | @compL w f g _ hn _ ih =>
      intro z hz
      show (AL z).move 1 (permLift (inProgram f) w.ρ) (w.σ z) = w.σ z
      rw [← hinC f g, ← hn]
      exact ih z hz
  | @compR w f g hw hn _ _ =>
      intro z hz
      exact hc w hw f g hn z hz
  | tensorL _ _ _ =>
      intro z _
      exact hmm z _ _ _
  | @tensorR w f g hw hn ih =>
      intro z hz
      have h1 := (ht w hw f g hn z hz).2
      rw [← hn, ih z hz] at h1
      exact h1.symm

end MoveOne

section CoreValues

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
/-- The walk of the island cores at a context. -/
local notation "𝕎𝕂" x => routeRecordCoreWalk C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ
  words op hop couponOutL carries island arity RW harity x

include harity in
/-- **The codes of a node reached by the walk of the text are label congruences on the domain** (Lemma 14.36): a
segment of the codes of the root, which decode their blocks (`labelCongruence_decodes`), read through the cast. -/
theorem routeCoreStart_y_congruent (x : Context)
    {v : RowVisit (C₀.datum f conj).signature (Equiv.Perm V) (Fin (arity x) → Fin q) (fun z => ((𝔸 x) z).Sel) d}
    (hv : RowVisits code act (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x) (ℍ x) carries island (ℝ x) v) (j : ℕ) :
    SymPlGH.Core.LabelCongruence op (𝔻 x) fun a => (v.y a)[j]? :=
  rowVisits_y_congruent (fun a => (RW x).cz ((𝕔 x) a))
    (fun i => labelCongruence_comap op (𝕔 x) (fun _ _ _ => rfl)
      (labelCongruence_decodes op (RW x).D (RW x).hD (RW x).cz (RW x).hdec
        (fun _ a a' y h h' => (RecordCodeLegs.ofSlots (C.datum f conj) hq laws).atomBlock_injective code _ a a' y h h')
        i))
    (CExpr.length_varKinds X (RW x).ws (RW x).c (RW x).hE).ge hv j

variable (hcount : ∀ x, 0 < (C.datum f conj).readerCount x)
  (hτ : SlotTwist (routeLiftedU C f conj s C₀) A act readers hreaders τ)
  (hΦall : ∀ x, (C.datum f conj).letterSort x ∈ Φ) (hτΦ : ∀ t x, (τ t x).1 ∈ Φ ↔ x.1 ∈ Φ)

include hcount hτ hΦall hτΦ in
/-- **The turn tuple of a node reached by the walk of the text is a label congruence on the domain** letter by letter
(Lemma 14.36): a segment of the turn tuple of the root (`rowVisits_turns_congruent`), whose turns are legs of the
labellings of the root (`routeRoot_turns_congruent`), read through the cast. -/
theorem routeCoreStart_turns_congruent (x : Context)
    {v : RowVisit (C₀.datum f conj).signature (Equiv.Perm V) (Fin (arity x) → Fin q) (fun z => ((𝔸 x) z).Sel) d}
    (hv : RowVisits code act (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x) (ℍ x) carries island (ℝ x) v) (j : ℕ) :
    SymPlGH.Core.LabelCongruence op (𝔻 x) fun a => (oracleTurns hrd Asel ((𝕆 x) a) v.node v.off)[j]? :=
  rowVisits_turns_congruent hrd (preservesRelation_comp op (𝕔 x) (fun _ _ _ => rfl) (RW x).hD) hv
    (wp := (RW x).wp) (Qo := (RW x).Qo) (fun _ ha => (RW x).hfit₀ _ ha)
    (fun i => labelCongruence_comap op (𝕔 x) (fun _ _ _ => rfl)
      (routeRoot_turns_congruent (T := routeLiftedU C f conj s C₀) (laws := laws) (M := M) (mat := routeMat C₀ f conj)
        (A := A) (act := act) (hreaders := hreaders) (hcount := hcount) (hq := hq) (code := code) (hr := hrd)
        (hrL := hrL) (hτ := hτ) (X := X) (ws := (RW x).ws) (wp := (RW x).wp) (Asel := Asel) (outP := (RW x).outP)
        (houtP := (RW x).houtP) (hE := (RW x).hE) (Φ := Φ) (π := (RW x).π) (hτπ := (RW x).hτπ) (hπ := (RW x).hπ)
        (G := (RW x).G) (hΦ := (RW x).hΦ) (words := words) (hΦall := hΦall) (hτΦ := hτΦ) (hop := hop)
        (closed := (RW x).closed) (dflt := (RW x).dflt) (D := (RW x).D) (hD := (RW x).hD) (hDt := (RW x).hDt)
        (cz := (RW x).cz) (hdec := (RW x).hdec) (AL := (RW x).AL) (O := (RW x).O) (hwb := (RW x).hwb)
        (off₀ := (RW x).off₀) (σ₀ := (RW x).σ₀) (ℓ₀ := (RW x).ℓ₀) (hℓ₀ := (RW x).hℓ₀) (sv := (RW x).sv)
        (Wm := (RW x).Wm) (lit := (RW x).lit) (refOK := (RW x).refOK) (htv := (RW x).htv) (hrail := (RW x).hrail)
        (hcover := (RW x).hcover₀) i)) j

variable (hΦslot : ∀ y : Σ s, Fin ((C.datum f conj).slots s), y.1 ∈ Φ) (hpos : ∀ a, 0 < readers a)
  (couponLetters : ∀ ρ k g (tu : TSel readers), tu.letters = (C₀.datum f conj).signature.input k →
    (couponOutL ρ k g tu).letters = (C₀.datum f conj).signature.output k) (hact1 : ∀ t, act t 1 = 1)

include hcount hτ hΦall hτΦ hpos couponLetters hact1 in
/-- **The output selected word of a node reached by the walk of the text is a label congruence on the domain**
letter by letter (Lemma 14.36): its letters have position codes combining under the operation
(`routeVisit_outSel_congruent`), read through the cast, the move by `1` keeping the input. -/
theorem routeCoreStart_sv_congruent (x : Context)
    {v : RowVisit (C₀.datum f conj).signature (Equiv.Perm V) (Fin (arity x) → Fin q) (fun z => ((𝔸 x) z).Sel) d}
    (hv : RowVisits code act (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x) (ℍ x) carries island (ℝ x) v) (j : ℕ) :
    SymPlGH.Core.LabelCongruence op (𝔻 x) fun a => (((𝔸 x) a).den (outOL code act (RW x).inProgram (RW x).outP (RW x).ws
      ((𝔸 x) a) ((ℍ x) a) v.node (v.y a) v.off v.ρ (v.σ a)))[j]? := by
  obtain ⟨v₁, hv₁, rfl⟩ := RowVisits.exists_comap (𝕔 x) hv
  obtain ⟨E, qs, hE'⟩ := expands_of_rowVisits code act (RW x).inProgram (RW x).outP (RW x).ws (RW x).AL (RW x).HoutL carries
    island X (RW x).root ⟨_, _, (RW x).hE⟩ v₁ hv₁
  have h := routeVisit_outSel_congruent (T := routeLiftedU C f conj s C₀) (laws := laws) (M := M)
    (mat := routeMat C₀ f conj) (A := A) (act := act) (hreaders := hreaders) (hpos := hpos) (hcount := hcount)
    (hq := hq) (code := code) (hr := hrd) (hrL := hrL) (hτ := hτ) (X := X) (ws := (RW x).ws) (wp := (RW x).wp)
    (Asel := Asel) (inProgram := (RW x).inProgram) (outP := (RW x).outP) (hinP := (RW x).hinP) (houtP := (RW x).houtP)
    (hE := (RW x).hE) (Φ := Φ) (π := (RW x).π) (hτπ := (RW x).hτπ) (hπ := (RW x).hπ) (G := (RW x).G)
    (hΦ := (RW x).hΦ) (words := words) (hΦall := hΦall) (hτΦ := hτΦ) (hop := hop) (closed := (RW x).closed)
    (dflt := (RW x).dflt) (D := (RW x).D) (hD := (RW x).hD) (hDt := (RW x).hDt) (cz := (RW x).cz)
    (hdec := (RW x).hdec) (AL := (RW x).AL) (HoutL := (RW x).HoutL) (couponOutL := couponOutL)
    (couponLetters := couponLetters) (O := (RW x).O) (Qo := (RW x).Qo) (Q := (RW x).Q) (hQc := (RW x).hQc)
    (hQt := (RW x).hQt) (hQ1 := fun z hz ρ g y off σ h => (RW x).hQ1 z hz ρ g y off _ σ h) (hact1 := hact1)
    (hwb := (RW x).hwb) (hout := (RW x).hout) (hcoup := (RW x).hcoup) (hnat := (RW x).hnat) (hunt := (RW x).hunt)
    (off₀ := (RW x).off₀) (σ₀ := (RW x).σ₀) (hQ₀ := (RW x).hQ₀) (hden₀ := (RW x).hden₀) (hfit₀ := (RW x).hfit₀)
    (ℓ₀ := (RW x).ℓ₀) (hℓ₀ := (RW x).hℓ₀) (sv := (RW x).sv) (Wm := (RW x).Wm) (lit := (RW x).lit)
    (refOK := (RW x).refOK) (htv := (RW x).htv) (hrail := (RW x).hrail) (hcover := (RW x).hcover₀)
    (carries := carries) (island := island) (S' := routeSignatureM C₀ f conj) hv₁ hE' j
  have hQv := rowVisits_Q (routeLiftedU C f conj s C₀) readers hreaders act code (RW x).ws (RW x).AL (RW x).D
    (RW x).inProgram (RW x).outP (RW x).HoutL carries island (RW x).root (RW x).Q (RW x).hQc (RW x).hQt (RW x).hQ1 hact1
    (RW x).hQ₀
  have hmo := rowVisits_move_one hv₁ (RW x).D (RW x).hinC (RW x).hmm (RW x).h0
    (fun w hw g h hn z hz => (RW x).hcQ z hz w.ρ g h (w.y z) w.off (w.σ z) (hn ▸ hQv w hw z hz))
    (fun w hw g h hn z hz => (RW x).htQ z hz w.ρ g h (w.y z) w.off (w.σ z) (hn ▸ hQv w hw z hz))
  have e : ∀ z, (RW x).D z → ((RW x).AL z).den (outOL code act (RW x).inProgram (RW x).outP (RW x).ws ((RW x).AL z)
      ((RW x).HoutL z) v₁.node (v₁.y z) v₁.off v₁.ρ (v₁.σ z)) =
      v₁.outSel readers code act (RW x).inProgram (RW x).outP (RW x).ws (RW x).AL (RW x).HoutL z := fun z hz => by
    unfold RowVisit.outSel
    rw [hmo z hz]
  have h₁ := labelCongruence_congr (RW x).hD (f := fun z => (((RW x).AL z).den (outOL code act (RW x).inProgram (RW x).outP
    (RW x).ws ((RW x).AL z) ((RW x).HoutL z) v₁.node (v₁.y z) v₁.off v₁.ρ (v₁.σ z)))[j]?)
    (fun z hz => by rw [e z hz]) h
  exact labelCongruence_comap op (𝕔 x) (fun _ _ _ => rfl) h₁

include hcount hτ hΦall hτΦ hpos couponLetters hact1 in
/-- **The input selected word of a node reached by the walk of the text is a label congruence on the domain** letter
by letter (Lemma 14.36): its letters have position codes combining under the operation
(`routeVisit_inSel_congruent`), read through the cast. -/
theorem routeCoreStart_inSel_congruent (x : Context)
    {v : RowVisit (C₀.datum f conj).signature (Equiv.Perm V) (Fin (arity x) → Fin q) (fun z => ((𝔸 x) z).Sel) d}
    (hv : RowVisits code act (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x) (ℍ x) carries island (ℝ x) v) (j : ℕ) :
    SymPlGH.Core.LabelCongruence op (𝔻 x) fun a => (((𝔸 x) a).den (v.σ a))[j]? := by
  obtain ⟨v₁, hv₁, rfl⟩ := RowVisits.exists_comap (𝕔 x) hv
  obtain ⟨E, qs, hE'⟩ := expands_of_rowVisits code act (RW x).inProgram (RW x).outP (RW x).ws (RW x).AL (RW x).HoutL carries
    island X (RW x).root ⟨_, _, (RW x).hE⟩ v₁ hv₁
  have h := routeVisit_inSel_congruent (T := routeLiftedU C f conj s C₀) (laws := laws) (M := M)
    (mat := routeMat C₀ f conj) (A := A) (act := act) (hreaders := hreaders) (hpos := hpos) (hcount := hcount)
    (hq := hq) (code := code) (hr := hrd) (hrL := hrL) (hτ := hτ) (X := X) (ws := (RW x).ws) (wp := (RW x).wp)
    (Asel := Asel) (inProgram := (RW x).inProgram) (outP := (RW x).outP) (hinP := (RW x).hinP) (houtP := (RW x).houtP)
    (hE := (RW x).hE) (Φ := Φ) (π := (RW x).π) (hτπ := (RW x).hτπ) (hπ := (RW x).hπ) (G := (RW x).G)
    (hΦ := (RW x).hΦ) (words := words) (hΦall := hΦall) (hτΦ := hτΦ) (hop := hop) (closed := (RW x).closed)
    (dflt := (RW x).dflt) (D := (RW x).D) (hD := (RW x).hD) (hDt := (RW x).hDt) (cz := (RW x).cz)
    (hdec := (RW x).hdec) (AL := (RW x).AL) (HoutL := (RW x).HoutL) (couponOutL := couponOutL)
    (couponLetters := couponLetters) (O := (RW x).O) (Qo := (RW x).Qo) (Q := (RW x).Q) (hQc := (RW x).hQc)
    (hQt := (RW x).hQt) (hQ1 := fun z hz ρ g y off σ h => (RW x).hQ1 z hz ρ g y off _ σ h) (hact1 := hact1)
    (hwb := (RW x).hwb) (hout := (RW x).hout) (hcoup := (RW x).hcoup) (hnat := (RW x).hnat) (hunt := (RW x).hunt)
    (off₀ := (RW x).off₀) (σ₀ := (RW x).σ₀) (hQ₀ := (RW x).hQ₀) (hden₀ := (RW x).hden₀) (hfit₀ := (RW x).hfit₀)
    (ℓ₀ := (RW x).ℓ₀) (hℓ₀ := (RW x).hℓ₀) (sv := (RW x).sv) (Wm := (RW x).Wm) (lit := (RW x).lit)
    (refOK := (RW x).refOK) (htv := (RW x).htv) (hrail := (RW x).hrail) (hcover := (RW x).hcover₀)
    (carries := carries) (island := island) (S' := routeSignatureM C₀ f conj) hv₁ hE' j
  exact labelCongruence_comap op (𝕔 x) (fun _ _ _ => rfl) h

include hcount hτ hΦall hτΦ hpos couponLetters hact1 in
/-- **The input selected word of a node reached by the walk of the text has the input letters of its expansion** on
the domain (Lemma 14.36): the first part of `routeVisit_posCodeIn`, read through the cast. -/
theorem routeCoreStart_inLetters (x : Context)
    {v : RowVisit (C₀.datum f conj).signature (Equiv.Perm V) (Fin (arity x) → Fin q) (fun z => ((𝔸 x) z).Sel) d}
    (hv : RowVisits code act (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x) (ℍ x) carries island (ℝ x) v)
    {E : Σ u v, OExpr (C₀.datum f conj).signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars X (RW x).ws v.node = some (E, ps)) :
    ∀ a, (𝔻 x) a → TSel.letters (((𝔸 x) a).den (v.σ a)) = E.1 := by
  obtain ⟨v₁, hv₁, rfl⟩ := RowVisits.exists_comap (𝕔 x) hv
  intro a ha
  exact (routeVisit_posCodeIn (T := routeLiftedU C f conj s C₀) (laws := laws) (M := M)
    (mat := routeMat C₀ f conj) (A := A) (act := act) (hreaders := hreaders) (hpos := hpos) (hcount := hcount)
    (hq := hq) (code := code) (hr := hrd) (hrL := hrL) (hτ := hτ) (X := X) (ws := (RW x).ws) (wp := (RW x).wp)
    (Asel := Asel) (inProgram := (RW x).inProgram) (outP := (RW x).outP) (hinP := (RW x).hinP) (houtP := (RW x).houtP)
    (hE := (RW x).hE) (Φ := Φ) (π := (RW x).π) (hτπ := (RW x).hτπ) (hπ := (RW x).hπ) (G := (RW x).G)
    (hΦ := (RW x).hΦ) (words := words) (hΦall := hΦall) (hτΦ := hτΦ) (hop := hop) (closed := (RW x).closed)
    (dflt := (RW x).dflt) (D := (RW x).D) (hD := (RW x).hD) (hDt := (RW x).hDt) (cz := (RW x).cz)
    (hdec := (RW x).hdec) (AL := (RW x).AL) (HoutL := (RW x).HoutL) (couponOutL := couponOutL)
    (couponLetters := couponLetters) (O := (RW x).O) (Qo := (RW x).Qo) (Q := (RW x).Q) (hQc := (RW x).hQc)
    (hQt := (RW x).hQt) (hQ1 := fun z hz ρ g y off σ h => (RW x).hQ1 z hz ρ g y off _ σ h) (hact1 := hact1)
    (hwb := (RW x).hwb) (hout := (RW x).hout) (hcoup := (RW x).hcoup) (hnat := (RW x).hnat) (hunt := (RW x).hunt)
    (off₀ := (RW x).off₀) (σ₀ := (RW x).σ₀) (hQ₀ := (RW x).hQ₀) (hden₀ := (RW x).hden₀) (hfit₀ := (RW x).hfit₀)
    (ℓ₀ := (RW x).ℓ₀) (hℓ₀ := (RW x).hℓ₀) (sv := (RW x).sv) (Wm := (RW x).Wm) (lit := (RW x).lit)
    (refOK := (RW x).refOK) (htv := (RW x).htv) (hrail := (RW x).hrail) (hcover := (RW x).hcover₀)
    (carries := carries) (island := island) (S' := routeSignatureM C₀ f conj) hv₁ hE).1 _ ha

/-- **The codes of the visits of the walk of a core are label congruences on the domain** (Lemma 14.36): at
every visit reached from the second arm of an island core reached by the walk of the text, a segment of the codes of
the core (`routeCoreStart_y_congruent`, `coreVisit_y_congruent`). -/
theorem routeCore_y_congruent (x : Context) {v : CoreVisit.Of (𝕎𝕂 x)}
    (hv : RowVisits code act (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x) (ℍ x) carries island (ℝ x) v.row)
    {cl U : CExpr (C₀.datum f conj).signature} {leafL : ℕ → Bool}
    {carriesC : Fin (C₀.datum f conj).signature.coupons → Bool} {w : CoreVisit.Of (𝕎𝕂 x)}
    (hw : WalkVisits (S := (C₀.datum f conj).signature) carriesC (isLeafC leafL)
      (fun u : CoreVisit.Of (𝕎𝕂 x) => u.row.node) (CoreVisit.armCL (𝕎𝕂 x)) (CoreVisit.armCR (𝕎𝕂 x))
      (CoreVisit.armTL (𝕎𝕂 x)) (CoreVisit.armTR (𝕎𝕂 x)) (CoreVisit.armCR (𝕎𝕂 x) v cl U) w)
    (hlenY : ∀ a, (v.row.y a).length ≤ nVars (.comp cl U)) (j : ℕ) :
    SymPlGH.Core.LabelCongruence op (𝔻 x) fun a => (w.row.y a)[j]? := by
  refine coreVisit_y_congruent (preservesRelation_comp op (𝕔 x) (fun _ _ _ => rfl) (RW x).hD) hw
    (fun a => ?_) (fun i => ?_) j
  · show ((v.row.y a).drop (nVars cl)).length ≤ nVars U
    rw [List.length_drop]
    have h := hlenY a
    rw [EvenProg.nVars_comp] at h
    omega
  · exact labelCongruence_drop_entries (routeCoreStart_y_congruent C f conj s laws C₀ A act readers hreaders hq code
      hrd hrL M τ X Asel Φ words op hop couponOutL carries island arity RW harity x hv) (nVars cl) i

include hcount hτ hΦall hτΦ in
/-- **The turn tuples of the visits of the walk of a core are label congruences on the domain** (Lemma 14.36): at
every visit reached from the second arm of an island core reached by the walk of the text, a segment of the turn
tuple of the core, after that of its closure (`routeCoreStart_turns_congruent`, `coreVisit_turns_congruent`). -/
theorem routeCore_turns_congruent (x : Context) {v : CoreVisit.Of (𝕎𝕂 x)}
    (hv : RowVisits code act (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x) (ℍ x) carries island (ℝ x) v.row)
    {cl U : CExpr (C₀.datum f conj).signature} (hn : v.row.node = .comp cl U) {leafL : ℕ → Bool}
    {carriesC : Fin (C₀.datum f conj).signature.coupons → Bool} {w : CoreVisit.Of (𝕎𝕂 x)}
    (hw : WalkVisits (S := (C₀.datum f conj).signature) carriesC (isLeafC leafL)
      (fun u : CoreVisit.Of (𝕎𝕂 x) => u.row.node) (CoreVisit.armCL (𝕎𝕂 x)) (CoreVisit.armCR (𝕎𝕂 x))
      (CoreVisit.armTL (𝕎𝕂 x)) (CoreVisit.armTR (𝕎𝕂 x)) (CoreVisit.armCR (𝕎𝕂 x) v cl U) w) (j : ℕ) :
    SymPlGH.Core.LabelCongruence op (𝔻 x) fun a => (oracleTurns hrd Asel ((𝕆 x) a) w.row.node w.row.off)[j]? := by
  have hDx : PreservesRelation op (𝔻 x) := preservesRelation_comp op (𝕔 x) (fun _ _ _ => rfl) (RW x).hD
  have hT := RowVisits.turns_eq (wp := (RW x).wp) (Asel := Asel) (O := fun a => (𝕆 x) a) (Qo := (RW x).Qo)
    (D := fun a => (𝔻 x) a) hrd hv (fun _ ha => (RW x).hfit₀ _ ha)
  have hfit' : ∀ a, (𝔻 x) a → OracleFits (RW x).wp Asel ((𝕆 x) a) (RW x).Qo v.row.node v.row.off := fun a ha =>
    (hT.choose_spec a ha).1
  refine coreVisit_turns_congruent hrd hDx hw (wp := (RW x).wp) (Qo := (RW x).Qo) (fun a ha => ?_) (fun i => ?_) j
  · have h := hfit' a ha
    rw [hn] at h
    exact h.2
  · refine labelCongruence_congr hDx (g := fun a =>
        (oracleTurns hrd Asel ((𝕆 x) a) v.row.node v.row.off)[turnLen (RW x).wp cl + i]?) (fun a ha => ?_)
      (routeCoreStart_turns_congruent C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op
        hop couponOutL carries island arity RW harity hcount hτ hΦall hτΦ x hv _)
    have h := hfit' a ha
    rw [hn] at h
    show (oracleTurns hrd Asel ((𝕆 x) a) U (v.row.off + nWord cl))[i]? = _
    rw [hn]
    show _ = (oracleTurns hrd Asel ((𝕆 x) a) cl v.row.off ++
      oracleTurns hrd Asel ((𝕆 x) a) U (v.row.off + nWord cl))[turnLen (RW x).wp cl + i]?
    rw [List.getElem?_append_right (by rw [length_oracleTurns hrd cl _ h.1]; omega),
      length_oracleTurns hrd cl _ h.1, Nat.add_sub_cancel_left]

include hcount hτ hΦall hτΦ hpos couponLetters hact1 in
/-- **The output selected words of the visits of the walk of a core are label congruences on the domain** letter by
letter (Lemma 14.36): at every visit reached from the second arm of an island core reached by the walk of the text,
taken and dropped from the output selected word of the core (`routeCoreStart_sv_congruent`,
`coreVisit_sv_congruent`). -/
theorem routeCore_sv_congruent (x : Context)
    {vr : RowVisit (C₀.datum f conj).signature (Equiv.Perm V) (Fin (arity x) → Fin q) (fun z => ((𝔸 x) z).Sel) d}
    (hv : RowVisits code act (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x) (ℍ x) carries island (ℝ x) vr)
    {cl U : CExpr (C₀.datum f conj).signature} {leafL : ℕ → Bool}
    {carriesC : Fin (C₀.datum f conj).signature.coupons → Bool} {w : CoreVisit.Of (𝕎𝕂 x)}
    (hw : WalkVisits (S := (C₀.datum f conj).signature) carriesC (isLeafC leafL)
      (fun u : CoreVisit.Of (𝕎𝕂 x) => u.row.node) (CoreVisit.armCL (𝕎𝕂 x)) (CoreVisit.armCR (𝕎𝕂 x))
      (CoreVisit.armTL (𝕎𝕂 x)) (CoreVisit.armTR (𝕎𝕂 x))
        (CoreVisit.armCR (𝕎𝕂 x) (EvenProg.rowCoreVisit (𝕎𝕂 x) vr) cl U) w) (j : ℕ) :
    SymPlGH.Core.LabelCongruence op (𝔻 x) fun a => (((𝕎𝕂 x).AL a).den (w.sv a))[j]? :=
  coreVisit_sv_congruent (u₀ := CoreVisit.armCR (𝕎𝕂 x) (EvenProg.rowCoreVisit (𝕎𝕂 x) vr) cl U) hw
    (fun i => routeCoreStart_sv_congruent C f conj s laws C₀ A act readers hreaders hq code hrd
    hrL M τ X Asel Φ words op hop couponOutL carries island arity RW harity hcount hτ hΦall hτΦ hpos couponLetters
    hact1 x hv i) j

/-- **The forms of the labels of the readings of the island cores of the route** (Lemma 14.36; the read
descriptors of the second segment of the labels): on the domain, the code of the value of a leaf or of a local
composite reached by the walk of a core from the second arm of an island core reached by the walk of the text, at its
turn tuple; the code of the input letter of the core, the single letter of its input selected word; the code of the
codes of the closure of the core with its turn tuple; or an injective image of a code of a variable of the root. -/
inductive RouteCoreLabelCover (x : Context) {r : ℕ} (lab : (Fin (arity x) → Fin q) → Fin r) : Prop
  | leaf {t : ℕ}
      {vr : RowVisit (C₀.datum f conj).signature (Equiv.Perm V) (Fin (arity x) → Fin q) (fun z => ((𝔸 x) z).Sel) d}
      (hv : RowVisitsAt code act (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x) (ℍ x) carries island (ℝ x) vr t)
      {cl U : CExpr (C₀.datum f conj).signature} (hn : vr.node = .comp cl U) {leafL : ℕ → Bool}
      {carriesC : Fin (C₀.datum f conj).signature.coupons → Bool} {w : CoreVisit.Of (𝕎𝕂 x)}
      (hw : WalkVisits (S := (C₀.datum f conj).signature) carriesC (isLeafC leafL)
        (fun u : CoreVisit.Of (𝕎𝕂 x) => u.row.node) (CoreVisit.armCL (𝕎𝕂 x)) (CoreVisit.armCR (𝕎𝕂 x))
        (CoreVisit.armTL (𝕎𝕂 x)) (CoreVisit.armTR (𝕎𝕂 x))
        (CoreVisit.armCR (𝕎𝕂 x) (EvenProg.rowCoreVisit (𝕎𝕂 x) vr) cl U) w)
      (hlenY : ∀ a, (vr.y a).length ≤ nVars (.comp cl U)) {Kmax Omax : ℕ} (k : Fin (Kmax + 1)) (m : Fin (Omax + 1))
      (ky : ℕ) (hy : ∀ a, (𝔻 x) a → (w.row.y a).length = ky)
      (hk : ∀ a, (𝔻 x) a → (w.row.y a ++ oracleTurns hrd Asel ((𝕆 x) a) w.row.node w.row.off).length = k)
      (hm : ∀ a, (𝔻 x) a → (((𝕎𝕂 x).AL a).den (w.sv a)).length = m)
      (hlab : ∀ a, (𝔻 x) a → (lab a : ℕ) = valueCode readers d (CoreShape.leaf k m)
        (coreLeafValue code w (oracleTurns hrd Asel ((𝕆 x) a) w.row.node w.row.off) a))
  | local {t : ℕ}
      {vr : RowVisit (C₀.datum f conj).signature (Equiv.Perm V) (Fin (arity x) → Fin q) (fun z => ((𝔸 x) z).Sel) d}
      (hv : RowVisitsAt code act (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x) (ℍ x) carries island (ℝ x) vr t)
      {cl U : CExpr (C₀.datum f conj).signature} (hn : vr.node = .comp cl U) {leafL : ℕ → Bool}
      {carriesC : Fin (C₀.datum f conj).signature.coupons → Bool} {w : CoreVisit.Of (𝕎𝕂 x)}
      (hw : WalkVisits (S := (C₀.datum f conj).signature) carriesC (isLeafC leafL)
        (fun u : CoreVisit.Of (𝕎𝕂 x) => u.row.node) (CoreVisit.armCL (𝕎𝕂 x)) (CoreVisit.armCR (𝕎𝕂 x))
        (CoreVisit.armTL (𝕎𝕂 x)) (CoreVisit.armTR (𝕎𝕂 x))
        (CoreVisit.armCR (𝕎𝕂 x) (EvenProg.rowCoreVisit (𝕎𝕂 x) vr) cl U) w)
      (hlenY : ∀ a, (vr.y a).length ≤ nVars (.comp cl U)) {f₁ : CExpr (C₀.datum f conj).signature}
      {g₁ : CExpr (C₀.datum f conj).signature} (hwn : w.row.node = .comp f₁ g₁) {Kmax Omax : ℕ} (k : Fin (Kmax + 1))
      (ky : ℕ) (hy : ∀ a, (𝔻 x) a → ((w.row.y a).take (nVars f₁)).length = ky)
      (hk : ∀ a, (𝔻 x) a →
        ((w.row.y a).take (nVars f₁) ++ oracleTurns hrd Asel ((𝕆 x) a) f₁ w.row.off).length = k)
      (hlab : ∀ a, (𝔻 x) a → (lab a : ℕ) = valueCode readers d (CoreShape.local (Omax := Omax) k)
        (coreLocalValue code w f₁ (oracleTurns hrd Asel ((𝕆 x) a) f₁ w.row.off) a))
  | inLetter {t : ℕ}
      {vr : RowVisit (C₀.datum f conj).signature (Equiv.Perm V) (Fin (arity x) → Fin q) (fun z => ((𝔸 x) z).Sel) d}
      (hv : RowVisitsAt code act (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x) (ℍ x) carries island (ℝ x) vr t)
      (inL : (Fin (arity x) → Fin q) → Σ a : Fin (C₀.datum f conj).letters, Fin (readers a))
      (hinL : ∀ a, (𝔻 x) a → ((𝔸 x) a).den (vr.σ a) = [inL a]) {Kmax Omax : ℕ}
      (hlab : ∀ a, (𝔻 x) a → (lab a : ℕ) = valueCode readers d (CoreShape.inLetter (Kmax := Kmax) (Omax := Omax))
        (coreInValue (d := d) (inL a)))
  | closure {t : ℕ}
      {vr : RowVisit (C₀.datum f conj).signature (Equiv.Perm V) (Fin (arity x) → Fin q) (fun z => ((𝔸 x) z).Sel) d}
      (hv : RowVisitsAt code act (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x) (ℍ x) carries island (ℝ x) vr t)
      {cl U : CExpr (C₀.datum f conj).signature} (hn : vr.node = .comp cl U) {Kmax Omax : ℕ} (k : Fin (Kmax + 1))
      (ky : ℕ) (hy : ∀ a, (𝔻 x) a → ((vr.y a).take (nVars cl)).length = ky)
      (hk : ∀ a, (𝔻 x) a → ((vr.y a).take (nVars cl) ++ oracleTurns hrd Asel ((𝕆 x) a) cl vr.off).length = k)
      (hlab : ∀ a, (𝔻 x) a → (lab a : ℕ) = valueCode readers d (CoreShape.closure (Omax := Omax) k)
        (coreClosureValue (EvenProg.rowCoreVisit (𝕎𝕂 x) vr) cl (oracleTurns hrd Asel ((𝕆 x) a) cl vr.off) a))
  | strip (j : ℕ) (φ : Option (Fin d) → Fin r) (hφ : Function.Injective φ)
      (hlab : ∀ a, (𝔻 x) a → lab a = φ ((List.ofFn ((RW x).cz ((𝕔 x) a)))[j]?))

/-- **The oracle fits every node reached by the walk of the text on the domain** (`RowVisits.turns_eq`). -/
theorem routeCoreStart_fits (x : Context)
    {vr : RowVisit (C₀.datum f conj).signature (Equiv.Perm V) (Fin (arity x) → Fin q) (fun z => ((𝔸 x) z).Sel) d}
    (hv : RowVisits code act (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x) (ℍ x) carries island (ℝ x) vr) :
    ∀ a, (𝔻 x) a → OracleFits (RW x).wp Asel ((𝕆 x) a) (RW x).Qo vr.node vr.off := fun a ha =>
  ((RowVisits.turns_eq (wp := (RW x).wp) (Asel := Asel) (O := fun a => (𝕆 x) a) (Qo := (RW x).Qo)
    (D := fun a => (𝔻 x) a) hrd hv (fun _ hb => (RW x).hfit₀ _ hb)).choose_spec a ha).1

/-- **The oracle fits every visit of the walk of a core on the domain**, reached from the second arm of an island core
reached by the walk of the text. -/
theorem routeCore_fits (x : Context)
    {vr : RowVisit (C₀.datum f conj).signature (Equiv.Perm V) (Fin (arity x) → Fin q) (fun z => ((𝔸 x) z).Sel) d}
    (hv : RowVisits code act (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x) (ℍ x) carries island (ℝ x) vr)
    {cl U : CExpr (C₀.datum f conj).signature} (hn : vr.node = .comp cl U) {leafL : ℕ → Bool}
    {carriesC : Fin (C₀.datum f conj).signature.coupons → Bool} {w : CoreVisit.Of (𝕎𝕂 x)}
    (hw : WalkVisits (S := (C₀.datum f conj).signature) carriesC (isLeafC leafL)
      (fun u : CoreVisit.Of (𝕎𝕂 x) => u.row.node) (CoreVisit.armCL (𝕎𝕂 x)) (CoreVisit.armCR (𝕎𝕂 x))
      (CoreVisit.armTL (𝕎𝕂 x)) (CoreVisit.armTR (𝕎𝕂 x))
        (CoreVisit.armCR (𝕎𝕂 x) (EvenProg.rowCoreVisit (𝕎𝕂 x) vr) cl U) w) :
    ∀ a, (𝔻 x) a → OracleFits (RW x).wp Asel ((𝕆 x) a) (RW x).Qo w.row.node w.row.off := fun a ha =>
  ((RowVisits.turns_eq (wp := (RW x).wp) (Asel := Asel) (O := fun a => (𝕆 x) a) (Qo := (RW x).Qo)
    (D := fun a => (𝔻 x) a) hrd (CoreVisit.rowVisits_of_walkVisits hw) (fun b hb => by
      have h := routeCoreStart_fits C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op
        hop couponOutL carries island arity RW harity x hv b hb
      rw [hn] at h
      exact h.2)).choose_spec a ha).1

include hcount hτ hΦall hτΦ hpos couponLetters hact1 hΦslot in
/-- **The labels of the readings of the island cores of the route are label congruences on the domain**
(Lemmas 12.4 and 14.36): the code of a value of a shape lying in the values of the shape is a label congruence when
the value is (`labelCongruence_of_valueCode`), and the codes, the turn tuples, the twists and the output selected
words of the visits of the walk of a core are (`routeCore_y_congruent`, `routeCore_turns_congruent`,
`routeCore_twist_congruent`, `routeCore_sv_congruent`), so are the input letter and the closure of a core
(`routeCoreStart_inSel_congruent`, `routeCoreStart_y_congruent`, `routeCoreStart_turns_congruent`), and a code of a
variable of the root. -/
theorem routeCoreLabelCover_congruent (x : Context) {r : ℕ} {lab : (Fin (arity x) → Fin q) → Fin r}
    (h : RouteCoreLabelCover C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop
      couponOutL carries island arity RW harity x lab) :
    SymPlGH.Core.LabelCongruence op (𝔻 x) lab := by
  have hDx : PreservesRelation op (𝔻 x) := preservesRelation_comp op (𝕔 x) (fun _ _ _ => rfl) (RW x).hD
  cases h with
  | leaf hv hn hw hlenY k m ky hy hk hm hlab =>
      refine labelCongruence_of_valueCode hlab (fun a ha => mem_shapeValues_leaf _ (code _) _ (hk a ha) (hm a ha))
        ?_ hDx
      exact coreVisit_leafValue_congruent _ _ hy
        (routeCore_y_congruent C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop
          couponOutL carries island arity RW harity x hv.row_visits hw hlenY)
        (routeCore_turns_congruent C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop
          couponOutL carries island arity RW harity hcount hτ hΦall hτΦ x hv.row_visits hn hw)
        (routeCore_twist_congruent C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop
          couponOutL carries island arity RW harity hτ hτΦ hΦslot x hv hn hw)
        (routeCore_sv_congruent C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop
          couponOutL carries island arity RW harity hcount hτ hΦall hτΦ hpos couponLetters hact1 x hv.row_visits hw)
  | «local» hv hn hw hlenY hwn k ky hy hk hlab =>
      refine labelCongruence_of_valueCode hlab (fun a ha => mem_shapeValues_local _ (code _) (hk a ha)) ?_ hDx
      have hfit := routeCore_fits C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop
        couponOutL carries island arity RW harity x hv.row_visits hn hw
      rw [hwn] at hfit
      exact coreVisit_localValue_congruent _ _ _ hy
        (routeCore_y_congruent C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop
          couponOutL carries island arity RW harity x hv.row_visits hw hlenY)
        (labelCongruence_turns_left hrd hDx hfit (fun j => by
            have hc := routeCore_turns_congruent C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel
              Φ words op hop couponOutL carries island arity RW harity hcount hτ hΦall hτΦ x hv.row_visits hn hw j
            rw [hwn] at hc
            exact hc))
        (routeCore_twist_congruent C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop
          couponOutL carries island arity RW harity hτ hτΦ hΦslot x hv hn hw)
  | inLetter hv inL hinL hlab =>
      refine labelCongruence_of_valueCode hlab (fun a _ => mem_shapeValues_inLetter (inL a)) ?_ hDx
      refine labelCongruence_coreInValue (labelCongruence_of_comp_inj (g := Option.some) (Option.some_injective _) ?_)
      refine labelCongruence_congr hDx (fun a ha => ?_) (routeCoreStart_inSel_congruent C f conj s laws C₀ A act
        readers hreaders hq code hrd hrL M τ X Asel Φ words op hop couponOutL carries island arity RW harity hcount hτ
        hΦall hτΦ hpos couponLetters hact1 x hv.row_visits 0)
      rw [hinL a ha]
      rfl
  | closure hv hn k ky hy hk hlab =>
      refine labelCongruence_of_valueCode hlab (fun a ha => mem_shapeValues_closure _ (hk a ha)) ?_ hDx
      have hfit := routeCoreStart_fits C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op
        hop couponOutL carries island arity RW harity x hv.row_visits
      rw [hn] at hfit
      exact labelCongruence_coreClosureValue _ _ _ hy
        (labelCongruence_of_getElem? (labelCongruence_take_entries (routeCoreStart_y_congruent C f conj s laws C₀ A act
          readers hreaders hq code hrd hrL M τ X Asel Φ words op hop couponOutL carries island arity RW harity x
          hv.row_visits) _))
        (labelCongruence_of_getElem? (labelCongruence_turns_left hrd hDx hfit (fun j => by
            have hc := routeCoreStart_turns_congruent C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X
              Asel Φ words op hop couponOutL carries island arity RW harity hcount hτ hΦall hτΦ x hv.row_visits j
            rw [hn] at hc
            exact hc)))
  | strip j φ hφ hlab =>
      refine labelCongruence_congr hDx hlab (labelCongruence_comp_inj hφ ?_)
      exact routeCoreStart_y_congruent C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op
        hop couponOutL carries island arity RW harity x RowVisits.root j

end CoreValues

end SymPlGH.Record.Direct
