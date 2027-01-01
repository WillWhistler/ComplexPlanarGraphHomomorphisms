module

public import SymPlGH.Even.Direct.RouteWalk.RouteWalkAt
public import SymPlGH.Even.Direct.Route.RouteLiftedNodeInputs

/-!
# The facts of the walk of the route at its leaf nodes

See Lemmas 14.36 and 14.37, read in the labelled frame of
Lemmas 13.25, 13.27, 14.36 and 14.37.

At a leaf node without variables and without coordinates of variables reached by the walk of the route from the root
(a cup, a cap, an identity or a table entry), its expansion is untwisted, it has no variable, its input has the
letters of the input of its expansion on the domain, it carries a consistent labelling at its lift agreeing with the
turns of the oracle, and at every such labelling its output handle, on its input moved by `1`, outputs the output
selection of the expansion at the lift (`routeFields_leaf`, `RouteWalkAt.leaf`): the facts of the walk in the
hypotheses of the rows of the read cups and the caps. The invariant of the walk holds at every visited node
(`RouteWalkAt.visit_q`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen SymPlGH.Statement
open PlanarCounting.Statement (ExactFieldPresentation)

section Fields

attribute [local instance] Classical.propDecidable

variable {V : Type} [Fintype V] [DecidableEq V] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)) {L : ExactFieldPresentation} (f : ℂ → L.K)
  (conj : L.K →+* L.K) (s : Letter → Equiv.Perm V) (laws : (C.datum f conj).Laws) {q : ℕ}
  (C₀ : EvenDatumCore K' e names dimOf) (laws₀ : (C₀.datum f conj).Laws)
  (A : Equiv.Perm V → Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K)
  (act : Equiv.Perm V → (C.datum f conj).Perms → (C.datum f conj).Perms)
  (readers : Fin (C₀.datum f conj).letters → ℕ)
  (hreaders : ∀ l a, (C.datum f conj).readerCount ((routeLiftedU C f conj s C₀).lo l a) = readers a)
  (hpos : ∀ a, 0 < readers a) (hcount : ∀ x, 0 < (C.datum f conj).readerCount x)
  (hq : (C.datum f conj).slotWidth ≤ q) {d : ℕ} (code : (C.datum f conj).Perms ↪ Fin d)
  (hrd : ∀ a, (C.datum f conj).readerCount a ≤ d) (hrL : ∀ a, readers a ≤ d)
  (M : MoritaLines (C.datum f conj) laws) (WL : WordLines M) (hsize : ∀ b, 0 < M.size b)
  {τ : Equiv.Perm V → Equiv.Perm (Σ t, Fin ((C.datum f conj).slots t))}
  (hτ : SlotTwist (routeLiftedU C f conj s C₀) A act readers hreaders τ)
  (X : CompressedExpansion (C₀.datum f conj).signature) (ws : WordProgram)
  (wp : CExpr (C₀.datum f conj).signature → List ℕ) (Asel : SymPlGH.Evaluation.Odd.Record.SelAlg (C.datum f conj))
  (inProgram outP : CExpr (C₀.datum f conj).signature → Equiv.Perm V)
  (hinP : ∀ (c : CExpr (C₀.datum f conj).signature) {E : Σ u v, OExpr (C₀.datum f conj).signature u v} {ps : List ℕ},
    CExpr.expandVars X ws c = some (E, ps) → inProgram c = wordPerm (routeLiftedU C f conj s C₀).σ E.1)
  (houtP : ∀ (c : CExpr (C₀.datum f conj).signature) {E : Σ u v, OExpr (C₀.datum f conj).signature u v} {ps : List ℕ},
    CExpr.expandVars X ws c = some (E, ps) → outP c = wordPerm (routeLiftedU C f conj s C₀).σ E.2.1)
  {c : CExpr (C₀.datum f conj).signature} {e₀ : OExpr (C₀.datum f conj).signature [] []} {ps : List ℕ}
  (hE : CExpr.expandVars X ws c = some (⟨[], [], e₀⟩, ps)) (Φ : Finset (C.datum f conj).sorts)
  (π : Fin (Fintype.card ((routeLiftedU C f conj s C₀).OccVar e₀ (CExpr.selectOf X ws hE))) →
    Equiv.Perm (C.datum f conj).sorts)
  (hτπ : ∀ g x, (τ (occTwist (routeLiftedU C f conj s C₀) X ws outP hE M g) x).1 = π g x.1)
  (hπ : ∀ g t, π g t ∈ Φ ↔ t ∈ Φ)
  (G : Fin (Fintype.card ((routeLiftedU C f conj s C₀).OccVar e₀ (CExpr.selectOf X ws hE))) →
    Set (C.datum f conj).Perms)
  (hΦ : ∀ r, (C.datum f conj).letterSort ((routeLiftedU C f conj s C₀).rdLetter e₀ (CExpr.selectOf X ws hE) r) ∈ Φ)
  (words : List GroupWordNode) (hΦall : ∀ x, (C.datum f conj).letterSort x ∈ Φ)
  (hτΦ : ∀ t x, (τ t x).1 ∈ Φ ↔ x.1 ∈ Φ) {op : Fin q → Fin q → Fin q → Fin q}
  (hop : TwistOperation ((C.datum f conj).sortFrame hq Φ) op)
  (closed : hop.Closed ((routeLiftedU C f conj s C₀).textLayout laws hq e₀ (CExpr.selectOf X ws hE) Φ τ
    (occTwist (routeLiftedU C f conj s C₀) X ws outP hE M) π hτπ hπ G hΦ words))
  (dflt : (r : Fin (Fintype.card ((routeLiftedU C f conj s C₀).RdVar e₀ (CExpr.selectOf X ws hE)))) →
    Fin ((C.datum f conj).slots ((C.datum f conj).sortFrameSort Φ ((C.datum f conj).sortFrameCode Φ _ (hΦ r)))))

set_option hygiene false in
/-- The tuples of the text. -/
local notation "𝒵" =>
  Fin (∑ j, LiftedLetters.textWidth (routeLiftedU C f conj s C₀) laws hq e₀ (CExpr.selectOf X ws hE) j) → Fin q

variable (D : 𝒵 → Prop) (hD : PreservesRelation op D)
  (hDt : ∀ z, D z → (routeLiftedU C f conj s C₀).TextDomain laws hq e₀ (CExpr.selectOf X ws hE) Φ τ
    (occTwist (routeLiftedU C f conj s C₀) X ws outP hE M) π hτπ hπ G hΦ words z)
  (cz : 𝒵 → Fin ps.length → Fin d)
  (hdec : ∀ z, D z → Decodes ((routeLiftedU C f conj s C₀).textWidth laws hq e₀ (CExpr.selectOf X ws hE))
    (fun j => (RecordCodeLegs.ofSlots (C.datum f conj) hq laws).kindBlocks code
      ((routeLiftedU C f conj s C₀).liftKindAt 1 e₀ (CExpr.selectOf X ws hE j)).kindIndex) (cz z) z)

set_option hygiene false in
/-- The leaves of the root read from the codes. -/
local notation "𝓁" => fun z => liftLeaf (routeLiftedU C f conj s C₀) code outP c (List.ofFn (cz z))

variable (AL : 𝒵 → LiftSelAlg (C₀.datum f conj).letters readers (C.datum f conj).Perms (Equiv.Perm V)
    ((routeLiftedU C f conj s C₀).moveSel readers hreaders))
  (HoutL : (z : 𝒵) → CExpr (C₀.datum f conj).signature → List (Fin d) → ℕ → Equiv.Perm V → (AL z).Sel → (AL z).Sel)
  (couponOutL : Equiv.Perm V → Fin (C₀.datum f conj).signature.coupons → (C.datum f conj).Perms → TSel readers →
    TSel readers)
  (couponLetters : ∀ ρ k g (tu : TSel readers), tu.letters = (C₀.datum f conj).signature.input k →
    (couponOutL ρ k g tu).letters = (C₀.datum f conj).signature.output k)
  (O : 𝒵 → ℕ → Asel.Sel) (Qo : CExpr (C₀.datum f conj).signature → Asel.Sel → Prop)
  (Q : (z : 𝒵) → Equiv.Perm V → CExpr (C₀.datum f conj).signature → List (Fin d) → ℕ → (AL z).Sel → Prop)
  (hQc : ∀ z, D z → ∀ (ρ : Equiv.Perm V) (g h : CExpr (C₀.datum f conj).signature) (y : List (Fin d)) (off : ℕ)
    (σ : (AL z).Sel), Q z ρ (.comp g h) y off σ → Q z ρ g (y.take (nVars g)) off σ ∧
      Q z ρ h (y.drop (nVars g)) (off + nWord g)
        (outOL code act inProgram outP ws (AL z) (HoutL z) g (y.take (nVars g)) off ρ σ))
  (hQt : ∀ z, D z → ∀ (ρ : Equiv.Perm V) (g h : CExpr (C₀.datum f conj).signature) (y : List (Fin d)) (off : ℕ)
    (σ : (AL z).Sel), Q z ρ (.tensor g h) y off σ →
      Q z (permLift (outP h) ρ) g (y.take (nVars g)) off ((AL z).move (topCL code act inProgram outP h (y.drop (nVars g)) ρ)
        (permLift (inProgram g) (permLift (outP h) ρ)) ((AL z).take (inLen ws g) σ)) ∧
      Q z ρ h (y.drop (nVars g)) (off + nWord g) ((AL z).drop (inLen ws g) σ))
  (hQ1 : ∀ z, D z → ∀ (ρ : Equiv.Perm V) (g : CExpr (C₀.datum f conj).signature) (y : List (Fin d)) (off : ℕ)
    (l : Equiv.Perm V) (σ : (AL z).Sel), Q z ρ g y off σ → Q z ρ g y off ((AL z).move 1 l σ))
  (hcQ : ∀ z, D z → ∀ (ρ : Equiv.Perm V) (g h : CExpr (C₀.datum f conj).signature) (y : List (Fin d)) (off : ℕ)
    (σ : (AL z).Sel), Q z ρ (.comp g h) y off σ →
      (AL z).move 1 (permLift (inProgram h) ρ) (outOL code act inProgram outP ws (AL z) (HoutL z) g (y.take (nVars g)) off ρ
          ((AL z).move 1 (permLift (inProgram g) ρ) σ)) =
        outOL code act inProgram outP ws (AL z) (HoutL z) g (y.take (nVars g)) off ρ ((AL z).move 1 (permLift (inProgram g) ρ) σ))
  (htQ : ∀ z, D z → ∀ (ρ : Equiv.Perm V) (g h : CExpr (C₀.datum f conj).signature) (y : List (Fin d)) (off : ℕ)
    (σ : (AL z).Sel), Q z ρ (.tensor g h) y off σ →
      (AL z).move (topCL code act inProgram outP h (y.drop (nVars g)) ρ) (permLift (inProgram g) (permLift (outP h) ρ))
          ((AL z).take (inLen ws g) ((AL z).move 1 (permLift (inProgram (.tensor g h)) ρ) σ)) =
        (AL z).move 1 (permLift (inProgram g) (permLift (outP h) ρ))
          ((AL z).move (topCL code act inProgram outP h (y.drop (nVars g)) ρ * act (permTwist (inProgram h) (outP h) ρ) 1)
            (permLift (inProgram g) (permLift (outP h) ρ)) ((AL z).take (inLen ws g) σ)) ∧
      (AL z).drop (inLen ws g) ((AL z).move 1 (permLift (inProgram (.tensor g h)) ρ) σ) =
        (AL z).move 1 (permLift (inProgram h) ρ) ((AL z).drop (inLen ws g) σ))
  (hact1 : ∀ t, act t 1 = 1)
  (hwb : ∀ g : CExpr (C₀.datum f conj).signature, IsWordNode g →
    ∀ {E : Σ u v, OExpr (C₀.datum f conj).signature u v} {ps : List ℕ},
    CExpr.expandVars X ws g = some (E, ps) → ∀ p ∈ wp g, p < SymPlGH.Evaluation.Odd.Record.Expr.arity E.2.2)
  (hout : ∀ z, D z → ∀ g : CExpr (C₀.datum f conj).signature, IsLeafC g →
    ∀ {E : Σ u v, OExpr (C₀.datum f conj).signature u v} {ps : List ℕ},
    CExpr.expandVars X ws g = some (E, ps) → ∀ (ρ : Equiv.Perm V) (y : List (Fin d)) (off : ℕ) (σ : (AL z).Sel)
      (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (C.datum f conj).Perms readers E.2.2), Q z ρ g y off σ →
      (C.datum f conj).LiftConsistentNode laws (routeLiftedU C f conj s C₀).dim (routeLiftedU C f conj s C₀).σ
        ((routeLiftedU C f conj s C₀).passage laws) (routeMat C₀ f conj) A act readers ρ E.2.2 ℓ →
      Agrees code hrL E.2.2 ℓ ps y → OracleFits wp Asel (O z) Qo g off →
      Agrees code hrL E.2.2 ℓ (wordCoords ws X wp g) (oracleTurns hrd Asel (O z) g off) →
      ((AL z).den σ).map Sigma.fst = E.1 →
      (AL z).den (HoutL z g y off ρ σ) =
        (routeLiftedU C f conj s C₀).outSelL readers hreaders couponOutL ρ E.2.2 ℓ ((AL z).den σ))
  (hcoup : ∀ (ρ : Equiv.Perm V) (k : Fin (C₀.datum f conj).signature.coupons)
    (ℓ : 𝒵 → SymPlGH.Evaluation.Odd.Record.Expr.Labels (C.datum f conj).Perms readers
      (SymPlGH.Evaluation.Odd.Record.Expr.coupon (S := (C₀.datum f conj).signature) k)), CExpr.CouponOccurs X ws c k →
    PosNodes (routeLiftedU C f conj s C₀) hreaders couponOutL τ 𝓁
      (LiftedLetters.textStart (routeLiftedU C f conj s C₀) laws hq e₀ (CExpr.selectOf X ws hE) Φ τ
        (occTwist (routeLiftedU C f conj s C₀) X ws outP hE M) π hτπ hπ G hΦ words dflt) D ρ
      (SymPlGH.Evaluation.Odd.Record.Expr.coupon k) ℓ)
  (hnat : ∀ g : CExpr (C₀.datum f conj).signature, IsLeafC g → (∀ k, g ≠ .occ k) →
    ∀ {E : Σ u v, OExpr (C₀.datum f conj).signature u v} {ps : List ℕ},
    CExpr.expandVars X ws g = some (E, ps) →
      CouponsAll (NaturalAll (routeLiftedU C f conj s C₀) A laws (routeMat C₀ f conj)) E.2.2)
  (hunt : ∀ g : CExpr (C₀.datum f conj).signature, IsLeafC g → (∀ k, g ≠ .occ k) →
    ∀ {E : Σ u v, OExpr (C₀.datum f conj).signature u v} {ps : List ℕ},
    CExpr.expandVars X ws g = some (E, ps) →
      SymPlGH.Evaluation.Odd.Record.Expr.Untwisted (routeLiftedU C f conj s C₀).σ E.2.2)
  (off₀ : ℕ) (σ₀ : ∀ z, (AL z).Sel) (hQ₀ : ∀ z, D z → Q z 1 c (List.ofFn (cz z)) off₀ (σ₀ z))
  (hden₀ : ∀ z, D z → ((AL z).den (σ₀ z)).map Sigma.fst = [])
  (hfit₀ : ∀ z, D z → OracleFits wp Asel (O z) Qo c off₀)
  (ℓ₀ : 𝒵 → SymPlGH.Evaluation.Odd.Record.Expr.Labels (C.datum f conj).Perms readers e₀)
  (hℓ₀ : ∀ z, D z → (C.datum f conj).LiftConsistentNode laws (routeLiftedU C f conj s C₀).dim
      (routeLiftedU C f conj s C₀).σ ((routeLiftedU C f conj s C₀).passage laws) (routeMat C₀ f conj) A act readers 1 e₀
      (ℓ₀ z) ∧
    Agrees code hrL e₀ (ℓ₀ z) ps (List.ofFn (cz z)) ∧
    Agrees code hrL e₀ (ℓ₀ z) (wordCoords ws X wp c) (oracleTurns hrd Asel (O z) c off₀))
  (sv : ℕ → ℕ) (Wm : ℕ → FreeGroup ℕ)
  (lit : ℕ → Option (Σ a : Fin (C.datum f conj).letters, Fin ((C.datum f conj).readerCount a))) (refOK : ℕ → Prop)
  (htv : ∀ z, D z → TurnValuesAtK refOK (fun j => (routeLiftedU C f conj s C₀).kindAt 1 e₀ j) (wordCoords ws X wp c) ps
    sv (fun m => listValue τ 𝓁 z (Wm m)) lit (List.ofFn (cz z)) (oracleTurns hrd Asel (O z) c off₀))
  (hrail : ∀ m (hm : m < (wordCoords ws X wp c).length), lit m = none → ¬ refOK m →
    ∃ p : FreeGroup ℕ × (Fin (Fintype.card ((routeLiftedU C f conj s C₀).RdVar e₀ (CExpr.selectOf X ws hE))) ⊕
        Σ s, Fin ((C.datum f conj).slots s)),
      ∀ z, D z → ∀ (t : Fin d) (x : Fin (C.datum f conj).letters) (i : Fin ((C.datum f conj).readerCount x)),
        (oracleTurns hrd Asel (O z) c off₀)[m]? = some t →
        (routeLiftedU C f conj s C₀).kindAt 1 e₀ (wordCoords ws X wp c)[m] = .reader x → t.val = i.val →
          (⟨(C.datum f conj).letterSort x, i⟩ : Σ s, Fin ((C.datum f conj).slots s)) = listValue τ 𝓁 z p.1
            (p.2.elim (LiftedLetters.textStart (routeLiftedU C f conj s C₀) laws hq e₀ (CExpr.selectOf X ws hE) Φ τ
              (occTwist (routeLiftedU C f conj s C₀) X ws outP hE M) π hτπ hπ G hΦ words dflt z) id))
  (hcover₀ : ∀ j, j < SymPlGH.Evaluation.Odd.Record.Expr.arity e₀ →
    (j ∈ ps ∨ j ∈ wordCoords ws X wp c) ∨ (routeLiftedU C f conj s C₀).FreeCoord laws (routeMat C₀ f conj) A 1 e₀ j)
  (carries : Fin (C₀.datum f conj).signature.coupons → Bool) (island : CExpr (C₀.datum f conj).signature → Bool)

set_option hygiene false in
/-- The root node of the walk: the closed expression at the offset `off₀`, the right lift `1`, the codes of the tuple
and the input selection `σ₀`. -/
local notation "𝓋" => (⟨c, off₀, 1, fun z => List.ofFn (cz z), σ₀⟩ :
  RowVisit (C₀.datum f conj).signature (Equiv.Perm V) 𝒵 (fun z => (AL z).Sel) d)

include hpos hcount hτ hinP houtP hDt hdec couponLetters hQc hQt hQ1 hact1 hwb hout hcoup hnat hunt hQ₀ hden₀ hfit₀
  hℓ₀ htv hrail hcover₀ hD hΦall hτΦ closed in
/-- **The facts of the walk of the route at a leaf node without variables**
(Lemmas 13.25, 14.36 and 14.37): at a leaf node
reached from the root, other than an occurrence, without variables and with expansion `E` without coordinates of
variables, the expansion is untwisted; the node has no variable; on the domain its input has the letters of the input of
`E`, it carries a labelling of `E` consistent at its lift agreeing with the turns of the oracle (`rowVisits_labelled`),
and at every such labelling its output handle on its input moved by `1` outputs the output selection of `E` at the lift
(`hout` under the invariant of the walk, `rowVisits_Q`, with the oracle fitting the node, `rowVisits_oracleFits`; the
move by `1` keeps the selected word, `moveSel_one`). -/
theorem routeFields_leaf
    (v : RowVisit (C₀.datum f conj).signature (Equiv.Perm V) 𝒵 (fun z => (AL z).Sel) d)
    (hv : RowVisits code act inProgram outP ws AL HoutL carries island 𝓋 v) (hleafC : IsLeafC v.node)
    (hnocc : ∀ k, v.node ≠ .occ k) (hvar : nVars v.node = 0)
    {E : Σ u v, OExpr (C₀.datum f conj).signature u v} {qs : List ℕ}
    (hEv : CExpr.expandVars X ws v.node = some (E, qs)) (hqs : qs = []) :
    SymPlGH.Evaluation.Odd.Record.Expr.Untwisted (routeLiftedU C f conj s C₀).σ E.2.2 ∧
      (∀ z, D z → v.y z = []) ∧
      (∀ z, D z → TSel.letters ((AL z).den (v.σ z)) = E.1) ∧
      (∀ z, D z → ∃ ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (C.datum f conj).Perms readers E.2.2,
        (C.datum f conj).LiftConsistentNode laws (routeLiftedU C f conj s C₀).dim (routeLiftedU C f conj s C₀).σ
          ((routeLiftedU C f conj s C₀).passage laws) (routeMat C₀ f conj) A act readers v.ρ E.2.2 ℓ ∧
        Agrees code hrL E.2.2 ℓ (wordCoords ws X wp v.node) (oracleTurns hrd Asel (O z) v.node v.off)) ∧
      ∀ z, D z → ∀ (l : Equiv.Perm V) (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (C.datum f conj).Perms readers
        E.2.2),
        (C.datum f conj).LiftConsistentNode laws (routeLiftedU C f conj s C₀).dim (routeLiftedU C f conj s C₀).σ
          ((routeLiftedU C f conj s C₀).passage laws) (routeMat C₀ f conj) A act readers v.ρ E.2.2 ℓ →
        Agrees code hrL E.2.2 ℓ (wordCoords ws X wp v.node) (oracleTurns hrd Asel (O z) v.node v.off) →
        (AL z).den (HoutL z v.node (v.y z) v.off v.ρ ((AL z).move 1 l (v.σ z))) =
          (routeLiftedU C f conj s C₀).outSelL readers hreaders couponOutL v.ρ E.2.2 ℓ ((AL z).den (v.σ z)) := by
  have hroot : ∃ E qs, CExpr.expandVars X ws c = some (E, qs) := ⟨_, _, hE⟩
  obtain ⟨E, qs, hE'⟩ := expands_of_rowVisits code act inProgram outP ws AL HoutL carries island X 𝓋 hroot v hv
  have hfitv := rowVisits_oracleFits (routeLiftedU C f conj s C₀) readers hreaders act code ws wp Asel O AL D inProgram outP
    HoutL carries island 𝓋 Qo hfit₀
  have h₀ := routeRoot_labelled (T := routeLiftedU C f conj s C₀) (laws := laws) (M := M) (mat := routeMat C₀ f conj)
    (A := A) (act := act) (hreaders := hreaders) (hcount := hcount) (hq := hq) (code := code) (hr := hrd) (hrL := hrL)
    (hτ := hτ) (X := X) (ws := ws) (wp := wp) (Asel := Asel) (outP := outP) (houtP := houtP) (hE := hE) (Φ := Φ)
    (π := π) (hτπ := hτπ) (hπ := hπ) (G := G) (hΦ := hΦ) (words := words) (hΦall := hΦall) (hτΦ := hτΦ) (hop := hop)
    (closed := closed) (dflt := dflt) (D := D) (hD := hD) (hDt := hDt) (cz := cz) (hdec := hdec) (AL := AL) (O := O)
    (hwb := hwb) (off₀ := off₀) (σ₀ := σ₀) (ℓ₀ := ℓ₀) (hℓ₀ := hℓ₀) (sv := sv) (Wm := Wm) (lit := lit)
    (refOK := refOK) (htv := htv) (hrail := hrail)
    (hcover := hcover₀)
  obtain ⟨E'', qs'', hE'', ℓv, hℓv, -⟩ := rowVisits_labelled (routeLiftedU C f conj s C₀) (routeMat C₀ f conj) A
    act (RecordCodeLegs.ofSlots (C.datum f conj) hq laws) code hrd hrL op X ws wp Asel O AL D inProgram outP HoutL carries
    island houtP hwb 𝓋 hfitv h₀ v hv
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hE'.symm.trans hE''))
  obtain ⟨hletters, -⟩ := routeVisit_posCodeIn (T := routeLiftedU C f conj s C₀) (laws := laws) (M := M)
    (mat := routeMat C₀ f conj) (A := A) (act := act) (hreaders := hreaders) (hpos := hpos) (hcount := hcount)
    (hq := hq) (code := code) (hr := hrd) (hrL := hrL) (hτ := hτ) (X := X) (ws := ws) (wp := wp) (Asel := Asel)
    (inProgram := inProgram) (outP := outP) (hinP := hinP) (houtP := houtP) (hE := hE) (Φ := Φ) (π := π) (hτπ := hτπ) (hπ := hπ)
    (G := G) (hΦ := hΦ) (words := words) (hΦall := hΦall) (hτΦ := hτΦ) (hop := hop) (closed := closed) (dflt := dflt)
    (D := D) (hD := hD) (hDt := hDt) (cz := cz) (hdec := hdec) (AL := AL) (HoutL := HoutL) (couponOutL := couponOutL)
    (couponLetters := couponLetters) (O := O) (Qo := Qo) (Q := Q) (hQc := hQc) (hQt := hQt)
    (hQ1 := fun z hz ρ g y off σ h => hQ1 z hz ρ g y off _ σ h)
    (hact1 := hact1) (hwb := hwb) (hout := hout) (hcoup := hcoup) (hnat := hnat) (hunt := hunt) (off₀ := off₀)
    (σ₀ := σ₀) (hQ₀ := hQ₀) (hden₀ := hden₀) (hfit₀ := hfit₀) (ℓ₀ := ℓ₀) (hℓ₀ := hℓ₀) (sv := sv) (Wm := Wm)
    (lit := lit)
    (refOK := refOK) (htv := htv) (hrail := hrail) (hcover := hcover₀) (carries := carries) (island := island)
    (S' := routeSignatureM C₀ f conj) hv hE'
  obtain ⟨vb, -, hyv⟩ := RowVisits.y_eq hv (fun z => by
    show (List.ofFn (cz z)).length ≤ nVars c
    rw [List.length_ofFn]
    exact (CExpr.length_varKinds X ws c hE).ge)
  have hy : ∀ z, v.y z = [] := by
    intro z
    rw [hyv z, hvar]
    rfl
  have hQv := rowVisits_Q (T := routeLiftedU C f conj s C₀) (readers := readers) (hreaders := hreaders)
    (code := code) (act := act) (inProgram := inProgram) (outP := outP) (ws := ws) (AL := AL)
    (HoutL := HoutL) (carries := carries) (island := island) (v₀ := 𝓋) (D := D) (Q := Q) (hQc := hQc) (hQt := hQt)
    (hQ1 := hQ1) (hact1 := hact1) (hQ₀ := hQ₀) v hv
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hEv.symm.trans hE'))
  have hU := hunt v.node hleafC hnocc hE'
  have hhout := fun z hz => hout z hz v.node hleafC hE'
  refine ⟨hU, fun z _ => hy z, hletters, fun z hz => ⟨ℓv z, (hℓv z hz).1, (hℓv z hz).2.2⟩,
    fun z hz l ℓ hc hag => ?_⟩
  have hag₀ : Agrees code hrL E.2.2 ℓ qs (v.y z) := by
    rw [hqs, hy z]
    exact List.Forall₂.nil
  have hmv : (AL z).den ((AL z).move 1 l (v.σ z)) = (AL z).den (v.σ z) := by
    rw [(AL z).den_move]
    exact (routeLiftedU C f conj s C₀).moveSel_one readers hreaders l _
  rw [← hmv]
  exact hhout z hz v.ρ (v.y z) v.off _ ℓ (hQ1 z hz v.ρ v.node (v.y z) v.off l (v.σ z) (hQv z hz)) hc hag₀
    (hfitv v hv z hz) hag (by rw [hmv]; exact hletters z hz)

end Fields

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


variable {C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop couponOutL carries
  island}

variable (W : RouteWalkAt C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop couponOutL
    carries island)
  (hpos : ∀ a, 0 < readers a) (hcount : ∀ x, 0 < (C.datum f conj).readerCount x)
  (hτ : SlotTwist (routeLiftedU C f conj s C₀) A act readers hreaders τ)
  (hΦall : ∀ x, (C.datum f conj).letterSort x ∈ Φ) (hτΦ : ∀ t x, (τ t x).1 ∈ Φ ↔ x.1 ∈ Φ)
  (couponLetters : ∀ ρ k g (tu : TSel readers), tu.letters = (C₀.datum f conj).signature.input k →
    (couponOutL ρ k g tu).letters = (C₀.datum f conj).signature.output k)
  (hact1 : ∀ t, act t 1 = 1)

include hpos hcount hτ hΦall hτΦ couponLetters hact1 in
/-- **The facts of the walk of a text at a leaf node without variables** (Lemma 14.36; `routeFields_leaf`): at a leaf
node visited by the walk from the root at a token, other than an occurrence, without variables and with expansion `E`
without coordinates of variables, the expansion is untwisted, the node has no variable, and on the domain the input
has the letters of the input of `E`, a labelling of `E` consistent at the lift agrees with the turns of the oracle,
and at every such labelling the output handle on the input moved by `1` outputs the output selection of `E` at the
lift. -/
theorem RouteWalkAt.leaf
    (v : RowVisit (C₀.datum f conj).signature (Equiv.Perm V) (RouteTuples C f conj s laws C₀ hq X W.ws W.hE)
      (fun z => (W.AL z).Sel) d) {t : ℕ}
    (hv : RowVisitsAt code act W.inProgram W.outP W.ws W.AL W.HoutL carries island W.root v t) (hleafC : IsLeafC v.node)
    (hnocc : ∀ k, v.node ≠ .occ k) (hvar : nVars v.node = 0)
    {E : Σ u v, OExpr (C₀.datum f conj).signature u v} {qs : List ℕ}
    (hEv : CExpr.expandVars X W.ws v.node = some (E, qs)) (hqs : qs = []) :
    SymPlGH.Evaluation.Odd.Record.Expr.Untwisted (routeLiftedU C f conj s C₀).σ E.2.2 ∧
      (∀ z, W.D z → v.y z = []) ∧
      (∀ z, W.D z → TSel.letters ((W.AL z).den (v.σ z)) = E.1) ∧
      (∀ z, W.D z → ∃ ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (C.datum f conj).Perms readers E.2.2,
        (C.datum f conj).LiftConsistentNode laws (routeLiftedU C f conj s C₀).dim (routeLiftedU C f conj s C₀).σ
          ((routeLiftedU C f conj s C₀).passage laws) (routeMat C₀ f conj) A act readers v.ρ E.2.2 ℓ ∧
        Agrees code hrL E.2.2 ℓ (wordCoords W.ws X W.wp v.node) (oracleTurns hrd Asel (W.O z) v.node v.off)) ∧
      ∀ z, W.D z → ∀ (l : Equiv.Perm V) (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (C.datum f conj).Perms
        readers E.2.2),
        (C.datum f conj).LiftConsistentNode laws (routeLiftedU C f conj s C₀).dim (routeLiftedU C f conj s C₀).σ
          ((routeLiftedU C f conj s C₀).passage laws) (routeMat C₀ f conj) A act readers v.ρ E.2.2 ℓ →
        Agrees code hrL E.2.2 ℓ (wordCoords W.ws X W.wp v.node) (oracleTurns hrd Asel (W.O z) v.node v.off) →
        (W.AL z).den (W.HoutL z v.node (v.y z) v.off v.ρ ((W.AL z).move 1 l (v.σ z))) =
          (routeLiftedU C f conj s C₀).outSelL readers hreaders couponOutL v.ρ E.2.2 ℓ ((W.AL z).den (v.σ z)) :=
  routeFields_leaf (C := C) (f := f) (conj := conj) (s := s) (laws := laws) (C₀ := C₀) (A := A) (act := act)
    (readers := readers) (hreaders := hreaders) (hpos := hpos) (hcount := hcount) (hq := hq) (code := code)
    (hrd := hrd) (hrL := hrL) (M := M) (hτ := hτ) (X := X) (ws := W.ws) (wp := W.wp)
    (Asel := Asel) (inProgram := W.inProgram) (outP := W.outP) (hinP := W.hinP) (houtP := W.houtP) (hE := W.hE) (Φ := Φ)
    (π := W.π) (hτπ := W.hτπ) (hπ := W.hπ) (G := W.G) (hΦ := W.hΦ) (words := words) (hΦall := hΦall) (hτΦ := hτΦ)
    (hop := hop) (closed := W.closed) (dflt := W.dflt) (D := W.D) (hD := W.hD) (hDt := W.hDt) (cz := W.cz)
    (hdec := W.hdec) (AL := W.AL) (HoutL := W.HoutL) (couponOutL := couponOutL) (couponLetters := couponLetters)
    (O := W.O) (Qo := W.Qo) (Q := W.Q) (hQc := W.hQc) (hQt := W.hQt) (hQ1 := W.hQ1) (hact1 := hact1)
    (hwb := W.hwb) (hout := W.hout) (hcoup := W.hcoup) (hnat := W.hnat) (hunt := W.hunt) (off₀ := W.off₀)
    (σ₀ := W.σ₀) (hQ₀ := W.hQ₀) (hden₀ := W.hden₀) (hfit₀ := W.hfit₀) (ℓ₀ := W.ℓ₀) (hℓ₀ := W.hℓ₀) (sv := W.sv)
    (Wm := W.Wm) (lit := W.lit) (refOK := W.refOK) (htv := W.htv)
    (hrail := W.hrail) (hcover₀ := W.hcover₀) (carries := carries) (island := island) v hv.row_visits hleafC hnocc hvar
    hEv hqs


include hact1 in
/-- **The invariant of the walk of a text holds at every node visited from the root** (`rowVisits_Q` at the walk). -/
theorem RouteWalkAt.visit_q
    (v : RowVisit (C₀.datum f conj).signature (Equiv.Perm V) (RouteTuples C f conj s laws C₀ hq X W.ws W.hE)
      (fun z => (W.AL z).Sel) d) {t : ℕ}
    (hv : RowVisitsAt code act W.inProgram W.outP W.ws W.AL W.HoutL carries island W.root v t) :
    ∀ z, W.D z → W.Q z v.ρ v.node (v.y z) v.off (v.σ z) :=
  rowVisits_Q (T := routeLiftedU C f conj s C₀) (readers := readers) (hreaders := hreaders)
    (code := code) (act := act) (inProgram := W.inProgram) (outP := W.outP) (ws := W.ws) (AL := W.AL)
    (HoutL := W.HoutL) (carries := carries) (island := island) (v₀ := W.root) (D := W.D) (Q := W.Q) (hQc := W.hQc)
    (hQt := W.hQt) (hQ1 := W.hQ1) (hact1 := hact1) (hQ₀ := W.hQ₀) v hv.row_visits

end Walk

end SymPlGH.Record.Direct
