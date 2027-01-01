module

public import SymPlGH.Even.Direct.RouteWalk.RouteWalkFields

/-!
# The walk of a text of the route with its facts

See Lemmas 14.34, 14.36 and 14.37, read in the labelled frame of
Lemmas 13.25, 13.27, 14.36 and 14.37.

The walk of the supports at one text of the route (`RouteWalkAt`): the word program, the output and input permutations
and the closed expression of the text with its expansion; the data of the layout of the text and its domain on the
tuples of the text (`RouteTuples`) with the codes of the variables; the selection algebras, the output handles, the
oracle and the invariant of the walk with its laws; the root node and its consistent labellings reading the codes and
the turns of the oracle at the values of the group words; the coordinates covered and the leaves keeping their
selections with line port words. These are the hypotheses of the fields of the fold at the nodes of the walk
(`RouteWalkFields`), so at every node reached from the root the supports at the reached columns and the output classes
are preserved (`RouteWalkAt.closedS`, `RouteWalkAt.closedO`), the identities at old-only compositions and tensor
products hold (`RouteWalkAt.kindO`), and at
the leaves of kind F the support and the output classes are tables of the legs (`RouteWalkAt.leafF`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen SymPlGH.Statement
open PlanarCounting.Statement (ExactFieldPresentation)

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

/-- **The tuples of a text of the route**: one value per coordinate of the blocks of the widths of its variables. -/
abbrev RouteTuples (ws : WordProgram) {c : CExpr (C₀.datum f conj).signature}
    {e₀ : OExpr (C₀.datum f conj).signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars X ws c = some (⟨[], [], e₀⟩, ps)) : Type :=
  Fin (∑ j, LiftedLetters.textWidth (routeLiftedU C f conj s C₀) laws hq e₀ (CExpr.selectOf X ws hE) j) → Fin q

/-- **The walk of the supports at a text of the route with its facts**
(Lemmas 13.25, 13.27, 14.34, 14.36 and 14.37): the
text, its layout and domain, the walk at the lifts with its invariant and the laws of its leaves, the root with its
labellings reading the codes and the turns at the values of the group words, the coordinates covered and the leaves
keeping their selections with line port words. -/
structure RouteWalkAt where
  ws : WordProgram
  wp : CExpr (C₀.datum f conj).signature → List ℕ
  inProgram : CExpr (C₀.datum f conj).signature → Equiv.Perm V
  outP : CExpr (C₀.datum f conj).signature → Equiv.Perm V
  hinP : ∀ (c' : CExpr (C₀.datum f conj).signature) {E : Σ u v, OExpr (C₀.datum f conj).signature u v} {ps' : List ℕ},
    CExpr.expandVars X ws c' = some (E, ps') → inProgram c' = wordPerm (routeLiftedU C f conj s C₀).σ E.1
  houtP : ∀ (c' : CExpr (C₀.datum f conj).signature) {E : Σ u v, OExpr (C₀.datum f conj).signature u v} {ps' : List ℕ},
    CExpr.expandVars X ws c' = some (E, ps') → outP c' = wordPerm (routeLiftedU C f conj s C₀).σ E.2.1
  c : CExpr (C₀.datum f conj).signature
  e₀ : OExpr (C₀.datum f conj).signature [] []
  ps : List ℕ
  hE : CExpr.expandVars X ws c = some (⟨[], [], e₀⟩, ps)
  π : Fin (Fintype.card ((routeLiftedU C f conj s C₀).OccVar e₀ (CExpr.selectOf X ws hE))) →
    Equiv.Perm (C.datum f conj).sorts
  hτπ : ∀ g x, (τ (occTwist (routeLiftedU C f conj s C₀) X ws outP hE M g) x).1 = π g x.1
  hπ : ∀ g t, π g t ∈ Φ ↔ t ∈ Φ
  G : Fin (Fintype.card ((routeLiftedU C f conj s C₀).OccVar e₀ (CExpr.selectOf X ws hE))) →
    Set (C.datum f conj).Perms
  hΦ : ∀ r, (C.datum f conj).letterSort ((routeLiftedU C f conj s C₀).rdLetter e₀ (CExpr.selectOf X ws hE) r) ∈ Φ
  closed : hop.Closed ((routeLiftedU C f conj s C₀).textLayout laws hq e₀ (CExpr.selectOf X ws hE) Φ τ
    (occTwist (routeLiftedU C f conj s C₀) X ws outP hE M) π hτπ hπ G hΦ words)
  dflt : (r : Fin (Fintype.card ((routeLiftedU C f conj s C₀).RdVar e₀ (CExpr.selectOf X ws hE)))) →
    Fin ((C.datum f conj).slots ((C.datum f conj).sortFrameSort Φ ((C.datum f conj).sortFrameCode Φ _ (hΦ r))))
  D : RouteTuples C f conj s laws C₀ hq X ws hE → Prop
  hD : PreservesRelation op D
  hDt : ∀ z, D z → (routeLiftedU C f conj s C₀).TextDomain laws hq e₀ (CExpr.selectOf X ws hE) Φ τ
    (occTwist (routeLiftedU C f conj s C₀) X ws outP hE M) π hτπ hπ G hΦ words z
  cz : RouteTuples C f conj s laws C₀ hq X ws hE → Fin ps.length → Fin d
  hdec : ∀ z, D z → Decodes ((routeLiftedU C f conj s C₀).textWidth laws hq e₀ (CExpr.selectOf X ws hE))
    (fun j => (RecordCodeLegs.ofSlots (C.datum f conj) hq laws).kindBlocks code
      ((routeLiftedU C f conj s C₀).liftKindAt 1 e₀ (CExpr.selectOf X ws hE j)).kindIndex) (cz z) z
  AL : RouteTuples C f conj s laws C₀ hq X ws hE → LiftSelAlg (C₀.datum f conj).letters readers
    (C.datum f conj).Perms (Equiv.Perm V) ((routeLiftedU C f conj s C₀).moveSel readers hreaders)
  HoutL : (z : RouteTuples C f conj s laws C₀ hq X ws hE) → CExpr (C₀.datum f conj).signature → List (Fin d) → ℕ →
    Equiv.Perm V → (AL z).Sel → (AL z).Sel
  O : RouteTuples C f conj s laws C₀ hq X ws hE → ℕ → Asel.Sel
  Qo : CExpr (C₀.datum f conj).signature → Asel.Sel → Prop
  Q : (z : RouteTuples C f conj s laws C₀ hq X ws hE) → Equiv.Perm V → CExpr (C₀.datum f conj).signature →
    List (Fin d) → ℕ → (AL z).Sel → Prop
  hQc : ∀ z, D z → ∀ (ρ : Equiv.Perm V) (g h : CExpr (C₀.datum f conj).signature) (y : List (Fin d)) (off : ℕ)
    (σ : (AL z).Sel), Q z ρ (.comp g h) y off σ → Q z ρ g (y.take (nVars g)) off σ ∧
      Q z ρ h (y.drop (nVars g)) (off + nWord g)
        (outOL code act inProgram outP ws (AL z) (HoutL z) g (y.take (nVars g)) off ρ σ)
  hQt : ∀ z, D z → ∀ (ρ : Equiv.Perm V) (g h : CExpr (C₀.datum f conj).signature) (y : List (Fin d)) (off : ℕ)
    (σ : (AL z).Sel), Q z ρ (.tensor g h) y off σ →
      Q z (permLift (outP h) ρ) g (y.take (nVars g)) off ((AL z).move (topCL code act inProgram outP h (y.drop (nVars g)) ρ)
        (permLift (inProgram g) (permLift (outP h) ρ)) ((AL z).take (inLen ws g) σ)) ∧
      Q z ρ h (y.drop (nVars g)) (off + nWord g) ((AL z).drop (inLen ws g) σ)
  hQ1 : ∀ z, D z → ∀ (ρ : Equiv.Perm V) (g : CExpr (C₀.datum f conj).signature) (y : List (Fin d)) (off : ℕ)
    (l : Equiv.Perm V) (σ : (AL z).Sel), Q z ρ g y off σ → Q z ρ g y off ((AL z).move 1 l σ)
  hcQ : ∀ z, D z → ∀ (ρ : Equiv.Perm V) (g h : CExpr (C₀.datum f conj).signature) (y : List (Fin d)) (off : ℕ)
    (σ : (AL z).Sel), Q z ρ (.comp g h) y off σ →
      (AL z).move 1 (permLift (inProgram h) ρ) (outOL code act inProgram outP ws (AL z) (HoutL z) g (y.take (nVars g)) off ρ
          ((AL z).move 1 (permLift (inProgram g) ρ) σ)) =
        outOL code act inProgram outP ws (AL z) (HoutL z) g (y.take (nVars g)) off ρ ((AL z).move 1 (permLift (inProgram g) ρ) σ)
  htQ : ∀ z, D z → ∀ (ρ : Equiv.Perm V) (g h : CExpr (C₀.datum f conj).signature) (y : List (Fin d)) (off : ℕ)
    (σ : (AL z).Sel), Q z ρ (.tensor g h) y off σ →
      (AL z).move (topCL code act inProgram outP h (y.drop (nVars g)) ρ) (permLift (inProgram g) (permLift (outP h) ρ))
          ((AL z).take (inLen ws g) ((AL z).move 1 (permLift (inProgram (.tensor g h)) ρ) σ)) =
        (AL z).move 1 (permLift (inProgram g) (permLift (outP h) ρ))
          ((AL z).move (topCL code act inProgram outP h (y.drop (nVars g)) ρ * act (permTwist (inProgram h) (outP h) ρ) 1)
            (permLift (inProgram g) (permLift (outP h) ρ)) ((AL z).take (inLen ws g) σ)) ∧
      (AL z).drop (inLen ws g) ((AL z).move 1 (permLift (inProgram (.tensor g h)) ρ) σ) =
        (AL z).move 1 (permLift (inProgram h) ρ) ((AL z).drop (inLen ws g) σ)
  hwb : ∀ g : CExpr (C₀.datum f conj).signature, IsWordNode g →
    ∀ {E : Σ u v, OExpr (C₀.datum f conj).signature u v} {ps' : List ℕ},
    CExpr.expandVars X ws g = some (E, ps') → ∀ p ∈ wp g, p < SymPlGH.Evaluation.Odd.Record.Expr.arity E.2.2
  hout : ∀ z, D z → ∀ g : CExpr (C₀.datum f conj).signature, IsLeafC g →
    ∀ {E : Σ u v, OExpr (C₀.datum f conj).signature u v} {ps' : List ℕ},
    CExpr.expandVars X ws g = some (E, ps') → ∀ (ρ : Equiv.Perm V) (y : List (Fin d)) (off : ℕ) (σ : (AL z).Sel)
      (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (C.datum f conj).Perms readers E.2.2), Q z ρ g y off σ →
      (C.datum f conj).LiftConsistentNode laws (routeLiftedU C f conj s C₀).dim (routeLiftedU C f conj s C₀).σ
        ((routeLiftedU C f conj s C₀).passage laws) (routeMat C₀ f conj) A act readers ρ E.2.2 ℓ →
      Agrees code hrL E.2.2 ℓ ps' y → OracleFits wp Asel (O z) Qo g off →
      Agrees code hrL E.2.2 ℓ (wordCoords ws X wp g) (oracleTurns hrd Asel (O z) g off) →
      ((AL z).den σ).map Sigma.fst = E.1 →
      (AL z).den (HoutL z g y off ρ σ) =
        (routeLiftedU C f conj s C₀).outSelL readers hreaders couponOutL ρ E.2.2 ℓ ((AL z).den σ)
  hcoup : ∀ (ρ : Equiv.Perm V) (k : Fin (C₀.datum f conj).signature.coupons)
    (ℓ : RouteTuples C f conj s laws C₀ hq X ws hE → SymPlGH.Evaluation.Odd.Record.Expr.Labels (C.datum f conj).Perms
      readers (SymPlGH.Evaluation.Odd.Record.Expr.coupon (S := (C₀.datum f conj).signature) k)),
    CExpr.CouponOccurs X ws c k →
    PosNodes (routeLiftedU C f conj s C₀) hreaders couponOutL τ
      (fun z => liftLeaf (routeLiftedU C f conj s C₀) code outP c (List.ofFn (cz z)))
      (LiftedLetters.textStart (routeLiftedU C f conj s C₀) laws hq e₀ (CExpr.selectOf X ws hE) Φ τ
        (occTwist (routeLiftedU C f conj s C₀) X ws outP hE M) π hτπ hπ G hΦ words dflt) D ρ
      (SymPlGH.Evaluation.Odd.Record.Expr.coupon k) ℓ
  hnat : ∀ g : CExpr (C₀.datum f conj).signature, IsLeafC g → (∀ k, g ≠ .occ k) →
    ∀ {E : Σ u v, OExpr (C₀.datum f conj).signature u v} {ps' : List ℕ},
    CExpr.expandVars X ws g = some (E, ps') →
      CouponsAll (NaturalAll (routeLiftedU C f conj s C₀) A laws (routeMat C₀ f conj)) E.2.2
  hunt : ∀ g : CExpr (C₀.datum f conj).signature, IsLeafC g → (∀ k, g ≠ .occ k) →
    ∀ {E : Σ u v, OExpr (C₀.datum f conj).signature u v} {ps' : List ℕ},
    CExpr.expandVars X ws g = some (E, ps') →
      SymPlGH.Evaluation.Odd.Record.Expr.Untwisted (routeLiftedU C f conj s C₀).σ E.2.2
  off₀ : ℕ
  σ₀ : ∀ z, (AL z).Sel
  hQ₀ : ∀ z, D z → Q z 1 c (List.ofFn (cz z)) off₀ (σ₀ z)
  hden₀ : ∀ z, D z → ((AL z).den (σ₀ z)).map Sigma.fst = []
  hinC : ∀ g h : CExpr (C₀.datum f conj).signature, inProgram (.comp g h) = inProgram g
  hmm : ∀ z (a : (C.datum f conj).Perms) (l : Equiv.Perm V) (x : (AL z).Sel),
    (AL z).move 1 l ((AL z).move a l x) = (AL z).move a l x
  h0 : ∀ z, D z → (AL z).move 1 (permLift (inProgram c) 1) (σ₀ z) = σ₀ z
  hfit₀ : ∀ z, D z → OracleFits wp Asel (O z) Qo c off₀
  ℓ₀ : RouteTuples C f conj s laws C₀ hq X ws hE → SymPlGH.Evaluation.Odd.Record.Expr.Labels (C.datum f conj).Perms
    readers e₀
  hℓ₀ : ∀ z, D z → (C.datum f conj).LiftConsistentNode laws (routeLiftedU C f conj s C₀).dim
      (routeLiftedU C f conj s C₀).σ ((routeLiftedU C f conj s C₀).passage laws) (routeMat C₀ f conj) A act readers 1 e₀
      (ℓ₀ z) ∧
    Agrees code hrL e₀ (ℓ₀ z) ps (List.ofFn (cz z)) ∧
    Agrees code hrL e₀ (ℓ₀ z) (wordCoords ws X wp c) (oracleTurns hrd Asel (O z) c off₀)
  sv : ℕ → ℕ
  Wm : ℕ → FreeGroup ℕ
  lit : ℕ → Option (Σ a : Fin (C.datum f conj).letters, Fin ((C.datum f conj).readerCount a))
  refOK : ℕ → Prop
  htv : ∀ z, D z → TurnValuesAtK refOK (fun j => (routeLiftedU C f conj s C₀).kindAt 1 e₀ j) (wordCoords ws X wp c) ps
    sv (fun m => listValue τ (fun z => liftLeaf (routeLiftedU C f conj s C₀) code outP c (List.ofFn (cz z))) z (Wm m))
    lit (List.ofFn (cz z)) (oracleTurns hrd Asel (O z) c off₀)
  hrail : ∀ m (hm : m < (wordCoords ws X wp c).length), lit m = none → ¬ refOK m →
    ∃ p : FreeGroup ℕ × (Fin (Fintype.card ((routeLiftedU C f conj s C₀).RdVar e₀ (CExpr.selectOf X ws hE))) ⊕
        Σ s, Fin ((C.datum f conj).slots s)),
      ∀ z, D z → ∀ (t : Fin d) (x : Fin (C.datum f conj).letters) (i : Fin ((C.datum f conj).readerCount x)),
        (oracleTurns hrd Asel (O z) c off₀)[m]? = some t →
        (routeLiftedU C f conj s C₀).kindAt 1 e₀ (wordCoords ws X wp c)[m] = .reader x → t.val = i.val →
          (⟨(C.datum f conj).letterSort x, i⟩ : Σ s, Fin ((C.datum f conj).slots s)) =
            listValue τ (fun z => liftLeaf (routeLiftedU C f conj s C₀) code outP c (List.ofFn (cz z))) z p.1
              (p.2.elim (LiftedLetters.textStart (routeLiftedU C f conj s C₀) laws hq e₀ (CExpr.selectOf X ws hE) Φ τ
                (occTwist (routeLiftedU C f conj s C₀) X ws outP hE M) π hτπ hπ G hΦ words dflt z) id)
  hcover₀ : ∀ j, j < SymPlGH.Evaluation.Odd.Record.Expr.arity e₀ →
    (j ∈ ps ∨ j ∈ wordCoords ws X wp c) ∨ (routeLiftedU C f conj s C₀).FreeCoord laws (routeMat C₀ f conj) A 1 e₀ j
  hcover : ∀ (g : CExpr (C₀.datum f conj).signature) (ρ : Equiv.Perm V)
      {E : Σ u v, OExpr (C₀.datum f conj).signature u v} {qs : List ℕ}, CExpr.expandVars X ws g = some (E, qs) →
    ∀ j, j < SymPlGH.Evaluation.Odd.Record.Expr.arity E.2.2 →
      (j ∈ qs ∨ j ∈ wordCoords ws X wp g) ∨
        (routeLiftedU C f conj s C₀).FreeCoord laws (routeMat C₀ f conj) A ρ E.2.2 j
  hleaf : ∀ v, RowVisits code act inProgram outP ws AL HoutL carries island
      (⟨c, off₀, 1, fun z => List.ofFn (cz z), σ₀⟩ :
        RowVisit (C₀.datum f conj).signature (Equiv.Perm V) (RouteTuples C f conj s laws C₀ hq X ws hE)
          (fun z => (AL z).Sel) d) v → IsEvalLeaf carries island v.node →
    ∀ {E : Σ u v, OExpr (C₀.datum f conj).signature u v} {qs : List ℕ},
    CExpr.expandVars X ws v.node = some (E, qs) →
      (routeLiftedU C f conj s C₀).KeepsSelL readers hreaders couponOutL laws (routeMat C₀ f conj) A act E.2.2 ∧
        (∀ a ∈ E.1, ∀ l, M.isLine ((routeLiftedU C f conj s C₀).lo l a)) ∧
        ∀ a ∈ E.2.1, ∀ l, M.isLine ((routeLiftedU C f conj s C₀).lo l a)

variable {C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop couponOutL carries
  island}

/-- **The root node of the walk of a text**: the closed expression at the offset of the root, the right lift `1`, the
codes of the tuple and the input selection of the root. -/
def RouteWalkAt.root (W : RouteWalkAt C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op
    hop couponOutL carries island) :
    RowVisit (C₀.datum f conj).signature (Equiv.Perm V) (RouteTuples C f conj s laws C₀ hq X W.ws W.hE)
      (fun z => (W.AL z).Sel) d :=
  ⟨W.c, W.off₀, 1, fun z => List.ofFn (W.cz z), W.σ₀⟩

variable (W : RouteWalkAt C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop couponOutL
    carries island)
  (laws₀ : (C₀.datum f conj).Laws) (hpos : ∀ a, 0 < readers a) (hcount : ∀ x, 0 < (C.datum f conj).readerCount x)
  (WL : WordLines M) (hsize : ∀ b, 0 < M.size b) (hτ : SlotTwist (routeLiftedU C f conj s C₀) A act readers hreaders τ)
  (hΦall : ∀ x, (C.datum f conj).letterSort x ∈ Φ) (hτΦ : ∀ t x, (τ t x).1 ∈ Φ ↔ x.1 ∈ Φ)
  (couponLetters : ∀ ρ k g (tu : TSel readers), tu.letters = (C₀.datum f conj).signature.input k →
    (couponOutL ρ k g tu).letters = (C₀.datum f conj).signature.output k)
  (hact1 : ∀ t, act t 1 = 1)
  (hA : TwistLaws (C.datum f conj) A act) (hT : TwistsLetters A (routeLifted C f conj s) laws)
  (hR : TwistsReaders A (routeLifted C f conj s) readers hreaders)
  (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹) (hA1 : A 1 = 1)
  (hf₀ : ∀ z ∈ C₀.complexData.entries, L.complexEmbedding (f z) = z)
  (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
  {dual : Fin (2 * names.length) → Fin (2 * names.length)} (hL : (routeLifted C f conj s).TotalLines M dual)

include laws₀ hpos hcount hτ hΦall hτΦ couponLetters hact1 hA hT hR mate hA1 hf₀ hf hL in
/-- **The supports of the nodes of the walk of a text at the reached columns are preserved** (Lemma 14.36;
`routeFields_closedS`). -/
theorem RouteWalkAt.closedS (φK : K' →+* L.K) (hφ : ∀ x, L.complexEmbedding (φK x) = e x) (H : TypedCouponsOf C s C₀)
    (hmal : IsMalTsev op)
    (hfam : ∀ m (F : (Fin m → Fin q) → L.K),
      F ∈ (twPlanarFamily (RecordCodeLegs.ofSlots (C.datum f conj) hq laws) A act).functions m →
        PreservesRelation op (fun a => F a ≠ 0))
    {couponOutLM : Equiv.Perm V → Fin (routeSignatureM C₀ f conj).coupons → (C.datum f conj).Perms →
      TSel readers → TSel readers}
    (hco : ∀ ρ k g tu, couponOutLM ρ ((C₀.datum f conj).embedIdx k) g tu = couponOutL ρ k g tu)
    (v : RowVisit (C₀.datum f conj).signature (Equiv.Perm V) (RouteTuples C f conj s laws C₀ hq X W.ws W.hE)
      (fun z => (W.AL z).Sel) d)
    (hv : RowVisits code act W.inProgram W.outP W.ws W.AL W.HoutL carries island W.root v) (col : Fin M.blocks) :
    PreservesRelation op (fun z => v.suppAt WL (routeLiftedU C f conj s C₀) readers hreaders (routeMat C₀ f conj) A act
      couponOutL hsize code hrd hrL X W.ws W.wp Asel W.O W.AL W.D col z) :=
  routeFields_closedS (C := C) (f := f) (conj := conj) (s := s) (laws := laws) (C₀ := C₀) (A := A) (act := act)
    (readers := readers) (hreaders := hreaders) (hpos := hpos) (hcount := hcount) (hq := hq) (code := code)
    (hrd := hrd) (hrL := hrL) (M := M) (WL := WL) (hsize := hsize) (hτ := hτ) (X := X) (ws := W.ws) (wp := W.wp)
    (Asel := Asel) (inProgram := W.inProgram) (outP := W.outP) (hinP := W.hinP) (houtP := W.houtP) (hE := W.hE) (Φ := Φ)
    (π := W.π) (hτπ := W.hτπ) (hπ := W.hπ) (G := W.G) (hΦ := W.hΦ) (words := words) (hΦall := hΦall) (hτΦ := hτΦ)
    (hop := hop) (closed := W.closed) (dflt := W.dflt) (D := W.D) (hD := W.hD) (hDt := W.hDt) (cz := W.cz)
    (hdec := W.hdec) (AL := W.AL) (HoutL := W.HoutL) (couponOutL := couponOutL) (couponLetters := couponLetters)
    (O := W.O) (Qo := W.Qo) (Q := W.Q) (hQc := W.hQc) (hQt := W.hQt) (hQ1 := W.hQ1) (hact1 := hact1)
    (hwb := W.hwb) (hout := W.hout) (hcoup := W.hcoup) (hnat := W.hnat) (hunt := W.hunt) (off₀ := W.off₀)
    (σ₀ := W.σ₀) (hQ₀ := W.hQ₀) (hden₀ := W.hden₀) (hfit₀ := W.hfit₀) (ℓ₀ := W.ℓ₀) (hℓ₀ := W.hℓ₀) (sv := W.sv)
    (Wm := W.Wm) (lit := W.lit) (refOK := W.refOK) (htv := W.htv)
    (hrail := W.hrail) (hcover₀ := W.hcover₀) (carries := carries) (island := island)
    (laws₀ := laws₀) hA hT hR mate hf₀ hf φK hφ H hmal hfam hA1 hL hco W.hcover W.hleaf v hv col

include hpos hcount hτ hΦall hτΦ couponLetters hact1 hR in
/-- **The output classes of the nodes of the walk of a text at the reached columns are preserved**, for the visible
classes of the reached pairs (Lemma 14.36; `routeFields_closedO`). -/
theorem RouteWalkAt.closedO (φK : K' →+* L.K) (hφ : ∀ x, L.complexEmbedding (φK x) = e x) (H : TypedCouponsOf C s C₀)
    (hmal : IsMalTsev op)
    (hfam : ∀ m (F : (Fin m → Fin q) → L.K),
      F ∈ (twPlanarFamily (RecordCodeLegs.ofSlots (C.datum f conj) hq laws) A act).functions m →
        PreservesRelation op (fun a => F a ≠ 0))
    (v : RowVisit (C₀.datum f conj).signature (Equiv.Perm V) (RouteTuples C f conj s laws C₀ hq X W.ws W.hE)
      (fun z => (W.AL z).Sel) d)
    (hv : RowVisits code act W.inProgram W.outP W.ws W.AL W.HoutL carries island W.root v) (col : Fin M.blocks)
    (Kc : Fin ((routeLoopCaps C C₀ f conj s laws A mate hA1 hf₀ hf).visibleReached readers hreaders M hA hT
      hL).classes) :
    PreservesRelation op (v.outCls (routeLiftedU C f conj s C₀) readers hreaders code act W.inProgram W.outP W.ws W.AL
      W.HoutL ((routeLoopCaps C C₀ f conj s laws A mate hA1 hf₀ hf).visibleReached readers hreaders M hA hT hL) W.D
      col Kc) :=
  routeFields_closedO (C := C) (f := f) (conj := conj) (s := s) (laws := laws) (C₀ := C₀) (A := A) (act := act)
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
    (hrail := W.hrail) (hcover₀ := W.hcover₀) (carries := carries) (island := island)
    hA hT hR mate hA1 hf₀ hf φK hφ H hmal hfam hL W.hleaf v hv col Kc

end Walk

end SymPlGH.Record.Direct
