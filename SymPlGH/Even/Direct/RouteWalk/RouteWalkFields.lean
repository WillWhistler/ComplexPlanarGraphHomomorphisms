module

public import SymPlGH.Even.Direct.Route.RouteVisitPositions
public import SymPlGH.Even.Direct.Route.RouteVisitSupports
public import SymPlGH.Evaluation.Odd.Record.Row.RowWalkFields
public import SymPlGH.Evaluation.Odd.Record.Row.RowVisitLabels
public import SymPlGH.Evaluation.Odd.Record.VisibleReach
public import SymPlGH.Even.Direct.Route.RouteReadRep
public import SymPlGH.Even.Direct.Route.RouteLiftedU
public import SymPlGH.Evaluation.Odd.Record.Row.RowLeafSupports
public import SymPlGH.Evaluation.Odd.Record.Row.RowWordIdentity

/-!
# The fields of the support fold at the nodes of the walk of the route

See Lemma 14.36 (the supports `R_(v,gamma)` and the output classes of the nodes, preserved by the operation, with
the identities at compositions, tensor products, duals and adjoints) and Lemmas 14.34, 14.36 and 14.37, read in the
labelled frame of Lemmas 13.25, 13.27, 14.36 and 14.37.

At the root of the text the walk starts at the closed expression with the codes of a point of the domain, the right
lift `1` and the empty word. From the facts of the root (its consistent labellings reading the codes and the turns of
the oracle, `routeRoot_labelled`; the positions of its input, `routeRoot_visitPositions`) and of the leaves (their
selections kept with line port words), every node reached by the walk has:

* a family of consistent labellings with legs commuting with the operation (`rowVisits_labelled`), the letters of its
  input and output words on its selections at positions whose codes combine (`routeVisit_posCodeIn`,
  `routeVisit_posCodeOut`), and its selections kept with line port words (`rowVisits_keepsLines`);
* so its supports at the reached columns are preserved (`routeFields_closedS`, by `routeVisit_suppAt_preserved`) and so
  are its output classes (`routeFields_closedO`, by `routeVisit_outCls_preserved`): the fields `closedS` and `closedO`
  of the fold at the route;
* and the identities at old-only compositions and tensor products hold with the visible classes of the
  reached pairs of the route (`routeFields_kindO`): the fields `comp`, `compO`, `tens` and `tensO` of the fold at the
  route.

The layout of the text reads the lifts of its occurrences on the letters of the untyped datum, so the lifted letters of
the route are read there (`routeLiftedU`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen SymPlGH.Statement
open PlanarCounting.Statement (ExactFieldPresentation)

section LeavesF

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n} {d : ℕ}
  (hr : ∀ a, R.readerCount a ≤ d) (Asel : SymPlGH.Evaluation.Odd.Record.SelAlg R) (ws : WordProgram)
  (X : CompressedExpansion S) (wp : CExpr S → List ℕ) {carries : Fin S.coupons → Bool} {island : CExpr S → Bool}

/-- **The leaves of kind F have no word nodes**: an occurrence, a reader, a layer of readers and an occurrence read at
its output have no turns and no word coordinates. -/
theorem noWords_of_leafF {c : CExpr S} (hF : (∃ k, c = .occ k) ∨ IsReaderBlock carries island c) :
    (∀ (O : ℕ → Asel.Sel) (off : ℕ), oracleTurns hr Asel O c off = []) ∧ wordCoords ws X wp c = [] := by
  rcases hF with ⟨k, rfl⟩ | hF
  · exact ⟨fun _ _ => rfl, rfl⟩
  · cases c with
    | read _ => exact ⟨fun _ _ => rfl, rfl⟩
    | select _ => exact ⟨fun _ _ => rfl, rfl⟩
    | comp f g =>
        obtain ⟨k, ls, rfl, rfl, -⟩ := eq_of_occReadNode hF.2
        exact ⟨fun _ _ => rfl, rfl⟩
    | occ _ => exact hF.elim
    | table _ _ _ => exact hF.elim
    | identity _ => exact hF.elim
    | cup _ => exact hF.elim
    | cap _ => exact hF.elim
    | tensor _ _ => exact hF.elim

/-- **The leaves of kind F do not read the word program**: their expansions, word coordinates and input lengths are
those at any other word program. -/
theorem wsIndep_of_leafF {c : CExpr S} (hF : (∃ k, c = .occ k) ∨ IsReaderBlock carries island c)
    (ws' : WordProgram) (wp' : CExpr S → List ℕ) :
    CExpr.expandVars X ws c = CExpr.expandVars X ws' c ∧ wordCoords ws X wp c = wordCoords ws' X wp' c ∧
      inLen ws c = inLen ws' c := by
  rcases hF with ⟨k, rfl⟩ | hF
  · exact ⟨rfl, rfl, rfl⟩
  · cases c with
    | read _ => exact ⟨rfl, rfl, rfl⟩
    | select _ => exact ⟨rfl, rfl, rfl⟩
    | comp f g =>
        obtain ⟨k, ls, rfl, rfl, -⟩ := eq_of_occReadNode hF.2
        exact ⟨rfl, rfl, rfl⟩
    | occ _ => exact hF.elim
    | table _ _ _ => exact hF.elim
    | identity _ => exact hF.elim
    | cup _ => exact hF.elim
    | cap _ => exact hF.elim
    | tensor _ _ => exact hF.elim

end LeavesF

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
      (SymPlGH.Evaluation.Odd.Record.Expr.coupon (S := (C₀.datum f conj).signature) k)),
    CExpr.CouponOccurs X ws c k →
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

include laws₀ hpos hcount hτ hinP houtP hDt hdec couponLetters hQc hQt hQ1 hact1 hwb hout hcoup hnat hunt hQ₀ hden₀
  hfit₀ hℓ₀ htv hrail hcover₀ hD hΦall hτΦ closed in
/-- **The supports of the nodes of the walk of the route at the reached columns are preserved** (Lemma 14.36, the field
`closedS` of the fold): at every node reached from the root, the family of consistent labellings restricted from the
root (`rowVisits_labelled` from `routeRoot_labelled`), the letters of its input at positions whose codes combine
(`routeVisit_posCodeIn`), its selections kept with line port words (`rowVisits_keepsLines`) and the coordinates
covered (`hcover`) give the preservation of its supports (`routeVisit_suppAt_preserved`). -/
theorem routeFields_closedS (hA : TwistLaws (C.datum f conj) A act)
    (hT : TwistsLetters A (routeLifted C f conj s) laws)
    (hR : TwistsReaders A (routeLifted C f conj s) readers hreaders)
    (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹) (hf₀ : ∀ z ∈ C₀.complexData.entries, L.complexEmbedding (f z) = z)
    (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z) (φ : K' →+* L.K)
    (hφ : ∀ x, L.complexEmbedding (φ x) = e x) (H : TypedCouponsOf C s C₀) (hmal : IsMalTsev op)
    (hfam : ∀ m (F : (Fin m → Fin q) → L.K),
      F ∈ (twPlanarFamily (RecordCodeLegs.ofSlots (C.datum f conj) hq laws) A act).functions m →
        PreservesRelation op (fun a => F a ≠ 0))
    (hA1 : A 1 = 1) {dual : Fin (2 * names.length) → Fin (2 * names.length)}
    (hL : (routeLifted C f conj s).TotalLines M dual)
    {couponOutLM : Equiv.Perm V → Fin (routeSignatureM C₀ f conj).coupons → (C.datum f conj).Perms →
      TSel readers → TSel readers}
    (hco : ∀ ρ k g tu, couponOutLM ρ ((C₀.datum f conj).embedIdx k) g tu = couponOutL ρ k g tu)
    (hcover : ∀ (g : CExpr (C₀.datum f conj).signature) (ρ : Equiv.Perm V)
      {E : Σ u v, OExpr (C₀.datum f conj).signature u v} {qs : List ℕ}, CExpr.expandVars X ws g = some (E, qs) →
        ∀ j, j < SymPlGH.Evaluation.Odd.Record.Expr.arity E.2.2 →
          (j ∈ qs ∨ j ∈ wordCoords ws X wp g) ∨
            (routeLiftedU C f conj s C₀).FreeCoord laws (routeMat C₀ f conj) A ρ E.2.2 j)
    (hleaf : ∀ v, RowVisits code act inProgram outP ws AL HoutL carries island 𝓋 v → IsEvalLeaf carries island v.node →
      ∀ {E : Σ u v, OExpr (C₀.datum f conj).signature u v} {qs : List ℕ},
      CExpr.expandVars X ws v.node = some (E, qs) →
        (routeLiftedU C f conj s C₀).KeepsSelL readers hreaders couponOutL laws (routeMat C₀ f conj) A act E.2.2 ∧
          (∀ a ∈ E.1, ∀ l, M.isLine ((routeLiftedU C f conj s C₀).lo l a)) ∧
          ∀ a ∈ E.2.1, ∀ l, M.isLine ((routeLiftedU C f conj s C₀).lo l a))
    (v : RowVisit (C₀.datum f conj).signature (Equiv.Perm V) 𝒵 (fun z => (AL z).Sel) d)
    (hv : RowVisits code act inProgram outP ws AL HoutL carries island 𝓋 v) (col : Fin M.blocks) :
    PreservesRelation op (fun z => v.suppAt WL (routeLiftedU C f conj s C₀) readers hreaders (routeMat C₀ f conj) A act
      couponOutL hsize code hrd hrL X ws wp Asel O AL D col z) := by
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
  obtain ⟨E'', qs'', hE'', ℓv, hℓv, hcommv⟩ := rowVisits_labelled (routeLiftedU C f conj s C₀) (routeMat C₀ f conj) A
    act (RecordCodeLegs.ofSlots (C.datum f conj) hq laws) code hrd hrL op X ws wp Asel O AL D inProgram outP HoutL carries
    island houtP hwb 𝓋 hfitv h₀ v hv
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hE''.symm.trans hE'))
  obtain ⟨hletters, hposIn⟩ := routeVisit_posCodeIn (T := routeLiftedU C f conj s C₀) (laws := laws) (M := M)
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
  obtain ⟨hs, hlu, hlv⟩ := rowVisits_keepsLines (T := routeLiftedU C f conj s C₀) (readers := readers)
    (hreaders := hreaders) (mat := routeMat C₀ f conj) (A := A) (act := act) (couponOutL := couponOutL) (code := code)
    (X := X) (ws := ws) (inProgram := inProgram) (outP := outP) (AL := AL) (HoutL := HoutL) (carries := carries) (island := island)
    (v₀ := 𝓋) (couponLetters := couponLetters) (hA := hA) (hT := hT) (hR := hR) hleaf v hv hE'
  exact routeVisit_suppAt_preserved C f conj s laws (RecordCodeLegs.ofSlots (C.datum f conj) hq laws) C₀ laws₀ A act
    readers hreaders code hrL (routeLoopCaps C C₀ f conj s laws A mate hA1 hf₀ hf) WL hsize hA hT hR mate hf₀ hf φ hφ H
    hrd hmal hfam EvenDatumCore.dualAt_dualAt hL X ws wp Asel O AL D hD hco
    couponLetters v hE' (hcover v.node v.ρ hE') ℓv hℓv hcommv hpos hletters hs hlu hlv hq rfl hposIn col

include hpos hcount hτ hinP houtP hDt hdec couponLetters hQc hQt hQ1 hact1 hwb hout hcoup hnat hunt hQ₀ hden₀ hfit₀
  hℓ₀ htv hrail hcover₀ hD hΦall hτΦ closed in
/-- **The output classes of the nodes of the walk of the route at the reached columns are preserved** (Lemma 14.36, the
field `closedO` of the fold), for the visible classes of the reached pairs: at every node reached from the root, the
letters of its output selection at positions whose codes combine (`routeVisit_posCodeOut`) and the lines of its output
word (`rowVisits_keepsLines`) give the preservation of its output classes (`routeVisit_outCls_preserved`). -/
theorem routeFields_closedO (hA : TwistLaws (C.datum f conj) A act)
    (hT : TwistsLetters A (routeLifted C f conj s) laws)
    (hR : TwistsReaders A (routeLifted C f conj s) readers hreaders)
    (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹) (hA1 : A 1 = 1)
    (hf₀ : ∀ z ∈ C₀.complexData.entries, L.complexEmbedding (f z) = z)
    (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z) (φ : K' →+* L.K)
    (hφ : ∀ x, L.complexEmbedding (φ x) = e x) (H : TypedCouponsOf C s C₀) (hmal : IsMalTsev op)
    (hfam : ∀ m (F : (Fin m → Fin q) → L.K),
      F ∈ (twPlanarFamily (RecordCodeLegs.ofSlots (C.datum f conj) hq laws) A act).functions m →
        PreservesRelation op (fun a => F a ≠ 0))
    {dual : Fin (2 * names.length) → Fin (2 * names.length)} (hL : (routeLifted C f conj s).TotalLines M dual)
    (hleaf : ∀ v, RowVisits code act inProgram outP ws AL HoutL carries island 𝓋 v → IsEvalLeaf carries island v.node →
      ∀ {E : Σ u v, OExpr (C₀.datum f conj).signature u v} {qs : List ℕ},
      CExpr.expandVars X ws v.node = some (E, qs) →
        (routeLiftedU C f conj s C₀).KeepsSelL readers hreaders couponOutL laws (routeMat C₀ f conj) A act E.2.2 ∧
          (∀ a ∈ E.1, ∀ l, M.isLine ((routeLiftedU C f conj s C₀).lo l a)) ∧
          ∀ a ∈ E.2.1, ∀ l, M.isLine ((routeLiftedU C f conj s C₀).lo l a))
    (v : RowVisit (C₀.datum f conj).signature (Equiv.Perm V) 𝒵 (fun z => (AL z).Sel) d)
    (hv : RowVisits code act inProgram outP ws AL HoutL carries island 𝓋 v) (col : Fin M.blocks)
    (Kc : Fin ((routeLoopCaps C C₀ f conj s laws A mate hA1 hf₀ hf).visibleReached readers hreaders M hA hT
      hL).classes) :
    PreservesRelation op (v.outCls (routeLiftedU C f conj s C₀) readers hreaders code act inProgram outP ws AL HoutL
      ((routeLoopCaps C C₀ f conj s laws A mate hA1 hf₀ hf).visibleReached readers hreaders M hA hT hL) D col Kc) := by
  have hroot : ∃ E qs, CExpr.expandVars X ws c = some (E, qs) := ⟨_, _, hE⟩
  obtain ⟨E, qs, hE'⟩ := expands_of_rowVisits code act inProgram outP ws AL HoutL carries island X 𝓋 hroot v hv
  obtain ⟨hletO, hposOut⟩ := routeVisit_posCodeOut (T := routeLiftedU C f conj s C₀) (laws := laws) (M := M)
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
  obtain ⟨-, -, hlv⟩ := rowVisits_keepsLines (T := routeLiftedU C f conj s C₀) (readers := readers)
    (hreaders := hreaders) (mat := routeMat C₀ f conj) (A := A) (act := act) (couponOutL := couponOutL) (code := code)
    (X := X) (ws := ws) (inProgram := inProgram) (outP := outP) (AL := AL) (HoutL := HoutL) (carries := carries) (island := island)
    (v₀ := 𝓋) (couponLetters := couponLetters) (hA := hA) (hT := hT) (hR := hR) hleaf v hv hE'
  exact routeVisit_outCls_preserved C f conj s laws (RecordCodeLegs.ofSlots (C.datum f conj) hq laws) C₀ A act readers
    hreaders code hA hT mate hA1 hf₀ hf φ hφ H hrd hmal hfam hq rfl hL inProgram outP ws AL HoutL D hD v (houtP v.node hE')
    hpos hletO (isLine_of_mem_word (C₀.datum f conj) (routeLiftedU C f conj s C₀) E.2.1 (fun l a ha => hlv a ha l) _)
    hposOut col Kc

set_option hygiene false in
/-- The visible classes of the reached pairs of the route. -/
local notation "𝒱" => (routeLoopCaps C C₀ f conj s laws A mate hA1 hf₀ hf).visibleReached readers hreaders M hA hT hL

include laws₀ hpos hcount hτ hinP houtP hDt hdec couponLetters hQc hQt hQ1 hact1 hwb hout hcoup hnat hunt hQ₀ hden₀
  hfit₀ hℓ₀ htv hrail hcover₀ hD hΦall hτΦ closed hcQ htQ in
/-- **The identities at compositions and tensor products at the nodes of the walk of the route**
(Lemma 14.36; the fields
`comp`, `compO`, `tens` and `tensO` of the fold): at every node reached from the root, the support of a composite off
the island cores and the occurrences read at their outputs is that of its arms, the second on the output of the first,
its output class that of its second arm; the support of a tensor product is the union over the output classes of its
right arm of the supports of the right arm at the column and of the left arm at the representative, its output class the
same union of the output classes of the left arm (`rowVisits_comp_supp`, `rowVisits_comp_outCls`,
`rowVisits_tensor_supp`, `rowVisits_tensor_outCls`), with the visible classes of the reached pairs of the route
(`LoopCaps.visibleReached`): every reached pair has a class, the representatives are reached, and the supports are
constant on the classes, the visible classes re-numbered, through the mirrors of the route
(`RowVisit.supp_congr_class`). -/
theorem routeFields_kindO (hA : TwistLaws (C.datum f conj) A act)
    (hT : TwistsLetters A (routeLifted C f conj s) laws)
    (hR : TwistsReaders A (routeLifted C f conj s) readers hreaders)
    (hS : (routeLiftedU C f conj s C₀).ActsOnSorts readers hreaders act)
    (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹) (hA1 : A 1 = 1)
    (hf₀ : ∀ z ∈ C₀.complexData.entries, L.complexEmbedding (f z) = z)
    (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
    {dual : Fin (2 * names.length) → Fin (2 * names.length)} (hL : (routeLifted C f conj s).TotalLines M dual)
    {couponOutLM : Equiv.Perm V → Fin (routeSignatureM C₀ f conj).coupons → (C.datum f conj).Perms →
      TSel readers → TSel readers}
    (hco : ∀ ρ k g tu, couponOutLM ρ ((C₀.datum f conj).embedIdx k) g tu = couponOutL ρ k g tu)
    (hleaf : ∀ v, RowVisits code act inProgram outP ws AL HoutL carries island 𝓋 v → IsEvalLeaf carries island v.node →
      ∀ {E : Σ u v, OExpr (C₀.datum f conj).signature u v} {qs : List ℕ},
      CExpr.expandVars X ws v.node = some (E, qs) →
        (routeLiftedU C f conj s C₀).KeepsSelL readers hreaders couponOutL laws (routeMat C₀ f conj) A act E.2.2 ∧
          (∀ a ∈ E.1, ∀ l, M.isLine ((routeLiftedU C f conj s C₀).lo l a)) ∧
          ∀ a ∈ E.2.1, ∀ l, M.isLine ((routeLiftedU C f conj s C₀).lo l a)) :
    (∀ v g h, RowVisits code act inProgram outP ws AL HoutL carries island 𝓋 v → v.node = .comp g h →
      (island (.comp g h) || occReadNode carries g h) = false → ∀ col z,
        v.suppAt WL (routeLiftedU C f conj s C₀) readers hreaders (routeMat C₀ f conj) A act couponOutL hsize code hrd
            hrL X ws wp Asel O AL D col z ↔
          D z ∧ (v.compL AL g).suppAt WL (routeLiftedU C f conj s C₀) readers hreaders (routeMat C₀ f conj) A act
              couponOutL hsize code hrd hrL X ws wp Asel O AL D col z ∧
            (v.compR code act inProgram outP ws AL HoutL g h).suppAt WL (routeLiftedU C f conj s C₀) readers hreaders
              (routeMat C₀ f conj) A act couponOutL hsize code hrd hrL X ws wp Asel O AL D col z) ∧
    (∀ v g h, RowVisits code act inProgram outP ws AL HoutL carries island 𝓋 v → v.node = .comp g h → ∀ col Kc z,
      v.outCls (routeLiftedU C f conj s C₀) readers hreaders code act inProgram outP ws AL HoutL 𝒱 D col Kc z ↔
        D z ∧ (v.compR code act inProgram outP ws AL HoutL g h).outCls (routeLiftedU C f conj s C₀) readers hreaders code act
          inProgram outP ws AL HoutL 𝒱 D col Kc z) ∧
    (∀ v g h, RowVisits code act inProgram outP ws AL HoutL carries island 𝓋 v → v.node = .tensor g h → ∀ col z,
      v.suppAt WL (routeLiftedU C f conj s C₀) readers hreaders (routeMat C₀ f conj) A act couponOutL hsize code hrd hrL
          X ws wp Asel O AL D col z ↔
        D z ∧ ∃ Kc, (v.tensorR ws AL g h).outCls (routeLiftedU C f conj s C₀) readers hreaders code act inProgram outP ws AL
            HoutL 𝒱 D col Kc z ∧
          (v.tensorR ws AL g h).suppAt WL (routeLiftedU C f conj s C₀) readers hreaders (routeMat C₀ f conj) A act
            couponOutL hsize code hrd hrL X ws wp Asel O AL D col z ∧
          (v.tensorL code act inProgram outP ws AL g h).suppAt WL (routeLiftedU C f conj s C₀) readers hreaders
            (routeMat C₀ f conj) A act couponOutL hsize code hrd hrL X ws wp Asel O AL D ((𝒱).rep Kc).2 z) ∧
    (∀ v g h, RowVisits code act inProgram outP ws AL HoutL carries island 𝓋 v → v.node = .tensor g h → ∀ col Kc z,
      v.outCls (routeLiftedU C f conj s C₀) readers hreaders code act inProgram outP ws AL HoutL 𝒱 D col Kc z ↔
        D z ∧ ∃ Kc', (v.tensorR ws AL g h).outCls (routeLiftedU C f conj s C₀) readers hreaders code act inProgram outP ws
            AL HoutL 𝒱 D col Kc' z ∧
          (v.tensorL code act inProgram outP ws AL g h).outCls (routeLiftedU C f conj s C₀) readers hreaders code act inProgram outP
            ws AL HoutL 𝒱 D ((𝒱).rep Kc').2 Kc z) := by
  have hroot : ∃ E qs, CExpr.expandVars X ws c = some (E, qs) := ⟨_, _, hE⟩
  have htop := leafTop_eq_one (T := routeLiftedU C f conj s C₀) (readers := readers) (act := act) (X := X) (ws := ws)
    (laws := laws) (mat := routeMat C₀ f conj) (A := A) hact1 hnat
  have hKL : ∀ v, RowVisits code act inProgram outP ws AL HoutL carries island 𝓋 v →
      ∀ {E : Σ u v, OExpr (C₀.datum f conj).signature u v} {qs : List ℕ}, CExpr.expandVars X ws v.node = some (E, qs) →
        (routeLiftedU C f conj s C₀).KeepsSelL readers hreaders couponOutL laws (routeMat C₀ f conj) A act E.2.2 ∧
          (∀ a ∈ E.1, ∀ l, M.isLine ((routeLiftedU C f conj s C₀).lo l a)) ∧
          ∀ a ∈ E.2.1, ∀ l, M.isLine ((routeLiftedU C f conj s C₀).lo l a) :=
    fun v hv _ _ hE' => rowVisits_keepsLines (T := routeLiftedU C f conj s C₀) (readers := readers)
      (hreaders := hreaders) (mat := routeMat C₀ f conj) (A := A) (act := act) (couponOutL := couponOutL)
      (code := code) (X := X) (ws := ws) (inProgram := inProgram) (outP := outP) (AL := AL) (HoutL := HoutL) (carries := carries)
      (island := island) (v₀ := 𝓋) (couponLetters := couponLetters) (hA := hA) (hT := hT) (hR := hR) hleaf v hv hE'
  have hletv : ∀ v, RowVisits code act inProgram outP ws AL HoutL carries island 𝓋 v → ∀ z, D z →
      ∀ {E : Σ u v, OExpr (C₀.datum f conj).signature u v} {qs : List ℕ}, CExpr.expandVars X ws v.node = some (E, qs) →
        TSel.letters (v.outSel readers code act inProgram outP ws AL HoutL z) = E.2.1 :=
    fun v hv z hz _ _ hE' => (routeVisit_posCodeOut (T := routeLiftedU C f conj s C₀) (laws := laws) (M := M)
      (mat := routeMat C₀ f conj) (A := A) (act := act) (hreaders := hreaders) (hpos := hpos) (hcount := hcount)
      (hq := hq) (code := code) (hr := hrd) (hrL := hrL) (hτ := hτ) (X := X) (ws := ws) (wp := wp) (Asel := Asel)
      (inProgram := inProgram) (outP := outP) (hinP := hinP) (houtP := houtP) (hE := hE) (Φ := Φ) (π := π) (hτπ := hτπ)
      (hπ := hπ) (G := G) (hΦ := hΦ) (words := words) (hΦall := hΦall) (hτΦ := hτΦ) (hop := hop) (closed := closed)
      (dflt := dflt) (D := D) (hD := hD) (hDt := hDt) (cz := cz) (hdec := hdec) (AL := AL) (HoutL := HoutL)
      (couponOutL := couponOutL) (couponLetters := couponLetters) (O := O) (Qo := Qo) (Q := Q) (hQc := hQc)
      (hQt := hQt) (hQ1 := fun z hz ρ g y off σ h => hQ1 z hz ρ g y off _ σ h) (hact1 := hact1) (hwb := hwb)
      (hout := hout) (hcoup := hcoup) (hnat := hnat) (hunt := hunt) (off₀ := off₀) (σ₀ := σ₀) (hQ₀ := hQ₀)
      (hden₀ := hden₀) (hfit₀ := hfit₀) (ℓ₀ := ℓ₀) (hℓ₀ := hℓ₀) (sv := sv) (Wm := Wm) (lit := lit)
      (refOK := refOK) (htv := htv) (hrail := hrail)
      (hcover := hcover₀) (carries := carries) (island := island) (S' := routeSignatureM C₀ f conj) hv hE').1 z hz
  have hvis : ∀ l c', (routeLiftedU C f conj s C₀).Reached M l c' → ((𝒱).classOf l c').isSome :=
    fun _ _ hc => LoopCaps.visibleReached_classOf_isSome (routeLoopCaps C C₀ f conj s laws A mate hA1 hf₀ hf) readers
      hreaders M hA hT hL hc
  have hrep : ∀ l c' Kc, (routeLiftedU C f conj s C₀).Reached M l c' → (𝒱).classOf l c' = some Kc →
      (routeLiftedU C f conj s C₀).Reached M ((𝒱).rep Kc).1 ((𝒱).rep Kc).2 :=
    fun _ _ Kc _ _ => LoopCaps.visibleReached_rep_reached (routeLoopCaps C C₀ f conj s laws A mate hA1 hf₀ hf) readers
      hreaders M hA hT hL Kc
  have hU3v : ∀ v, RowVisits code act inProgram outP ws AL HoutL carries island 𝓋 v → ∀ z, D z →
      ∀ (c₁ c₂ : Fin M.blocks) (Kc : Fin (𝒱).classes), (𝒱).classOf v.ρ c₁ = some Kc → (𝒱).classOf v.ρ c₂ = some Kc →
        (v.supp WL (routeLiftedU C f conj s C₀) readers hreaders (routeMat C₀ f conj) A act couponOutL hsize code hrd
            hrL X ws wp Asel O AL D c₁ z ↔
          v.supp WL (routeLiftedU C f conj s C₀) readers hreaders (routeMat C₀ f conj) A act couponOutL hsize code hrd
            hrL X ws wp Asel O AL D c₂ z) := by
    intro v hv z _ c₁ c₂ Kc h₁ h₂
    have hp : ∀ c', (𝒱).classOf v.ρ c' = some Kc → (routeLiftedU C f conj s C₀).Reached M v.ρ c' := by
      intro c' h
      by_contra hn
      have h0 : (𝒱).classOf v.ρ c' = none := WordClasses.restrict_classOf_of_not _ _ hn
      rw [h0] at h
      exact absurd h (by simp)
    obtain ⟨K₀, hK₀⟩ := WordClasses.exists_restrict_classOf_iff _ _ Kc
    have hcl := ((hK₀ (hp c₁ h₁)).mp h₁).trans ((hK₀ (hp c₂ h₂)).mp h₂).symm
    obtain ⟨E, qs, hE'⟩ := expands_of_rowVisits code act inProgram outP ws AL HoutL carries island X 𝓋 hroot v hv
    obtain ⟨hs, hlu, hlv⟩ := hKL v hv hE'
    exact RowVisit.supp_congr_class (W := WL) (T := routeLiftedU C f conj s C₀) (readers := readers)
      (hreaders := hreaders) (mat := routeMat C₀ f conj) (A := A) (act := act) (couponOutL := couponOutL)
      (hsize := hsize) (code := code) (hr := hrd) (hrL := hrL) (X := X) (ws := ws) (wp := wp) (Asel := Asel) (O := O)
      (AL := AL) (D := D) (v := v) hA hT hR (C₀.datum f conj).embedIdx (C₀.datum f conj).input_embedIdx
      (C₀.datum f conj).output_embedIdx (C₀.datum f conj).signatureMat_embedIdx hco
      (routeLoopCaps C C₀ f conj s laws A mate hA1 hf₀ hf) hL (routeMirrors C f conj s C₀ laws₀)
      EvenDatumCore.dualAt_dualAt (fun _ _ _ => routeMirrors_good C f conj s C₀ laws₀ _) hE' hs hlu hlv z hcl
  have hQv := rowVisits_Q (routeLiftedU C f conj s C₀) readers hreaders act code ws AL D inProgram outP HoutL carries island 𝓋
    Q hQc hQt hQ1 hact1 hQ₀
  refine ⟨fun v g h hv hn hi col z => ?_, fun v g h hv hn col Kc z => ?_, fun v g h hv hn col z => ?_,
    fun v g h hv hn col Kc z => ?_⟩
  · exact rowVisits_comp_supp (W := WL) (T := routeLiftedU C f conj s C₀) (readers := readers) (hreaders := hreaders)
      (mat := routeMat C₀ f conj) (A := A) (act := act) (couponOutL := couponOutL) (hsize := hsize) (code := code)
      (hr := hrd) (hrL := hrL) (X := X) (ws := ws) (wp := wp) (Asel := Asel) (O := O) (AL := AL) (D := D) (inProgram := inProgram)
      (outP := outP) (HoutL := HoutL) (carries := carries) (island := island) (v₀ := 𝓋)
      (couponLetters := couponLetters) (hinP := hinP) (houtP := houtP) (htop := htop) (hwb := hwb) (Q := Q)
      (hQc := hQc) (hQt := hQt) (hQ1 := hQ1) (hact1 := hact1) (hQ₀ := hQ₀) (Qo := Qo) (hout := hout)
      (hfit₀ := hfit₀) (hA := hA) (hT := hT) (hR := hR) (hroot := hroot) (hKL := hKL) v g h hv hn hi col z
  · exact rowVisits_comp_outCls (T := routeLiftedU C f conj s C₀) (readers := readers) (hreaders := hreaders)
      (act := act) (code := code) (X := X) (ws := ws) (AL := AL) (D := D) (inProgram := inProgram) (outP := outP) (HoutL := HoutL)
      (carries := carries) (island := island) (v₀ := 𝓋) (hinP := hinP) (houtP := houtP) (hroot := hroot)
      (hcR := fun v hv g h hn z hz => hcQ z hz v.ρ g h (v.y z) v.off (v.σ z) (hn ▸ hQv v hv z hz))
      (VC := 𝒱) v g h hv hn col Kc z
  · exact rowVisits_tensor_supp (W := WL) (T := routeLiftedU C f conj s C₀) (readers := readers)
      (hreaders := hreaders) (mat := routeMat C₀ f conj) (A := A) (act := act) (couponOutL := couponOutL)
      (hsize := hsize) (code := code) (hr := hrd) (hrL := hrL) (X := X) (ws := ws) (wp := wp) (Asel := Asel) (O := O)
      (AL := AL) (D := D) (inProgram := inProgram) (outP := outP) (HoutL := HoutL) (carries := carries) (island := island)
      (v₀ := 𝓋) (couponLetters := couponLetters) (hinP := hinP) (houtP := houtP) (htop := htop) (hwb := hwb) (Q := Q)
      (hQc := hQc) (hQt := hQt) (hQ1 := hQ1) (hact1 := hact1) (hQ₀ := hQ₀) (Qo := Qo) (hout := hout)
      (hfit₀ := hfit₀) (hA := hA) (hT := hT) (hR := hR) (hroot := hroot) (hKL := hKL) (hletv := hletv) (hS := hS)
      (VC := 𝒱) (hU3v := hU3v) (hvis := hvis) (hrep := hrep) v g h hv hn col z
  · exact rowVisits_tensor_outCls (T := routeLiftedU C f conj s C₀) (readers := readers) (hreaders := hreaders)
      (mat := routeMat C₀ f conj) (A := A) (act := act) (couponOutL := couponOutL)
      (code := code) (X := X) (ws := ws) (AL := AL) (D := D) (inProgram := inProgram) (outP := outP) (HoutL := HoutL)
      (carries := carries) (island := island) (v₀ := 𝓋) (houtP := houtP)
      (hTv := fun v hv g h hn z hz => htQ z hz v.ρ g h (v.y z) v.off (v.σ z) (hn ▸ hQv v hv z hz))
      (hroot := hroot) (hKL := hKL) (hletv := hletv) (VC := 𝒱) (hvis := hvis) (hrep := hrep) v g h hv hn col Kc z

include hpos hcount hτ hinP houtP hDt hdec couponLetters hQc hQt hQ1 hact1 hwb hout hcoup hnat hunt hQ₀ hden₀ hfit₀
  hℓ₀ htv hrail hcover₀ hD hΦall hτΦ closed in
/-- **The support and the output classes of a leaf of kind F of the walk of the route are tables of its legs**
(Lemma 14.36): at an occurrence, a reader, a layer of readers or an occurrence read at its output reached from
the root, with at most `By` variables and an input of at most `Kd` letters, the support at a reached column is the
table of its row (`leafSb`) and the output classes are the table of its output (`leafOb`) at its `By + Kd` legs
(`RowVisit.suppAt_leaf_iff`, `RowVisit.outCls_leaf_iff`): it has no word nodes (`noWords_of_leafF`), its consistent
labelling agreeing with its codes is unique (`LiftedLetters.eq_of_cons_of_agrees`, the coordinates covered) and its
output selection is its output at that labelling (`RowVisit.outOL_moved_spec`). -/
theorem routeFields_leafF
    (hcover : ∀ (g : CExpr (C₀.datum f conj).signature) (ρ : Equiv.Perm V)
      {E : Σ u v, OExpr (C₀.datum f conj).signature u v} {qs : List ℕ}, CExpr.expandVars X ws g = some (E, qs) →
        ∀ j, j < SymPlGH.Evaluation.Odd.Record.Expr.arity E.2.2 →
          (j ∈ qs ∨ j ∈ wordCoords ws X wp g) ∨
            (routeLiftedU C f conj s C₀).FreeCoord laws (routeMat C₀ f conj) A ρ E.2.2 j)
    (VC : WordClasses (routeLiftedU C f conj s C₀) M)
    (v : RowVisit (C₀.datum f conj).signature (Equiv.Perm V) 𝒵 (fun z => (AL z).Sel) d)
    (hv : RowVisits code act inProgram outP ws AL HoutL carries island 𝓋 v)
    (hF : (∃ k, v.node = .occ k) ∨ IsReaderBlock carries island v.node) {rV : ℕ} (hd : d ≤ rV)
    (hs : Fintype.card (Σ a : Fin (C₀.datum f conj).letters, Fin (readers a)) ≤ rV) (By Kd : ℕ) (dl : Fin rV)
    (hBy : nVars v.node ≤ By) (hKd : inLen ws v.node ≤ Kd) :
    ∃ (E : Σ u v, OExpr (C₀.datum f conj).signature u v) (qs : List ℕ), CExpr.expandVars X ws v.node = some (E, qs) ∧
      (∀ col z, v.suppAt WL (routeLiftedU C f conj s C₀) readers hreaders (routeMat C₀ f conj) A act couponOutL hsize
          code hrd hrL X ws wp Asel O AL D col z ↔
        D z ∧ leafSb WL (routeLiftedU C f conj s C₀) readers hreaders (routeMat C₀ f conj) A act couponOutL hsize code
          hrL X ws wp By v.ρ v.node (nVars v.node) (inLen ws v.node)
          (List.ofFn fun j : Fin (By + Kd) => legValue By rV hd hs dl (v.y z) (((AL z).den (v.σ z)).take Kd) j) col =
            true) ∧
      ∀ col Kc z, v.outCls (routeLiftedU C f conj s C₀) readers hreaders code act inProgram outP ws AL HoutL VC D col Kc z ↔
        D z ∧ leafOb (routeLiftedU C f conj s C₀) readers hreaders (routeMat C₀ f conj) A act couponOutL code hrL outP
          VC By v.ρ v.node E qs (nVars v.node) (inLen ws v.node)
          (List.ofFn fun j : Fin (By + Kd) => legValue By rV hd hs dl (v.y z) (((AL z).den (v.σ z)).take Kd) j) col
            Kc = true := by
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
  obtain ⟨hnil, hwc⟩ := noWords_of_leafF hrd Asel ws X wp hF
  obtain ⟨vb, hvb, hyv⟩ := RowVisits.y_eq hv (fun z => by
    show (List.ofFn (cz z)).length ≤ nVars c
    rw [List.length_ofFn]
    exact (CExpr.length_varKinds X ws c hE).ge)
  have hnV : ∀ z, (v.y z).length = nVars v.node := by
    intro z
    have h₁ : nVars c = ps.length := CExpr.length_varKinds X ws c hE
    have h₂ : vb + nVars v.node ≤ nVars c := hvb
    rw [hyv z, List.length_take, List.length_drop]
    show min (nVars v.node) ((List.ofFn (cz z)).length - vb) = nVars v.node
    rw [List.length_ofFn]
    omega
  have hm : ∀ z, D z → ((AL z).den (v.σ z)).length = inLen ws v.node := by
    intro z hz
    have h := congrArg List.length (hletters z hz)
    simp only [TSel.letters, List.length_map] at h
    rw [h, inLen_spec X ws v.node hE']
  have htop := leafTop_eq_one (T := routeLiftedU C f conj s C₀) (readers := readers) (act := act) (X := X) (ws := ws)
    (laws := laws) (mat := routeMat C₀ f conj) (A := A) hact1 hnat
  refine ⟨E, qs, hE', fun col z => ?_, fun col Kc z => ?_⟩
  · exact RowVisit.suppAt_leaf_iff (W := WL) (T := routeLiftedU C f conj s C₀) (readers := readers)
      (hreaders := hreaders) (mat := routeMat C₀ f conj) (A := A) (act := act) (couponOutL := couponOutL)
      (hsize := hsize) (code := code) (hr := hrd) (hrL := hrL) (X := X) (ws := ws) (wp := wp) (Asel := Asel) (O := O)
      (AL := AL) (D := D) (hd := hd) (hs := hs) (By := By) (v := v) (By + Kd) Kd dl (fun z => hnil (O z) v.off)
      (fun z _ => (hnV z).le.trans hBy) (Nat.le_add_right By Kd) (nVars v.node) (inLen ws v.node) (fun z _ => hnV z)
      hm hKd (by omega) col z
  · refine RowVisit.outCls_leaf_iff (T := routeLiftedU C f conj s C₀) (readers := readers) (hreaders := hreaders)
      (mat := routeMat C₀ f conj) (A := A) (act := act) (couponOutL := couponOutL) (code := code) (hrL := hrL)
      (inProgram := inProgram) (outP := outP) (ws := ws) (AL := AL) (HoutL := HoutL) (VC := VC) (D := D) (hd := hd) (hs := hs)
      (By := By) (v := v) (By + Kd) Kd dl E qs ℓv (fun z hz => ⟨(hℓv z hz).1, (hℓv z hz).2.1⟩)
      (fun z hz ℓ' hc hag => ?_) (fun z hz => ?_) (fun z _ => (hnV z).le.trans hBy) (Nat.le_add_right By Kd)
      (nVars v.node) (inLen ws v.node) (fun z _ => hnV z) hm hKd (by omega) col Kc z
    · refine (LiftedLetters.eq_of_cons_of_agrees (routeLiftedU C f conj s C₀) code hrL v.ρ E.2.2 qs
        (wordCoords ws X wp v.node) (hcover v.node v.ρ hE') (ℓv z) ℓ' (v.y z) (oracleTurns hrd Asel (O z) v.node v.off)
        (hℓv z hz).1 hc (hℓv z hz).2.1 hag (hℓv z hz).2.2 ?_).symm
      rw [hwc, hnil]
      exact List.Forall₂.nil
    · exact RowVisit.outOL_moved_spec (T := routeLiftedU C f conj s C₀) (readers := readers) (hreaders := hreaders)
        (mat := routeMat C₀ f conj) (A := A) (act := act) (couponOutL := couponOutL) (code := code) (hr := hrd)
        (hrL := hrL) (X := X) (ws := ws) (wp := wp) (Asel := Asel) (O := O) (AL := AL) (D := D) (inProgram := inProgram)
        (outP := outP) (HoutL := HoutL) (carries := carries) (island := island) (v₀ := 𝓋)
        (couponLetters := couponLetters) (hinP := hinP) (houtP := houtP) (htop := htop) (hwb := hwb) (Q := Q)
        (hQc := hQc) (hQt := hQt) (hQ1 := hQ1) (hact1 := hact1) (hQ₀ := hQ₀) (Qo := Qo) (hout := hout)
        (hfit₀ := hfit₀) hv z hz hE' (ℓv z) (hℓv z hz).1 (hℓv z hz).2.1 (hℓv z hz).2.2 ((AL z).den (v.σ z))
        (by rw [(AL z).den_move, LiftedLetters.moveSel_one]) (hletters z hz)

include hpos hcount hτ hinP houtP hDt hdec couponLetters hQc hQt hQ1 hact1 hwb hout hcoup hnat hunt hQ₀ hden₀ hfit₀
  hℓ₀ htv hrail hcover₀ hD hΦall hτΦ closed in
/-- **The support and the output classes of an identity of the walk of the route** (Lemma 14.36), for the visible
classes of the reached pairs: at a reached column its support is the union over the classes of the tuples at which
its selected input word carries the column into the class, and its output class is that class
(`RowVisit.suppAt_identity_iff`, `RowVisit.outCls_identity_iff`). It has no variable (`RowVisits.y_eq`), its only
label is `1` with the turns of the oracle (`rowVisits_labelled`), its input has the letters of its word
(`routeVisit_posCodeIn`) of line letters (`rowVisits_keepsLines`), the blocks reached from a reached column by its input
word are reached (`LiftedLetters.Reached.append`) and so have classes (`LoopCaps.visibleReached_classOf_isSome`), and
its output is its input (`RowVisit.outOL_moved_spec`). -/
theorem routeFields_identity (hA : TwistLaws (C.datum f conj) A act)
    (hT : TwistsLetters A (routeLifted C f conj s) laws)
    (hR : TwistsReaders A (routeLifted C f conj s) readers hreaders)
    (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹) (hA1 : A 1 = 1)
    (hf₀ : ∀ z ∈ C₀.complexData.entries, L.complexEmbedding (f z) = z)
    (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
    {dual : Fin (2 * names.length) → Fin (2 * names.length)} (hL : (routeLifted C f conj s).TotalLines M dual)
    (hleaf : ∀ v, RowVisits code act inProgram outP ws AL HoutL carries island 𝓋 v → IsEvalLeaf carries island v.node →
      ∀ {E : Σ u v, OExpr (C₀.datum f conj).signature u v} {qs : List ℕ},
      CExpr.expandVars X ws v.node = some (E, qs) →
        (routeLiftedU C f conj s C₀).KeepsSelL readers hreaders couponOutL laws (routeMat C₀ f conj) A act E.2.2 ∧
          (∀ a ∈ E.1, ∀ l, M.isLine ((routeLiftedU C f conj s C₀).lo l a)) ∧
          ∀ a ∈ E.2.1, ∀ l, M.isLine ((routeLiftedU C f conj s C₀).lo l a))
    (v : RowVisit (C₀.datum f conj).signature (Equiv.Perm V) 𝒵 (fun z => (AL z).Sel) d)
    (hv : RowVisits code act inProgram outP ws AL HoutL carries island 𝓋 v) {w : ℕ × Bool}
    (hn : v.node = .identity w) :
    (∀ col z, v.suppAt WL (routeLiftedU C f conj s C₀) readers hreaders (routeMat C₀ f conj) A act couponOutL hsize
        code hrd hrL X ws wp Asel O AL D col z ↔
      D z ∧ ∃ K : Fin (𝒱).classes, (routeLiftedU C f conj s C₀).Reached M v.ρ col ∧ D z ∧
        (M.leftOf ((routeLiftedU C f conj s C₀).selWord readers hreaders ((AL z).den (v.σ z))
          (leftLift (routeLiftedU C f conj s C₀).σ ((portWordAt ws w).map X.letterOf) v.ρ)) col).bind
            ((𝒱).classOf (leftLift (routeLiftedU C f conj s C₀).σ ((portWordAt ws w).map X.letterOf) v.ρ)) =
          some K) ∧
    ∀ col (K : Fin (𝒱).classes) z, v.outCls (routeLiftedU C f conj s C₀) readers hreaders code act inProgram outP ws AL
        HoutL 𝒱 D col K z ↔
      (routeLiftedU C f conj s C₀).Reached M v.ρ col ∧ D z ∧
        (M.leftOf ((routeLiftedU C f conj s C₀).selWord readers hreaders ((AL z).den (v.σ z))
          (leftLift (routeLiftedU C f conj s C₀).σ ((portWordAt ws w).map X.letterOf) v.ρ)) col).bind
            ((𝒱).classOf (leftLift (routeLiftedU C f conj s C₀).σ ((portWordAt ws w).map X.letterOf) v.ρ)) =
          some K := by
  have hroot : ∃ E qs, CExpr.expandVars X ws c = some (E, qs) := ⟨_, _, hE⟩
  have hE' : CExpr.expandVars X ws v.node = some (⟨_, _, SymPlGH.Evaluation.Odd.Record.Expr.id
      ((portWordAt ws w).map X.letterOf)⟩, []) := by
    rw [hn]
    rfl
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
  obtain ⟨-, hlu, -⟩ := rowVisits_keepsLines (T := routeLiftedU C f conj s C₀) (readers := readers)
    (hreaders := hreaders) (mat := routeMat C₀ f conj) (A := A) (act := act) (couponOutL := couponOutL) (code := code)
    (X := X) (ws := ws) (inProgram := inProgram) (outP := outP) (AL := AL) (HoutL := HoutL) (carries := carries) (island := island)
    (v₀ := 𝓋) (couponLetters := couponLetters) (hA := hA) (hT := hT) (hR := hR) hleaf v hv hE'
  obtain ⟨vb, -, hyv⟩ := RowVisits.y_eq hv (fun z => by
    show (List.ofFn (cz z)).length ≤ nVars c
    rw [List.length_ofFn]
    exact (CExpr.length_varKinds X ws c hE).ge)
  have hy : ∀ z, D z → v.y z = [] := by
    intro z _
    have h₃ : nVars v.node = 0 := by rw [hn]; rfl
    rw [hyv z, h₃, List.take_zero]
  have hτv : ∀ z, D z → Agrees code hrL (SymPlGH.Evaluation.Odd.Record.Expr.id (S := (C₀.datum f conj).signature)
      ((portWordAt ws w).map X.letterOf)) (1 : (C.datum f conj).Perms) (wordCoords ws X wp (.identity w))
      (oracleTurns hrd Asel (O z) v.node v.off) := by
    intro z hz
    have hc : ℓv z = 1 := (hℓv z hz).1
    have h := (hℓv z hz).2.2
    rw [hc, hn] at h
    rw [hn]
    exact h
  have hl : ∀ z, D z → ∀ x ∈ (routeLiftedU C f conj s C₀).selWord readers hreaders ((AL z).den (v.σ z))
      (leftLift (routeLiftedU C f conj s C₀).σ ((portWordAt ws w).map X.letterOf) v.ρ), M.isLine x.1 :=
    fun z hz => LiftedLetters.isLine_of_mem_selWord (routeLiftedU C f conj s C₀) readers hreaders
      ((AL z).den (v.σ z)) (fun a ha l => hlu a (by rw [← hletters z hz]; exact ha) l) _
  have hcls : ∀ z, D z → ∀ c', (routeLiftedU C f conj s C₀).Reached M v.ρ c' → ∀ b,
      M.leftOf ((routeLiftedU C f conj s C₀).selWord readers hreaders ((AL z).den (v.σ z))
        (leftLift (routeLiftedU C f conj s C₀).σ ((portWordAt ws w).map X.letterOf) v.ρ)) c' = some b →
        ((𝒱).classOf (leftLift (routeLiftedU C f conj s C₀).σ ((portWordAt ws w).map X.letterOf) v.ρ) b).isSome := by
    intro z hz c' hc' b hb
    obtain ⟨pos, hpos⟩ := exists_selectedAt _ _ ((routeLiftedU C f conj s C₀).letters_selWord readers hreaders
      ((AL z).den (v.σ z)) (leftLift (routeLiftedU C f conj s C₀).σ ((portWordAt ws w).map X.letterOf) v.ρ)
      (hletters z hz))
    exact LoopCaps.visibleReached_classOf_isSome (routeLoopCaps C C₀ f conj s laws A mate hA1 hf₀ hf) readers hreaders
      M hA hT hL (LiftedLetters.Reached.append hc' _ pos (isLine_of_mem_word (C₀.datum f conj)
        (routeLiftedU C f conj s C₀) _ (fun l a ha => hlu a ha l) _) (by rw [hpos]; exact hb))
  have htop := leafTop_eq_one (T := routeLiftedU C f conj s C₀) (readers := readers) (act := act) (X := X) (ws := ws)
    (laws := laws) (mat := routeMat C₀ f conj) (A := A) hact1 hnat
  have hsel : ∀ z, D z → v.outSel readers code act inProgram outP ws AL HoutL z = (AL z).den (v.σ z) := by
    intro z hz
    have h := RowVisit.outOL_moved_spec (T := routeLiftedU C f conj s C₀) (readers := readers) (hreaders := hreaders)
      (mat := routeMat C₀ f conj) (A := A) (act := act) (couponOutL := couponOutL) (code := code) (hr := hrd)
      (hrL := hrL) (X := X) (ws := ws) (wp := wp) (Asel := Asel) (O := O) (AL := AL) (D := D) (inProgram := inProgram)
      (outP := outP) (HoutL := HoutL) (carries := carries) (island := island) (v₀ := 𝓋)
      (couponLetters := couponLetters) (hinP := hinP) (houtP := houtP) (htop := htop) (hwb := hwb) (Q := Q)
      (hQc := hQc) (hQt := hQt) (hQ1 := hQ1) (hact1 := hact1) (hQ₀ := hQ₀) (Qo := Qo) (hout := hout)
      (hfit₀ := hfit₀) hv z hz hE' (ℓv z) (hℓv z hz).1 (hℓv z hz).2.1 (hℓv z hz).2.2 ((AL z).den (v.σ z))
      (by rw [(AL z).den_move, LiftedLetters.moveSel_one]) (hletters z hz)
    exact h
  have hlift : permLift (outP v.node) v.ρ =
      leftLift (routeLiftedU C f conj s C₀).σ ((portWordAt ws w).map X.letterOf) v.ρ := by
    rw [houtP v.node hE', permLift_wordPerm]
  refine ⟨fun col z => ?_, fun col K z => ?_⟩
  · exact RowVisit.suppAt_identity_iff (W := WL) (T := routeLiftedU C f conj s C₀) (readers := readers)
      (hreaders := hreaders) (mat := routeMat C₀ f conj) (A := A) (act := act) (couponOutL := couponOutL)
      (hsize := hsize) (code := code) (hr := hrd) (hrL := hrL) (X := X) (ws := ws) (wp := wp) (Asel := Asel) (O := O)
      (AL := AL) (D := D) (VC := 𝒱) (v := v) hA hn hy hτv hletters hl hcls col z
  · exact RowVisit.outCls_identity_iff (T := routeLiftedU C f conj s C₀) (readers := readers) (hreaders := hreaders)
      (code := code) (act := act) (X := X) (ws := ws) (AL := AL) (D := D) (inProgram := inProgram) (outP := outP)
      (HoutL := HoutL) (VC := 𝒱) (v := v) hsel hlift col K z

end Fields

end SymPlGH.Record.Direct
