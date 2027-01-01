module

public import SymPlGH.Even.Direct.RouteWalk.RouteWalkAt

/-!
# The output classes of the nodes of the walk of the route from the lines of their outputs

See Lemma 14.36 (the output classes of the nodes, preserved by the operation), read in the labelled frame of
Lemmas 13.25 and 14.37.

The output classes of a node reached by the walk of the route, for any predicate of the island nodes, are preserved
when the letters of its output word are lines at every lift (`routeFields_closedO_lines`, `RouteWalkAt.closedO_lines`):
the letters of its output selection sit at positions whose codes combine (`routeVisit_posCodeOut`), which needs the
facts of the walk only, and the lines of the output word are given at the node. At the nodes of an island core, reached
by the walk without island nodes, the lines of the outputs come from the enlarged form of the core.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen SymPlGH.Statement
open PlanarCounting.Statement (ExactFieldPresentation)

section FieldsLines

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


include hpos hcount hτ hinP houtP hDt hdec couponLetters hQc hQt hQ1 hact1 hwb hout hcoup hnat hunt hQ₀ hden₀ hfit₀
  hℓ₀ htv hrail hcover₀ hD hΦall hτΦ closed in
/-- **The output classes of a node of the walk of the route at the reached columns are preserved when its output
letters are lines at every lift** (Lemma 14.36): the letters of its output selection at positions whose codes combine
(`routeVisit_posCodeOut`) and the lines of its output word give the preservation of its output classes
(`routeVisit_outCls_preserved`). -/
theorem routeFields_closedO_lines (hA : TwistLaws (C.datum f conj) A act)
    (hT : TwistsLetters A (routeLifted C f conj s) laws)
    (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹) (hA1 : A 1 = 1)
    (hf₀ : ∀ z ∈ C₀.complexData.entries, L.complexEmbedding (f z) = z)
    (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z) (φ : K' →+* L.K)
    (hφ : ∀ x, L.complexEmbedding (φ x) = e x) (H : TypedCouponsOf C s C₀) (hmal : IsMalTsev op)
    (hfam : ∀ m (F : (Fin m → Fin q) → L.K),
      F ∈ (twPlanarFamily (RecordCodeLegs.ofSlots (C.datum f conj) hq laws) A act).functions m →
        PreservesRelation op (fun a => F a ≠ 0))
    {dual : Fin (2 * names.length) → Fin (2 * names.length)} (hL : (routeLifted C f conj s).TotalLines M dual)
    (v : RowVisit (C₀.datum f conj).signature (Equiv.Perm V) 𝒵 (fun z => (AL z).Sel) d)
    (hv : RowVisits code act inProgram outP ws AL HoutL carries island 𝓋 v)
    (hlines : ∀ {E : Σ u v, OExpr (C₀.datum f conj).signature u v} {qs : List ℕ},
      CExpr.expandVars X ws v.node = some (E, qs) → ∀ a ∈ E.2.1, ∀ l, M.isLine ((routeLiftedU C f conj s C₀).lo l a))
    (col : Fin M.blocks)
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
  exact routeVisit_outCls_preserved C f conj s laws (RecordCodeLegs.ofSlots (C.datum f conj) hq laws) C₀ A act readers
    hreaders code hA hT mate hA1 hf₀ hf φ hφ H hrd hmal hfam hq rfl hL inProgram outP ws AL HoutL D hD v (houtP v.node hE')
    hpos hletO (isLine_of_mem_word (C₀.datum f conj) (routeLiftedU C f conj s C₀) E.2.1
      (fun l a ha => hlines hE' a ha l) _)
    hposOut col Kc

include hpos hcount hτ hinP houtP hDt hdec couponLetters hQc hQt hQ1 hact1 hwb hout hcoup hnat hunt hQ₀ hden₀ hfit₀
  hℓ₀ htv hrail hcover₀ hD hΦall hτΦ closed in
/-- **The letters of the output selection of every node of the walk of the route are its output letters** on the
domain (Lemmas 14.36 and 14.37; `routeVisit_posCodeOut`), for any predicate of the island nodes. -/
theorem routeFields_outLetters (v : RowVisit (C₀.datum f conj).signature (Equiv.Perm V) 𝒵 (fun z => (AL z).Sel) d)
    (hv : RowVisits code act inProgram outP ws AL HoutL carries island 𝓋 v) (z : 𝒵) (hz : D z)
    {E : Σ u v, OExpr (C₀.datum f conj).signature u v} {qs : List ℕ}
    (hE' : CExpr.expandVars X ws v.node = some (E, qs)) :
    TSel.letters (v.outSel readers code act inProgram outP ws AL HoutL z) = E.2.1 :=
  (routeVisit_posCodeOut (T := routeLiftedU C f conj s C₀) (laws := laws) (M := M)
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
    (S' := routeSignatureM C₀ f conj) hv hE').1 z hz

end FieldsLines

section WalkLines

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


include hpos hcount hτ hΦall hτΦ couponLetters hact1 in
/-- **The letters of the output selection of every node of the walk of a text reached without the island nodes
`island'` are its output letters** on the domain (`routeFields_outLetters`). -/
theorem RouteWalkAt.outLetters (island' : CExpr (C₀.datum f conj).signature → Bool)
    (v : RowVisit (C₀.datum f conj).signature (Equiv.Perm V) (RouteTuples C f conj s laws C₀ hq X W.ws W.hE)
      (fun z => (W.AL z).Sel) d)
    (hv : RowVisits code act W.inProgram W.outP W.ws W.AL W.HoutL carries island' W.root v)
    (z : RouteTuples C f conj s laws C₀ hq X W.ws W.hE) (hz : W.D z)
    {E : Σ u v, OExpr (C₀.datum f conj).signature u v} {qs : List ℕ}
    (hE' : CExpr.expandVars X W.ws v.node = some (E, qs)) :
    TSel.letters (v.outSel readers code act W.inProgram W.outP W.ws W.AL W.HoutL z) = E.2.1 :=
  routeFields_outLetters (C := C) (f := f) (conj := conj) (s := s) (laws := laws) (C₀ := C₀) (A := A) (act := act)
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
    (hrail := W.hrail) (hcover₀ := W.hcover₀) (carries := carries) (island := island') v hv z hz hE'

end WalkLines

end SymPlGH.Record.Direct
