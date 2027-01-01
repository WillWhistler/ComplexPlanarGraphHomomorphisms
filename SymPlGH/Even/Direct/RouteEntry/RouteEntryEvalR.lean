module

public import SymPlGH.Even.Direct.RouteEntry.RouteEntryEval
public import SymPlGH.Even.Direct.RouteWalk.RouteWalkRoute

/-!
# The facts of the evaluator at a tuple from the flow condition of the walk at the nodes it reaches

Lemmas 14.34, 14.36 and 14.37, at the lifts of the letters (Section 14).

The flow condition of the evaluator may carry the nodes of the walk it reaches from the expression
(`RouteWalkNode`): the root is reached, and the arms of a composite read in two steps and of a tensor product are
reached with it, exactly where the flow passes to them. With that condition the leaves of the evaluator are asked only
at the nodes the walk reaches (`EntryEvalFacts.ofFlowLIR`), where the facts of the island cores of a text hold.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion OExpr)
open SymPlGH.Evaluation.Summation (marginal)
open scoped BigOperators

section Eval

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {readers : Fin n → ℕ}
  {d : ℕ} (code : R.Perms ↪ Fin d) (act : H → R.Perms → R.Perms) (inProgram outP : CExpr S → H)
  (ws : SymPlGH.Record.Direct.WordProgram)
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  (AL : LiftSelAlg n readers R.Perms H mv) (T : EvenTables M hsize Λ val) (carries : Fin S.coupons → Bool)
  (island : CExpr S → Bool) (hr : ∀ a, R.readerCount a ≤ d) (hrL : ∀ a, readers a ≤ d)
  (X : CompressedExpansion S) (wp : CExpr S → List ℕ) {A : SelAlg R} (Q : CExpr S → A.Sel → Prop)
  (lift : Fin n → H)
  (Cons : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels R.Perms readers e → Prop)
  (Line : H → ∀ {u v : List (Fin n)}, Expr S u v → Prop) (Keeps : H → ∀ {u v : List (Fin n)}, Expr S u v → Prop)
  (outSelL : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels R.Perms readers e →
    List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a)))
  (rowL : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels R.Perms readers e → R.Perms → H →
    ∀ tu tv : List (Σ a : Fin n, Fin (readers a)), tu.map Sigma.fst = u → tv.map Sigma.fst = v →
      Fin M.blocks → M.FullRow)
  (C : CExpr S → List (Fin d) → ℕ → H → R.Perms → H → AL.Sel → Prop)
  (C' : CExpr S → List (Fin d) → ℕ → H → AL.Sel → Prop)

/-- **The facts of the evaluator at a tuple from the flow condition of the walk at the nodes it reaches**
(Lemmas 14.34, 14.36 and 14.37): as `EntryEvalFacts.ofFlowLI`, at the island-aware flow condition `FlowLI`
of the walk at the nodes the walk reaches from the expression (`RouteWalkNode`), which pass to the arms of the
composites read in two steps and of the tensor products and hold at the root, so that the leaves are asked only at
the nodes the walk reaches. -/
def EntryEvalFacts.ofFlowLIR {tw : ℕ → A.Sel} {HoutL : CExpr S → List (Fin d) → ℕ → H → AL.Sel → AL.Sel}
    {HL : CExpr S → List (Fin d) → ℕ → H → R.Perms → H → AL.Sel → Fin M.blocks → T.Entry} {c : CExpr S}
    {e : OExpr S [] []} {ps : List ℕ} {rec : Expr.Labels R.Perms readers e → L.K} {c₀ : Fin M.blocks}
    {z : Fin ps.length → Fin d}
    (RL : LiftedRowLaws hsize lift act mv Cons Line Keeps outSelL rowL)
    (hinP : ∀ (c : CExpr S) {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) →
      inProgram c = wordPerm lift E.1)
    (houtP : ∀ (c : CExpr S) {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) →
      outP c = wordPerm lift E.2.1)
    (htop : ∀ c : CExpr S, IsLeafC c → (∀ k, c ≠ .occ k) → ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → ∀ (ρ : H) (ℓ : Expr.Labels R.Perms readers E.2.2),
        Cons ρ E.2.2 ℓ → Expr.top E.2.2 ℓ = 1)
    (hwb : ∀ c : CExpr S, IsWordNode c → ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → ∀ p ∈ wp c, p < Expr.arity E.2.2)
    (OI : CExpr S → List (Fin d) → ℕ → H → AL.Sel → Prop)
    (hOIc : ∀ (f g : CExpr S) (y : List (Fin d)) (off : ℕ) (ρ : H) (σ : AL.Sel), OI (.comp f g) y off ρ σ →
      OI f (y.take (nVars f)) off ρ σ ∧
        OI g (y.drop (nVars f)) (off + nWord f) ρ (outOL code act inProgram outP ws AL HoutL f (y.take (nVars f)) off ρ σ))
    (hOIt : ∀ (f g : CExpr S) (y : List (Fin d)) (off : ℕ) (ρ : H) (σ : AL.Sel), OI (.tensor f g) y off ρ σ →
      OI f (y.take (nVars f)) off (permLift (outP g) ρ)
          (AL.move (topCL code act inProgram outP g (y.drop (nVars f)) ρ) (permLift (inProgram f) (permLift (outP g) ρ))
            (AL.take (inLen ws f) σ)) ∧
        OI g (y.drop (nVars f)) (off + nWord f) ρ (AL.drop (inLen ws f) σ))
    (hout : ∀ (c : CExpr S), IsLeafC c → ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → ∀ (ρ : H) (ℓ : Expr.Labels R.Perms readers E.2.2)
        (y : List (Fin d)) (off : ℕ), Cons ρ E.2.2 ℓ → Agrees code hrL E.2.2 ℓ ps y → OracleFits wp A tw Q c off →
        Agrees code hrL E.2.2 ℓ (wordCoords ws X wp c) (oracleTurns hr A tw c off) →
        ∀ (σ : AL.Sel) (tu : List (Σ a : Fin n, Fin (readers a))), AL.den σ = tu → tu.map Sigma.fst = E.1 →
          OI c y off ρ σ → AL.den (HoutL c y off ρ σ) = outSelL ρ E.2.2 ℓ tu)
    (hflow_oi : ∀ (f g : CExpr S) (y : List (Fin d)) (off : ℕ) (ρ : H) (h : R.Perms) (s : H) (σ : AL.Sel)
      {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws (.comp f g) = some (E, ps) →
      (island (.comp f g) || occReadNode carries f g) = false →
      FlowLI code act inProgram outP ws AL HoutL carries island X Line Keeps C C' lift (.comp f g) y off ρ h s σ →
        OI f (y.take (nVars f)) off ρ (AL.move h (permLift (inProgram f) ρ) σ))
    (hbank : ∀ (c : CExpr S) {E : Σ u v, OExpr S u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) →
      ∀ (y : List (Fin d)) (off : ℕ) (ρ : H) (h : R.Perms) (s : H) (σ : AL.Sel),
        FlowLI code act inProgram outP ws AL HoutL carries island X Line Keeps C C' lift c y off ρ h s σ →
      ∀ (ℓ : Expr.Labels R.Perms readers E.2.2) (tu tv : List (Σ a : Fin n, Fin (readers a)))
        (eu : tu.map Sigma.fst = E.1) (ev : tv.map Sigma.fst = E.2.1) (col : Fin M.blocks), Cons ρ E.2.2 ℓ →
        Keeps ρ E.2.2 → tv = outSelL ρ E.2.2 ℓ (mv h (leftLift lift E.1 ρ) tu) →
          InLines T.rep (rowL ρ E.2.2 ℓ h s tu tv eu ev col))
    (hleaf : ∀ (c' : CExpr S), IsEvalLeaf carries island c' → CExpr.OccReadOI carries island c' →
      ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws c' = some (E, ps) →
      ∀ (ρ : H) (ℓ : Expr.Labels R.Perms readers E.2.2) (y : List (Fin d)) (off : ℕ), Cons ρ E.2.2 ℓ →
        Agrees code hrL E.2.2 ℓ ps y → OracleFits wp A tw Q c' off →
        Agrees code hrL E.2.2 ℓ (wordCoords ws X wp c') (oracleTurns hr A tw c' off) →
        ∀ (h : R.Perms) (s : H) (σ : AL.Sel) (tu : List (Σ a : Fin n, Fin (readers a))), AL.den σ = tu →
        SymPlGH.Record.Direct.RouteWalkNode carries island c c' ∧
          FlowLI code act inProgram outP ws AL HoutL carries island X Line Keeps C C' lift c' y off ρ h s σ →
        ∀ (eu : tu.map Sigma.fst = E.1) (tv : List (Σ a : Fin n, Fin (readers a))) (ev : tv.map Sigma.fst = E.2.1)
          (col : Fin M.blocks), tv = outSelL ρ E.2.2 ℓ (mv h (leftLift lift E.1 ρ) tu) →
          T.Represents (HL c' y off ρ h s σ col) (rowL ρ E.2.2 ℓ h s tu tv eu ev col))
    (ho : CExpr.OccReadOI carries island c)
    (hroot : ∀ ℓ, Cons 1 e ℓ → rec ℓ = M.rootRead hsize c₀ (rowL 1 e ℓ 1 1 [] [] rfl rfl c₀))
    (hcons : ∀ ℓ, rec ℓ ≠ 0 → Cons 1 e ℓ)
    (huniq : ∀ (ℓ ℓ' : Expr.Labels R.Perms readers e) (y τ : List (Fin d)), Cons 1 e ℓ → Cons 1 e ℓ' →
      Agrees code hrL e ℓ ps y → Agrees code hrL e ℓ' ps y → Agrees code hrL e ℓ (wordCoords ws X wp c) τ →
      Agrees code hrL e ℓ' (wordCoords ws X wp c) τ → ℓ = ℓ')
    (hfit : OracleFits wp A tw Q c 0)
    (hflow0 : FlowLI code act inProgram outP ws AL HoutL carries island X Line Keeps C C' lift c (List.ofFn z) 0 1 1 1
      (AL.lit []))
    (hdef : ∃ ℓ, Cons 1 e ℓ ∧ Agrees code hrL e ℓ ps (List.ofFn z) ∧
      Agrees code hrL e ℓ (wordCoords ws X wp c) (oracleTurns hr A tw c 0))
    (hlive : ∀ ℓ, Cons 1 e ℓ → Agrees code hrL e ℓ ps (List.ofFn z) → rec ℓ ≠ 0 →
      Agrees code hrL e ℓ (wordCoords ws X wp c) (oracleTurns hr A tw c 0)) :
    EntryEvalFacts code act inProgram outP ws AL T carries island hr hrL X wp Q lift Cons Line Keeps outSelL rowL
      (CExpr.OccReadOI carries island) tw HoutL HL
      (fun c' y off ρ h s σ => SymPlGH.Record.Direct.RouteWalkNode carries island c c' ∧
        FlowLI code act inProgram outP ws AL HoutL carries island X Line Keeps C C' lift c' y off ρ h s σ) c e ps rec c₀ z :=
  { RL := RL
    hinP := hinP
    houtP := houtP
    htop := htop
    hwb := hwb
    OI := OI
    hOIc := hOIc
    hOIt := hOIt
    hout := hout
    hflow_oi := fun f g y off ρ h s σ _ _ hE hi hf => hflow_oi f g y off ρ h s σ hE hi hf.2
    hflow_comp := fun f g y off ρ h s σ _ _ hE hi hf =>
      have r := flowLI_comp code act inProgram outP ws AL HoutL carries island X Line Keeps C C' lift f g y off ρ h s σ hE hi
        hf.2
      ⟨⟨.compL hf.1 hi, r.1⟩, ⟨.compR hf.1 hi, r.2⟩⟩
    hflow_tensor := fun f g y off ρ h s σ _ _ hE hf =>
      have r := flowLI_tensor code act inProgram outP ws AL HoutL carries island X Line Keeps C C' lift f g y off ρ h s σ hE
        hf.2
      ⟨⟨.tensorL hf.1, r.1⟩, ⟨.tensorR hf.1, r.2⟩⟩
    hflow_line := fun c y off ρ h s σ _ _ hE hf =>
      flowLI_line code act inProgram outP ws AL HoutL carries island X Line Keeps C C' lift c y off ρ h s σ hE hf.2
    hOR_comp := fun f g h hi => CExpr.occReadOI_comp carries island f g h hi
    hOR_tensor := fun f g h => CExpr.occReadOI_tensor carries island f g h
    hkeeps := fun c hc _ _ hE y off ρ h s σ hf =>
      flowLI_keeps code act inProgram outP ws AL HoutL carries island X Line Keeps C C' lift c hc hE y off ρ h s σ hf.2
    hbank := fun c' _ _ hE y off ρ h s σ hf => hbank c' hE y off ρ h s σ hf.2
    hleaf := hleaf
    ho := ho
    hroot := hroot
    hcons := hcons
    huniq := huniq
    hfit := hfit
    hflow0 := ⟨.root, hflow0⟩
    hdef := hdef
    hlive := hlive }

end Eval

end SymPlGH.Evaluation.Odd.Record
