module

public import SymPlGH.Even.Direct.TD.TDEntry

/-!
# The record of the text at a tuple from the root of the evaluator at the lifts

See Lemmas 14.34, 14.36 and 14.37. The marginal of the record of the text at the selected labels
is, at a tuple of a domain, the record of the labelling of the tuple, and `0` off the domain
(`routeMarginal_eq_live`, from `routeMarginal_eq_rec` and `routeMarginal_eq_zero`): when no labelling agreeing with a
tuple off the domain has a nonzero record, the labelling of a tuple of the domain is consistent and agrees with the
tuple and the turn tuple, every live labelling agreeing with the tuple agrees with the turn tuple, and two consistent
labellings agreeing with both are equal. Under the hypotheses of `evalOL_rootP` at every oracle datum that record is the
root value of the evaluator at the lifts with the oracle datum of the tuple (`marginal_eq_evalOL`). So a tuple where
the marginal does not vanish lies in the domain, and there the record is read at the root of the evaluator.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion OExpr)
open SymPlGH.Evaluation.Summation (marginal)
open scoped BigOperators

section Marginal

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {readers : Fin n → ℕ}
  {d : ℕ} (code : R.Perms ↪ Fin d) (act : H → R.Perms → R.Perms) (inProgram outP : CExpr S → H)
  (ws : SymPlGH.Record.Direct.WordProgram)
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  (AL : LiftSelAlg n readers R.Perms H mv) (T : EvenTables M hsize Λ val) (carries : Fin S.coupons → Bool)
  (island : CExpr S → Bool) (hr : ∀ a, R.readerCount a ≤ d) (hrL : ∀ a, readers a ≤ d)
  {X : CompressedExpansion S} {wp : CExpr S → List ℕ} {A : SelAlg R} {Q : CExpr S → A.Sel → Prop}
  {lift : Fin n → H}
  {Cons : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels R.Perms readers e → Prop}
  {Line : H → ∀ {u v : List (Fin n)}, Expr S u v → Prop} {Keeps : H → ∀ {u v : List (Fin n)}, Expr S u v → Prop}
  {outSelL : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels R.Perms readers e →
    List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  {rowL : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels R.Perms readers e → R.Perms → H →
    ∀ tu tv : List (Σ a : Fin n, Fin (readers a)), tu.map Sigma.fst = u → tv.map Sigma.fst = v →
      Fin M.blocks → M.FullRow}

open Classical in
/-- **Off the domain the marginal vanishes**, when no labelling agreeing with the tuple has a nonzero record. -/
theorem routeMarginal_eq_zero {c : CExpr S} {e : OExpr S [] []} {ps : List ℕ}
    (hE : CExpr.expandVars X ws c = some (⟨[], [], e⟩, ps)) (rec : Expr.Labels R.Perms readers e → L.K)
    (z : Fin ps.length → Fin d)
    (hoff : ∑ ℓ, (if Agrees code hrL e ℓ ps (List.ofFn z) then rec ℓ else 0) = 0) :
    marginal (CExpr.selectOf X ws hE) (Expr.tupleRecord code rec) z = 0 := by
  rw [marginal_selectOf_eq_sum code hrL hE rec z]
  exact hoff

/-- **On the domain the marginal is the record of the labelling of the tuple** (Lemma 14.34): when that labelling is
consistent and agrees with the tuple and with the turn tuple, every live labelling agreeing with the tuple agrees with
the turn tuple, and two consistent labellings agreeing with both are equal. -/
theorem routeMarginal_eq_rec {c : CExpr S} {e : OExpr S [] []} {ps : List ℕ}
    (hE : CExpr.expandVars X ws c = some (⟨[], [], e⟩, ps)) (rec : Expr.Labels R.Perms readers e → L.K)
    (cons : Expr.Labels R.Perms readers e → Prop) (qs : List ℕ) (τ : List (Fin d)) (z : Fin ps.length → Fin d)
    (ℓy : Expr.Labels R.Perms readers e) (hcons : ∀ ℓ, rec ℓ ≠ 0 → cons ℓ)
    (huniq : ∀ ℓ ℓ', cons ℓ → cons ℓ' → Agrees code hrL e ℓ ps (List.ofFn z) → Agrees code hrL e ℓ' ps (List.ofFn z) →
      Agrees code hrL e ℓ qs τ → Agrees code hrL e ℓ' qs τ → ℓ = ℓ')
    (hdef : cons ℓy ∧ Agrees code hrL e ℓy ps (List.ofFn z) ∧ Agrees code hrL e ℓy qs τ)
    (hlive : ∀ ℓ, cons ℓ → Agrees code hrL e ℓ ps (List.ofFn z) → rec ℓ ≠ 0 → Agrees code hrL e ℓ qs τ) :
    marginal (CExpr.selectOf X ws hE) (Expr.tupleRecord code rec) z = rec ℓy := by
  classical
  rw [marginal_selectOf_eq_sum code hrL hE rec z, Finset.sum_eq_single ℓy]
  · exact ite_eq_left hdef.2.1
  · intro ℓ _ hne
    by_cases hx : Agrees code hrL e ℓ ps (List.ofFn z)
    · rw [ite_eq_left hx]
      by_contra hz
      have hcℓ := hcons ℓ hz
      exact hne (huniq ℓ ℓy hcℓ hdef.1 hx hdef.2.1 (hlive ℓ hcℓ hx hz) hdef.2.2)
    · exact ite_eq_right hx
  · intro hn
    exact absurd (Finset.mem_univ _) hn

open Classical in
/-- **The marginal at the route is the record of the labelling of the tuple on the domain and `0` off it**
(Lemma 14.34): from the vanishing off the domain, the labelling of the tuple on it, the agreement of the live
labellings with the turn tuple and the uniqueness of the consistent labellings agreeing with both. -/
theorem routeMarginal_eq_live {c : CExpr S} {e : OExpr S [] []} {ps : List ℕ}
    (hE : CExpr.expandVars X ws c = some (⟨[], [], e⟩, ps)) (rec : Expr.Labels R.Perms readers e → L.K)
    (cons : Expr.Labels R.Perms readers e → Prop) (qs : List ℕ) (τ : List (Fin d)) (z : Fin ps.length → Fin d)
    (ℓy : Expr.Labels R.Perms readers e) (hcons : ∀ ℓ, rec ℓ ≠ 0 → cons ℓ)
    (huniq : ∀ ℓ ℓ', cons ℓ → cons ℓ' → Agrees code hrL e ℓ ps (List.ofFn z) → Agrees code hrL e ℓ' ps (List.ofFn z) →
      Agrees code hrL e ℓ qs τ → Agrees code hrL e ℓ' qs τ → ℓ = ℓ') (Dom : Prop)
    (hoff : ¬ Dom → ∑ ℓ, (if Agrees code hrL e ℓ ps (List.ofFn z) then rec ℓ else 0) = 0)
    (hdef : Dom → cons ℓy ∧ Agrees code hrL e ℓy ps (List.ofFn z) ∧ Agrees code hrL e ℓy qs τ)
    (hlive : Dom → ∀ ℓ, cons ℓ → Agrees code hrL e ℓ ps (List.ofFn z) → rec ℓ ≠ 0 → Agrees code hrL e ℓ qs τ) :
    marginal (CExpr.selectOf X ws hE) (Expr.tupleRecord code rec) z = if Dom then rec ℓy else 0 := by
  by_cases hy : Dom
  · rw [ite_eq_left hy]
    exact routeMarginal_eq_rec code ws hrL hE rec cons qs τ z ℓy hcons huniq (hdef hy) (hlive hy)
  · rw [ite_eq_right hy]
    exact routeMarginal_eq_zero code ws hrL hE rec z (hoff hy)

open Classical in
/-- **The record of the text at one tuple is read at the root of the evaluator at the lifts**
(Lemmas 14.34, 14.36 and 14.37): under the hypotheses of `evalOL_rootP_on`, with the hypotheses of
the domain at the one tuple `List.ofFn z`, the
marginal of the record at the selected coordinates is the root value of the evaluator on the domain and `0` off it, the
handle reading the output selections of the leaves on the inputs where a condition `OI` holds that passes along the
output selected words. The selection algebra, the oracle and the handles are those of the tuple. -/
theorem marginal_eq_evalOL_at_on (tw : ℕ → A.Sel)
    {HoutL : CExpr S → List (Fin d) → ℕ → H → AL.Sel → AL.Sel}
    {HL : CExpr S → List (Fin d) → ℕ → H → R.Perms → H → AL.Sel → Fin M.blocks → T.Entry}
    {Flow : CExpr S → List (Fin d) → ℕ → H → R.Perms → H → AL.Sel → Prop}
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
    (hflow_comp : ∀ (f g : CExpr S) (y : List (Fin d)) (off : ℕ) (ρ : H) (h : R.Perms) (s : H)
      (σ : AL.Sel) {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws (.comp f g) = some (E, ps) →
      (island (.comp f g) || occReadNode carries f g) = false → Flow (.comp f g) y off ρ h s σ →
        Flow f (y.take (nVars f)) off ρ h s σ ∧
          Flow g (y.drop (nVars f)) (off + nWord f) ρ 1 1
            (outOL code act inProgram outP ws AL HoutL f (y.take (nVars f)) off ρ (AL.move h (permLift (inProgram f) ρ) σ)))
    (hflow_oi : ∀ (f g : CExpr S) (y : List (Fin d)) (off : ℕ) (ρ : H) (h : R.Perms) (s : H) (σ : AL.Sel)
      {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws (.comp f g) = some (E, ps) →
      (island (.comp f g) || occReadNode carries f g) = false → Flow (.comp f g) y off ρ h s σ →
        OI f (y.take (nVars f)) off ρ (AL.move h (permLift (inProgram f) ρ) σ))
    (hflow_tensor : ∀ (f g : CExpr S) (y : List (Fin d)) (off : ℕ) (ρ : H) (h : R.Perms) (s : H)
      (σ : AL.Sel) {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws (.tensor f g) = some (E, ps) →
      Flow (.tensor f g) y off ρ h s σ →
        Flow f (y.take (nVars f)) off (permLift (outP g) ρ)
            (topCL code act inProgram outP g (y.drop (nVars f)) ρ * act (permTwist (inProgram g) (outP g) ρ) h)
            (permTwist (inProgram g) (outP g) ρ * s) (AL.take (inLen ws f) σ) ∧
          Flow g (y.drop (nVars f)) (off + nWord f) ρ h s (AL.drop (inLen ws f) σ))
    (hflow_line : ∀ (c : CExpr S) (y : List (Fin d)) (off : ℕ) (ρ : H) (h : R.Perms) (s : H)
      (σ : AL.Sel) {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) →
        Flow c y off ρ h s σ → Line ρ E.2.2)
    (OR : CExpr S → Prop)
    (hOR_comp : ∀ f g : CExpr S, OR (.comp f g) → (island (.comp f g) || occReadNode carries f g) = false →
      OR f ∧ OR g)
    (hOR_tensor : ∀ f g : CExpr S, OR (.tensor f g) → OR f ∧ OR g)
    (hkeeps : ∀ (c : CExpr S), OR c → ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → ∀ (y : List (Fin d)) (off : ℕ) (ρ : H) (h : R.Perms) (s : H)
        (σ : AL.Sel), Flow c y off ρ h s σ → Keeps ρ E.2.2)
    (hbank : ∀ (c : CExpr S) {E : Σ u v, OExpr S u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) →
      ∀ (y : List (Fin d)) (off : ℕ) (ρ : H) (h : R.Perms) (s : H) (σ : AL.Sel), Flow c y off ρ h s σ →
      ∀ (ℓ : Expr.Labels R.Perms readers E.2.2) (tu tv : List (Σ a : Fin n, Fin (readers a)))
        (eu : tu.map Sigma.fst = E.1) (ev : tv.map Sigma.fst = E.2.1) (col : Fin M.blocks), Cons ρ E.2.2 ℓ →
        Keeps ρ E.2.2 → tv = outSelL ρ E.2.2 ℓ (mv h (leftLift lift E.1 ρ) tu) →
          InLines T.rep (rowL ρ E.2.2 ℓ h s tu tv eu ev col))
    (hleaf : ∀ (c : CExpr S), IsEvalLeaf carries island c → OR c →
      ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) →
      ∀ (ρ : H) (ℓ : Expr.Labels R.Perms readers E.2.2) (y : List (Fin d)) (off : ℕ), Cons ρ E.2.2 ℓ →
        Agrees code hrL E.2.2 ℓ ps y → OracleFits wp A tw Q c off →
        Agrees code hrL E.2.2 ℓ (wordCoords ws X wp c) (oracleTurns hr A tw c off) →
        ∀ (h : R.Perms) (s : H) (σ : AL.Sel) (tu : List (Σ a : Fin n, Fin (readers a))), AL.den σ = tu →
        Flow c y off ρ h s σ →
        ∀ (eu : tu.map Sigma.fst = E.1) (tv : List (Σ a : Fin n, Fin (readers a))) (ev : tv.map Sigma.fst = E.2.1)
          (col : Fin M.blocks), tv = outSelL ρ E.2.2 ℓ (mv h (leftLift lift E.1 ρ) tu) →
          T.Represents (HL c y off ρ h s σ col) (rowL ρ E.2.2 ℓ h s tu tv eu ev col))
    {c : CExpr S} (ho : OR c) {e : OExpr S [] []} {ps : List ℕ}
    (hE : CExpr.expandVars X ws c = some (⟨[], [], e⟩, ps)) (rec : Expr.Labels R.Perms readers e → L.K)
    (c₀ : Fin M.blocks)
    (hroot : ∀ ℓ, Cons 1 e ℓ → rec ℓ = M.rootRead hsize c₀ (rowL 1 e ℓ 1 1 [] [] rfl rfl c₀))
    (hcons : ∀ ℓ, rec ℓ ≠ 0 → Cons 1 e ℓ)
    (huniq : ∀ (ℓ ℓ' : Expr.Labels R.Perms readers e) (y τ : List (Fin d)), Cons 1 e ℓ → Cons 1 e ℓ' →
      Agrees code hrL e ℓ ps y → Agrees code hrL e ℓ' ps y → Agrees code hrL e ℓ (wordCoords ws X wp c) τ →
      Agrees code hrL e ℓ' (wordCoords ws X wp c) τ → ℓ = ℓ')
    (z : Fin ps.length → Fin d) (Dom : Prop)
    (hoff : ¬ Dom → ∑ ℓ, (if Agrees code hrL e ℓ ps (List.ofFn z) then rec ℓ else 0) = 0)
    (hfit : Dom → OracleFits wp A tw Q c 0)
    (hflow0 : Dom → Flow c (List.ofFn z) 0 1 1 1 (AL.lit []))
    (hdef : Dom → ∃ ℓ, Cons 1 e ℓ ∧ Agrees code hrL e ℓ ps (List.ofFn z) ∧
      Agrees code hrL e ℓ (wordCoords ws X wp c) (oracleTurns hr A tw c 0))
    (hlive : Dom → ∀ ℓ, Cons 1 e ℓ → Agrees code hrL e ℓ ps (List.ofFn z) → rec ℓ ≠ 0 →
      Agrees code hrL e ℓ (wordCoords ws X wp c) (oracleTurns hr A tw c 0)) :
    marginal (CExpr.selectOf X ws hE) (Expr.tupleRecord code rec) z =
      if Dom then
        EvenTables.rootVal val (T.rootE c₀ (evalOL code act inProgram outP ws AL HoutL T HL carries island c (List.ofFn z) 0
          1 1 1 (AL.lit []) c₀))
      else 0 := by
  by_cases hy : Dom
  · rw [ite_eq_left hy]
    obtain ⟨ℓ₀, hc₀, hy₀, hw₀⟩ := hdef hy
    have key := evalOL_rootP_on code act inProgram outP ws AL T carries island hr hrL RL hinP houtP htop hwb OI hOIc hOIt
      hout hflow_comp hflow_oi hflow_tensor hflow_line OR hOR_comp hOR_tensor hkeeps hbank hleaf c₀ c e ps ho hE ℓ₀
      (List.ofFn z) hc₀ hy₀ (hfit hy) hw₀ (hflow0 hy)
    rw [routeMarginal_eq_rec code ws hrL hE rec (Cons 1 e) (wordCoords ws X wp c) (oracleTurns hr A tw c 0) z ℓ₀
      hcons (fun ℓ ℓ' => huniq ℓ ℓ' (List.ofFn z) _) ⟨hc₀, hy₀, hw₀⟩ (hlive hy), key.2, hroot ℓ₀ hc₀]
  · rw [ite_eq_right hy]
    exact routeMarginal_eq_zero code ws hrL hE rec z (hoff hy)

open Classical in
/-- **The value of an entry at one tuple is the record of the text there**
(Lemmas 14.34, 14.36 and 14.37): an entry that
is, on the domain, the root entry of the evaluator at the lifts and absent off it, under the hypotheses of
`marginal_eq_evalOL_at_on` at that tuple, has the marginal of the record as its value there. -/
theorem entry_value_at_on {I : Type} (run : I × List (Fin d) → Option Λ) (x : I) (tw : ℕ → A.Sel)
    {HoutL : CExpr S → List (Fin d) → ℕ → H → AL.Sel → AL.Sel}
    {HL : CExpr S → List (Fin d) → ℕ → H → R.Perms → H → AL.Sel → Fin M.blocks → T.Entry}
    {Flow : CExpr S → List (Fin d) → ℕ → H → R.Perms → H → AL.Sel → Prop}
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
    (hflow_comp : ∀ (f g : CExpr S) (y : List (Fin d)) (off : ℕ) (ρ : H) (h : R.Perms) (s : H)
      (σ : AL.Sel) {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws (.comp f g) = some (E, ps) →
      (island (.comp f g) || occReadNode carries f g) = false → Flow (.comp f g) y off ρ h s σ →
        Flow f (y.take (nVars f)) off ρ h s σ ∧
          Flow g (y.drop (nVars f)) (off + nWord f) ρ 1 1
            (outOL code act inProgram outP ws AL HoutL f (y.take (nVars f)) off ρ (AL.move h (permLift (inProgram f) ρ) σ)))
    (hflow_oi : ∀ (f g : CExpr S) (y : List (Fin d)) (off : ℕ) (ρ : H) (h : R.Perms) (s : H) (σ : AL.Sel)
      {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws (.comp f g) = some (E, ps) →
      (island (.comp f g) || occReadNode carries f g) = false → Flow (.comp f g) y off ρ h s σ →
        OI f (y.take (nVars f)) off ρ (AL.move h (permLift (inProgram f) ρ) σ))
    (hflow_tensor : ∀ (f g : CExpr S) (y : List (Fin d)) (off : ℕ) (ρ : H) (h : R.Perms) (s : H)
      (σ : AL.Sel) {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws (.tensor f g) = some (E, ps) →
      Flow (.tensor f g) y off ρ h s σ →
        Flow f (y.take (nVars f)) off (permLift (outP g) ρ)
            (topCL code act inProgram outP g (y.drop (nVars f)) ρ * act (permTwist (inProgram g) (outP g) ρ) h)
            (permTwist (inProgram g) (outP g) ρ * s) (AL.take (inLen ws f) σ) ∧
          Flow g (y.drop (nVars f)) (off + nWord f) ρ h s (AL.drop (inLen ws f) σ))
    (hflow_line : ∀ (c : CExpr S) (y : List (Fin d)) (off : ℕ) (ρ : H) (h : R.Perms) (s : H)
      (σ : AL.Sel) {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) →
        Flow c y off ρ h s σ → Line ρ E.2.2)
    (OR : CExpr S → Prop)
    (hOR_comp : ∀ f g : CExpr S, OR (.comp f g) → (island (.comp f g) || occReadNode carries f g) = false →
      OR f ∧ OR g)
    (hOR_tensor : ∀ f g : CExpr S, OR (.tensor f g) → OR f ∧ OR g)
    (hkeeps : ∀ (c : CExpr S), OR c → ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → ∀ (y : List (Fin d)) (off : ℕ) (ρ : H) (h : R.Perms) (s : H)
        (σ : AL.Sel), Flow c y off ρ h s σ → Keeps ρ E.2.2)
    (hbank : ∀ (c : CExpr S) {E : Σ u v, OExpr S u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) →
      ∀ (y : List (Fin d)) (off : ℕ) (ρ : H) (h : R.Perms) (s : H) (σ : AL.Sel), Flow c y off ρ h s σ →
      ∀ (ℓ : Expr.Labels R.Perms readers E.2.2) (tu tv : List (Σ a : Fin n, Fin (readers a)))
        (eu : tu.map Sigma.fst = E.1) (ev : tv.map Sigma.fst = E.2.1) (col : Fin M.blocks), Cons ρ E.2.2 ℓ →
        Keeps ρ E.2.2 → tv = outSelL ρ E.2.2 ℓ (mv h (leftLift lift E.1 ρ) tu) →
          InLines T.rep (rowL ρ E.2.2 ℓ h s tu tv eu ev col))
    (hleaf : ∀ (c : CExpr S), IsEvalLeaf carries island c → OR c →
      ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) →
      ∀ (ρ : H) (ℓ : Expr.Labels R.Perms readers E.2.2) (y : List (Fin d)) (off : ℕ), Cons ρ E.2.2 ℓ →
        Agrees code hrL E.2.2 ℓ ps y → OracleFits wp A tw Q c off →
        Agrees code hrL E.2.2 ℓ (wordCoords ws X wp c) (oracleTurns hr A tw c off) →
        ∀ (h : R.Perms) (s : H) (σ : AL.Sel) (tu : List (Σ a : Fin n, Fin (readers a))), AL.den σ = tu →
        Flow c y off ρ h s σ →
        ∀ (eu : tu.map Sigma.fst = E.1) (tv : List (Σ a : Fin n, Fin (readers a))) (ev : tv.map Sigma.fst = E.2.1)
          (col : Fin M.blocks), tv = outSelL ρ E.2.2 ℓ (mv h (leftLift lift E.1 ρ) tu) →
          T.Represents (HL c y off ρ h s σ col) (rowL ρ E.2.2 ℓ h s tu tv eu ev col))
    {c : CExpr S} (ho : OR c) {e : OExpr S [] []} {ps : List ℕ}
    (hE : CExpr.expandVars X ws c = some (⟨[], [], e⟩, ps)) (rec : Expr.Labels R.Perms readers e → L.K)
    (c₀ : Fin M.blocks)
    (hroot : ∀ ℓ, Cons 1 e ℓ → rec ℓ = M.rootRead hsize c₀ (rowL 1 e ℓ 1 1 [] [] rfl rfl c₀))
    (hcons : ∀ ℓ, rec ℓ ≠ 0 → Cons 1 e ℓ)
    (huniq : ∀ (ℓ ℓ' : Expr.Labels R.Perms readers e) (y τ : List (Fin d)), Cons 1 e ℓ → Cons 1 e ℓ' →
      Agrees code hrL e ℓ ps y → Agrees code hrL e ℓ' ps y → Agrees code hrL e ℓ (wordCoords ws X wp c) τ →
      Agrees code hrL e ℓ' (wordCoords ws X wp c) τ → ℓ = ℓ')
    (z : Fin ps.length → Fin d) (Dom : Prop)
    (hoff : ¬ Dom → ∑ ℓ, (if Agrees code hrL e ℓ ps (List.ofFn z) then rec ℓ else 0) = 0)
    (hfit : Dom → OracleFits wp A tw Q c 0)
    (hflow0 : Dom → Flow c (List.ofFn z) 0 1 1 1 (AL.lit []))
    (hdef : Dom → ∃ ℓ, Cons 1 e ℓ ∧ Agrees code hrL e ℓ ps (List.ofFn z) ∧
      Agrees code hrL e ℓ (wordCoords ws X wp c) (oracleTurns hr A tw c 0))
    (hlive : Dom → ∀ ℓ, Cons 1 e ℓ → Agrees code hrL e ℓ ps (List.ofFn z) → rec ℓ ≠ 0 →
      Agrees code hrL e ℓ (wordCoords ws X wp c) (oracleTurns hr A tw c 0))
    (hrun : Dom → run (x, List.ofFn z) =
      (T.rootE c₀ (evalOL code act inProgram outP ws AL HoutL T HL carries island c (List.ofFn z) 0 1 1 1
        (AL.lit []) c₀)).bind id)
    (hrun' : ¬ Dom → run (x, List.ofFn z) = none) :
    (run (x, List.ofFn z)).elim 0 (fun g => ((val g : L.Kˣ) : L.K)) =
      marginal (CExpr.selectOf X ws hE) (Expr.tupleRecord code rec) z := by
  rw [marginal_eq_evalOL_at_on code act inProgram outP ws AL T carries island hr hrL tw RL hinP houtP htop hwb OI hOIc hOIt
    hout hflow_comp hflow_oi hflow_tensor hflow_line OR hOR_comp hOR_tensor hkeeps hbank hleaf ho hE rec c₀ hroot hcons
    huniq z Dom hoff hfit hflow0 hdef hlive]
  by_cases hy : Dom
  · rw [ite_eq_left hy, hrun hy, elim_bind_rootE T c₀]
  · rw [ite_eq_right hy, hrun' hy]
    rfl

end Marginal

end SymPlGH.Evaluation.Odd.Record
