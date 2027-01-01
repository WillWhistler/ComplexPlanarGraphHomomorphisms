module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenEntryLifted

/-!
# The record of the text from the evaluator at the lifts, with island cores read as one node

Lemmas 14.34, 14.36 and 14.37 (the external line calculation treats an island as one node.
Inside it the enlarged recursion is used, retaining every coordinate in both physical rails) and
Lemma 14.37. As `evalOL_root` and `sum_agrees_eq_evalOL`, under a condition `OR` on the occurrences that passes to the
arms of the nodes not read by the handle (`evalOL_rootP`, `sum_agrees_eq_evalOLP`), in place of the condition that
every occurrence carries positions or is read at its output: inside an island core a decoder is read beside the
identity of its leg, and the core is read by its hook as one node. The island-aware condition `CExpr.OccReadOI` passes
to the arms of the composites that are neither island cores nor occurrences read at their outputs and of the tensor
products (`CExpr.occReadOI_comp`, `CExpr.occReadOI_tensor`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion OExpr)
open scoped BigOperators

section OccRead

variable {n : ℕ} {S : CouponSignature n} (carries : Fin S.coupons → Bool) (island : CExpr S → Bool)

/-- The island-aware condition on the occurrences passes to the arms of a composite that is neither an island core nor
an occurrence read at its output. -/
theorem CExpr.occReadOI_comp (f g : CExpr S) (h : CExpr.OccReadOI carries island (.comp f g))
    (hi : (island (.comp f g) || occReadNode carries f g) = false) :
    CExpr.OccReadOI carries island f ∧ CExpr.OccReadOI carries island g := by
  rw [Bool.or_eq_false_iff] at hi
  rcases h with ⟨h, -⟩ | h | h
  · rw [hi.1] at h
    exact absurd h Bool.false_ne_true
  · rw [hi.2] at h
    exact absurd h Bool.false_ne_true
  · exact h

/-- The island-aware condition on the occurrences passes to the arms of a tensor product. -/
theorem CExpr.occReadOI_tensor (f g : CExpr S) (h : CExpr.OccReadOI carries island (.tensor f g)) :
    CExpr.OccReadOI carries island f ∧ CExpr.OccReadOI carries island g :=
  h

end OccRead

section Root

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

/-- **The root step of the evaluator at the lifts** (`evalOL_root`) under a condition `OR` on the occurrences passed to
the arms of the nodes not read by the handle, the handle reading the output selections of the leaves on the inputs
where a condition `OI` holds that passes along the output selected words (`evalOL_specP_on`). -/
theorem evalOL_rootP_on {O : ℕ → A.Sel} {HoutL : CExpr S → List (Fin d) → ℕ → H → AL.Sel → AL.Sel}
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
    (hout : ∀ c : CExpr S, IsLeafC c → ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → ∀ (ρ : H) (ℓ : Expr.Labels R.Perms readers E.2.2)
        (y : List (Fin d)) (off : ℕ), Cons ρ E.2.2 ℓ → Agrees code hrL E.2.2 ℓ ps y → OracleFits wp A O Q c off →
        Agrees code hrL E.2.2 ℓ (wordCoords ws X wp c) (oracleTurns hr A O c off) →
        ∀ (σ : AL.Sel) (tu : List (Σ a : Fin n, Fin (readers a))), AL.den σ = tu → tu.map Sigma.fst = E.1 →
          OI c y off ρ σ → AL.den (HoutL c y off ρ σ) = outSelL ρ E.2.2 ℓ tu)
    (hflow_comp : ∀ (f g : CExpr S) (y : List (Fin d)) (off : ℕ) (ρ : H) (h : R.Perms) (s : H) (σ : AL.Sel)
      {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws (.comp f g) = some (E, ps) →
      (island (.comp f g) || occReadNode carries f g) = false → Flow (.comp f g) y off ρ h s σ →
        Flow f (y.take (nVars f)) off ρ h s σ ∧
          Flow g (y.drop (nVars f)) (off + nWord f) ρ 1 1
            (outOL code act inProgram outP ws AL HoutL f (y.take (nVars f)) off ρ (AL.move h (permLift (inProgram f) ρ) σ)))
    (hflow_oi : ∀ (f g : CExpr S) (y : List (Fin d)) (off : ℕ) (ρ : H) (h : R.Perms) (s : H) (σ : AL.Sel)
      {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws (.comp f g) = some (E, ps) →
      (island (.comp f g) || occReadNode carries f g) = false → Flow (.comp f g) y off ρ h s σ →
        OI f (y.take (nVars f)) off ρ (AL.move h (permLift (inProgram f) ρ) σ))
    (hflow_tensor : ∀ (f g : CExpr S) (y : List (Fin d)) (off : ℕ) (ρ : H) (h : R.Perms) (s : H) (σ : AL.Sel)
      {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws (.tensor f g) = some (E, ps) →
      Flow (.tensor f g) y off ρ h s σ →
        Flow f (y.take (nVars f)) off (permLift (outP g) ρ)
            (topCL code act inProgram outP g (y.drop (nVars f)) ρ * act (permTwist (inProgram g) (outP g) ρ) h)
            (permTwist (inProgram g) (outP g) ρ * s) (AL.take (inLen ws f) σ) ∧
          Flow g (y.drop (nVars f)) (off + nWord f) ρ h s (AL.drop (inLen ws f) σ))
    (hflow_line : ∀ (c : CExpr S) (y : List (Fin d)) (off : ℕ) (ρ : H) (h : R.Perms) (s : H) (σ : AL.Sel)
      {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) → Flow c y off ρ h s σ →
        Line ρ E.2.2)
    (OR : CExpr S → Prop)
    (hOR_comp : ∀ f g : CExpr S, OR (.comp f g) → (island (.comp f g) || occReadNode carries f g) = false →
      OR f ∧ OR g)
    (hOR_tensor : ∀ f g : CExpr S, OR (.tensor f g) → OR f ∧ OR g)
    (hkeeps : ∀ c : CExpr S, OR c → ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → ∀ (y : List (Fin d)) (off : ℕ) (ρ : H) (h : R.Perms) (s : H)
        (σ : AL.Sel), Flow c y off ρ h s σ → Keeps ρ E.2.2)
    (hbank : ∀ (c : CExpr S) {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) →
      ∀ (y : List (Fin d)) (off : ℕ) (ρ : H) (h : R.Perms) (s : H) (σ : AL.Sel), Flow c y off ρ h s σ →
      ∀ (ℓ : Expr.Labels R.Perms readers E.2.2) (tu tv : List (Σ a : Fin n, Fin (readers a)))
        (eu : tu.map Sigma.fst = E.1) (ev : tv.map Sigma.fst = E.2.1) (col : Fin M.blocks), Cons ρ E.2.2 ℓ →
        Keeps ρ E.2.2 → tv = outSelL ρ E.2.2 ℓ (mv h (leftLift lift E.1 ρ) tu) →
          InLines T.rep (rowL ρ E.2.2 ℓ h s tu tv eu ev col))
    (hleaf : ∀ c : CExpr S, IsEvalLeaf carries island c → OR c →
      ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) →
      ∀ (ρ : H) (ℓ : Expr.Labels R.Perms readers E.2.2) (y : List (Fin d)) (off : ℕ), Cons ρ E.2.2 ℓ →
        Agrees code hrL E.2.2 ℓ ps y → OracleFits wp A O Q c off →
        Agrees code hrL E.2.2 ℓ (wordCoords ws X wp c) (oracleTurns hr A O c off) →
        ∀ (h : R.Perms) (s : H) (σ : AL.Sel) (tu : List (Σ a : Fin n, Fin (readers a))), AL.den σ = tu →
        Flow c y off ρ h s σ →
        ∀ (eu : tu.map Sigma.fst = E.1) (tv : List (Σ a : Fin n, Fin (readers a))) (ev : tv.map Sigma.fst = E.2.1)
          (col : Fin M.blocks), tv = outSelL ρ E.2.2 ℓ (mv h (leftLift lift E.1 ρ) tu) →
          T.Represents (HL c y off ρ h s σ col) (rowL ρ E.2.2 ℓ h s tu tv eu ev col))
    (c₀ : Fin M.blocks) :
    ∀ (c : CExpr S) (e : OExpr S [] []) (ps : List ℕ), OR c →
      CExpr.expandVars X ws c = some (⟨[], [], e⟩, ps) →
      ∀ (ℓ : Expr.Labels R.Perms readers e) (y : List (Fin d)), Cons 1 e ℓ → Agrees code hrL e ℓ ps y →
        OracleFits wp A O Q c 0 → Agrees code hrL e ℓ (wordCoords ws X wp c) (oracleTurns hr A O c 0) →
        Flow c y 0 1 1 1 (AL.lit []) →
        T.rootE c₀ (evalOL code act inProgram outP ws AL HoutL T HL carries island c y 0 1 1 1 (AL.lit []) c₀) ≠ none ∧
          EvenTables.rootVal val (T.rootE c₀ (evalOL code act inProgram outP ws AL HoutL T HL carries island c y 0 1 1 1
            (AL.lit []) c₀)) = M.rootRead hsize c₀ (rowL 1 e ℓ 1 1 [] [] rfl rfl c₀) := by
  intro c e ps ho hE ℓ y hc hy hfit hw hfl
  have hnil : outSelL 1 e ℓ (mv 1 (leftLift lift [] 1) []) = [] := by
    have := RL.letters_outSel 1 e ℓ (mv 1 (leftLift lift [] 1) []) ((RL.letters_mv 1 _ []).trans rfl)
    exact List.map_eq_nil_iff.mp this
  have rep := evalOL_specP_on code act inProgram outP ws AL HoutL T HL carries island hr hrL RL hinP houtP htop hwb OI hOIc
    hOIt hout hflow_comp hflow_oi hflow_tensor hflow_line OR hOR_comp hOR_tensor hkeeps hbank hleaf c ho hE 1 ℓ y 0
    hc hy hfit hw 1 1 (AL.lit []) [] (AL.den_lit _) hfl rfl [] rfl c₀ hnil.symm
  exact T.rootE_spec c₀ rep

end Root

end SymPlGH.Evaluation.Odd.Record
