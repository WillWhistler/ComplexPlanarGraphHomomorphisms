module

public import SymPlGH.Even.Direct.RouteEntry.RouteEntryTupleOpen

/-!
# The premises of the entry tuple of `D⁺` that hold without island cores and strips (Lemma 14.37)

The expansion `D⁺` has no island cores, no strips, no local maps and no leaf coupons of the probe evaluator: every
run is an arc with one reader. With the tests of the closure, local, strip and leaf labels all `false`:

* the local, strip and leaf tests of the probe evaluator are `false` at every node (`isLocalC_noFlags`,
  `isStripC_noFlags`, `isLeafC_noFlags`), so no node has the enlarged recursion form (`not_probeForm_noFlags`), and the
  hypotheses of the probe evaluator at the lifts hold on an expansion with read cups at the turn coordinates
  (`probeHypsL_noFlags`);
* the facts of the island cores hold at every node when no node is an island core (`coreFactsL_noIsland`);
* a table node where a condition implying its expansion holds has a label with an entry, so it is not a label without
  entries (`ne_of_nodesFit_table`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Tests

variable {n : ℕ} {S : CouponSignature n}

/-- **No local map** without closure and local labels. -/
theorem isLocalC_noFlags (c : CExpr S) : isLocalC (fun _ => false) (fun _ => false) c = false := by
  cases c <;> rfl

/-- **No strip** without strip labels. -/
theorem isStripC_noFlags (c : CExpr S) : isStripC (fun _ => false) c = false := by
  unfold isStripC
  split <;> rfl

/-- **No leaf coupon of the probe evaluator** without leaf labels. -/
theorem isLeafC_noFlags (c : CExpr S) : isLeafC (fun _ => false) c = false := by
  unfold isLeafC
  split <;> rfl

/-- **No island core** without closure labels. -/
theorem isIslandC_noFlags (c : CExpr S) : isIslandC (fun _ => false) c = false := by
  unfold isIslandC
  split <;> rfl

/-- **No node has the enlarged recursion form** without local, strip and leaf labels. -/
theorem not_probeForm_noFlags : ∀ c : CExpr S,
    ¬ ProbeForm (isLocalC (fun _ => false) (fun _ => false)) (isStripC (fun _ => false)) (isLeafC (fun _ => false)) c
  | .comp f g, h => by
      unfold ProbeForm at h
      rw [isLocalC_noFlags] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · rw [isStripC_noFlags] at h
        simp only [Bool.false_eq_true, ↓reduceIte, isLeafC_noFlags] at h
      · rw [isLeafC_noFlags] at h
        exact Bool.false_ne_true h
  | .tensor f _, h => not_probeForm_noFlags f h.1
  | .occ _, h => Bool.false_ne_true h
  | .read _, h => Bool.false_ne_true h
  | .select _, h => Bool.false_ne_true h
  | .table _ _ _, h => Bool.false_ne_true h
  | .identity _, h => Bool.false_ne_true h
  | .cup _, h => Bool.false_ne_true h
  | .cap _, h => Bool.false_ne_true h

end Tests

section Probe

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {R₀ : RecordDatum L} {H : Type} [Group H] {readers : Fin R₀.letters → ℕ}
  {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d) (hrL : ∀ a, readers a ≤ d)
  (outP : CExpr R₀.signature → H) (ws : WordProgram) (A : SelAlg R) (lift : Fin R₀.letters → H)
  {mv : R.Perms → H → List (Σ a : Fin R₀.letters, Fin (readers a)) → List (Σ a : Fin R₀.letters, Fin (readers a))}
  (AL : LiftSelAlg R₀.letters readers R.Perms H mv) (P : ProbeTables M hsize Λ val)
  (LH : CExpr R₀.signature → List (Fin d) → ℕ → H → R.Perms → H → P.LEntry)
  (SH : CExpr R₀.signature → CExpr R₀.signature → CExpr R₀.signature → CExpr R₀.signature → List (Fin d) → ℕ → H →
    R.Perms → H → AL.Sel → Fin M.blocks → (Fin M.blocks → P.Entry) → P.Entry)
  (PH : CExpr R₀.signature → List (Fin d) → ℕ → H → R.Perms → H → AL.Sel → Fin M.blocks → P.Entry)
  (X : CompressedExpansion R₀.signature)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (O : ℕ → A.Sel) (Q : CExpr R₀.signature → A.Sel → Prop) (K : ℕ)
  (Cons : H → ∀ {u v : List (Fin R₀.letters)} (e : SymPlGH.Evaluation.Odd.Record.Expr R₀.signature u v),
    SymPlGH.Evaluation.Odd.Record.Expr.Labels R.Perms readers e → Prop)
  (outSelL : H → ∀ {u v : List (Fin R₀.letters)} (e : SymPlGH.Evaluation.Odd.Record.Expr R₀.signature u v),
    SymPlGH.Evaluation.Odd.Record.Expr.Labels R.Perms readers e →
      List (Σ a : Fin R₀.letters, Fin (readers a)) → List (Σ a : Fin R₀.letters, Fin (readers a)))
  (ty : List (Fin R₀.letters) → H → List (Fin R.letters))
  (tySel : List (Σ a : Fin R₀.letters, Fin (readers a)) → H → SelWord R)
  (prowL : H → ∀ {u v : List (Fin R₀.letters)} (e : SymPlGH.Evaluation.Odd.Record.Expr R₀.signature u v),
    SymPlGH.Evaluation.Odd.Record.Expr.Labels R.Perms readers e → R.Perms → H →
    ∀ tv : List (Σ a : Fin R₀.letters, Fin (readers a)), tv.map Sigma.fst = v → Fin M.blocks → M.PRow)
  (lmatL : H → ∀ {u v : List (Fin R₀.letters)} (e : SymPlGH.Evaluation.Odd.Record.Expr R₀.signature u v),
    SymPlGH.Evaluation.Odd.Record.Expr.Labels R.Perms readers e → R.Perms → H → M.LMat)

/-- **The hypotheses of the probe evaluator at the lifts without local maps, strips and leaf coupons**: over an expansion with read cups at the turn coordinates, the word coordinates of the word nodes are
labels of their expansions (`turnCoords_lt`), and every other hypothesis is about a local map, a strip, a leaf coupon
or a node of the enlarged form, of which there is none. -/
theorem probeHypsL_noFlags (hcupX : ∀ w, X.cup w = some (readCup X.letterOf letterCup w)) :
    ProbeHypsL code hr hrL outP ws (turnCoords X letterCup ws) A lift AL P
      (isLocalC (fun _ => false) (fun _ => false)) (isStripC (fun _ => false)) (isLeafC (fun _ => false))
      LH SH PH X O Q K Cons outSelL ty tySel prowL lmatL where
  wordBound := turnCoords_lt hcupX
  localOut := fun f hf => absurd hf (by rw [isLocalC_noFlags]; exact Bool.false_ne_true)
  localRep := fun f hf => absurd hf (by rw [isLocalC_noFlags]; exact Bool.false_ne_true)
  leafRep := fun c _ hc => absurd hc (by rw [isLeafC_noFlags]; exact Bool.false_ne_true)
  stripRep := fun f i₁ C i₂ _ hs => absurd hs (by rw [isStripC_noFlags]; exact Bool.false_ne_true)
  bank := fun c hc => absurd hc (not_probeForm_noFlags c)

end Probe

section Core

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L}

/-- **The facts of the island cores hold at every node when no node is an island core.** -/
theorem coreFactsL_noIsland (X : CompressedExpansion R₀.signature) (ws : WordProgram)
    (closeL localL stripL leafL : ℕ → Bool) (c : CExpr R₀.signature) :
    CoreFactsL X ws (fun _ => false) closeL localL stripL leafL c :=
  fun h => absurd h Bool.false_ne_true

end Core

section Labels

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {d : ℕ}

/-- **A table node where a condition implying its expansion holds is not at a label without entries**: the condition
at the node itself (`NodesFit` at a leaf) gives its expansion, an entry of the table at its label. -/
theorem ne_of_nodesFit_table (outP : CExpr S → H) (X : CompressedExpansion S) (ws : WordProgram)
    {Qo : CExpr S → List (Fin d) → ℕ → H → Prop}
    (hQo : ∀ s y off ρ, Qo s y off ρ → ∃ (E : Σ u v, OExpr S u v) (ps : List ℕ), CExpr.expandVars X ws s = some (E, ps))
    {trLabel : ℕ} (htr : ∀ u v, X.table trLabel u v = none) {l : ℕ} {a b : ℕ × Bool} {y : List (Fin d)} {off : ℕ}
    {ρ : H} (h : NodesFit outP Qo (.table l a b) y off ρ) : l ≠ trLabel := by
  rintro rfl
  obtain ⟨E, ps, hE⟩ := hQo _ _ _ _ h
  simp only [CExpr.expandVars, htr, Option.map_none, reduceCtorEq] at hE

end Labels

end SymPlGH.Paper.Section14Record
