module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalLifted

/-!
# The record of the text from the evaluator at the lifts

Lemmas 14.34, 14.36 and 14.37 (membership in `Z_*` is checked, and outside it the entry is zero.
Inside it the exact invariant is used), read in the labelled frame of Lemmas 13.25, 13.27 and 14.24.

The record of the text at a tuple of labels of its variables is the marginal, at the selected coordinates, of a record
of the labellings of the expansion: the sum of the record over the labellings whose selected labels are the tuple
(`marginal_selectOf_eq_sum`). Suppose that off a domain this sum vanishes; that on the domain an oracle is given whose
turn tuple is read, with the tuple, by a consistent labelling at the lift `1`, and by every consistent labelling with a
nonzero record agreeing with the tuple; that two consistent labellings agreeing with the tuple and with one turn tuple
are equal; that only consistent labellings have a nonzero record; and that the record of a consistent labelling is the
root reading of its row (Lemma 14.34). Then the sum is the root reading of the evaluator at the lifts with that oracle
(`sum_agrees_eq_evalOL`), since the labelling read at the tuple and the oracle turn tuple is the only one with a
nonzero record. This is `textRecord_eq_evalO` at the lifts of the letters, the handles and the condition passed along
the evaluator depending on the oracle.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion OExpr)
open SymPlGH.Evaluation.Summation (marginal)
open scoped BigOperators

section Select

variable {n : ℕ} {S : CouponSignature n} {G : Type} {readers : Fin n → ℕ} {d : ℕ} (code : G ↪ Fin d)
  (hr : ∀ a, readers a ≤ d) {X : CompressedExpansion S} {ws : SymPlGH.Record.Direct.WordProgram}

/-- The label at a selected coordinate of the variables. -/
theorem getElem?_encode_selectOf {c : CExpr S} {e : OExpr S [] []} {ps : List ℕ}
    (hE : CExpr.expandVars X ws c = some (⟨[], [], e⟩, ps)) (ℓ : Expr.Labels G readers e) (j : Fin ps.length) :
    (Expr.encode code hr e ℓ)[ps.get j]? = some (Expr.codeTuple code hr e ℓ (CExpr.selectOf X ws hE j)) := by
  have hb := (CExpr.expandVars_spec X ws c hE).2 (ps.get j) (List.get_mem ps j)
  rw [List.getElem?_eq_getElem (by rw [Expr.length_encode]; exact hb)]
  rfl

/-- **A labelling agrees with a tuple of labels of the variables** exactly when its labels at the selected coordinates
are the tuple. -/
theorem agrees_ofFn_iff {c : CExpr S} {e : OExpr S [] []} {ps : List ℕ}
    (hE : CExpr.expandVars X ws c = some (⟨[], [], e⟩, ps)) (ℓ : Expr.Labels G readers e)
    (z : Fin ps.length → Fin d) :
    Agrees code hr e ℓ ps (List.ofFn z) ↔ Expr.codeTuple code hr e ℓ ∘ CExpr.selectOf X ws hE = z := by
  unfold Agrees
  rw [List.forall₂_iff_get]
  constructor
  · rintro ⟨-, h⟩
    funext j
    have hj : (Expr.encode code hr e ℓ)[ps.get ⟨j.val, j.isLt⟩]? =
        some ((List.ofFn z).get ⟨j.val, by rw [List.length_ofFn]; exact j.isLt⟩) :=
      h j.val j.isLt (by rw [List.length_ofFn]; exact j.isLt)
    rw [List.get_ofFn, getElem?_encode_selectOf code hr hE ℓ ⟨j.val, j.isLt⟩] at hj
    exact Option.some.inj hj
  · intro h
    refine ⟨by rw [List.length_ofFn], fun i h₁ h₂ => ?_⟩
    rw [List.get_ofFn, getElem?_encode_selectOf code hr hE ℓ ⟨i, h₁⟩]
    exact congrArg some (congrFun h ⟨i, h₁⟩)

open Classical in
/-- **The marginal of the record at the selected labels of the text is the sum over the agreeing labellings.** -/
theorem marginal_selectOf_eq_sum [Fintype G] {L : ExactFieldPresentation} {c : CExpr S} {e : OExpr S [] []}
    {ps : List ℕ} (hE : CExpr.expandVars X ws c = some (⟨[], [], e⟩, ps)) (F : Expr.Labels G readers e → L.K)
    (z : Fin ps.length → Fin d) :
    marginal (CExpr.selectOf X ws hE) (Expr.tupleRecord code F) z =
      ∑ ℓ, if Agrees code hr e ℓ ps (List.ofFn z) then F ℓ else 0 := by
  rw [SymPlGH.Record.Direct.marginal_tupleRecord code hr]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  by_cases h : Expr.codeTuple code hr e ℓ ∘ CExpr.selectOf X ws hE = z
  · rw [ite_eq_left h, ite_eq_left ((agrees_ofFn_iff code hr hE ℓ z).mpr h)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h ((agrees_ofFn_iff code hr hE ℓ z).mp h'))]

end Select

section Entry

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {readers : Fin n → ℕ}

variable {d : ℕ} (code : R.Perms ↪ Fin d) (act : H → R.Perms → R.Perms) (inProgram outP : CExpr S → H)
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
  {HoutL : (ℕ → A.Sel) → CExpr S → List (Fin d) → ℕ → H → AL.Sel → AL.Sel}
  {HL : (ℕ → A.Sel) → CExpr S → List (Fin d) → ℕ → H → R.Perms → H → AL.Sel → Fin M.blocks → T.Entry}
  {Flow : (ℕ → A.Sel) → CExpr S → List (Fin d) → ℕ → H → R.Perms → H → AL.Sel → Prop}

end Entry

end SymPlGH.Evaluation.Odd.Record
