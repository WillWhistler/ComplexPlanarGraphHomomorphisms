module

public import SymPlGH.Evaluation.Odd.Record.Row.RowOutputs
public import SymPlGH.Evaluation.Odd.Record.Row.RowUnions

/-!
# The rows of the composites and the tensor products of the text

Lemmas 12.7, 12.9 and 15.23, read at the nodes of the compressed text (Lemmas 13.25 and 13.27).

* `rowNZ_comp_iff`: the row of a composite of the text at a column does not vanish exactly when the rows of its two
  arms do not, the first on the input of the composite, the second on the output of the first;
* `rowNZ_tensor_iff`: the row of a tensor product does not vanish exactly when the row of its right arm does not and
  the row of its left arm does not at the left block of the column under the output of the right arm, on its part of
  the input moved by the top label of the right arm with its twist;
* `rowNZ_congr_col`: rows nonzero together at two columns at every consistent labelling give the same support;
* `supp_comp_iff`, `suppR_tensor_iff`: the supports of the composites and the tensor products of the walk, the latter
  at the reached columns through the visible classes and the output classes of the right arm (`RowVisit.outCls`).

The expansion of a composite or a tensor product is that of its arms, its labellings are those of the arms with its
label fixed by consistency, and its agreements with the codes and the turns are those of the arms (`forall₂_join`);
the rows are those of the composite and tensor rules `WordLines.fullRowOfL_comp_ne_zero_iff` and
`WordLines.fullRowOfL_tensor_ne_zero_iff`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion OExpr)

/-! ## Joining the agreements of the arms -/

/-- **The agreements of two arms join** into the agreement of a composite or a tensor product at the shifted
coordinates. -/
theorem forall₂_join {d : ℕ} {A B : List (Fin d)} {k : Fin d} {pf pg : List ℕ} {yf yg : List (Fin d)}
    (bf : ∀ p ∈ pf, p < A.length) (hf : List.Forall₂ (fun p t => A[p]? = some t) pf yf)
    (hg : List.Forall₂ (fun p t => B[p]? = some t) pg yg) :
    List.Forall₂ (fun p t => (k :: (A ++ B))[p]? = some t) (pf.map (· + 1) ++ pg.map (· + (1 + A.length)))
      (yf ++ yg) := by
  refine List.rel_append ?_ ?_
  · rw [List.forall₂_map_left_iff]
    refine forall₂_imp_of_mem_left (fun p t hp hpt => ?_) hf
    rw [List.getElem?_cons_succ, List.getElem?_append_left (bf p hp)]
    exact hpt
  · rw [List.forall₂_map_left_iff]
    refine hg.imp fun p t hpt => ?_
    rw [show p + (1 + A.length) = (A.length + p) + 1 by omega, List.getElem?_cons_succ,
      List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
    exact hpt

/-! ## The lines of a selected word -/

namespace LiftedLetters

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws} {n : ℕ} {H : Type}
  [Group H] (T : LiftedLetters R n H) (readers : Fin n → ℕ) (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)

/-- **A selected word whose letters are lines at every lift is a word of line letters.** -/
theorem isLine_of_mem_selWord :
    ∀ (tw : TSel readers), (∀ a ∈ TSel.letters tw, ∀ l : H, M.isLine (T.lo l a)) →
      ∀ (l : H), ∀ x ∈ T.selWord readers hreaders tw l, M.isLine x.1
  | [], _, _, x, hx => absurd hx List.not_mem_nil
  | ⟨a, i⟩ :: rest, hl, l, x, hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hl a List.mem_cons_self l
      · exact isLine_of_mem_selWord rest (fun b hb => hl b (List.mem_cons_of_mem _ hb)) (T.σ a * l) x hx

end LiftedLetters

/-! ## The rows of the composites of the text -/

section Comp

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  (W : WordLines M) {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H) (readers : Fin n → ℕ)
  (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) {S : CouponSignature n}
  (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
  (A : H → Matrix R.Reg R.Reg L.K) (act : H → R.Perms → R.Perms)
  (couponOutL : H → Fin S.coupons → R.Perms → TSel readers → TSel readers) (hsize : ∀ b, 0 < M.size b)
  {d : ℕ} (code : R.Perms ↪ Fin d) (hrL : ∀ a, readers a ≤ d) (X : CompressedExpansion S)
  (ws : SymPlGH.Record.Direct.WordProgram) (wp : CExpr S → List ℕ)

/-- **The row of a composite of the text is nonzero exactly when the rows of its arms are** (Lemma 12.9 at a node of
kind O): the first on the input of the composite, the second on the output of the first, at every column, when the
output words of the arms are words of line letters at every lift, the arms keep their selections, and the output of the
first arm at its consistent labellings agreeing with the codes and the turns is the given one. -/
theorem rowNZ_comp_iff (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hR : TwistsReaders A T readers hreaders)
    (hcl : ∀ ρ k g (tu : TSel readers), tu.letters = S.input k → (couponOutL ρ k g tu).letters = S.output k)
    {f g : CExpr S} {u v w : List (Fin n)} {ef : OExpr S u v} {eg : OExpr S v w} {pf pg : List ℕ}
    (hf : CExpr.expandVars X ws f = some (⟨u, v, ef⟩, pf)) (hg : CExpr.expandVars X ws g = some (⟨v, w, eg⟩, pg))
    (hsf : T.KeepsSelL readers hreaders couponOutL laws mat A act ef)
    (hsg : T.KeepsSelL readers hreaders couponOutL laws mat A act eg)
    (hlv : ∀ a ∈ v, ∀ l : H, M.isLine (T.lo l a)) (hlw : ∀ a ∈ w, ∀ l : H, M.isLine (T.lo l a))
    (hwf : ∀ p ∈ wordCoords ws X wp f, p < Expr.arity ef) (ρ : H) (y τf τg : List (Fin d))
    (hτf : τf.length = (wordCoords ws X wp f).length) (tu tvf : TSel readers)
    (hout : ∀ ℓf : Expr.Labels R.Perms readers ef,
      R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ ef ℓf →
      Agrees code hrL ef ℓf pf (y.take pf.length) → Agrees code hrL ef ℓf (wordCoords ws X wp f) τf →
      tu.letters = u →
        T.outSelL readers hreaders couponOutL ρ ef ℓf (T.moveSel readers hreaders 1 (leftLift T.σ u ρ) tu) = tvf)
    (col : Fin M.blocks) :
    rowNZ W T readers hreaders mat A act couponOutL hsize code hrL X ws wp ρ (.comp f g) y (τf ++ τg) tu col ↔
      rowNZ W T readers hreaders mat A act couponOutL hsize code hrL X ws wp ρ f (y.take (nVars f)) τf tu col ∧
        rowNZ W T readers hreaders mat A act couponOutL hsize code hrL X ws wp ρ g (y.drop (nVars f)) τg tvf
          col := by
  have hnf : nVars f = pf.length := CExpr.length_varKinds X ws f hf
  have hbf : ∀ p ∈ pf, p < Expr.arity ef := (CExpr.expandVars_spec X ws f hf).2
  have hE : CExpr.expandVars X ws (.comp f g) =
      some (⟨u, w, Expr.comp ef eg⟩, pf.map (· + 1) ++ pg.map (· + (1 + Expr.arity ef))) := by
    simp only [CExpr.expandVars, hf, hg]
    rfl
  have hwc : wordCoords ws X wp (.comp f g) =
      (wordCoords ws X wp f).map (· + 1) ++ (wordCoords ws X wp g).map (· + (1 + Expr.arity ef)) := by
    rw [wordCoords, arityC_eq ws hf]
  have hlines : ∀ (tw : TSel readers) (x : List (Fin n)), tw.letters = x → (∀ a ∈ x, ∀ l : H, M.isLine (T.lo l a)) →
      ∀ (l : H), ∀ s ∈ T.selWord readers hreaders tw l, M.isLine s.1 := by
    intro tw x hx hl
    subst hx
    exact T.isLine_of_mem_selWord readers hreaders tw hl
  rw [hnf]
  constructor
  · rintro ⟨E, ps, hE', ℓ, eu, ev, hc, hy, hτ, hrow⟩
    rw [hE, Option.some.injEq, Prod.mk.injEq] at hE'
    obtain ⟨rfl, rfl⟩ := hE'
    obtain ⟨hcf, hcg, htop⟩ := hc
    obtain ⟨hyf, hyg⟩ := agrees_arms code hrL hbf hy
    have hτ' := hτ
    unfold Agrees at hτ'
    rw [hwc, ← Expr.length_encode code hrL ef ℓ.2.1] at hτ'
    obtain ⟨hτf', hτg'⟩ := forall₂_split (k := code ℓ.1)
      (fun p hp => by rw [Expr.length_encode]; exact hwf p hp) hτ'
    rw [← hτf, List.take_left' rfl] at hτf'
    rw [← hτf, List.drop_left' rfl] at hτg'
    have em : (T.outSelL readers hreaders couponOutL ρ ef ℓ.2.1
        (T.moveSel readers hreaders 1 (leftLift T.σ u ρ) tu)).letters = v :=
      T.letters_outSelL hcl ρ ef ℓ.2.1 _ (by rw [T.letters_moveSel]; exact eu)
    have hrow' := (W.fullRowOfL_comp_ne_zero_iff T readers hreaders hsize hA hT hR ρ ef eg ℓ ⟨hcf, hcg, htop⟩ hsf hsg
      tu eu em ev (hlines _ v em hlv _) (hlines _ w ev hlw _) col).mp hrow
    have eo := hout ℓ.2.1 hcf hyf hτf' eu
    refine ⟨⟨⟨u, v, ef⟩, pf, hf, ℓ.2.1, eu, em, hcf, hyf, hτf', hrow'.1⟩, ?_⟩
    have eug : tvf.letters = v := eo ▸ em
    have evg : (T.outSelL readers hreaders couponOutL ρ eg ℓ.2.2
        (T.moveSel readers hreaders 1 (leftLift T.σ v ρ) tvf)).letters = w := by
      rw [T.moveSel_one readers hreaders, ← eo]
      exact ev
    refine ⟨⟨v, w, eg⟩, pg, hg, ℓ.2.2, eug, evg, hcg, hyg, hτg', ?_⟩
    have h2 := hrow'.2
    subst eo
    rw [W.fullRowOfL_congr_out T readers hreaders hsize ρ eg ℓ.2.2 1 1 _ _ _ em
      (by simp only [T.moveSel_one readers hreaders]; rfl) ev evg col] at h2
    exact h2
  · rintro ⟨⟨E, ps, hE', ℓf, eu, em, hcf, hyf, hτf', hrowf⟩, ⟨E', ps', hE'', ℓg, eug, evg, hcg, hyg, hτg', hrowg⟩⟩
    rw [hf, Option.some.injEq, Prod.mk.injEq] at hE'
    obtain ⟨rfl, rfl⟩ := hE'
    rw [hg, Option.some.injEq, Prod.mk.injEq] at hE''
    obtain ⟨rfl, rfl⟩ := hE''
    have eo := hout ℓf hcf hyf hτf' eu
    subst eo
    let ℓ : Expr.Labels R.Perms readers (Expr.comp ef eg) :=
      (Expr.top eg ℓg * act (nodeTwist T.σ v w ρ) (Expr.top ef ℓf), ℓf, ℓg)
    have hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (Expr.comp ef eg) ℓ :=
      ⟨hcf, hcg, rfl⟩
    have ev : (T.outSelL readers hreaders couponOutL ρ (Expr.comp ef eg) ℓ
        (T.moveSel readers hreaders 1 (leftLift T.σ u ρ) tu)).letters = w := by
      have e2 := evg
      rw [T.moveSel_one readers hreaders] at e2
      exact e2
    refine ⟨⟨u, w, Expr.comp ef eg⟩, _, hE, ℓ, eu, ev, hc, ?_, ?_, ?_⟩
    · have hj := forall₂_join (k := code ℓ.1) (by rw [Expr.length_encode]; exact hbf) hyf hyg
      rw [Expr.length_encode, List.take_append_drop] at hj
      exact hj
    · unfold Agrees
      rw [hwc]
      have hj := forall₂_join (k := code ℓ.1) (by rw [Expr.length_encode]; exact hwf) hτf' hτg'
      rw [Expr.length_encode] at hj
      exact hj
    · refine (W.fullRowOfL_comp_ne_zero_iff T readers hreaders hsize hA hT hR ρ ef eg ℓ hc hsf hsg tu eu em ev
        (hlines _ v em hlv _) (hlines _ w ev hlw _) col).mpr ⟨hrowf, ?_⟩
      rw [W.fullRowOfL_congr_out T readers hreaders hsize ρ eg ℓ.2.2 1 1 _ _ _ em
        (by simp only [T.moveSel_one readers hreaders]; rfl) ev evg col]
      exact hrowg

/-- **The row of a tensor product of the text is nonzero exactly when** the row of its right arm is, on its part of
the input, and the row of its left arm is at the left block of the column under the output of the right arm, at the
left lift of that output, on its part of the input moved by the top label of the right arm with its twist
(Lemma 14.36), when the words of the arms are words of line letters at every lift, the arms keep their selections,
and the top label and the output of the right arm at its consistent labellings agreeing with the codes and the turns
are the given ones. -/
theorem rowNZ_tensor_iff (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hR : TwistsReaders A T readers hreaders) (hS : T.ActsOnSorts readers hreaders act)
    (hcl : ∀ ρ k g (tu : TSel readers), tu.letters = S.input k → (couponOutL ρ k g tu).letters = S.output k)
    {f g : CExpr S} {u v u' v' : List (Fin n)} {ef : OExpr S u v} {eg : OExpr S u' v'} {pf pg : List ℕ}
    (hf : CExpr.expandVars X ws f = some (⟨u, v, ef⟩, pf)) (hg : CExpr.expandVars X ws g = some (⟨u', v', eg⟩, pg))
    (hsf : T.KeepsSelL readers hreaders couponOutL laws mat A act ef)
    (hsg : T.KeepsSelL readers hreaders couponOutL laws mat A act eg)
    (hlu : ∀ a ∈ u, ∀ l : H, M.isLine (T.lo l a)) (hlv : ∀ a ∈ v, ∀ l : H, M.isLine (T.lo l a))
    (hlv' : ∀ a ∈ v', ∀ l : H, M.isLine (T.lo l a))
    (hwf : ∀ p ∈ wordCoords ws X wp f, p < Expr.arity ef) (ρ : H) (y τf τg : List (Fin d))
    (hτf : τf.length = (wordCoords ws X wp f).length) (tu : TSel readers) (tg : R.Perms) (tvg : TSel readers)
    (htop : ∀ ℓg : Expr.Labels R.Perms readers eg,
      R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ eg ℓg →
      Agrees code hrL eg ℓg pg (y.drop pf.length) → Agrees code hrL eg ℓg (wordCoords ws X wp g) τg →
        Expr.top eg ℓg = tg)
    (hout : ∀ ℓg : Expr.Labels R.Perms readers eg,
      R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ eg ℓg →
      Agrees code hrL eg ℓg pg (y.drop pf.length) → Agrees code hrL eg ℓg (wordCoords ws X wp g) τg →
      TSel.letters (tu.drop u.length) = u' →
        T.outSelL readers hreaders couponOutL ρ eg ℓg
          (T.moveSel readers hreaders 1 (leftLift T.σ u' ρ) (tu.drop u.length)) = tvg)
    (col : Fin M.blocks) :
    rowNZ W T readers hreaders mat A act couponOutL hsize code hrL X ws wp ρ (.tensor f g) y (τf ++ τg) tu col ↔
      rowNZ W T readers hreaders mat A act couponOutL hsize code hrL X ws wp ρ g (y.drop (nVars f)) τg
          (tu.drop u.length) col ∧
        ∃ c₁, M.leftOf (T.selWord readers hreaders tvg (leftLift T.σ v' ρ)) col = some c₁ ∧
          rowNZ W T readers hreaders mat A act couponOutL hsize code hrL X ws wp (leftLift T.σ v' ρ) f
            (y.take (nVars f)) τf (T.moveSel readers hreaders (tg * act (nodeTwist T.σ u' v' ρ) 1)
              (leftLift T.σ u (leftLift T.σ v' ρ)) (tu.take u.length)) c₁ := by
  have hnf : nVars f = pf.length := CExpr.length_varKinds X ws f hf
  have hbf : ∀ p ∈ pf, p < Expr.arity ef := (CExpr.expandVars_spec X ws f hf).2
  have hE : CExpr.expandVars X ws (.tensor f g) =
      some (⟨u ++ u', v ++ v', Expr.tensor ef eg⟩, pf.map (· + 1) ++ pg.map (· + (1 + Expr.arity ef))) := by
    simp only [CExpr.expandVars, hf, hg]
  have hwc : wordCoords ws X wp (.tensor f g) =
      (wordCoords ws X wp f).map (· + 1) ++ (wordCoords ws X wp g).map (· + (1 + Expr.arity ef)) := by
    rw [wordCoords, arityC_eq ws hf]
  have hlines : ∀ (tw : TSel readers) (x : List (Fin n)), tw.letters = x → (∀ a ∈ x, ∀ l : H, M.isLine (T.lo l a)) →
      ∀ (l : H), ∀ s ∈ T.selWord readers hreaders tw l, M.isLine s.1 := by
    intro tw x hx hl
    subst hx
    exact T.isLine_of_mem_selWord readers hreaders tw hl
  rw [hnf]
  constructor
  · rintro ⟨E, ps, hE', ℓ, eu, ev, hc, hy, hτ, hrow⟩
    rw [hE, Option.some.injEq, Prod.mk.injEq] at hE'
    obtain ⟨rfl, rfl⟩ := hE'
    obtain ⟨hcf, hcg, htop'⟩ := hc
    obtain ⟨hyf, hyg⟩ := agrees_arms code hrL hbf hy
    have hτ' := hτ
    unfold Agrees at hτ'
    rw [hwc, ← Expr.length_encode code hrL ef ℓ.2.1] at hτ'
    obtain ⟨hτf', hτg'⟩ := forall₂_split (k := code ℓ.1)
      (fun p hp => by rw [Expr.length_encode]; exact hwf p hp) hτ'
    rw [← hτf, List.take_left' rfl] at hτf'
    rw [← hτf, List.drop_left' rfl] at hτg'
    have e₁ : TSel.letters (tu.take u.length) = u := by
      unfold TSel.letters
      rw [List.map_take, show List.map Sigma.fst tu = u ++ u' from eu, List.take_left' rfl]
    have e₂ : TSel.letters (tu.drop u.length) = u' := by
      unfold TSel.letters
      rw [List.map_drop, show List.map Sigma.fst tu = u ++ u' from eu, List.drop_left' rfl]
    have hgt := htop ℓ.2.2 hcg hyg hτg'
    have e₁' : (T.moveSel readers hreaders (Expr.top eg ℓ.2.2 * act (nodeTwist T.σ u' v' ρ) 1)
        (leftLift T.σ u (leftLift T.σ v' ρ)) (tu.take u.length)).letters = u := by
      rw [T.letters_moveSel]; exact e₁
    have f₁ := T.letters_outSelL (hreaders := hreaders) hcl (leftLift T.σ v' ρ) ef ℓ.2.1 _ e₁'
    have f₂ := T.letters_outSelL (hreaders := hreaders) hcl ρ eg ℓ.2.2
      (T.moveSel readers hreaders 1 (leftLift T.σ u' ρ) (tu.drop u.length)) (by rw [T.letters_moveSel]; exact e₂)
    have hrow' := (W.fullRowOfL_tensor_ne_zero_iff T readers hreaders hsize hA hT hR hS ρ ef eg ℓ ⟨hcf, hcg, htop'⟩
      hsf hsg tu eu e₁ e₂ e₁' f₁ f₂ ev (hlines _ u e₁ hlu _) (hlines _ u e₁' hlu _) (hlines _ v f₁ hlv _)
      (hlines _ v' f₂ hlv' _) col).mp hrow
    have eo := hout ℓ.2.2 hcg hyg hτg' e₂
    obtain ⟨hrg, c₁, hc₁, hrf⟩ := hrow'
    refine ⟨⟨⟨u', v', eg⟩, pg, hg, ℓ.2.2, e₂, f₂, hcg, hyg, hτg', hrg⟩, c₁, by rw [← eo]; exact hc₁, ?_⟩
    have e₁'' : (T.moveSel readers hreaders (tg * act (nodeTwist T.σ u' v' ρ) 1)
        (leftLift T.σ u (leftLift T.σ v' ρ)) (tu.take u.length)).letters = u := by
      rw [T.letters_moveSel]; exact e₁
    have f₁' : (T.outSelL readers hreaders couponOutL (leftLift T.σ v' ρ) ef ℓ.2.1
        (T.moveSel readers hreaders 1 (leftLift T.σ u (leftLift T.σ v' ρ))
          (T.moveSel readers hreaders (tg * act (nodeTwist T.σ u' v' ρ) 1)
            (leftLift T.σ u (leftLift T.σ v' ρ)) (tu.take u.length)))).letters = v := by
      rw [T.moveSel_one readers hreaders, ← hgt]
      exact f₁
    refine ⟨⟨u, v, ef⟩, pf, hf, ℓ.2.1, e₁'', f₁', hcf, hyf, hτf', ?_⟩
    subst hgt
    rw [W.fullRowOfL_congr_out T readers hreaders hsize (leftLift T.σ v' ρ) ef ℓ.2.1 1 1 _ _ _ e₁'
      (by simp only [T.moveSel_one readers hreaders]) f₁ f₁' c₁] at hrf
    exact hrf
  · rintro ⟨⟨E, ps, hE', ℓg, e₂, f₂, hcg, hyg, hτg', hrg⟩, c₁, hc₁, ⟨E', ps', hE'', ℓf, e₁', f₁', hcf, hyf, hτf',
      hrf⟩⟩
    rw [hg, Option.some.injEq, Prod.mk.injEq] at hE'
    obtain ⟨rfl, rfl⟩ := hE'
    rw [hf, Option.some.injEq, Prod.mk.injEq] at hE''
    obtain ⟨rfl, rfl⟩ := hE''
    have hgt := htop ℓg hcg hyg hτg'
    have eo := hout ℓg hcg hyg hτg' e₂
    subst hgt
    subst eo
    have e₁ : TSel.letters (tu.take u.length) = u := by
      rw [← T.letters_moveSel readers hreaders (Expr.top eg ℓg * act (nodeTwist T.σ u' v' ρ) 1)
        (leftLift T.σ u (leftLift T.σ v' ρ))]
      exact e₁'
    have eu : tu.letters = u ++ u' := by
      rw [← List.take_append_drop u.length tu]
      unfold TSel.letters at e₁ e₂ ⊢
      rw [List.map_append, e₁, e₂]
    let ℓ : Expr.Labels R.Perms readers (Expr.tensor ef eg) :=
      (Expr.top ef ℓf * act (nodeTwist T.σ u v (leftLift T.σ v' ρ)) (Expr.top eg ℓg), ℓf, ℓg)
    have hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (Expr.tensor ef eg) ℓ :=
      ⟨hcf, hcg, rfl⟩
    have f₁ : (T.outSelL readers hreaders couponOutL (leftLift T.σ v' ρ) ef ℓ.2.1
        (T.moveSel readers hreaders (Expr.top eg ℓ.2.2 * act (nodeTwist T.σ u' v' ρ) 1)
          (leftLift T.σ u (leftLift T.σ v' ρ)) (tu.take u.length))).letters = v := by
      have e := f₁'
      rw [T.moveSel_one readers hreaders] at e
      exact e
    have ev : (T.outSelL readers hreaders couponOutL ρ (Expr.tensor ef eg) ℓ
        (T.moveSel readers hreaders 1 (leftLift T.σ (u ++ u') ρ) tu)).letters = v ++ v' :=
      T.letters_outSelL hcl ρ (Expr.tensor ef eg) ℓ _ (by rw [T.letters_moveSel]; exact eu)
    refine ⟨⟨u ++ u', v ++ v', Expr.tensor ef eg⟩, _, hE, ℓ, eu, ev, hc, ?_, ?_, ?_⟩
    · have hj := forall₂_join (k := code ℓ.1) (by rw [Expr.length_encode]; exact hbf) hyf hyg
      rw [Expr.length_encode, List.take_append_drop] at hj
      exact hj
    · unfold Agrees
      rw [hwc]
      have hj := forall₂_join (k := code ℓ.1) (by rw [Expr.length_encode]; exact hwf) hτf' hτg'
      rw [Expr.length_encode] at hj
      exact hj
    · refine (W.fullRowOfL_tensor_ne_zero_iff T readers hreaders hsize hA hT hR hS ρ ef eg ℓ hc hsf hsg tu eu e₁ e₂
        e₁' f₁ f₂ ev (hlines _ u e₁ hlu _) (hlines _ u e₁' hlu _) (hlines _ v f₁ hlv _) (hlines _ v' f₂ hlv' _)
        col).mpr ⟨hrg, c₁, hc₁, ?_⟩
      rw [W.fullRowOfL_congr_out T readers hreaders hsize (leftLift T.σ v' ρ) ef ℓ.2.1 1 1 _ _ _ e₁'
        (by simp only [T.moveSel_one readers hreaders]; rfl) f₁ f₁' c₁]
      exact hrf

/-- **The rows at two columns are nonzero together** when they are so at every consistent labelling of the expansion
(the class congruence of Lemma 12.7 at a node of the text). -/
theorem rowNZ_congr_col {ρ : H} {c : CExpr S} {y τ : List (Fin d)} {tu : TSel readers} {col col' : Fin M.blocks}
    (h : ∀ (E : Σ u v, OExpr S u v) (ps : List ℕ), CExpr.expandVars X ws c = some (E, ps) →
      ∀ (ℓ : Expr.Labels R.Perms readers E.2.2) (eu : tu.letters = E.1)
        (ev : (T.outSelL readers hreaders couponOutL ρ E.2.2 ℓ
          (T.moveSel readers hreaders 1 (leftLift T.σ E.1 ρ) tu)).letters = E.2.1),
        R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ E.2.2 ℓ →
        (W.fullRowOfL T readers hreaders mat A hsize ρ E.2.2 ℓ 1 1 tu _ eu ev col ≠ 0 ↔
          W.fullRowOfL T readers hreaders mat A hsize ρ E.2.2 ℓ 1 1 tu _ eu ev col' ≠ 0)) :
    rowNZ W T readers hreaders mat A act couponOutL hsize code hrL X ws wp ρ c y τ tu col ↔
      rowNZ W T readers hreaders mat A act couponOutL hsize code hrL X ws wp ρ c y τ tu col' := by
  constructor
  · rintro ⟨E, ps, hE, ℓ, eu, ev, hc, hy, hτ, hrow⟩
    exact ⟨E, ps, hE, ℓ, eu, ev, hc, hy, hτ, (h E ps hE ℓ eu ev hc).mp hrow⟩
  · rintro ⟨E, ps, hE, ℓ, eu, ev, hc, hy, hτ, hrow⟩
    exact ⟨E, ps, hE, ℓ, eu, ev, hc, hy, hτ, (h E ps hE ℓ eu ev hc).mpr hrow⟩

end Comp

/-! ## The supports of the composites of the walk -/

section Visits

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  (W : WordLines M) {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H) (readers : Fin n → ℕ)
  (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) {S : CouponSignature n}
  (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
  (A : H → Matrix R.Reg R.Reg L.K) (act : H → R.Perms → R.Perms)
  (couponOutL : H → Fin S.coupons → R.Perms → TSel readers → TSel readers) (hsize : ∀ b, 0 < M.size b)
  {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d) (hrL : ∀ a, readers a ≤ d)
  (X : CompressedExpansion S) (ws : SymPlGH.Record.Direct.WordProgram) (wp : CExpr S → List ℕ)
  (Asel : SelAlg R) {Z : Type} (O : Z → ℕ → Asel.Sel)
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  (AL : Z → LiftSelAlg n readers R.Perms H mv) (D : Z → Prop) (inProgram outP : CExpr S → H)
  (HoutL : (z : Z) → CExpr S → List (Fin d) → ℕ → H → (AL z).Sel → (AL z).Sel)

/-- **The support of a composite of the walk at a column** is that of its first arm there and of its second arm on the
output of the first (Lemma 12.9 at a node of kind O), when the arms expand, keep their selections and have output words
of line letters at every lift, the oracle fits the first arm, and the evaluator at the lifts reads the output of the
first arm on the moved input of the composite at its consistent labellings agreeing with the codes and the turns. -/
theorem supp_comp_iff (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (hR : TwistsReaders A T readers hreaders)
    (hcl : ∀ ρ k g (tu : TSel readers), tu.letters = S.input k → (couponOutL ρ k g tu).letters = S.output k)
    (hmv : ∀ g l w, mv g l w = T.moveSel readers hreaders g l w)
    (v : RowVisit S H Z (fun z => (AL z).Sel) d) {f g : CExpr S} (hv : v.node = .comp f g)
    {u w₁ w₂ : List (Fin n)} {ef : OExpr S u w₁} {eg : OExpr S w₁ w₂} {pf pg : List ℕ}
    (hf : CExpr.expandVars X ws f = some (⟨u, w₁, ef⟩, pf)) (hg : CExpr.expandVars X ws g = some (⟨w₁, w₂, eg⟩, pg))
    (hsf : T.KeepsSelL readers hreaders couponOutL laws mat A act ef)
    (hsg : T.KeepsSelL readers hreaders couponOutL laws mat A act eg)
    (hlv : ∀ a ∈ w₁, ∀ l : H, M.isLine (T.lo l a)) (hlw : ∀ a ∈ w₂, ∀ l : H, M.isLine (T.lo l a))
    (hwf : ∀ p ∈ wordCoords ws X wp f, p < Expr.arity ef) (hinPf : inProgram f = wordPerm T.σ u)
    {Q : CExpr S → Asel.Sel → Prop} (z : Z) (hfit : OracleFits wp Asel (O z) Q f v.off)
    (hspec : ∀ ℓf : Expr.Labels R.Perms readers ef,
      R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers v.ρ ef ℓf →
      Agrees code hrL ef ℓf pf ((v.y z).take pf.length) →
      Agrees code hrL ef ℓf (wordCoords ws X wp f) (oracleTurns hr Asel (O z) f v.off) →
      ∀ tu : TSel readers, (AL z).den ((AL z).move 1 (permLift (inProgram f) v.ρ) (v.σ z)) = tu → tu.letters = u →
        (AL z).den (outOL code act inProgram outP ws (AL z) (HoutL z) f ((v.y z).take (nVars f)) v.off v.ρ
          ((AL z).move 1 (permLift (inProgram f) v.ρ) (v.σ z))) = T.outSelL readers hreaders couponOutL v.ρ ef ℓf tu)
    (col : Fin M.blocks) :
    v.supp W T readers hreaders mat A act couponOutL hsize code hr hrL X ws wp Asel O AL D col z ↔
      D z ∧ (v.compL AL f).supp W T readers hreaders mat A act couponOutL hsize code hr hrL X ws wp Asel O AL D
          col z ∧
        (v.compR code act inProgram outP ws AL HoutL f g).supp W T readers hreaders mat A act couponOutL hsize code hr hrL X
          ws wp Asel O AL D col z := by
  have hτf : (oracleTurns hr Asel (O z) f v.off).length = (wordCoords ws X wp f).length := by
    rw [length_oracleTurns hr f v.off hfit, length_wordCoords]
  unfold RowVisit.supp
  dsimp only [RowVisit.compL, RowVisit.compR]
  rw [hv]
  change D z ∧ rowNZ W T readers hreaders mat A act couponOutL hsize code hrL X ws wp v.ρ (.comp f g) (v.y z)
    (oracleTurns hr Asel (O z) f v.off ++ oracleTurns hr Asel (O z) g (v.off + nWord f)) ((AL z).den (v.σ z)) col ↔ _
  rw [rowNZ_comp_iff W T readers hreaders mat A act couponOutL hsize code hrL X ws wp hA hT hR hcl hf hg hsf hsg hlv
    hlw hwf v.ρ (v.y z) _ _ hτf ((AL z).den (v.σ z))
    ((AL z).den (outOL code act inProgram outP ws (AL z) (HoutL z) f ((v.y z).take (nVars f)) v.off v.ρ
      ((AL z).move 1 (permLift (inProgram f) v.ρ) (v.σ z)))) ?_ col]
  · exact ⟨fun ⟨hD, h1, h2⟩ => ⟨hD, ⟨hD, h1⟩, hD, h2⟩, fun ⟨hD, ⟨_, h1⟩, _, h2⟩ => ⟨hD, h1, h2⟩⟩
  · intro ℓf hc hy hτ eu
    refine (hspec ℓf hc hy hτ _ ?_ ?_).symm
    · rw [(AL z).den_move, hmv, hinPf, permLift_wordPerm]
    · rw [T.letters_moveSel]
      exact eu

/-- **The support of a tensor product of the walk at a reached column** (Lemma 12.9 at a node of kind O, with the
visible classes of Lemma 12.7): the union over the classes `K` of the image of the column under the output of the right
arm of the output class `K` of the right arm, its support at the column, and the support of the left arm at the
representative of `K`, when the arms expand, keep their selections and have words of line letters at every lift, the
oracle fits the left arm, the evaluator at the lifts reads the top label of the right arm, and its output on the moved
part of the input it reads, at its consistent labellings agreeing with the codes and the turns, the support of the left
arm is constant on the classes, the reached blocks lie in classes and the representative of the class of a reached
block is reached. -/
theorem suppR_tensor_iff (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hR : TwistsReaders A T readers hreaders) (hS : T.ActsOnSorts readers hreaders act)
    (hcl : ∀ ρ k g (tu : TSel readers), tu.letters = S.input k → (couponOutL ρ k g tu).letters = S.output k)
    (hmv : ∀ g l w, mv g l w = T.moveSel readers hreaders g l w) (VC : WordClasses T M)
    (v : RowVisit S H Z (fun z => (AL z).Sel) d) {f g : CExpr S} (hv : v.node = .tensor f g)
    {u w₁ u' w₂ : List (Fin n)} {ef : OExpr S u w₁} {eg : OExpr S u' w₂} {pf pg : List ℕ}
    (hf : CExpr.expandVars X ws f = some (⟨u, w₁, ef⟩, pf)) (hg : CExpr.expandVars X ws g = some (⟨u', w₂, eg⟩, pg))
    (hsf : T.KeepsSelL readers hreaders couponOutL laws mat A act ef)
    (hsg : T.KeepsSelL readers hreaders couponOutL laws mat A act eg)
    (hlu : ∀ a ∈ u, ∀ l : H, M.isLine (T.lo l a)) (hlv : ∀ a ∈ w₁, ∀ l : H, M.isLine (T.lo l a))
    (hlv' : ∀ a ∈ w₂, ∀ l : H, M.isLine (T.lo l a)) (hwf : ∀ p ∈ wordCoords ws X wp f, p < Expr.arity ef)
    (hinPf : inProgram f = wordPerm T.σ u) (hinPg : inProgram g = wordPerm T.σ u') (houtPg : outP g = wordPerm T.σ w₂)
    (hinLen : inLen ws f = u.length) {Q : CExpr S → Asel.Sel → Prop} (z : Z) (hD : D z)
    (hfit : OracleFits wp Asel (O z) Q f v.off)
    (htopspec : ∀ ℓg : Expr.Labels R.Perms readers eg,
      R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers v.ρ eg ℓg →
      Agrees code hrL eg ℓg pg ((v.y z).drop pf.length) →
      Agrees code hrL eg ℓg (wordCoords ws X wp g) (oracleTurns hr Asel (O z) g (v.off + nWord f)) →
        Expr.top eg ℓg = topCL code act inProgram outP g ((v.y z).drop (nVars f)) v.ρ)
    (hspecG : ∀ ℓg : Expr.Labels R.Perms readers eg,
      R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers v.ρ eg ℓg →
      Agrees code hrL eg ℓg pg ((v.y z).drop pf.length) →
      Agrees code hrL eg ℓg (wordCoords ws X wp g) (oracleTurns hr Asel (O z) g (v.off + nWord f)) →
      ∀ tu : TSel readers,
        (AL z).den ((AL z).move 1 (permLift (inProgram g) v.ρ) ((AL z).drop (inLen ws f) (v.σ z))) = tu → tu.letters = u' →
        (AL z).den (outOL code act inProgram outP ws (AL z) (HoutL z) g ((v.y z).drop (nVars f)) (v.off + nWord f) v.ρ
          ((AL z).move 1 (permLift (inProgram g) v.ρ) ((AL z).drop (inLen ws f) (v.σ z)))) =
            T.outSelL readers hreaders couponOutL v.ρ eg ℓg tu)
    (hletG : TSel.letters ((v.tensorR ws AL f g).outSel readers code act inProgram outP ws AL HoutL z) = w₂)
    (hU3 : ∀ (c c' : Fin M.blocks) (K : Fin VC.classes),
        VC.classOf (v.tensorL code act inProgram outP ws AL f g).ρ c = some K →
        VC.classOf (v.tensorL code act inProgram outP ws AL f g).ρ c' = some K →
      ((v.tensorL code act inProgram outP ws AL f g).supp W T readers hreaders mat A act couponOutL hsize code hr hrL X ws
          wp Asel O AL D c z ↔
        (v.tensorL code act inProgram outP ws AL f g).supp W T readers hreaders mat A act couponOutL hsize code hr hrL X ws
          wp Asel O AL D c' z))
    (hvis : ∀ l c, T.Reached M l c → (VC.classOf l c).isSome)
    (hrep : ∀ l c Kc, T.Reached M l c → VC.classOf l c = some Kc → T.Reached M (VC.rep Kc).1 (VC.rep Kc).2)
    (col : Fin M.blocks) :
    (T.Reached M v.ρ col ∧
        v.supp W T readers hreaders mat A act couponOutL hsize code hr hrL X ws wp Asel O AL D col z) ↔
      D z ∧ ∃ K, (v.tensorR ws AL f g).outCls T readers hreaders code act inProgram outP ws AL HoutL VC D col K z ∧
        (T.Reached M (v.tensorR ws AL f g).ρ col ∧ (v.tensorR ws AL f g).supp W T readers hreaders mat A act
          couponOutL hsize code hr hrL X ws wp Asel O AL D col z) ∧
        (T.Reached M (v.tensorL code act inProgram outP ws AL f g).ρ (VC.rep K).2 ∧
          (v.tensorL code act inProgram outP ws AL f g).supp W T readers hreaders mat A act couponOutL hsize code hr hrL X
            ws wp Asel O AL D (VC.rep K).2 z) := by
  set tg := topCL code act inProgram outP g ((v.y z).drop (nVars f)) v.ρ with htg
  set tvg := (v.tensorR ws AL f g).outSel readers code act inProgram outP ws AL HoutL z with htvg
  have hτf : (oracleTurns hr Asel (O z) f v.off).length = (wordCoords ws X wp f).length := by
    rw [length_oracleTurns hr f v.off hfit, length_wordCoords]
  have hρL : (v.tensorL code act inProgram outP ws AL f g).ρ = leftLift T.σ w₂ v.ρ := by
    simp only [RowVisit.tensorL, houtPg, permLift_wordPerm]
  have hσL : (AL z).den ((v.tensorL code act inProgram outP ws AL f g).σ z) =
      T.moveSel readers hreaders (tg * act (nodeTwist T.σ u' w₂ v.ρ) 1) (leftLift T.σ u (leftLift T.σ w₂ v.ρ))
        (((AL z).den (v.σ z)).take u.length) := by
    simp only [RowVisit.tensorL, (AL z).den_move, (AL z).den_take, hmv, hinLen, hinPf, hinPg, houtPg,
      permLift_wordPerm, permTwist_wordPerm, htg]
  have hσR : (AL z).den ((v.tensorR ws AL f g).σ z) = ((AL z).den (v.σ z)).drop u.length := by
    simp only [RowVisit.tensorR, (AL z).den_drop, hinLen]
  -- the supports of the arms in the form of the rows of the tensor rule
  have hsuppL : ∀ c, (v.tensorL code act inProgram outP ws AL f g).supp W T readers hreaders mat A act couponOutL hsize
      code hr hrL X ws wp Asel O AL D c z ↔ D z ∧ rowNZ W T readers hreaders mat A act couponOutL hsize code hrL X
        ws wp (leftLift T.σ w₂ v.ρ) f ((v.y z).take (nVars f)) (oracleTurns hr Asel (O z) f v.off)
          (T.moveSel readers hreaders (tg * act (nodeTwist T.σ u' w₂ v.ρ) 1) (leftLift T.σ u (leftLift T.σ w₂ v.ρ))
            (((AL z).den (v.σ z)).take u.length)) c := by
    intro c
    unfold RowVisit.supp
    rw [hρL, hσL]
    rfl
  have hsuppR : (v.tensorR ws AL f g).supp W T readers hreaders mat A act couponOutL hsize code hr hrL X ws wp Asel
      O AL D col z ↔ D z ∧ rowNZ W T readers hreaders mat A act couponOutL hsize code hrL X ws wp v.ρ g
        ((v.y z).drop (nVars f)) (oracleTurns hr Asel (O z) g (v.off + nWord f)) (((AL z).den (v.σ z)).drop u.length)
          col := by
    unfold RowVisit.supp
    rw [hσR]
    rfl
  have hsuppV : v.supp W T readers hreaders mat A act couponOutL hsize code hr hrL X ws wp Asel O AL D col z =
      (D z ∧ rowNZ W T readers hreaders mat A act couponOutL hsize code hrL X ws wp v.ρ (.tensor f g) (v.y z)
        (oracleTurns hr Asel (O z) f v.off ++ oracleTurns hr Asel (O z) g (v.off + nWord f)) ((AL z).den (v.σ z))
        col) := by
    unfold RowVisit.supp
    rw [hv]
    rfl
  have hout : ∀ ℓg : Expr.Labels R.Perms readers eg,
      R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers v.ρ eg ℓg →
      Agrees code hrL eg ℓg pg ((v.y z).drop pf.length) →
      Agrees code hrL eg ℓg (wordCoords ws X wp g) (oracleTurns hr Asel (O z) g (v.off + nWord f)) →
      TSel.letters (((AL z).den (v.σ z)).drop u.length) = u' →
        T.outSelL readers hreaders couponOutL v.ρ eg ℓg
          (T.moveSel readers hreaders 1 (leftLift T.σ u' v.ρ) (((AL z).den (v.σ z)).drop u.length)) = tvg := by
    intro ℓg hc hy hτ e₂
    rw [htvg]
    unfold RowVisit.outSel
    dsimp only [RowVisit.tensorR]
    refine (hspecG ℓg hc hy hτ _ ?_ ?_).symm
    · rw [(AL z).den_move, (AL z).den_drop, hmv, hinPg, permLift_wordPerm, hinLen]
    · rw [T.letters_moveSel]
      exact e₂
  -- the blocks under the output of the right arm from a reached column are reached
  have hreach : T.Reached M v.ρ col → ∀ c₁,
      M.leftOf (T.selWord readers hreaders tvg (leftLift T.σ w₂ v.ρ)) col = some c₁ →
        T.Reached M (leftLift T.σ w₂ v.ρ) c₁ := by
    intro hRc c₁ hc₁
    obtain ⟨pos, hpos⟩ := exists_selectedAt (T.word w₂ (leftLift T.σ w₂ v.ρ))
      (T.selWord readers hreaders tvg (leftLift T.σ w₂ v.ρ)) (T.letters_selWord readers hreaders tvg _ hletG)
    have hW : ∀ x ∈ T.word w₂ (leftLift T.σ w₂ v.ρ), M.isLine x := by
      intro x hx
      rw [← T.letters_selWord readers hreaders tvg _ hletG] at hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact T.isLine_of_mem_selWord readers hreaders tvg (hletG ▸ hlv') _ y hy
    exact LiftedLetters.Reached.append hRc w₂ pos hW (by rw [hpos]; exact hc₁)
  have hoR : permLift (outP (v.tensorR ws AL f g).node) (v.tensorR ws AL f g).ρ = leftLift T.σ w₂ v.ρ := by
    simp only [RowVisit.tensorR, houtPg, permLift_wordPerm]
  unfold RowVisit.outCls
  rw [hoR, ← htvg]
  have hρR : (v.tensorR ws AL f g).ρ = v.ρ := rfl
  rw [hρR, hρL, hsuppR, hsuppV, rowNZ_tensor_iff W T readers hreaders mat A act couponOutL hsize code hrL X ws wp hA hT
    hR hS hcl hf hg hsf hsg hlu hlv hlv' hwf v.ρ (v.y z) _ _ hτf ((AL z).den (v.σ z)) tg tvg htopspec hout col]
  constructor
  · rintro ⟨hRc, -, hrg, c₁, hc₁, hrf⟩
    have hr₁ := hreach hRc c₁ hc₁
    obtain ⟨K, hK⟩ := Option.isSome_iff_exists.mp (hvis _ c₁ hr₁)
    have hrl := VC.lift_eq _ c₁ K hK
    have hcK := VC.classOf_rep_of _ c₁ K hK
    refine ⟨hD, K, ⟨hD, hRc, by rw [hc₁, Option.bind_some]; exact hK⟩, ⟨hRc, hD, hrg⟩,
      by rw [← hrl]; exact hrep _ c₁ K hr₁ hK, ?_⟩
    exact (hU3 c₁ (VC.rep K).2 K (by rw [hρL]; exact hK) (by rw [hρL]; exact hcK)).mp ((hsuppL c₁).mpr ⟨hD, hrf⟩)
  · rintro ⟨-, K, ⟨-, hRc, hcls⟩, ⟨-, -, hrg⟩, -, hrf⟩
    obtain ⟨c₁, hc₁, hK⟩ : ∃ c₁, M.leftOf (T.selWord readers hreaders tvg (leftLift T.σ w₂ v.ρ)) col = some c₁ ∧
        VC.classOf (leftLift T.σ w₂ v.ρ) c₁ = some K := by
      cases hdc : M.leftOf (T.selWord readers hreaders tvg (leftLift T.σ w₂ v.ρ)) col with
      | none => rw [hdc] at hcls; exact absurd hcls (by simp)
      | some c₁ => rw [hdc, Option.bind_some] at hcls; exact ⟨c₁, rfl, hcls⟩
    have hcK := VC.classOf_rep_of _ c₁ K hK
    have h3 := (hU3 c₁ (VC.rep K).2 K (by rw [hρL]; exact hK) (by rw [hρL]; exact hcK)).mpr hrf
    exact ⟨hRc, hD, hrg, c₁, hc₁, ((hsuppL c₁).mp h3).2⟩

end Visits

end SymPlGH.Evaluation.Odd.Record
