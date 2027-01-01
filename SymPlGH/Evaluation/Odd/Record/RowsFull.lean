module

public import SymPlGH.Evaluation.Odd.Record.RowsRoot

/-!
# Full rows: every input column at once

Lemma 14.37. The row of a node at an input column whose line vanishes is
zero (`trueRow_input_off`). So the tensor recursion holds summed over all middle blocks, with no
indicator of the partial bijections (`trueRow_tensor_full`): the terms at a wrong block vanish on
either side. The rows of a node at all input columns are therefore computed by fixed bilinear maps
from those of its children; only the leaves depend on the positions.

The same holds for the rows at lifts (`WordLines.trueRowL_input_off`, `trueRowL_output_off`,
`trueRowL_tensor_full`, Lemma 13.25); the statements of the datum are these at the trivial lifts.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}

/-! ## Full rows at lifts -/

section Lifted

namespace WordLines

variable {M : MoritaLines R laws} (W : WordLines M) {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  (readers : Fin n → ℕ) (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms}
  {couponOutL : H → Fin S.coupons → R.Perms → TSel readers → TSel readers}

/-- **At an input column off the partial bijection the row at lifts is zero.** -/
theorem trueRowL_input_off (hsize : ∀ b, 0 < M.size b) (ρ : H) {u v : List (Fin n)} (e : Expr S u v)
    (ℓ : Expr.Labels R.Perms readers e) (h : R.Perms) (s : H) (tu tv : TSel readers) (eu : tu.letters = u)
    (ev : tv.letters = v) (b c : Fin M.blocks)
    (hb : M.leftOf (T.selWord readers hreaders tu (leftLift T.σ u ρ * s)) c ≠ some b) (j : Fin (M.size b))
    (b' c' : Fin M.blocks) (j' : Fin (M.size b')) (k' : Fin (M.size c')) :
    W.trueRowL T readers hreaders mat A hsize ρ e ℓ h s tu tv eu ev b c j b' c' j' k' = 0 := by
  unfold trueRowL
  rw [W.castLineL_off T readers hreaders tu _ eu b c hb j _, Matrix.mulVec_zero, Matrix.mulVec_zero]
  unfold coefOfL coefOf
  simp [RecordDatum.inner]

/-- At an output pair off the partial bijection the row at lifts is zero. -/
theorem trueRowL_output_off (hsize : ∀ b, 0 < M.size b) (ρ : H) {u v : List (Fin n)} (e : Expr S u v)
    (ℓ : Expr.Labels R.Perms readers e) (h : R.Perms) (s : H) (tu tv : TSel readers) (eu : tu.letters = u)
    (ev : tv.letters = v) (b c : Fin M.blocks) (j : Fin (M.size b)) (b' c' : Fin M.blocks)
    (hb : M.leftOf (T.selWord readers hreaders tv (leftLift T.σ v ρ)) c' ≠ some b') (j' : Fin (M.size b'))
    (k' : Fin (M.size c')) :
    W.trueRowL T readers hreaders mat A hsize ρ e ℓ h s tu tv eu ev b c j b' c' j' k' = 0 :=
  W.coefOfL_off T readers hreaders tv _ ev _ b' c' hb j' k'

/-- **The row of a tensor product at lifts, summed over the middle blocks** (Section 14). -/
theorem trueRowL_tensor_full (hsize : ∀ b, 0 < M.size b) (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hR : TwistsReaders A T readers hreaders) (hS : T.ActsOnSorts readers hreaders act) (ρ : H)
    {u v u' v' : List (Fin n)} (f : Expr S u v) (g : Expr S u' v') (ℓ : Expr.Labels R.Perms readers (Expr.tensor f g))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (Expr.tensor f g) ℓ)
    (hsf : T.KeepsSelL readers hreaders couponOutL laws mat A act f)
    (hsg : T.KeepsSelL readers hreaders couponOutL laws mat A act g) (h : R.Perms) (s : H) (tu : TSel readers)
    (eu : tu.letters = u ++ u') (e₁ : TSel.letters (tu.take u.length) = u)
    (e₂ : TSel.letters (tu.drop u.length) = u')
    (f₁ : (T.outSelL readers hreaders couponOutL (leftLift T.σ v' ρ) f ℓ.2.1
      (T.moveSel readers hreaders (Expr.top g ℓ.2.2 * act (nodeTwist T.σ u' v' ρ) h)
        (leftLift T.σ u (leftLift T.σ v' ρ)) (tu.take u.length))).letters = v)
    (f₂ : (T.outSelL readers hreaders couponOutL ρ g ℓ.2.2
      (T.moveSel readers hreaders h (leftLift T.σ u' ρ) (tu.drop u.length))).letters = v')
    (ev : (T.outSelL readers hreaders couponOutL ρ (Expr.tensor f g) ℓ
      (T.moveSel readers hreaders h (leftLift T.σ (u ++ u') ρ) tu)).letters = v ++ v')
    (hlu : ∀ x ∈ T.selWord readers hreaders (tu.take u.length) (leftLift T.σ (u ++ u') ρ * s), M.isLine x.1)
    (hl₁ : ∀ x ∈ T.selWord readers hreaders (T.outSelL readers hreaders couponOutL (leftLift T.σ v' ρ) f ℓ.2.1
      (T.moveSel readers hreaders (Expr.top g ℓ.2.2 * act (nodeTwist T.σ u' v' ρ) h)
        (leftLift T.σ u (leftLift T.σ v' ρ)) (tu.take u.length))) (leftLift T.σ v (leftLift T.σ v' ρ)), M.isLine x.1)
    (hl₂ : ∀ x ∈ T.selWord readers hreaders (T.outSelL readers hreaders couponOutL ρ g ℓ.2.2
      (T.moveSel readers hreaders h (leftLift T.σ u' ρ) (tu.drop u.length))) (leftLift T.σ v' ρ), M.isLine x.1)
    (b c : Fin M.blocks) (j : Fin (M.size b)) (b'' c'' : Fin M.blocks) (j' : Fin (M.size b''))
    (k : Fin (M.size c'')) :
    W.trueRowL T readers hreaders mat A hsize ρ (Expr.tensor f g) ℓ h s tu _ eu ev b c j b'' c'' j' k =
      ∑ c₁, ∑ c₁', ∑ m, W.trueRowL T readers hreaders mat A hsize (leftLift T.σ v' ρ) f ℓ.2.1
          (Expr.top g ℓ.2.2 * act (nodeTwist T.σ u' v' ρ) h) (nodeTwist T.σ u' v' ρ * s) (tu.take u.length) _ e₁ f₁
          b c₁ j b'' c₁' j' m *
        W.trueRowL T readers hreaders mat A hsize ρ g ℓ.2.2 h s (tu.drop u.length) _ e₂ f₂ c₁ c ⟨0, hsize c₁⟩ c₁'
          c'' m k := by
  cases hc₁ : M.leftOf (T.selWord readers hreaders (tu.drop u.length) (leftLift T.σ u' ρ * s)) c with
  | none =>
      have hsu : M.leftOf (T.selWord readers hreaders tu (leftLift T.σ (u ++ u') ρ * s)) c ≠ some b := by
        intro hs'
        have hsplit : T.selWord readers hreaders tu (leftLift T.σ (u ++ u') ρ * s) =
            T.selWord readers hreaders (tu.take u.length) (leftLift T.σ (u ++ u') ρ * s) ++
              T.selWord readers hreaders (tu.drop u.length) (leftLift T.σ u' ρ * s) := by
          conv_lhs => rw [← List.take_append_drop u.length tu]
          exact T.selWord_append readers hreaders _ _ _ _ (by rw [e₁, ← mul_assoc, wordPerm_mul_leftLift_append])
        rw [hsplit, MoritaLines.leftOf_append, hc₁] at hs'
        simp at hs'
      rw [W.trueRowL_input_off T readers hreaders hsize ρ _ ℓ h s tu _ eu ev b c hsu j]
      symm
      refine Finset.sum_eq_zero fun c₁ _ => Finset.sum_eq_zero fun c₁' _ => Finset.sum_eq_zero fun m _ => ?_
      rw [W.trueRowL_input_off T readers hreaders hsize ρ g ℓ.2.2 h s _ _ e₂ f₂ c₁ c (by rw [hc₁]; simp), mul_zero]
  | some c₁ =>
      rw [W.trueRowL_tensor T readers hreaders hsize hA hT hR hS ρ f g ℓ hc hsf hsg h s tu eu e₁ e₂ f₁ f₂ ev hlu hl₁
        hl₂ b c c₁ hc₁ j b'' c'' j' k]
      symm
      rw [Finset.sum_eq_single c₁]
      · refine Finset.sum_congr rfl fun c₁' _ => ?_
        split_ifs with hl
        · rfl
        · refine Finset.sum_eq_zero fun m _ => ?_
          rw [W.trueRowL_output_off T readers hreaders hsize ρ g ℓ.2.2 h s _ _ e₂ f₂ c₁ c _ c₁' c'' hl, mul_zero]
      · intro c₁x _ hx
        refine Finset.sum_eq_zero fun c₁' _ => Finset.sum_eq_zero fun m _ => ?_
        rw [W.trueRowL_input_off T readers hreaders hsize ρ g ℓ.2.2 h s _ _ e₂ f₂ c₁x c
          (by rw [hc₁]; exact fun e => hx (Option.some.inj e).symm), mul_zero]
      · simp

end WordLines

end Lifted

/-! ## The full rows of the datum: the trivial lifts -/

namespace WordLines

variable {M : MoritaLines R laws} (W : WordLines M)

open RecordDatum in
/-- **At an input column off the partial bijection the row is zero.** -/
theorem trueRow_input_off (hsize : ∀ b, 0 < M.size b) {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) (h : R.Perms) (su sv : SelWord R) (eu : su.letters = u)
    (ev : sv.letters = v) (b c : Fin M.blocks) (hb : M.leftOf su c ≠ some b) (j : Fin (M.size b))
    (b' c' : Fin M.blocks) (j' : Fin (M.size b')) (k' : Fin (M.size c')) :
    W.trueRow hsize e ℓ h su sv eu ev b c j b' c' j' k' = 0 := by
  rw [← W.trueRowL_trivial hsize () ()]
  exact W.trueRowL_input_off R.trivialLetters R.readerCount trivialLetters_readerCount hsize () e ℓ h () su sv eu ev b c
    (by rw [selWord_trivial]; exact hb) j b' c' j' k'

open RecordDatum in
/-- At an output pair off the partial bijection the row is zero. -/
theorem trueRow_output_off (hsize : ∀ b, 0 < M.size b) {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) (h : R.Perms) (su sv : SelWord R) (eu : su.letters = u)
    (ev : sv.letters = v) (b c : Fin M.blocks) (j : Fin (M.size b))
    (b' c' : Fin M.blocks) (hb : M.leftOf sv c' ≠ some b') (j' : Fin (M.size b')) (k' : Fin (M.size c')) :
    W.trueRow hsize e ℓ h su sv eu ev b c j b' c' j' k' = 0 := by
  rw [← W.trueRowL_trivial hsize () ()]
  exact W.trueRowL_output_off R.trivialLetters R.readerCount trivialLetters_readerCount hsize () e ℓ h () su sv eu ev
    b c j b' c' (by rw [selWord_trivial]; exact hb) j' k'

end WordLines

end SymPlGH.Evaluation.Odd.Record
