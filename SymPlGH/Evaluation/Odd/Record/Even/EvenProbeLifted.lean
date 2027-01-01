module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeEval
public import SymPlGH.Evaluation.Odd.Record.LiftedProbeRows
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalLiftedRows
public import SymPlGH.Evaluation.Odd.Record.RowsFull

/-!
# The probe rows at the lifts satisfy the laws of the probe evaluator

Lemma 14.37 (the enlarged disks; for a composition the output line of the completed first child forces the middle
block), read in the labelled frame of Lemmas 13.25, 13.27 and 14.24.

The probe row of a node at a right lift `ρ`, a label `h` and a twist `s` is the probe row of its value at the lifts
in typed coordinates (`LiftedLetters.typedVal`, the typed input word at the lift `(left lift) · s`) at the typed
selected word of its output at its left lift, and its local matrix is the local matrix of that value. These satisfy
the rules (`LiftedLetters.liftedProbeRules_lift`) and the laws (`LiftedLetters.liftedProbeLaws_lift`) of the probe
evaluator at the lifts:

* the moves of the selected words at the lifts keep the cuts and compose at two lifts (`moveSel_take`,
  `moveSel_drop`, `moveSel_moveSel`), and the typed selected words split at a concatenation (`selWord_append`);
* a probe row sits at its typed input word, at its column and on the partial bijection of its typed output word
  (`MultLines.mrow_ne_zero`);
* the probe rows at the lifts of a composite and of a tensor product are the composite and tensor steps on the probe
  rows of the arms (`mrow_typedVal_comp`, `mrow_typedVal_tensor`), the lifts of the arms read as in the evaluator;
* at the label and the twist `1` the full row at the lifts is read off the probe row at the input lines of the typed
  input selected word (`WordLines.fullRowOfL_eq_readRow`, as `MultLines.fullRowOf_eq_readRow`): the coefficient of an
  output line in the image of an input line is the matrix in the bases (`MultLines.coefOf_mulVec_castLine`), and the
  value is right linear (`LiftedLetters.typedVal_one_rightLin`), so it keeps the right block and the right index of
  the input (`MultLines.basisRow_rightProj`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-! ## Probe rows of matrices -/

namespace MultLines

variable {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)

/-- A nonzero entry of the probe row of a matrix sits at an index of its input word, at its output column, on the
partial bijection of its output word. -/
theorem mrow_ne_zero {u v : List (Fin R.letters)}
    (V : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K) (sv : SelWord R)
    (ev : sv.letters = v) (c : Fin M.blocks) (p : Σ w : List (Fin R.letters), M.BasisIdx w) (o q : M.UnitIdx)
    (hne : ML.mrow V sv ev c p o q ≠ 0) : p.1 = u ∧ q.1 = c ∧ M.leftOf sv q.1 = some o.1 := by
  unfold mrow at hne
  split_ifs at hne with hu hq hb
  · exact ⟨hu, hq, hb⟩
  all_goals exact absurd rfl hne

/-- The probe row of a matrix at equal selected words. -/
theorem mrow_congr_sel {u v : List (Fin R.letters)}
    (V : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K) {sv sv' : SelWord R}
    (h : sv = sv') (ev : sv.letters = v) (ev' : sv'.letters = v) (c : Fin M.blocks) :
    ML.mrow V sv ev c = ML.mrow V sv' ev' c := by
  subst h
  rfl

variable (W : WordLines M)

/-- **The coefficient of an output line in the image of an input line is the matrix in the bases** (Section 14), at
the pairs of the partial bijections of selected words of line letters, the input line at the right index `0` (as
`MultLines.trueRow_eq_trow`). -/
theorem coefOf_mulVec_castLine {u v : List (Fin R.letters)}
    (V : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K) (su sv : SelWord R)
    (eu : su.letters = u) (ev : sv.letters = v) (hlu : ∀ s ∈ su, M.isLine s.1) (hlv : ∀ s ∈ sv, M.isLine s.1)
    (b c : Fin M.blocks) (hb : M.leftOf su c = some b) (j : Fin (M.size b)) (b' c' : Fin M.blocks)
    (hb' : M.leftOf sv c' = some b') (j' : Fin (M.size b')) (k' : Fin (M.size c')) :
    W.coefOf sv ev (V *ᵥ W.castLine su eu b c j ⟨0, hsize c⟩) b' c' j' k' =
      ML.basisRow V ⟨⟨su, eu⟩, b, c, M.lineIdx su b c hb, j, ⟨0, hsize c⟩⟩
        ⟨⟨sv, ev⟩, b', c', M.lineIdx sv b' c' hb', j', k'⟩ := by
  have hin : W.castLine su eu b c j ⟨0, hsize c⟩ =
      M.basisVec hsize ⟨⟨su, eu⟩, b, c, M.lineIdx su b c hb, j, ⟨0, hsize c⟩⟩ := by
    funext q
    unfold WordLines.castLine MoritaLines.basisVec
    rw [mline_lineIdx W su hlu b c hb]
  have hout : W.castLine sv ev b' c' j' k' =
      M.basisVec hsize ⟨⟨sv, ev⟩, b', c', M.lineIdx sv b' c' hb', j', k'⟩ := by
    funext q
    unfold WordLines.castLine MoritaLines.basisVec
    rw [mline_lineIdx W sv hlv b' c' hb']
  unfold WordLines.coefOf basisRow basisCoef basisNorm
  rw [hin, hout]
  simp only
  rw [RecordDatum.inner_selAt_of_sel _ _ _ _ (ML.selAt_basisVec _), ML.norm_lineIdx W sv hlv b' c' hb']

/-- **A right-linear matrix keeps the right block and the right index** (Lemma 13.19, as
`MultLines.trow_one_rightProj`): its row in the bases at an input index of right index `k` vanishes unless the output
index has the right block `c` and the right index `k`. -/
theorem basisRow_rightProj {u v : List (Fin R.letters)}
    {V : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K}
    (hV : RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (wordPassage (R.refPassage laws) v) V)
    (s : SelOver R u) (b c : Fin M.blocks) (ι : M.MIdx s.1 b c) (j : Fin (M.size b)) (k : Fin (M.size c))
    (q : M.BasisIdx v) :
    ML.basisRow V ⟨s, b, c, ι, j, k⟩ q = M.rightProj c k q * ML.basisRow V ⟨s, b, c, ι, j, k⟩ q := by
  have fix : M.basisVec hsize ⟨s, b, c, ι, j, k⟩ =
      passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (M.unit c k k) *ᵥ
        M.basisVec hsize ⟨s, b, c, ι, j, k⟩ := by
    rw [ML.basisVec_rightUnit]
    unfold MoritaLines.rightProj
    simp
  unfold basisRow
  conv_lhs => rw [fix, Matrix.mulVec_mulVec, hV, ← Matrix.mulVec_mulVec, ML.basisCoef_rightUnit]

end MultLines

/-! ## The value at the lifts in typed coordinates -/

namespace LiftedLetters

variable {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H) {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms} {readers : Fin n → ℕ}
  {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a}

/-- **At the label and the twist `1` the value at the lifts in typed coordinates is right linear**
(Lemmas 13.19, 13.25 and 13.27): it is the value at the unit, right linear between the passages of
its words at their lifts, read in
the coordinates of the typed words. -/
theorem typedVal_one_rightLin (hA : TwistLaws R A act) (ρ : H) {u v : List (Fin n)} (e : Expr S u v)
    (ℓ : Expr.Labels R.Perms readers e) :
    RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) (T.word u (leftLift T.σ u ρ)))
      (wordPassage (R.refPassage laws) (T.word v (leftLift T.σ v ρ)))
      (T.typedVal laws mat A readers hreaders (leftLift T.σ u ρ) ρ e ℓ 1 1) := by
  have h1 : T.unitL laws mat A readers hreaders ρ e ℓ *
      ((R.slotAction 1 * A 1) ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) =
      T.unitL laws mat A readers hreaders ρ e ℓ := by
    rw [laws.slotAction_one, hA.one, Matrix.mul_one, Matrix.one_kronecker_one, Matrix.mul_one]
  unfold typedVal
  rw [h1]
  exact RightLin.reindex (T.wordEquiv u (leftLift T.σ u ρ)) (T.wordEquiv v (leftLift T.σ v ρ))
    (WordLines.passRightAct_wordPassage_view (laws := laws) T u (leftLift T.σ u ρ))
    (WordLines.passRightAct_wordPassage_view (laws := laws) T v (leftLift T.σ v ρ))
    (T.unitL_rightLin hA ρ e ℓ)

end LiftedLetters

/-! ## The full rows at the lifts read off the probe rows -/

namespace WordLines

variable {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} (W : WordLines M) {n : ℕ} {H : Type} [Group H]
  (T : LiftedLetters R n H) (readers : Fin n → ℕ) (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)
  {S : CouponSignature n} {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms}

/-- **The row of a node at the lifts is the coefficient of the image of the typed input line under its value at the
lifts in typed coordinates** (Lemmas 13.25, 14.24 and 14.37), the typed input word at the lift
`lin = (left lift) · s`. -/
theorem trueRowL_eq_coefOf (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels R.Perms readers e)
    (h : R.Perms) (s : H) (tu tv : TSel readers) (eu : tu.letters = u) (ev : tv.letters = v) (lin : H)
    (hlin : leftLift T.σ u ρ * s = lin) (b c : Fin M.blocks) (j : Fin (M.size b)) (b' c' : Fin M.blocks)
    (j' : Fin (M.size b')) (k' : Fin (M.size c')) :
    W.trueRowL T readers hreaders mat A hsize ρ e ℓ h s tu tv eu ev b c j b' c' j' k' =
      W.coefOf (T.selWord readers hreaders tv (leftLift T.σ v ρ)) (T.letters_selWord readers hreaders tv _ ev)
        (T.typedVal laws mat A readers hreaders lin ρ e ℓ h s *ᵥ
          W.castLine (T.selWord readers hreaders tu lin) (T.letters_selWord readers hreaders tu lin eu) b c j
            ⟨0, hsize c⟩) b' c' j' k' := by
  subst hlin
  unfold trueRowL
  have hx : W.castLineL T readers hreaders tu (leftLift T.σ u ρ * s) eu b c j ⟨0, hsize c⟩ =
      T.liftVec u (leftLift T.σ u ρ * s) (W.castLine (T.selWord readers hreaders tu (leftLift T.σ u ρ * s))
        (T.letters_selWord readers hreaders tu _ eu) b c j ⟨0, hsize c⟩) := rfl
  rw [hx, Matrix.mulVec_mulVec, ← T.liftVec_typedVal_mulVec]
  unfold coefOfL LiftedLetters.liftVec
  simp only [Equiv.symm_apply_apply, Prod.mk.eta]

/-- **At the label and the twist `1` the full row at the lifts is read off the probe row at the
lifts** (Lemmas 13.25, 13.27, 14.24, 14.34 and 14.37, as `MultLines.fullRowOf_eq_readRow`): on input
and output selected words whose typed
selected words are of line letters, the full row of a node at the lifts at the column `c` is the probe row of its value
at the lifts in typed coordinates at the output column `c`, read at the input line of the typed input selected word at
its pair of the partial bijection. -/
theorem fullRowOfL_eq_readRow (ML : MultLines M hsize) (hA : TwistLaws R A act) (ρ : H) {u v : List (Fin n)}
    (e : Expr S u v) (ℓ : Expr.Labels R.Perms readers e) (tu tv : TSel readers) (eu : tu.letters = u)
    (ev : tv.letters = v)
    (eu' : (T.selWord readers hreaders tu (leftLift T.σ u ρ)).letters = T.word u (leftLift T.σ u ρ))
    (hlu : ∀ x ∈ T.selWord readers hreaders tu (leftLift T.σ u ρ), M.isLine x.1)
    (hlv : ∀ x ∈ T.selWord readers hreaders tv (leftLift T.σ v ρ), M.isLine x.1) (c : Fin M.blocks) :
    W.fullRowOfL T readers hreaders mat A hsize ρ e ℓ 1 1 tu tv eu ev c =
      M.readRow hsize (T.selWord readers hreaders tu (leftLift T.σ u ρ)) eu' c
        (ML.mrow (T.typedVal laws mat A readers hreaders (leftLift T.σ u ρ) ρ e ℓ 1 1)
          (T.selWord readers hreaders tv (leftLift T.σ v ρ)) (T.letters_selWord readers hreaders tv _ ev) c) := by
  funext q
  obtain ⟨⟨b, j⟩, ⟨b', j'⟩, ⟨c', k'⟩⟩ := q
  unfold WordLines.fullRowOfL MoritaLines.readRow
  simp only
  by_cases hb : M.leftOf (T.selWord readers hreaders tu (leftLift T.σ u ρ)) c = some b
  · simp only [hb, ↓reduceDIte, ML.mrow_mk]
    by_cases hb' : M.leftOf (T.selWord readers hreaders tv (leftLift T.σ v ρ)) c' = some b'
    · rw [W.trueRowL_eq_coefOf T readers hreaders ρ e ℓ 1 1 tu tv eu ev (leftLift T.σ u ρ) (mul_one _),
        ML.coefOf_mulVec_castLine W _ _ _ _ _ hlu hlv b c hb j b' c' hb' j' k']
      by_cases hc : c' = c
      · subst hc
        simp only [hb', ↓reduceIte, ↓reduceDIte]
      · simp only [hc, ↓reduceIte]
        rw [ML.basisRow_rightProj (T.typedVal_one_rightLin hA ρ e ℓ)]
        unfold MoritaLines.rightProj
        simp only [show ¬ (c = c') from fun e => hc e.symm, ↓reduceDIte, zero_mul]
    · rw [W.trueRowL_output_off T readers hreaders hsize ρ e ℓ 1 1 tu tv eu ev b c j b' c' hb' j' k']
      by_cases hc : c' = c
      · simp only [hc, ↓reduceIte]
        subst hc
        simp only [hb', ↓reduceDIte]
      · simp only [hc, ↓reduceIte]
  · rw [W.trueRowL_input_off T readers hreaders hsize ρ e ℓ 1 1 tu tv eu ev b c (by rw [mul_one]; exact hb) j b' c'
      j' k']
    simp only [hb, ↓reduceDIte]

end WordLines

/-! ## The laws of the probe rows at the lifts -/

namespace LiftedLetters

variable {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H) (readers : Fin n → ℕ)
  (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) {S : CouponSignature n}
  (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
  {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms}
  (couponOutL : H → Fin S.coupons → R.Perms → TSel readers → TSel readers)
  {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize) (W : WordLines M)

/-- **The probe rows at the lifts satisfy the rules of the probe evaluator** (Lemmas 13.25, 14.24 and 14.37): at the
consistent labellings at the lifts, with the typed words and the typed selected words of the untyped words at a left
lift, the probe rows and local matrices of the values at the lifts in typed coordinates (the typed input word at the
lift `(left lift) · s`, the typed output selected word at the left lift of the output). -/
theorem liftedProbeRules_lift (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) :
    LiftedProbeRules hsize T.σ act
      (fun ρ {_u _v} e ℓ => R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ e ℓ)
      (fun w l => T.word w l) (fun tw l => T.selWord readers hreaders tw l)
      (fun ρ {u v} e ℓ h s tv ev c => ML.mrow (T.typedVal laws mat A readers hreaders (leftLift T.σ u ρ * s) ρ e ℓ h s)
        (T.selWord readers hreaders tv (leftLift T.σ v ρ)) (T.letters_selWord readers hreaders tv _ ev) c)
      (fun ρ {u _v} e ℓ h s => ML.lmatM (T.typedVal laws mat A readers hreaders (leftLift T.σ u ρ * s) ρ e ℓ h s))
    where
  cons_comp := fun _ {_u _v _w} _ _ _ hc => hc
  cons_tensor := fun _ {_u _v _u' _v'} _ _ _ hc => hc
  letters_tySel := fun tw l => T.letters_selWord readers hreaders tw l rfl
  tySel_append := fun tw tw' l => T.selWord_append readers hreaders tw tw' l _ rfl
  prow_support := by
    intro ρ u v e ℓ h s tv ev c p o q hne
    exact ML.mrow_ne_zero _ _ _ c p o q hne
  prow_comp := by
    intro ρ u v w f g ℓ hc h s tw ew c
    rw [T.mrow_typedVal_comp ML hA (leftLift T.σ u ρ * s) ρ f g ℓ hc h s _ _ c, mul_one]
  prow_tensor := by
    intro ρ u v u' v' f g ℓ hc h s tv₁ tv₂ ev₁ ev₂ ev hl₁ hl₂ c c₁ hc₁
    have hlin : leftLift T.σ (u ++ u') ρ * s =
        leftLift T.σ u (leftLift T.σ v' ρ) * (nodeTwist T.σ u' v' ρ * s) := by
      unfold nodeTwist leftLift
      rw [wordPerm_append]
      group
    have hsel : T.selWord readers hreaders (tv₁ ++ tv₂) (leftLift T.σ (v ++ v') ρ) =
        T.selWord readers hreaders tv₁ (leftLift T.σ v (leftLift T.σ v' ρ)) ++
          T.selWord readers hreaders tv₂ (leftLift T.σ v' ρ) := by
      rw [T.selWord_append readers hreaders tv₁ tv₂ _ (leftLift T.σ v' ρ)
        (by rw [TSel.letters, ev₁, wordPerm_mul_leftLift_append]), leftLift_append]
    have ev₁' := T.letters_selWord readers hreaders tv₁ (leftLift T.σ v (leftLift T.σ v' ρ)) ev₁
    have ev₂' := T.letters_selWord readers hreaders tv₂ (leftLift T.σ v' ρ) ev₂
    have ev' : (T.selWord readers hreaders tv₁ (leftLift T.σ v (leftLift T.σ v' ρ)) ++
        T.selWord readers hreaders tv₂ (leftLift T.σ v' ρ)).letters = T.word (v ++ v') (leftLift T.σ (v ++ v') ρ) := by
      rw [SelWord.letters_append, ev₁', ev₂', T.word_tensorOut]
    conv_rhs => rw [← hlin]
    rw [ML.mrow_congr_sel _ hsel _ ev']
    exact T.mrow_typedVal_tensor ML hA hT ρ f g ℓ hc h s _ _ ev₁' ev₂' hl₁ hl₂ ev' c c₁ hc₁

/-- **The probe rows at the lifts satisfy the laws of the probe evaluator** (Lemma 14.37,
Lemmas 13.25, 13.27 and 14.24): at the consistent labellings at the lifts, with the moves and the
output selections at the lifts, the typed
words and the typed selected words of the untyped words at a left lift, the probe rows and local matrices of the
values at the lifts in typed coordinates (the typed input word at the lift `(left lift) · s`, the typed output
selected word at the left lift of the output), and the full rows at the lifts. -/
theorem liftedProbeLaws_lift (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hS : T.ActsOnSorts readers hreaders act)
    (couponLetters : ∀ ρ k g (tu : TSel readers), tu.letters = S.input k →
      (couponOutL ρ k g tu).letters = S.output k) :
    LiftedProbeLaws hsize T.σ act (T.moveSel readers hreaders)
      (fun ρ {_u _v} e ℓ => R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ e ℓ)
      (T.outSelL readers hreaders couponOutL) (fun w l => T.word w l) (fun tw l => T.selWord readers hreaders tw l)
      (fun ρ {u v} e ℓ h s tv ev c => ML.mrow (T.typedVal laws mat A readers hreaders (leftLift T.σ u ρ * s) ρ e ℓ h s)
        (T.selWord readers hreaders tv (leftLift T.σ v ρ)) (T.letters_selWord readers hreaders tv _ ev) c)
      (fun ρ {u _v} e ℓ h s => ML.lmatM (T.typedVal laws mat A readers hreaders (leftLift T.σ u ρ * s) ρ e ℓ h s))
      (fun ρ {_u _v} e ℓ h s tu tv eu ev c => W.fullRowOfL T readers hreaders mat A hsize ρ e ℓ h s tu tv eu ev c)
    where
  toLiftedSelLaws := liftedSelLaws_lift (laws := laws) (A := A) (act := act) T readers hreaders mat couponOutL
    couponLetters
  mv_take := fun g l k tw => (T.moveSel_take (hreaders := hreaders) g k l tw).symm
  mv_drop := fun g l k tw => T.moveSel_drop (hreaders := hreaders) g k l tw
  mv_mv := fun g' g b d tw => T.moveSel_moveSel readers hreaders hS g' g (d⁻¹ * b) tw b d rfl
  letters_tySel := (T.liftedProbeRules_lift readers hreaders mat ML hA hT).letters_tySel
  tySel_append := (T.liftedProbeRules_lift readers hreaders mat ML hA hT).tySel_append
  prow_support := (T.liftedProbeRules_lift readers hreaders mat ML hA hT).prow_support
  prow_comp := (T.liftedProbeRules_lift readers hreaders mat ML hA hT).prow_comp
  prow_tensor := (T.liftedProbeRules_lift readers hreaders mat ML hA hT).prow_tensor
  read_one := by
    intro ρ u v e ℓ _ tu tv eu ev eu' hlu hlv c
    rw [W.fullRowOfL_eq_readRow T readers hreaders ML hA ρ e ℓ tu tv eu ev eu' hlu hlv c, mul_one]

end LiftedLetters

end SymPlGH.Evaluation.Odd.Record
