module

public import SymPlGH.Evaluation.Odd.Record.RootColumn
/-!
# The full rows satisfy the evaluator's recursion

Lemma 14.37. The full row of a twisted node at a column (`fullRowOf`) is the
composite map of the full rows of its children at a composite (`fullRowOf_comp`), and the sum over the
middle blocks of the tensor maps of the full rows of its children at a tensor product
(`fullRowOf_tensor`). At the root it is read by `rootRead` at the column of the reading's block
(`recordOf_eq_rootRead`).

The same holds at lifts (Lemma 13.25): the full row of a node at a right lift, a label `h` and a twist `s`
(`WordLines.fullRowOfL`) is the composite map at a composite (`fullRowOfL_comp`, the second arm at the label and the
twist `1`) and the sum of the tensor maps at a tensor product (`fullRowOfL_tensor`, the first arm at the left lift of
the output of the second, the label `top g · act t h` and the twist `t s`), and the lifted record of a closed
expression is read by `rootRead` at the same column (`liftRecord_eq_rootRead`). The label and the twist of the input
split off as the full row of the identity of the input word (`fullRowOfL_split`). The statements of the datum are these
at the trivial lifts.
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

variable (mat A) in
/-- **The full row of a node at lifts at the column `c`**: its rows at every input index. -/
def fullRowOfL (hsize : ∀ b, 0 < M.size b) (ρ : H) {u v : List (Fin n)} (e : Expr S u v)
    (ℓ : Expr.Labels R.Perms readers e) (h : R.Perms) (s : H) (tu tv : TSel readers) (eu : tu.letters = u)
    (ev : tv.letters = v) (c : Fin M.blocks) : M.FullRow :=
  fun q => W.trueRowL T readers hreaders mat A hsize ρ e ℓ h s tu tv eu ev q.1.1 c q.1.2 q.2.1.1 q.2.2.1 q.2.1.2
    q.2.2.2

/-- At the label and the twist `1` the row of a map at lifts is its row at the identity. -/
theorem rowOfL_eq_trueRowL (hsize : ∀ b, 0 < M.size b) (hA : TwistLaws R A act) (ρ : H) {v w : List (Fin n)}
    (g : Expr S v w) (ℓ : Expr.Labels R.Perms readers g) (tm tw : TSel readers) (em : tm.letters = v)
    (ew : tw.letters = w) (b b' c : Fin M.blocks) (j' : Fin (M.size b')) (j : Fin (M.size b)) :
    W.rowOfL T readers hreaders hsize tm tw (leftLift T.σ v ρ) (leftLift T.σ w ρ) em ew
        (T.unitL laws mat A readers hreaders ρ g ℓ) b b' c j' j =
      W.trueRowL T readers hreaders mat A hsize ρ g ℓ 1 1 tm tw em ew b c j b' c j' ⟨0, hsize c⟩ := by
  unfold rowOfL trueRowL
  simp only [mul_one, hA.one, laws.slotAction_one, Matrix.one_kronecker_one, Matrix.one_mulVec]

/-- **The full row of a composite at lifts** (Section 14): the second arm at the label and the twist `1`. -/
theorem fullRowOfL_comp (hsize : ∀ b, 0 < M.size b) (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hR : TwistsReaders A T readers hreaders) (ρ : H) {u v w : List (Fin n)} (f : Expr S u v) (g : Expr S v w)
    (ℓ : Expr.Labels R.Perms readers (Expr.comp f g))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (Expr.comp f g) ℓ)
    (hsf : T.KeepsSelL readers hreaders couponOutL laws mat A act f)
    (hsg : T.KeepsSelL readers hreaders couponOutL laws mat A act g) (h : R.Perms) (s : H) (tu : TSel readers)
    (eu : tu.letters = u)
    (em : (T.outSelL readers hreaders couponOutL ρ f ℓ.2.1
      (T.moveSel readers hreaders h (leftLift T.σ u ρ) tu)).letters = v)
    (ew : (T.outSelL readers hreaders couponOutL ρ (Expr.comp f g) ℓ
      (T.moveSel readers hreaders h (leftLift T.σ u ρ) tu)).letters = w)
    (hlm : ∀ x ∈ T.selWord readers hreaders (T.outSelL readers hreaders couponOutL ρ f ℓ.2.1
      (T.moveSel readers hreaders h (leftLift T.σ u ρ) tu)) (leftLift T.σ v ρ), M.isLine x.1)
    (hlw : ∀ x ∈ T.selWord readers hreaders (T.outSelL readers hreaders couponOutL ρ (Expr.comp f g) ℓ
      (T.moveSel readers hreaders h (leftLift T.σ u ρ) tu)) (leftLift T.σ w ρ), M.isLine x.1) (c : Fin M.blocks) :
    W.fullRowOfL T readers hreaders mat A hsize ρ (Expr.comp f g) ℓ h s tu _ eu ew c =
      M.compMap hsize (W.fullRowOfL T readers hreaders mat A hsize ρ f ℓ.2.1 h s tu _ eu em c)
        (fun c' => W.fullRowOfL T readers hreaders mat A hsize ρ g ℓ.2.2 1 1
          (T.outSelL readers hreaders couponOutL ρ f ℓ.2.1 (T.moveSel readers hreaders h (leftLift T.σ u ρ) tu))
          (T.outSelL readers hreaders couponOutL ρ (Expr.comp f g) ℓ
            (T.moveSel readers hreaders h (leftLift T.σ u ρ) tu)) em ew c') := by
  funext q
  unfold fullRowOfL MoritaLines.compMap
  rw [W.trueRowL_comp T readers hreaders hsize hA hT hR ρ f g ℓ hc hsf hsg h s tu eu em ew hlm hlw]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun b₀ _ => Finset.sum_congr rfl fun j₀ _ => ?_
  rw [W.rowOfL_eq_trueRowL T readers hreaders hsize hA]

/-- **The label and the twist of the input split off** (Lemma 13.25): the full row of a node at lifts at the label
`h` and the twist `s` is the composite map of the full row of the identity of its input word at `(h, s)` with its full
rows at the label and the twist `1` (`fullRowOfL_comp` at the composite of the identity and the node). -/
theorem fullRowOfL_split (hsize : ∀ b, 0 < M.size b) (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hR : TwistsReaders A T readers hreaders) (ρ : H) {u v : List (Fin n)} (e : Expr S u v)
    (ℓ : Expr.Labels R.Perms readers e)
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ e ℓ)
    (hs : T.KeepsSelL readers hreaders couponOutL laws mat A act e) (h : R.Perms) (s : H) (tu : TSel readers)
    (eu : tu.letters = u) (em : (T.moveSel readers hreaders h (leftLift T.σ u ρ) tu).letters = u)
    (ev : (T.outSelL readers hreaders couponOutL ρ e ℓ
      (T.moveSel readers hreaders h (leftLift T.σ u ρ) tu)).letters = v)
    (hlm : ∀ x ∈ T.selWord readers hreaders (T.moveSel readers hreaders h (leftLift T.σ u ρ) tu) (leftLift T.σ u ρ),
      M.isLine x.1)
    (hlv : ∀ x ∈ T.selWord readers hreaders (T.outSelL readers hreaders couponOutL ρ e ℓ
      (T.moveSel readers hreaders h (leftLift T.σ u ρ) tu)) (leftLift T.σ v ρ), M.isLine x.1) (c : Fin M.blocks) :
    W.fullRowOfL T readers hreaders mat A hsize ρ e ℓ h s tu _ eu ev c =
      M.compMap hsize (W.fullRowOfL T readers hreaders mat A hsize ρ (Expr.id u) 1 h s tu
          (T.moveSel readers hreaders h (leftLift T.σ u ρ) tu) eu em c)
        (fun c' => W.fullRowOfL T readers hreaders mat A hsize ρ e ℓ 1 1
          (T.moveSel readers hreaders h (leftLift T.σ u ρ) tu) _ em ev c') := by
  let ℓ' : Expr.Labels R.Perms readers (Expr.comp (Expr.id u) e) :=
    (Expr.top e ℓ * act (nodeTwist T.σ u v ρ) 1, (1, ℓ))
  have hc' : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (Expr.comp (Expr.id u) e)
      ℓ' := ⟨rfl, hc, rfl⟩
  have hU : T.unitL laws mat A readers hreaders ρ (Expr.comp (Expr.id u) e) ℓ' =
      T.unitL laws mat A readers hreaders ρ e ℓ := by
    rw [T.unitL_comp hA ρ (Expr.id u) e ℓ' hc',
      T.unitL_id (laws := laws) (mat := mat) (readers := readers) (hreaders := hreaders) hA ρ u 1 rfl, Matrix.mul_one]
  have hL : W.fullRowOfL T readers hreaders mat A hsize ρ (Expr.comp (Expr.id u) e) ℓ' h s tu _ eu ev c =
      W.fullRowOfL T readers hreaders mat A hsize ρ e ℓ h s tu _ eu ev c := by
    funext q
    unfold fullRowOfL trueRowL
    rw [hU]
  rw [← hL]
  exact W.fullRowOfL_comp T readers hreaders hsize hA hT hR ρ (Expr.id u) e ℓ' hc'
    (T.keepsSelL_id hA u) hs h s tu eu em ev hlm hlv c

/-- **The full row of a tensor product at lifts** (Section 14): the sum over the middle blocks of the tensor maps, the
first arm at the left lift of the output of the second, at the label `top g · act t h` and the twist `t s`. -/
theorem fullRowOfL_tensor (hsize : ∀ b, 0 < M.size b) (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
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
    (c : Fin M.blocks) :
    W.fullRowOfL T readers hreaders mat A hsize ρ (Expr.tensor f g) ℓ h s tu _ eu ev c =
      ∑ c₁, M.tensMap hsize c₁
        (W.fullRowOfL T readers hreaders mat A hsize (leftLift T.σ v' ρ) f ℓ.2.1
          (Expr.top g ℓ.2.2 * act (nodeTwist T.σ u' v' ρ) h) (nodeTwist T.σ u' v' ρ * s) (tu.take u.length) _ e₁ f₁
          c₁)
        (W.fullRowOfL T readers hreaders mat A hsize ρ g ℓ.2.2 h s (tu.drop u.length) _ e₂ f₂ c) := by
  funext q
  unfold fullRowOfL MoritaLines.tensMap
  rw [W.trueRowL_tensor_full T readers hreaders hsize hA hT hR hS ρ f g ℓ hc hsf hsg h s tu eu e₁ e₂ f₁ f₂ ev hlu
    hl₁ hl₂]
  simp only [Finset.sum_apply]
  refine Finset.sum_congr rfl fun c₁ _ => ?_
  rw [Fintype.sum_sigma]

end WordLines

end Lifted

/-! ## The full rows of the datum: the trivial lifts -/

namespace WordLines

variable {M : MoritaLines R laws} (W : WordLines M)

/-- **The full row of a twisted node at the column `c`**: its rows at every input index. -/
def fullRowOf (hsize : ∀ b, 0 < M.size b) {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) (h : R.Perms) (su sv : SelWord R) (eu : su.letters = u)
    (ev : sv.letters = v) (c : Fin M.blocks) : M.FullRow :=
  fun q => W.trueRow hsize e ℓ h su sv eu ev q.1.1 c q.1.2 q.2.1.1 q.2.2.1 q.2.1.2 q.2.2.2

open RecordDatum in
/-- **At the trivial lifts the full rows at lifts are the full rows of the datum.** -/
theorem fullRowOfL_trivial (hsize : ∀ b, 0 < M.size b) (l s : Unit) {u v : List (Fin R.letters)}
    (e : Expr R.signature u v) (ℓ : Expr.Labels R.Perms R.readerCount e) (h : R.Perms) (su sv : SelWord R)
    (eu : su.letters = u) (ev : sv.letters = v) (c : Fin M.blocks) :
    W.fullRowOfL R.trivialLetters R.readerCount trivialLetters_readerCount R.signatureMat (fun _ => 1) hsize l e ℓ h s
      su sv eu ev c = W.fullRowOf hsize e ℓ h su sv eu ev c := by
  funext q
  exact W.trueRowL_trivial hsize l s e ℓ h su sv eu ev _ c _ _ _ _ _

open RecordDatum in
/-- **The full row of a composite** (Section 14). -/
theorem fullRowOf_comp (hsize : ∀ b, 0 < M.size b)
    {u v w : List (Fin R.letters)} (f : Expr R.signature u v) (g : Expr R.signature v w)
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp f g)) (hc : R.ConsistentNode laws (Expr.comp f g) ℓ)
    (hsf : KeepsSel laws couponOut f) (hsg : KeepsSel laws couponOut g) (h : R.Perms) (su : SelWord R)
    (eu : su.letters = u)
    (em : (outSel couponOut f ℓ.2.1 (SelWord.move h su)).letters = v)
    (ew : (outSel couponOut (Expr.comp f g) ℓ (SelWord.move h su)).letters = w)
    (hlm : ∀ s ∈ outSel couponOut f ℓ.2.1 (SelWord.move h su), M.isLine s.1)
    (hlw : ∀ s ∈ outSel couponOut (Expr.comp f g) ℓ (SelWord.move h su), M.isLine s.1) (c : Fin M.blocks) :
    W.fullRowOf hsize (Expr.comp f g) ℓ h su _ eu ew c =
      M.compMap hsize (W.fullRowOf hsize f ℓ.2.1 h su _ eu em c)
        (fun c' => W.fullRowOf hsize g ℓ.2.2 1 (outSel couponOut f ℓ.2.1 (SelWord.move h su))
          (outSel couponOut (Expr.comp f g) ℓ (SelWord.move h su)) em ew c') := by
  have hM : outSel couponOut f ℓ.2.1 (SelWord.move h su) = R.trivialLetters.outSelL R.readerCount
      trivialLetters_readerCount (fun _ => couponOut) () f ℓ.2.1 (R.trivialLetters.moveSel R.readerCount
        trivialLetters_readerCount h (leftLift R.trivialLetters.σ u ()) su) := by
    rw [moveSel_trivial, outSelL_trivial]
  have hW : outSel couponOut (Expr.comp f g) ℓ (SelWord.move h su) = R.trivialLetters.outSelL R.readerCount
      trivialLetters_readerCount (fun _ => couponOut) () (Expr.comp f g) ℓ (R.trivialLetters.moveSel R.readerCount
        trivialLetters_readerCount h (leftLift R.trivialLetters.σ u ()) su) := by
    rw [moveSel_trivial, outSelL_trivial]
  generalize hX : outSel couponOut f ℓ.2.1 (SelWord.move h su) = X at em hlm ⊢
  generalize hZ : outSel couponOut (Expr.comp f g) ℓ (SelWord.move h su) = Z at ew hlw ⊢
  obtain rfl : X = _ := hX.symm.trans hM
  obtain rfl : Z = _ := hZ.symm.trans hW
  have key := W.fullRowOfL_comp R.trivialLetters R.readerCount trivialLetters_readerCount hsize (twistLaws_one R)
    (twistsLetters_trivial (R := R) laws) (twistsReaders_trivial (R := R)) () f g ℓ
    ((R.consistentNode_iff_lift laws _ ℓ).mp hc) ((keepsSel_iff_trivial f).mp hsf) ((keepsSel_iff_trivial g).mp hsg)
    h () su eu em ew (by rw [selWord_trivial]; exact hlm) (by rw [selWord_trivial]; exact hlw) c
  simp only [W.fullRowOfL_trivial] at key
  exact key

open RecordDatum in
/-- **The full row of a tensor product** (Section 14): the sum over the middle blocks of the tensor maps. -/
theorem fullRowOf_tensor (hsize : ∀ b, 0 < M.size b)
    {u v u' v' : List (Fin R.letters)} (f : Expr R.signature u v) (g : Expr R.signature u' v')
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.tensor f g)) (hc : R.ConsistentNode laws (Expr.tensor f g) ℓ)
    (hsf : KeepsSel laws couponOut f) (hsg : KeepsSel laws couponOut g) (h : R.Perms) (su : SelWord R)
    (eu : su.letters = u ++ u')
    (e₁ : SelWord.letters (su.take u.length) = u) (e₂ : SelWord.letters (su.drop u.length) = u')
    (f₁ : (outSel couponOut f ℓ.2.1 (SelWord.move (R.topLabel g ℓ.2.2 * h) (su.take u.length))).letters = v)
    (f₂ : (outSel couponOut g ℓ.2.2 (SelWord.move h (su.drop u.length))).letters = v')
    (ev : (outSel couponOut (Expr.tensor f g) ℓ (SelWord.move h su)).letters = v ++ v')
    (hlu : ∀ s ∈ su.take u.length, M.isLine s.1)
    (hl₁ : ∀ s ∈ outSel couponOut f ℓ.2.1 (SelWord.move (R.topLabel g ℓ.2.2 * h) (su.take u.length)), M.isLine s.1)
    (hl₂ : ∀ s ∈ outSel couponOut g ℓ.2.2 (SelWord.move h (su.drop u.length)), M.isLine s.1) (c : Fin M.blocks) :
    W.fullRowOf hsize (Expr.tensor f g) ℓ h su _ eu ev c =
      ∑ c₁, M.tensMap hsize c₁
        (W.fullRowOf hsize f ℓ.2.1 (R.topLabel g ℓ.2.2 * h) (su.take u.length) _ e₁ f₁ c₁)
        (W.fullRowOf hsize g ℓ.2.2 h (su.drop u.length) _ e₂ f₂ c) := by
  have h₁ : outSel couponOut f ℓ.2.1 (SelWord.move (R.topLabel g ℓ.2.2 * h) (su.take u.length)) =
      R.trivialLetters.outSelL R.readerCount trivialLetters_readerCount (fun _ => couponOut)
        (leftLift R.trivialLetters.σ v' ()) f ℓ.2.1 (R.trivialLetters.moveSel R.readerCount trivialLetters_readerCount
          (Expr.top g ℓ.2.2 * h) (leftLift R.trivialLetters.σ u (leftLift R.trivialLetters.σ v' ()))
          (su.take u.length)) := by
    rw [moveSel_trivial, outSelL_trivial, R.topLabel_eq_top]
  have h₂ : outSel couponOut g ℓ.2.2 (SelWord.move h (su.drop u.length)) =
      R.trivialLetters.outSelL R.readerCount trivialLetters_readerCount (fun _ => couponOut) () g ℓ.2.2
        (R.trivialLetters.moveSel R.readerCount trivialLetters_readerCount h (leftLift R.trivialLetters.σ u' ())
          (su.drop u.length)) := by
    rw [moveSel_trivial, outSelL_trivial]
  have hv : outSel couponOut (Expr.tensor f g) ℓ (SelWord.move h su) =
      R.trivialLetters.outSelL R.readerCount trivialLetters_readerCount (fun _ => couponOut) () (Expr.tensor f g) ℓ
        (R.trivialLetters.moveSel R.readerCount trivialLetters_readerCount h
          (leftLift R.trivialLetters.σ (u ++ u') ()) su) := by
    rw [moveSel_trivial, outSelL_trivial]
  generalize hX₁ : outSel couponOut f ℓ.2.1 (SelWord.move (R.topLabel g ℓ.2.2 * h) (su.take u.length)) = X₁
    at f₁ hl₁ ⊢
  generalize hX₂ : outSel couponOut g ℓ.2.2 (SelWord.move h (su.drop u.length)) = X₂ at f₂ hl₂ ⊢
  generalize hXv : outSel couponOut (Expr.tensor f g) ℓ (SelWord.move h su) = Xv at ev ⊢
  rw [R.topLabel_eq_top]
  obtain rfl : X₁ = _ := hX₁.symm.trans h₁
  obtain rfl : X₂ = _ := hX₂.symm.trans h₂
  obtain rfl : Xv = _ := hXv.symm.trans hv
  have key := W.fullRowOfL_tensor R.trivialLetters R.readerCount trivialLetters_readerCount hsize (twistLaws_one R)
    (twistsLetters_trivial (R := R) laws) (twistsReaders_trivial (R := R)) actsOnSorts_trivial () f g ℓ
    ((R.consistentNode_iff_lift laws _ ℓ).mp hc) ((keepsSel_iff_trivial f).mp hsf) ((keepsSel_iff_trivial g).mp hsg)
    h () su eu e₁ e₂ f₁ f₂ ev (by rw [selWord_trivial]; exact hlu) (by rw [selWord_trivial]; exact hl₁)
    (by rw [selWord_trivial]; exact hl₂) c
  simp only [W.fullRowOfL_trivial] at key
  exact key

end WordLines

end SymPlGH.Evaluation.Odd.Record
