module

public import SymPlGH.Evaluation.Odd.Record.RowsEvalEq
public import SymPlGH.Evaluation.Odd.Record.Row.RowBankLifted
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalLiftedRows
public import SymPlGH.Evaluation.Odd.Record.VisibleClasses
public import SymPlGH.Evaluation.Odd.Record.VisibleTests
public import SymPlGH.Evaluation.Odd.Record.Row.RowReach
public import SymPlGH.Evaluation.Odd.Record.ProbeBend
public import SymPlGH.Evaluation.Odd.Record.ProbeLines

/-!
# The union identities of the rows of the nodes

Lemma 12.9 (at a node of kind O and an arrow column `c` a composition is nonzero exactly
when both children are, and a tensor exactly when the second child is nonzero at `c` and, for the class `H` of `w(c)`,
the first is nonzero at `b_H`; at a node of kind S: `R_(v,c)` is the union over `H` of
`{l^(-1)(c) in H}` and `R_(t,b_H)`), Lemma 15.23 (a composition reads its two children at `c`; a tensor
`f (x) f'` reads its second child at `c` and its first at `w(c)`, where `w` is the block bijection of the
output word of `f'`, so that the input word of `f` is read at the positions moved by the list of the second
branch), Lemma 12.7 (on each visible class of right blocks it is constant whether a column of a native node is
nonzero).

The full row of a node at lifts at a column, at the label and the twist `1` (`WordLines.fullRowOfL`), is nonzero
exactly when the image of some input line is (`WordLines.fullRowOfL_ne_zero_iff_sel`), and it lives on the column at the
right (`WordLines.trueRowL_right_off`). A composite is nonzero exactly when both children are
(`WordLines.fullRowOfL_comp_ne_zero_iff`): the image of an input line under the first child lies on the lines of one
left block at the column, and the second child, intertwining the left multiplications, is zero or injective there.
A tensor product is nonzero exactly when its second child is nonzero at the column and its first child, at the list of
the second branch, is nonzero at the left block of the output word of the second child there
(`WordLines.fullRowOfL_tensor_ne_zero_iff`): the two rows are contracted at the rank-one corner of that block
(`MoritaLines.corner_contract`). The nonvanishing at a column is constant on a visible class
(`WordLines.fullRowOfL_ne_zero_congr`).

* `WordClasses.exists_class_iff`: **a predicate constant on the classes, read at the image of a column, is the union
  over the classes of the word-table fibre and the predicate at the representative**;
* `WordLines.coefOf_castLine_self`, `WordLines.coefOfL_castLineL_self`: the coefficient of a line in itself;
* `WordLines.fullRowOfL_id_ne_zero_iff`: **the identity of a word is nonzero at a column exactly when its selected word
  has a left block there**;
* `WordLines.fullRowOfL_ne_zero_iff_sel`, `WordLines.trueRowL_right_off`: the rows and the images of the input lines;
* `WordLines.fullRowOfL_comp_ne_zero_iff`: **the composite rule**;
* `WordLines.fullRowOfL_ne_zero_congr`: **the nonvanishing at a column is constant on a visible class** (Section 12);
* `MoritaLines.corner_rank_one`, `MoritaLines.corner_idem`, `MoritaLines.corner_contract`: the rank-one corners of a
  multiplicative invertible matrix and the contraction of two vectors fixed by one of them;
* `WordLines.trueRowL_right_corner`, `WordLines.trueRowL_left_move`: the right corner and the left move of a row;
* `WordLines.fullRowOfL_tensor_ne_zero_iff`: **the tensor rule**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-! ## A predicate constant on the classes as a union over the classes -/

namespace WordClasses

variable {n : ℕ} {H : Type} [Group H] {T : LiftedLetters R n H} {M : MoritaLines R laws} (VC : WordClasses T M)

end WordClasses

/-! ## The coefficient of a line in itself -/

namespace WordLines

variable {M : MoritaLines R laws} (W : WordLines M)

/-- **The coefficient of a line of a word of line letters in itself is `1`**, at a pair of its partial bijection. -/
theorem coefOf_castLine_self (sw : SelWord R) (hl : ∀ s ∈ sw, M.isLine s.1) {u : List (Fin R.letters)}
    (e : sw.letters = u) (b c : Fin M.blocks) (hb : M.leftOf sw c = some b) (j : Fin (M.size b))
    (k : Fin (M.size c)) : W.coefOf sw e (W.castLine sw e b c j k) b c j k = 1 := by
  subst e
  unfold coefOf castLine
  simp only [castIdx_rfl, Prod.mk.eta]
  rw [W.line_orth sw b c j k b c j k]
  simp only [and_self, dite_true, hb, ite_true]
  exact div_self (W.norm_ne sw b c hl hb)

variable {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H) (readers : Fin n → ℕ)
  (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)

/-- **The coefficient of a line at a lift in itself is `1`**, at a pair of the partial bijection of a word of line
letters. -/
theorem coefOfL_castLineL_self (tw : TSel readers) (l : H)
    (hl : ∀ s ∈ T.selWord readers hreaders tw l, M.isLine s.1) {u : List (Fin n)} (e : tw.letters = u)
    (b c : Fin M.blocks) (hb : M.leftOf (T.selWord readers hreaders tw l) c = some b) (j : Fin (M.size b))
    (k : Fin (M.size c)) :
    W.coefOfL T readers hreaders tw l e (W.castLineL T readers hreaders tw l e b c j k) b c j k = 1 := by
  have h := W.coefOf_castLine_self (T.selWord readers hreaders tw l) hl (T.letters_selWord readers hreaders tw l e)
    b c hb j k
  unfold coefOfL
  convert h using 2
  funext q
  simp [castLineL]

end WordLines

/-! ## The rows of a node and the images of its input lines -/

namespace WordLines

variable {M : MoritaLines R laws} (W : WordLines M) {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  (readers : Fin n → ℕ) (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms}
  {couponOutL : H → Fin S.coupons → R.Perms → TSel readers → TSel readers}

/-- **The full row of a node is nonzero exactly when the image of some input line is**, when the images are selected
at the output positions and the output word is a word of line letters. -/
theorem fullRowOfL_ne_zero_iff_sel (hsize : ∀ b, 0 < M.size b) (ρ : H) {u v : List (Fin n)} (e : Expr S u v)
    (ℓ : Expr.Labels R.Perms readers e) (h : R.Perms) (s : H) (tu tv : TSel readers) (eu : tu.letters = u)
    (ev : tv.letters = v) (hl : ∀ x ∈ T.selWord readers hreaders tv (leftLift T.σ v ρ), M.isLine x.1)
    (c : Fin M.blocks)
    (hsel : ∀ (b : Fin M.blocks) (j : Fin (M.size b)), T.selAtL laws v (leftLift T.σ v ρ) tv.pos *ᵥ
      (T.unitL laws mat A readers hreaders ρ e ℓ *ᵥ
        (((R.slotAction h * A s) ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) *ᵥ
          W.castLineL T readers hreaders tu (leftLift T.σ u ρ * s) eu b c j ⟨0, hsize c⟩)) =
      T.unitL laws mat A readers hreaders ρ e ℓ *ᵥ
        (((R.slotAction h * A s) ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) *ᵥ
          W.castLineL T readers hreaders tu (leftLift T.σ u ρ * s) eu b c j ⟨0, hsize c⟩)) :
    W.fullRowOfL T readers hreaders mat A hsize ρ e ℓ h s tu tv eu ev c ≠ 0 ↔
      ∃ (b : Fin M.blocks) (j : Fin (M.size b)), T.unitL laws mat A readers hreaders ρ e ℓ *ᵥ
        (((R.slotAction h * A s) ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) *ᵥ
          W.castLineL T readers hreaders tu (leftLift T.σ u ρ * s) eu b c j ⟨0, hsize c⟩) ≠ 0 := by
  constructor
  · intro hne
    by_contra hall
    push Not at hall
    apply hne
    funext q
    unfold fullRowOfL trueRowL
    rw [hall q.1.1 q.1.2, W.coefOfL_zero]
    rfl
  · rintro ⟨b, j, hy⟩ h0
    apply hy
    rw [W.expand_coefOfL T readers hreaders tv (leftLift T.σ v ρ) hl ev _ (hsel b j)]
    refine Finset.sum_eq_zero fun b' _ => Finset.sum_eq_zero fun c' _ => Finset.sum_eq_zero fun j' _ =>
      Finset.sum_eq_zero fun k' _ => ?_
    have hq := congrFun h0 (⟨b, j⟩, (⟨b', j'⟩, ⟨c', k'⟩))
    unfold fullRowOfL trueRowL at hq
    simp only [Pi.zero_apply] at hq
    rw [hq, zero_smul]

/-- **The row of a node at the label and the twist `1` lives on the column at the right** (Theorem 13.30 at lifts): the
coefficients of the image of an input line at another right block, or at another right index, vanish. -/
theorem trueRowL_right_off (hsize : ∀ b, 0 < M.size b) (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hR : TwistsReaders A T readers hreaders) (ρ : H) {u v : List (Fin n)} (e : Expr S u v)
    (ℓ : Expr.Labels R.Perms readers e)
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ e ℓ)
    (hs : T.KeepsSelL readers hreaders couponOutL laws mat A act e) (tu : TSel readers) (eu : tu.letters = u)
    (ev : (T.outSelL readers hreaders couponOutL ρ e ℓ
      (T.moveSel readers hreaders 1 (leftLift T.σ u ρ) tu)).letters = v)
    (hl : ∀ x ∈ T.selWord readers hreaders (T.outSelL readers hreaders couponOutL ρ e ℓ
      (T.moveSel readers hreaders 1 (leftLift T.σ u ρ) tu)) (leftLift T.σ v ρ), M.isLine x.1)
    (b c : Fin M.blocks) (j : Fin (M.size b)) (b' c' : Fin M.blocks) (j' : Fin (M.size b')) (k' : Fin (M.size c'))
    (hoff : ¬ (c' = c ∧ k'.val = 0)) :
    W.trueRowL T readers hreaders mat A hsize ρ e ℓ 1 1 tu _ eu ev b c j b' c' j' k' = 0 := by
  unfold trueRowL
  rcases W.coefOfL_image_corners T readers hreaders hA hT hR ρ e ℓ hc hs 1 1 tu eu ev hl b c j ⟨0, hsize c⟩ with
    h0 | ⟨μ, b₀, p, c₀, r, hμ⟩
  · exact h0 b' c' j' k'
  · rw [hμ b' c' j' k']
    have hright : (if hc' : c₀ = c' then M.coord ((R.slotAction 1 * A 1) *ᵥ M.unit c ⟨0, hsize c⟩ ⟨0, hsize c⟩) c'
        (hc' ▸ r) k' else 0) = 0 := by
      split_ifs with hc'
      · rw [laws.slotAction_one, hA.one, Matrix.one_mul, Matrix.one_mulVec, M.coord_unit]
        split_ifs with hcc hjk
        · exfalso
          apply hoff
          refine ⟨hcc.symm, ?_⟩
          subst hcc
          have := hjk.2
          rw [← this]
        · rfl
        · rfl
      · rfl
    rw [hright, mul_zero, mul_zero]

/-- The image of an input line at the label and the twist `1` is the image under the value at the unit. -/
theorem image_one (hA : TwistLaws R A act) (ρ : H) {u v : List (Fin n)} (e : Expr S u v)
    (ℓ : Expr.Labels R.Perms readers e) (y : R.Reg × WordIdx T.dim u → L.K) :
    T.unitL laws mat A readers hreaders ρ e ℓ *ᵥ
        (((R.slotAction 1 * A 1) ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) *ᵥ y) =
      T.unitL laws mat A readers hreaders ρ e ℓ *ᵥ y := by
  rw [laws.slotAction_one, hA.one, Matrix.one_mul, Matrix.one_kronecker_one, Matrix.one_mulVec]

/-- **The value at the unit intertwines the left multiplications** at the label and the twist `1`: `X (L_z ⊗ 1) =
(L_(φ z) ⊗ 1) X`, `φ = α_top A_t` the stored list of the node. -/
theorem unitL_leftMul (hA : TwistLaws R A act) (ρ : H) {u v : List (Fin n)} (e : Expr S u v)
    (ℓ : Expr.Labels R.Perms readers e) (z : R.Reg → L.K) (y : R.Reg × WordIdx T.dim u → L.K) :
    T.unitL laws mat A readers hreaders ρ e ℓ *ᵥ
        ((leftMulR (R.regAlgebra laws) z ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) *ᵥ y) =
      (leftMulR (R.regAlgebra laws) ((R.slotAction (Expr.top e ℓ) * A (nodeTwist T.σ u v ρ)) *ᵥ z) ⊗ₖ
          (1 : Matrix (WordIdx T.dim v) (WordIdx T.dim v) L.K)) *ᵥ
        (T.unitL laws mat A readers hreaders ρ e ℓ *ᵥ y) := by
  have key := unitL_slot_leftMul T readers hreaders (laws := laws) (mat := mat) hA ρ e ℓ 1 1 z
  rw [laws.slotAction_one, hA.one, Matrix.one_mul, Matrix.one_kronecker_one, Matrix.one_mul, Matrix.mul_one,
    Matrix.mul_one] at key
  rw [Matrix.mulVec_mulVec, key, ← Matrix.mulVec_mulVec]

/-- **A selected vector living on the column `c` at the right index `0` is the combination of the lines of the left
block of `c`** at that column. -/
theorem eq_sum_column (hsize : ∀ b, 0 < M.size b) (tw : TSel readers) (l : H)
    (hl : ∀ s ∈ T.selWord readers hreaders tw l, M.isLine s.1) {u : List (Fin n)} (e : tw.letters = u)
    (y : R.Reg × WordIdx T.dim u → L.K) (hy : T.selAtL laws u l tw.pos *ᵥ y = y) (c : Fin M.blocks)
    (hcol : ∀ (b c' : Fin M.blocks) (j : Fin (M.size b)) (k : Fin (M.size c')), (c' ≠ c ∨ k.val ≠ 0) →
      W.coefOfL T readers hreaders tw l e y b c' j k = 0)
    (b : Fin M.blocks) (hb : M.leftOf (T.selWord readers hreaders tw l) c = some b) :
    y = ∑ j : Fin (M.size b), W.coefOfL T readers hreaders tw l e y b c j ⟨0, hsize c⟩ •
      W.castLineL T readers hreaders tw l e b c j ⟨0, hsize c⟩ := by
  conv_lhs => rw [W.expand_coefOfL T readers hreaders tw l hl e y hy]
  rw [Finset.sum_eq_single b]
  · rw [Finset.sum_eq_single c]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single ⟨0, hsize c⟩]
      · intro k _ hk
        rw [hcol b c j k (Or.inr fun h => hk (Fin.ext h)), zero_smul]
      · simp
    · intro c' _ hc'
      refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ?_
      rw [hcol b c' j k (Or.inl hc'), zero_smul]
    · simp
  · intro b' _ hb'
    refine Finset.sum_eq_zero fun c' _ => Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ?_
    by_cases hc' : c' = c
    · subst hc'
      rw [W.coefOfL_off T readers hreaders tw l e y b' c'
        (by rw [hb]; exact fun h => hb' (Option.some.inj h).symm) j k, zero_smul]
    · rw [hcol b' c' j k (Or.inl hc'), zero_smul]
  · simp

/-- **A matrix unit of the left block moves a combination of the lines of a column to one line.** -/
theorem leftMul_unit_sum (tw : TSel readers) (l : H) {u : List (Fin n)} (e : tw.letters = u) (b c : Fin M.blocks)
    (k : Fin (M.size c)) (a : Fin (M.size b) → L.K) (j₀ j₁ : Fin (M.size b)) :
    (leftMulR (R.regAlgebra laws) (M.unit b j₀ j₁) ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) *ᵥ
        (∑ j : Fin (M.size b), a j • W.castLineL T readers hreaders tw l e b c j k) =
      a j₁ • W.castLineL T readers hreaders tw l e b c j₀ k := by
  rw [Matrix.mulVec_sum]
  simp only [Matrix.mulVec_smul, W.leftMul_castLineL T readers hreaders]
  rw [Finset.sum_eq_single j₁]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

/-- **The identity of a word is nonzero at a column exactly when its selected word has a left block there** (the word
leaves of Lemma 12.9: the row of the identity at `c` is the coefficient of each input line in itself). -/
theorem fullRowOfL_id_ne_zero_iff (hsize : ∀ b, 0 < M.size b) (hA : TwistLaws R A act) (ρ : H) (w : List (Fin n))
    (tu : TSel readers) (eu : tu.letters = w)
    (hl : ∀ x ∈ T.selWord readers hreaders tu (leftLift T.σ w ρ), M.isLine x.1) (c : Fin M.blocks) :
    W.fullRowOfL T readers hreaders mat A hsize ρ (Expr.id (S := S) w) (1 : R.Perms) 1 1 tu tu eu eu c ≠ 0 ↔
      (M.leftOf (T.selWord readers hreaders tu (leftLift T.σ w ρ)) c).isSome := by
  have hU : T.unitL laws mat A readers hreaders ρ (Expr.id (S := S) w) (1 : R.Perms) = 1 :=
    T.unitL_id hA ρ w 1 rfl
  have hrow : ∀ (b : Fin M.blocks) (j : Fin (M.size b)) (b' c' : Fin M.blocks) (j' : Fin (M.size b'))
      (k' : Fin (M.size c')),
      W.trueRowL T readers hreaders mat A hsize ρ (Expr.id (S := S) w) (1 : R.Perms) 1 1 tu tu eu eu b c j b' c' j'
          k' =
        W.coefOfL T readers hreaders tu (leftLift T.σ w ρ) eu
          (W.castLineL T readers hreaders tu (leftLift T.σ w ρ) eu b c j ⟨0, hsize c⟩) b' c' j' k' := by
    intro b j b' c' j' k'
    unfold trueRowL
    rw [image_one T readers hreaders hA, hU, Matrix.one_mulVec, mul_one]
  constructor
  · intro hne
    by_contra hnone
    apply hne
    funext q
    unfold fullRowOfL
    rw [hrow, W.castLineL_off T readers hreaders tu _ eu q.1.1 c
      (fun h => hnone (by rw [h]; rfl)), W.coefOfL_zero]
    rfl
  · intro hs h0
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hs
    have hq := congrFun h0 (⟨b, ⟨0, hsize b⟩⟩, (⟨b, ⟨0, hsize b⟩⟩, ⟨c, ⟨0, hsize c⟩⟩))
    unfold fullRowOfL at hq
    simp only [Pi.zero_apply] at hq
    rw [hrow, W.coefOfL_castLineL_self T readers hreaders tu _ hl eu b c hb] at hq
    exact one_ne_zero hq

/-- **The composite rule** (Lemma 12.9 at a node of kind O; Lemma 15.23: a composition reads both children at `c`): a
composite is nonzero at a column exactly when both children are. The image of an input line under
the first child lies on the lines
of the left block of the column; the second child intertwines the left multiplications, so a matrix unit moves that
image to a nonzero multiple of one line, whose image is nonzero when the row of the second child is. -/
theorem fullRowOfL_comp_ne_zero_iff (hsize : ∀ b, 0 < M.size b) (hA : TwistLaws R A act)
    (hT : TwistsLetters A T laws) (hR : TwistsReaders A T readers hreaders) (ρ : H) {u v w : List (Fin n)}
    (f : Expr S u v) (g : Expr S v w) (ℓ : Expr.Labels R.Perms readers (Expr.comp f g))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (Expr.comp f g) ℓ)
    (hsf : T.KeepsSelL readers hreaders couponOutL laws mat A act f)
    (hsg : T.KeepsSelL readers hreaders couponOutL laws mat A act g) (tu : TSel readers) (eu : tu.letters = u)
    (em : (T.outSelL readers hreaders couponOutL ρ f ℓ.2.1
      (T.moveSel readers hreaders 1 (leftLift T.σ u ρ) tu)).letters = v)
    (ew : (T.outSelL readers hreaders couponOutL ρ (Expr.comp f g) ℓ
      (T.moveSel readers hreaders 1 (leftLift T.σ u ρ) tu)).letters = w)
    (hlm : ∀ x ∈ T.selWord readers hreaders (T.outSelL readers hreaders couponOutL ρ f ℓ.2.1
      (T.moveSel readers hreaders 1 (leftLift T.σ u ρ) tu)) (leftLift T.σ v ρ), M.isLine x.1)
    (hlw : ∀ x ∈ T.selWord readers hreaders (T.outSelL readers hreaders couponOutL ρ (Expr.comp f g) ℓ
      (T.moveSel readers hreaders 1 (leftLift T.σ u ρ) tu)) (leftLift T.σ w ρ), M.isLine x.1) (c : Fin M.blocks) :
    W.fullRowOfL T readers hreaders mat A hsize ρ (Expr.comp f g) ℓ 1 1 tu _ eu ew c ≠ 0 ↔
      W.fullRowOfL T readers hreaders mat A hsize ρ f ℓ.2.1 1 1 tu _ eu em c ≠ 0 ∧
        W.fullRowOfL T readers hreaders mat A hsize ρ g ℓ.2.2 1 1
          (T.outSelL readers hreaders couponOutL ρ f ℓ.2.1 (T.moveSel readers hreaders 1 (leftLift T.σ u ρ) tu)) _
          em ew c ≠ 0 := by
  set tvf := T.outSelL readers hreaders couponOutL ρ f ℓ.2.1 (T.moveSel readers hreaders 1 (leftLift T.σ u ρ) tu)
    with htvf
  -- the selections of the images
  have hselF := fun (b : Fin M.blocks) (j : Fin (M.size b)) =>
    W.image_selL T readers hreaders hA hT hR ρ f ℓ.2.1 hc.1 hsf 1 1 tu eu b c j ⟨0, hsize c⟩
  have hsg' := hsg ρ ℓ.2.2 tvf em hc.2.1
  have hsgv : ∀ y : R.Reg × WordIdx T.dim v → L.K,
      T.selAtL laws w (leftLift T.σ w ρ) (T.outSelL readers hreaders couponOutL ρ g ℓ.2.2 tvf).pos *ᵥ
          (T.unitL laws mat A readers hreaders ρ g ℓ.2.2 *ᵥ (T.selAtL laws v (leftLift T.σ v ρ) tvf.pos *ᵥ y)) =
        T.unitL laws mat A readers hreaders ρ g ℓ.2.2 *ᵥ (T.selAtL laws v (leftLift T.σ v ρ) tvf.pos *ᵥ y) := by
    intro y
    simp only [Matrix.mulVec_mulVec]
    rw [hsg']
  have hselG : ∀ (b' : Fin M.blocks) (j' : Fin (M.size b')),
      T.selAtL laws w (leftLift T.σ w ρ) (T.outSelL readers hreaders couponOutL ρ g ℓ.2.2 tvf).pos *ᵥ
        (T.unitL laws mat A readers hreaders ρ g ℓ.2.2 *ᵥ
          (((R.slotAction 1 * A 1) ⊗ₖ (1 : Matrix (WordIdx T.dim v) (WordIdx T.dim v) L.K)) *ᵥ
            W.castLineL T readers hreaders tvf (leftLift T.σ v ρ * 1) em b' c j' ⟨0, hsize c⟩)) =
      T.unitL laws mat A readers hreaders ρ g ℓ.2.2 *ᵥ
        (((R.slotAction 1 * A 1) ⊗ₖ (1 : Matrix (WordIdx T.dim v) (WordIdx T.dim v) L.K)) *ᵥ
          W.castLineL T readers hreaders tvf (leftLift T.σ v ρ * 1) em b' c j' ⟨0, hsize c⟩) := by
    intro b' j'
    rw [image_one T readers hreaders hA, mul_one, ← W.castLineL_sel T readers hreaders tvf (leftLift T.σ v ρ) em b' c
      j' ⟨0, hsize c⟩]
    exact hsgv _
  have hU := T.unitL_comp (hreaders := hreaders) hA ρ f g ℓ hc
  have hselC : ∀ (b : Fin M.blocks) (j : Fin (M.size b)),
      T.selAtL laws w (leftLift T.σ w ρ) (T.outSelL readers hreaders couponOutL ρ (Expr.comp f g) ℓ
          (T.moveSel readers hreaders 1 (leftLift T.σ u ρ) tu)).pos *ᵥ
        (T.unitL laws mat A readers hreaders ρ (Expr.comp f g) ℓ *ᵥ
          (((R.slotAction 1 * A 1) ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) *ᵥ
            W.castLineL T readers hreaders tu (leftLift T.σ u ρ * 1) eu b c j ⟨0, hsize c⟩)) =
      T.unitL laws mat A readers hreaders ρ (Expr.comp f g) ℓ *ᵥ
        (((R.slotAction 1 * A 1) ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) *ᵥ
          W.castLineL T readers hreaders tu (leftLift T.σ u ρ * 1) eu b c j ⟨0, hsize c⟩) := by
    intro b j
    rw [hU, ← Matrix.mulVec_mulVec, ← hselF b j]
    exact hsgv _
  rw [W.fullRowOfL_ne_zero_iff_sel T readers hreaders hsize ρ (Expr.comp f g) ℓ 1 1 tu _ eu ew hlw c hselC,
    W.fullRowOfL_ne_zero_iff_sel T readers hreaders hsize ρ f ℓ.2.1 1 1 tu tvf eu em hlm c hselF,
    W.fullRowOfL_ne_zero_iff_sel T readers hreaders hsize ρ g ℓ.2.2 1 1 tvf _ em ew hlw c hselG]
  simp only [hU, ← Matrix.mulVec_mulVec]
  -- the right support of the images of the first child
  have hcol : ∀ (b : Fin M.blocks) (j : Fin (M.size b)) (b' c' : Fin M.blocks) (j' : Fin (M.size b'))
      (k' : Fin (M.size c')), (c' ≠ c ∨ k'.val ≠ 0) →
      W.coefOfL T readers hreaders tvf (leftLift T.σ v ρ) em
        (T.unitL laws mat A readers hreaders ρ f ℓ.2.1 *ᵥ
          (((R.slotAction 1 * A 1) ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) *ᵥ
            W.castLineL T readers hreaders tu (leftLift T.σ u ρ * 1) eu b c j ⟨0, hsize c⟩)) b' c' j' k' = 0 := by
    intro b j b' c' j' k' hoff
    exact W.trueRowL_right_off T readers hreaders hsize hA hT hR ρ f ℓ.2.1 hc.1 hsf tu eu em hlm b c j b' c' j' k'
      (fun h => hoff.elim (fun h' => h' h.1) (fun h' => h' h.2))
  constructor
  · rintro ⟨b, j, hC⟩
    have hF : T.unitL laws mat A readers hreaders ρ f ℓ.2.1 *ᵥ
        (((R.slotAction 1 * A 1) ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) *ᵥ
          W.castLineL T readers hreaders tu (leftLift T.σ u ρ * 1) eu b c j ⟨0, hsize c⟩) ≠ 0 := by
      intro h0
      apply hC
      rw [h0, Matrix.mulVec_zero]
    refine ⟨⟨b, j, hF⟩, ?_⟩
    by_contra hall
    push Not at hall
    apply hC
    rw [W.expand_coefOfL T readers hreaders tvf (leftLift T.σ v ρ) hlm em _ (hselF b j), Matrix.mulVec_sum]
    refine Finset.sum_eq_zero fun b' _ => ?_
    rw [Matrix.mulVec_sum]
    refine Finset.sum_eq_zero fun c' _ => ?_
    rw [Matrix.mulVec_sum]
    refine Finset.sum_eq_zero fun j' _ => ?_
    rw [Matrix.mulVec_sum]
    refine Finset.sum_eq_zero fun k' _ => ?_
    rw [Matrix.mulVec_smul]
    by_cases hk : c' = c ∧ k'.val = 0
    · obtain ⟨hcc, hk0⟩ := hk
      subst hcc
      have hk' : k' = ⟨0, hsize c'⟩ := Fin.ext hk0
      subst hk'
      have h1 := hall b' j'
      rw [image_one T readers hreaders hA, mul_one] at h1
      rw [h1, smul_zero]
    · rw [hcol b j b' c' j' k' (by tauto), zero_smul]
  · rintro ⟨⟨b, j, hF⟩, ⟨b₀, j₀, hG⟩⟩
    refine ⟨b, j, ?_⟩
    set y := T.unitL laws mat A readers hreaders ρ f ℓ.2.1 *ᵥ
      (((R.slotAction 1 * A 1) ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) *ᵥ
        W.castLineL T readers hreaders tu (leftLift T.σ u ρ * 1) eu b c j ⟨0, hsize c⟩) with hy
    rw [image_one T readers hreaders hA, mul_one] at hG
    -- the left block of the column on the output of the first child
    have hb₀ : M.leftOf (T.selWord readers hreaders tvf (leftLift T.σ v ρ)) c = some b₀ := by
      by_contra hne
      apply hG
      rw [W.castLineL_off T readers hreaders tvf _ em b₀ c hne, Matrix.mulVec_zero]
    have hyexp := W.eq_sum_column T readers hreaders hsize tvf (leftLift T.σ v ρ) hlm em y (hselF b j) c
      (fun b' c' j' k' hoff => hcol b j b' c' j' k' hoff) b₀ hb₀
    -- a nonzero coefficient of the image
    obtain ⟨j₁, hj₁⟩ : ∃ j₁ : Fin (M.size b₀),
        W.coefOfL T readers hreaders tvf (leftLift T.σ v ρ) em y b₀ c j₁ ⟨0, hsize c⟩ ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hF
      rw [hyexp]
      exact Finset.sum_eq_zero fun j' _ => by rw [hall j', zero_smul]
    intro h0
    have hmove := W.leftMul_unit_sum T readers hreaders tvf (leftLift T.σ v ρ) em b₀ c ⟨0, hsize c⟩
      (fun j' => W.coefOfL T readers hreaders tvf (leftLift T.σ v ρ) em y b₀ c j' ⟨0, hsize c⟩) j₀ j₁
    rw [← hyexp] at hmove
    have hint := unitL_leftMul T readers hreaders (laws := laws) (mat := mat) hA ρ g ℓ.2.2 (M.unit b₀ j₀ j₁) y
    rw [hmove, Matrix.mulVec_smul, h0, Matrix.mulVec_zero] at hint
    exact hG ((smul_eq_zero.mp hint).resolve_left hj₁)

end WordLines

/-! ## The nonvanishing of a row is constant on the visible classes -/

namespace LiftedLetters

variable {M : MoritaLines R laws} {n : ℕ} {H : Type} [Group H] {T : LiftedLetters R n H}

/-- **The selected word of a selection of line letters is a bijection of the blocks** (Section 14). -/
theorem TotalLines.exists_perm_selWord {dual : Fin n → Fin n} (hL : T.TotalLines M dual) (readers : Fin n → ℕ)
    (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) :
    ∀ (tu : TSel readers) (l : H), (∀ x ∈ T.selWord readers hreaders tu l, M.isLine x.1) →
      ∃ e : Equiv.Perm (Fin M.blocks), ∀ c, M.leftOf (T.selWord readers hreaders tu l) c = some (e c)
  | [], _, _ => ⟨1, fun _ => rfl⟩
  | ⟨a, i⟩ :: rest, l, hl => by
      have hx : M.isLine (T.lo l a) := hl _ List.mem_cons_self
      obtain ⟨e, he⟩ := exists_perm_selWord hL readers hreaders rest (T.σ a * l)
        (fun x hx' => hl x (List.mem_cons_of_mem _ hx'))
      obtain ⟨ex, hex⟩ := hL.exists_equiv l a hx (finCongr (hreaders l a).symm i)
      refine ⟨e.trans ex, fun c => ?_⟩
      have happ := MoritaLines.leftOf_append (M := M) [⟨T.lo l a, finCongr (hreaders l a).symm i⟩]
        (T.selWord readers hreaders rest (T.σ a * l)) c
      change M.leftOf ([⟨T.lo l a, finCongr (hreaders l a).symm i⟩] ++
        T.selWord readers hreaders rest (T.σ a * l)) c = _
      rw [happ, he c, Option.bind_some, hex]
      rfl

end LiftedLetters

namespace WordLines

variable {M : MoritaLines R laws} (W : WordLines M) {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  (readers : Fin n → ℕ) (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms}
  {couponOutL : H → Fin S.coupons → R.Perms → TSel readers → TSel readers}

/-- **Whether the full row of a node is nonzero is constant on a visible class of its columns** (Lemma 12.7: whether a
column of a native node is nonzero is constant on every visible class of right blocks, and the diagonal
`G(λ, λ)` is a test). The row is nonzero at a column exactly when the Gram operator of the bent probe of the node is
nonzero at the image of the column under the input word (`twGramAt_bentProbe_ne_zero_iff`, the input word being a
bijection of the blocks), and that is constant on the visible class of the image (`twX_colMat_ne_zero_congr`), which the
input word carries the class of the column into (`WordClasses.word_congr`). -/
theorem fullRowOfL_ne_zero_congr [Finite H] (hsize : ∀ b, 0 < M.size b) (hA : TwistLaws R A act)
    (hT : TwistsLetters A T laws) (hR : TwistsReaders A T readers hreaders) (K : LoopCaps R laws T S mat A)
    {dual : Fin n → Fin n} (hL : T.TotalLines M dual) (Mr : LiftMirrors R T.dim S mat) (w : List (Fin n))
    {v : List (Fin n)} (tu : TSel readers) (h : tu.letters = dualRev K.dual w) (e : Expr S (dualRev K.dual w) v)
    (ρ : H) (ν : Expr.Labels R.Perms readers (Bend.cupW K.dual K.cupE w)) (hν : Expr.IsOnes _ ν)
    (ℓ : Expr.Labels R.Perms readers e)
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers (leftLift T.σ w ρ) e ℓ)
    (hs : T.KeepsSelL readers hreaders couponOutL laws mat A act e)
    (ev : (T.outSelL readers hreaders couponOutL (leftLift T.σ w ρ) e ℓ
      (T.moveSel readers hreaders 1 (leftLift T.σ (dualRev K.dual w) (leftLift T.σ w ρ)) tu)).letters = v)
    (hl : ∀ x ∈ T.selWord readers hreaders (T.outSelL readers hreaders couponOutL (leftLift T.σ w ρ) e ℓ
      (T.moveSel readers hreaders 1 (leftLift T.σ (dualRev K.dual w) (leftLift T.σ w ρ)) tu))
        (leftLift T.σ v (leftLift T.σ w ρ)), M.isLine x.1)
    (hlu : ∀ x ∈ T.selWord readers hreaders tu (leftLift T.σ (dualRev K.dual w) (leftLift T.σ w ρ)), M.isLine x.1)
    (hP : Mr.Good (Expr.bentProbe K.dual K.cupE w (Expr.comp (SymPlGH.Record.Direct.readsOn (S := S)
      (dualRev K.dual w)) e))) {c c' : Fin M.blocks}
    (hcl : (K.visibleClasses readers hreaders M hA hT hL).classOf (leftLift T.σ w ρ) c =
      (K.visibleClasses readers hreaders M hA hT hL).classOf (leftLift T.σ w ρ) c') :
    W.fullRowOfL T readers hreaders mat A hsize (leftLift T.σ w ρ) e ℓ 1 1 tu _ h ev c ≠ 0 ↔
      W.fullRowOfL T readers hreaders mat A hsize (leftLift T.σ w ρ) e ℓ 1 1 tu _ h ev c' ≠ 0 := by
  have hρρ : leftLift T.σ (dualRev K.dual w) (leftLift T.σ w ρ) = ρ := by
    rw [← leftLift_append, leftLift, wordPerm_append, wordPerm_dualRev T.σ K.dual K.sigma_dual w, mul_inv_cancel,
      inv_one, one_mul]
  obtain ⟨ein, hein⟩ := hL.exists_perm_selWord readers hreaders tu _ hlu
  have hprobe : ∀ x : Fin M.blocks,
      W.fullRowOfL T readers hreaders mat A hsize (leftLift T.σ w ρ) e ℓ 1 1 tu _ h ev x ≠ 0 ↔
        twX R laws T mat A readers (T.liftedReader readers hreaders) ρ
            (Expr.bentProbe K.dual K.cupE w (Expr.comp (SymPlGH.Record.Direct.readsOn (S := S)
              (dualRev K.dual w)) e))
            (Expr.bentProbeLabels K.dual K.cupE w _ ν (Expr.top e ℓ, Expr.selReadsLabelsOn _ tu h, ℓ)) *
          twColMat (T := T) M (ein x) ≠ 0 := by
    intro x
    rw [← twGramAt_ne_zero_iff, W.twGramAt_bentProbe_ne_zero_iff T readers hreaders hsize hA hT hR K.dual K.cupE
      K.forcedBy_cupE K.untwisted_cupE K.dim_dual K.value_cupE w tu h e ρ ν hν ℓ hc hs ev hl hlu (ein x)]
    constructor
    · intro hx
      exact ⟨x, hein x, hx⟩
    · rintro ⟨x₀, hx₀, hrow⟩
      have hxx : x₀ = x := ein.injective (Option.some.inj ((hein x₀).symm.trans hx₀))
      rwa [hxx] at hrow
  rw [hprobe c, hprobe c']
  obtain ⟨pos, hpos⟩ := exists_selectedAt (T.word (dualRev K.dual w)
      (leftLift T.σ (dualRev K.dual w) (leftLift T.σ w ρ)))
    (T.selWord readers hreaders tu (leftLift T.σ (dualRev K.dual w) (leftLift T.σ w ρ)))
    (T.letters_selWord readers hreaders tu _ h)
  have hline : ∀ x ∈ T.word (dualRev K.dual w) (leftLift T.σ (dualRev K.dual w) (leftLift T.σ w ρ)), M.isLine x := by
    intro x hx
    rw [← T.letters_selWord readers hreaders tu _ h] at hx
    obtain ⟨s, hs', rfl⟩ := List.mem_map.mp hx
    exact hlu s hs'
  have hright := wordPerm_mul_leftLift T.σ (dualRev K.dual w) (leftLift T.σ w ρ)
  have hwc := (K.visibleClasses readers hreaders M hA hT hL).word_congr (dualRev K.dual w) _ pos hline c c'
    (by rw [hright]; exact hcl) (by rw [hright]; rfl)
  rw [hpos, hein c, hein c', Option.bind_some, Option.bind_some, hρρ] at hwc
  exact K.twX_colMat_ne_zero_congr M hA hT hL Mr _ hP _ hwc

end WordLines

/-! ## A rank-one corner and the contraction at a middle block -/

namespace MoritaLines

variable {M : MoritaLines R laws}

include laws in
/-- **The image of the first matrix unit under a multiplicative invertible matrix is a rank-one corner**: its
coordinates at a block satisfy `Q_(i,a) Q_(b,k) = λ_(a,b) Q_(i,k)`, `λ_(a,b)` the coordinate of `ψ' e_(a,b)` at the
first matrix unit (`mul_unit_corner`, read through the sandwiches of matrix units). -/
theorem corner_rank_one {ψ ψ' : Matrix R.Reg R.Reg L.K} (hψ : ψ * R.mul = R.mul * (ψ ⊗ₖ ψ)) (hinv : ψ * ψ' = 1)
    (c d : Fin M.blocks) (i a b k : Fin (M.size d)) :
    M.coord (ψ *ᵥ M.corner c) d i a * M.coord (ψ *ᵥ M.corner c) d b k =
      M.coord (ψ' *ᵥ M.unit d a b) c ⟨0, M.size_pos c⟩ ⟨0, M.size_pos c⟩ * M.coord (ψ *ᵥ M.corner c) d i k := by
  have hcorner := M.mul_unit_corner hψ hinv c ⟨0, M.size_pos c⟩ (M.unit d a b)
  have e1 : R.prod (R.prod (M.unit d i i) (R.prod (R.prod (ψ *ᵥ M.corner c) (M.unit d a b)) (ψ *ᵥ M.corner c)))
      (M.unit d k k) = (M.coord (ψ *ᵥ M.corner c) d i a * M.coord (ψ *ᵥ M.corner c) d b k) • M.unit d i k := by
    rw [← R.prod_assoc laws (M.unit d i i), ← R.prod_assoc laws (M.unit d i i), M.unit_sandwich d i i a b,
      R.prod_smul_left, R.prod_smul_left, M.unit_sandwich d i b k k, smul_smul]
  have e2 : R.prod (R.prod (M.unit d i i) (R.prod (R.prod (ψ *ᵥ M.corner c) (M.unit d a b)) (ψ *ᵥ M.corner c)))
      (M.unit d k k) = (M.coord (ψ' *ᵥ M.unit d a b) c ⟨0, M.size_pos c⟩ ⟨0, M.size_pos c⟩ *
        M.coord (ψ *ᵥ M.corner c) d i k) • M.unit d i k := by
    rw [hcorner, R.prod_smul_right, R.prod_smul_left, M.unit_sandwich d i i k k, smul_smul]
  rw [e1] at e2
  exact smul_left_injective L.K (M.unit_ne d i k) e2

include laws in
/-- **The corner is idempotent in its coordinates**: `∑_m Q_(i,m) Q_(m,k) = Q_(i,k)` at the block of the corner. -/
theorem corner_idem {ψ : Matrix R.Reg R.Reg L.K} (hψ : ψ * R.mul = R.mul * (ψ ⊗ₖ ψ)) (c d : Fin M.blocks)
    (hd : R.prod (M.blockUnit d) (ψ *ᵥ M.corner c) = ψ *ᵥ M.corner c) (i k : Fin (M.size d)) :
    ∑ m, M.coord (ψ *ᵥ M.corner c) d i m * M.coord (ψ *ᵥ M.corner c) d m k = M.coord (ψ *ᵥ M.corner c) d i k := by
  have hQQ : R.prod (ψ *ᵥ M.corner c) (ψ *ᵥ M.corner c) = ψ *ᵥ M.corner c := by
    rw [← R.mulVec_prod_of_mul_eq laws hψ, M.prod_unit_same, ite_eq_left rfl]
  have e1 : R.prod (R.prod (M.unit d i i) (R.prod (ψ *ᵥ M.corner c) (ψ *ᵥ M.corner c))) (M.unit d k k) =
      M.coord (ψ *ᵥ M.corner c) d i k • M.unit d i k := by
    rw [hQQ, M.unit_sandwich d i i k k]
  have hsplit : R.prod (ψ *ᵥ M.corner c) (ψ *ᵥ M.corner c) =
      ∑ m, R.prod (R.prod (ψ *ᵥ M.corner c) (M.unit d m m)) (ψ *ᵥ M.corner c) := by
    calc R.prod (ψ *ᵥ M.corner c) (ψ *ᵥ M.corner c)
        = R.prod (ψ *ᵥ M.corner c) (R.prod (M.blockUnit d) (ψ *ᵥ M.corner c)) := by rw [hd]
      _ = R.prod (R.prod (ψ *ᵥ M.corner c) (M.blockUnit d)) (ψ *ᵥ M.corner c) := (R.prod_assoc laws _ _ _).symm
      _ = ∑ m, R.prod (R.prod (ψ *ᵥ M.corner c) (M.unit d m m)) (ψ *ᵥ M.corner c) := by
          unfold MoritaLines.blockUnit
          rw [R.prod_sum_right, R.prod_sum_left]
  have e2 : R.prod (R.prod (M.unit d i i) (R.prod (ψ *ᵥ M.corner c) (ψ *ᵥ M.corner c))) (M.unit d k k) =
      (∑ m, M.coord (ψ *ᵥ M.corner c) d i m * M.coord (ψ *ᵥ M.corner c) d m k) • M.unit d i k := by
    rw [hsplit, R.prod_sum_right, R.prod_sum_left, Finset.sum_smul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← R.prod_assoc laws (M.unit d i i), ← R.prod_assoc laws (M.unit d i i), M.unit_sandwich d i i m m,
      R.prod_smul_left, R.prod_smul_left, M.unit_sandwich d i m k k, smul_smul]
  rw [e1] at e2
  exact (smul_left_injective L.K (M.unit_ne d i k) e2).symm

include laws in
/-- **The contraction of two vectors at a rank-one corner** (Lemma 15.23 at a tensor product: the right index of the
first row and the left index of the second, both fixed by the corner `Q = ψ e_(c,0,0)` at its block `d`): when
`X = X Q`, `Y = Q Y` and both are nonzero, `∑_m X_m Y_m ≠ 0`. -/
theorem corner_contract {ψ ψ' : Matrix R.Reg R.Reg L.K} (hψ : ψ * R.mul = R.mul * (ψ ⊗ₖ ψ)) (hinv : ψ * ψ' = 1)
    (c d : Fin M.blocks) (hd : R.prod (M.blockUnit d) (ψ *ᵥ M.corner c) = ψ *ᵥ M.corner c)
    (X Y : Fin (M.size d) → L.K) (hX : ∀ m, X m = ∑ n, X n * M.coord (ψ *ᵥ M.corner c) d n m)
    (hY : ∀ m, Y m = ∑ n, M.coord (ψ *ᵥ M.corner c) d m n * Y n) (hX0 : X ≠ 0) (hY0 : Y ≠ 0) :
    ∑ m, X m * Y m ≠ 0 := by
  set Q : Fin (M.size d) → Fin (M.size d) → L.K := fun i k => M.coord (ψ *ᵥ M.corner c) d i k with hQ
  -- a nonzero coordinate of the corner
  obtain ⟨k₀, hk₀⟩ : ∃ k₀, X k₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hX0 (funext hall)
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, Q i₀ k₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hk₀
    rw [hX k₀]
    exact Finset.sum_eq_zero fun n _ => by rw [show M.coord (ψ *ᵥ M.corner c) d n k₀ = Q n k₀ from rfl, hall n,
      mul_zero]
  -- the rank-one form at the chosen coordinate
  have hrank : ∀ i k, Q i k₀ * Q i₀ k = Q i₀ k₀ * Q i k := by
    intro i k
    have h1 := corner_rank_one (laws := laws) (M := M) hψ hinv c d i k₀ i₀ k
    have h2 := corner_rank_one (laws := laws) (M := M) hψ hinv c d i₀ k₀ i₀ k₀
    have hl : M.coord (ψ' *ᵥ M.unit d k₀ i₀) c ⟨0, M.size_pos c⟩ ⟨0, M.size_pos c⟩ = Q i₀ k₀ :=
      mul_right_cancel₀ hi₀ h2.symm
    rw [hl] at h1
    exact h1
  set α := ∑ i, X i * Q i k₀ with hα
  set β := ∑ k, Q i₀ k * Y k with hβ
  have hXk : ∀ k, Q i₀ k₀ * X k = α * Q i₀ k := by
    intro k
    rw [hX k, Finset.mul_sum, hα, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    change Q i₀ k₀ * (X i * Q i k) = X i * Q i k₀ * Q i₀ k
    rw [mul_assoc, hrank i k]
    ring
  have hYi : ∀ i, Q i₀ k₀ * Y i = Q i k₀ * β := by
    intro i
    rw [hY i, Finset.mul_sum, hβ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    change Q i₀ k₀ * (Q i k * Y k) = Q i k₀ * (Q i₀ k * Y k)
    rw [← mul_assoc, ← hrank i k]
    ring
  have hα0 : α ≠ 0 := by
    intro h0
    apply hk₀
    have := hXk k₀
    rw [h0, zero_mul] at this
    exact (mul_eq_zero.mp this).resolve_left hi₀
  have hβ0 : β ≠ 0 := by
    intro h0
    apply hY0
    funext i
    have := hYi i
    rw [h0, mul_zero] at this
    exact (mul_eq_zero.mp this).resolve_left hi₀
  have hidem := corner_idem (laws := laws) (M := M) hψ c d hd i₀ k₀
  have key : Q i₀ k₀ * Q i₀ k₀ * ∑ m, X m * Y m = α * β * Q i₀ k₀ := by
    rw [Finset.mul_sum]
    calc ∑ m, Q i₀ k₀ * Q i₀ k₀ * (X m * Y m) = ∑ m, (Q i₀ k₀ * X m) * (Q i₀ k₀ * Y m) :=
          Finset.sum_congr rfl fun m _ => by ring
      _ = ∑ m, (α * Q i₀ m) * (Q m k₀ * β) := Finset.sum_congr rfl fun m _ => by rw [hXk m, hYi m]
      _ = α * β * ∑ m, Q i₀ m * Q m k₀ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun m _ => by ring
      _ = α * β * Q i₀ k₀ := by rw [show (∑ m, Q i₀ m * Q m k₀) = Q i₀ k₀ from hidem]
  intro h0
  rw [h0, mul_zero] at key
  exact mul_ne_zero (mul_ne_zero hα0 hβ0) hi₀ key.symm

end MoritaLines

/-! ## The right action on the coefficients -/

namespace WordLines

variable {M : MoritaLines R laws} (W : WordLines M)

/-- **The right action on the coefficients** of a selected vector on line letters (`right_expand4`). -/
theorem coefOf_passRightAct (sw : SelWord R) (hv : ∀ s ∈ sw, M.isLine s.1) {u : List (Fin R.letters)}
    (e : sw.letters = u) (y : R.Reg × WordIdx R.letterDim u → L.K) (hy : R.selAt laws u (R.posOf sw) *ᵥ y = y)
    (z : R.Reg → L.K) (b c : Fin M.blocks) (j : Fin (M.size b)) (k : Fin (M.size c)) :
    W.coefOf sw e (passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) z *ᵥ y) b c j k =
      ∑ m, W.coefOf sw e y b c j m * M.coord z c m k := by
  subst e
  have hy' : selProj R laws sw *ᵥ y = y := by rw [R.selProj_eq_selAt laws sw]; exact hy
  have ex := W.expand4_coef4 sw hv y hy'
  show W.coef4 sw _ b c j k = ∑ m, W.coef4 sw y b c j m * M.coord z c m k
  conv_lhs => rw [ex]
  rw [W.right_expand4, W.coef4_expand4 sw hv _ (supp_right sw _ (W.coef4_supp sw _))]

variable {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H) (readers : Fin n → ℕ)
  (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)

/-- **The right action on the coefficients at a lift** of a selected vector on line letters. -/
theorem coefOfL_passRightAct (tw : TSel readers) (l : H) (hv : ∀ x ∈ T.selWord readers hreaders tw l, M.isLine x.1)
    {v : List (Fin n)} (e : tw.letters = v) (y : R.Reg × WordIdx T.dim v → L.K)
    (hy : T.selAtL laws v l tw.pos *ᵥ y = y) (z : R.Reg → L.K) (b c : Fin M.blocks) (j : Fin (M.size b))
    (k : Fin (M.size c)) :
    W.coefOfL T readers hreaders tw l e
        (passRightAct (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) v l) z *ᵥ y) b c j k =
      ∑ m, W.coefOfL T readers hreaders tw l e y b c j m * M.coord z c m k := by
  have h := W.coefOf_passRightAct (T.selWord readers hreaders tw l) hv (T.letters_selWord readers hreaders tw l e)
    (T.typedView l y) (T.selAt_typedView readers hreaders tw l y hy) z b c j k
  rw [T.passRightAct_typedView (laws := laws)] at h
  exact h

variable {S : CouponSignature n} {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms}
  {couponOutL : H → Fin S.coupons → R.Perms → TSel readers → TSel readers}

/-- Full rows with equal output selections agree. -/
theorem fullRowOfL_congr_out (hsize : ∀ b, 0 < M.size b) (ρ : H) {u v : List (Fin n)} (e : Expr S u v)
    (ℓ : Expr.Labels R.Perms readers e) (h : R.Perms) (s : H) (tu tv tv' : TSel readers) (eu : tu.letters = u)
    (htv : tv = tv') (ev : tv.letters = v) (ev' : tv'.letters = v) (c : Fin M.blocks) :
    W.fullRowOfL T readers hreaders mat A hsize ρ e ℓ h s tu tv eu ev c =
      W.fullRowOfL T readers hreaders mat A hsize ρ e ℓ h s tu tv' eu ev' c := by
  subst htv
  rfl

/-- **The right corner of a row** (`unitL_slot_passRightAct`): on the input line at the first right index of the block
`c`, the row of a node is fixed on the right by the coordinates of the corner `ψ e_(c,0,0)`, `ψ = α_h A_s` the move of
its input. -/
theorem trueRowL_right_corner (hsize : ∀ b, 0 < M.size b) (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hR : TwistsReaders A T readers hreaders) (ρ : H) {u v : List (Fin n)} (e : Expr S u v)
    (ℓ : Expr.Labels R.Perms readers e)
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ e ℓ)
    (hs : T.KeepsSelL readers hreaders couponOutL laws mat A act e) (h : R.Perms) (s : H) (tu : TSel readers)
    (eu : tu.letters = u)
    (ev : (T.outSelL readers hreaders couponOutL ρ e ℓ
      (T.moveSel readers hreaders h (leftLift T.σ u ρ) tu)).letters = v)
    (hl : ∀ x ∈ T.selWord readers hreaders (T.outSelL readers hreaders couponOutL ρ e ℓ
      (T.moveSel readers hreaders h (leftLift T.σ u ρ) tu)) (leftLift T.σ v ρ), M.isLine x.1)
    (b c : Fin M.blocks) (j : Fin (M.size b)) (b' c' : Fin M.blocks) (j' : Fin (M.size b')) (m : Fin (M.size c')) :
    W.trueRowL T readers hreaders mat A hsize ρ e ℓ h s tu _ eu ev b c j b' c' j' m =
      ∑ n, W.trueRowL T readers hreaders mat A hsize ρ e ℓ h s tu _ eu ev b c j b' c' j' n *
        M.coord ((R.slotAction h * A s) *ᵥ M.corner c) c' n m := by
  have hline : passRightAct (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) u (leftLift T.σ u ρ * s))
      (M.unit c ⟨0, hsize c⟩ ⟨0, hsize c⟩) *ᵥ
        W.castLineL T readers hreaders tu (leftLift T.σ u ρ * s) eu b c j ⟨0, hsize c⟩ =
      W.castLineL T readers hreaders tu (leftLift T.σ u ρ * s) eu b c j ⟨0, hsize c⟩ := by
    rw [W.passRightAct_castLineL T readers hreaders]
    simp
  have key := unitL_slot_passRightAct T readers hreaders (mat := mat) hA hT ρ e ℓ h s
    (M.unit c ⟨0, hsize c⟩ ⟨0, hsize c⟩)
  have himg : passRightAct (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) v (leftLift T.σ v ρ))
        ((R.slotAction h * A s) *ᵥ M.unit c ⟨0, hsize c⟩ ⟨0, hsize c⟩) *ᵥ
        (T.unitL laws mat A readers hreaders ρ e ℓ *ᵥ
          (((R.slotAction h * A s) ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) *ᵥ
            W.castLineL T readers hreaders tu (leftLift T.σ u ρ * s) eu b c j ⟨0, hsize c⟩)) =
      T.unitL laws mat A readers hreaders ρ e ℓ *ᵥ
        (((R.slotAction h * A s) ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) *ᵥ
          W.castLineL T readers hreaders tu (leftLift T.σ u ρ * s) eu b c j ⟨0, hsize c⟩) := by
    conv_rhs => rw [← hline]
    simp only [Matrix.mulVec_mulVec]
    rw [← key]
  have hcoef := W.coefOfL_passRightAct T readers hreaders _ _ hl ev _
    (W.image_selL T readers hreaders hA hT hR ρ e ℓ hc hs h s tu eu b c j ⟨0, hsize c⟩)
    ((R.slotAction h * A s) *ᵥ M.unit c ⟨0, hsize c⟩ ⟨0, hsize c⟩) b' c' j' m
  rw [himg] at hcoef
  exact hcoef

/-- **The left move of the input index** (`unitL_slot_leftMul`): the row of a node on the input line at the left index
`j` is its row at `j₀` moved on the left by the coordinates of `φ ψ e_(b,j,j₀)`, `φ = α_top A_t` the stored list of the
node and `ψ = α_h A_s` the move of its input. -/
theorem trueRowL_left_move (hsize : ∀ b, 0 < M.size b) (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hR : TwistsReaders A T readers hreaders) (ρ : H) {u v : List (Fin n)} (e : Expr S u v)
    (ℓ : Expr.Labels R.Perms readers e)
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ e ℓ)
    (hs : T.KeepsSelL readers hreaders couponOutL laws mat A act e) (h : R.Perms) (s : H) (tu : TSel readers)
    (eu : tu.letters = u)
    (ev : (T.outSelL readers hreaders couponOutL ρ e ℓ
      (T.moveSel readers hreaders h (leftLift T.σ u ρ) tu)).letters = v)
    (hl : ∀ x ∈ T.selWord readers hreaders (T.outSelL readers hreaders couponOutL ρ e ℓ
      (T.moveSel readers hreaders h (leftLift T.σ u ρ) tu)) (leftLift T.σ v ρ), M.isLine x.1)
    (b c : Fin M.blocks) (j j₀ : Fin (M.size b)) (b' c' : Fin M.blocks) (j' : Fin (M.size b'))
    (k' : Fin (M.size c')) :
    W.trueRowL T readers hreaders mat A hsize ρ e ℓ h s tu _ eu ev b c j b' c' j' k' =
      ∑ m, M.coord (((R.slotAction (Expr.top e ℓ) * A (nodeTwist T.σ u v ρ)) * (R.slotAction h * A s)) *ᵥ
          M.unit b j j₀) b' j' m *
        W.trueRowL T readers hreaders mat A hsize ρ e ℓ h s tu _ eu ev b c j₀ b' c' m k' := by
  have hline : W.castLineL T readers hreaders tu (leftLift T.σ u ρ * s) eu b c j ⟨0, hsize c⟩ =
      (leftMulR (R.regAlgebra laws) (M.unit b j j₀) ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) *ᵥ
        W.castLineL T readers hreaders tu (leftLift T.σ u ρ * s) eu b c j₀ ⟨0, hsize c⟩ := by
    rw [W.leftMul_castLineL T readers hreaders]
    simp
  have key := unitL_slot_leftMul T readers hreaders (laws := laws) (mat := mat) hA ρ e ℓ h s (M.unit b j j₀)
  have himg : T.unitL laws mat A readers hreaders ρ e ℓ *ᵥ
      (((R.slotAction h * A s) ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) *ᵥ
        W.castLineL T readers hreaders tu (leftLift T.σ u ρ * s) eu b c j ⟨0, hsize c⟩) =
      (leftMulR (R.regAlgebra laws) (((R.slotAction (Expr.top e ℓ) * A (nodeTwist T.σ u v ρ)) *
          (R.slotAction h * A s)) *ᵥ M.unit b j j₀) ⊗ₖ
        (1 : Matrix (WordIdx T.dim v) (WordIdx T.dim v) L.K)) *ᵥ
        (T.unitL laws mat A readers hreaders ρ e ℓ *ᵥ
          (((R.slotAction h * A s) ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) *ᵥ
            W.castLineL T readers hreaders tu (leftLift T.σ u ρ * s) eu b c j₀ ⟨0, hsize c⟩)) := by
    rw [hline]
    simp only [Matrix.mulVec_mulVec]
    rw [key]
  have hcoef := W.coefOfL_leftMul T readers hreaders _ _ hl ev _
    (W.image_selL T readers hreaders hA hT hR ρ e ℓ hc hs h s tu eu b c j₀ ⟨0, hsize c⟩)
    (((R.slotAction (Expr.top e ℓ) * A (nodeTwist T.σ u v ρ)) * (R.slotAction h * A s)) *ᵥ M.unit b j j₀) b' c' j' k'
  rw [← himg] at hcoef
  exact hcoef

/-- **The tensor rule** (Lemma 12.9 at a node of kind O; Lemma 15.23: a tensor `f (x) f'` reads the second child at `c`
and the first at `w(c)`, `w` the block bijection of the output word of `f'`, the input word of `f` being read at the
positions moved by the list of the second branch). The row of the tensor product is the contraction,
at the left block of the input of `g`, of the
row of `f` at the list and the twist of the second branch with the row of `g` (`trueRowL_tensor`). The move of the input
of `f` by the list `ψ` of the second branch permutes the blocks (`MoritaLines.exists_blockPerm`), the row of `f`
there is nonzero exactly when its row at `1` on the moved input is nonzero at the moved column
(`fullRowOfL_ne_zero_iff_moved`), and the moved column is the left block of the output word of `g` when `g` is nonzero
there (the corner `ψ e_(c₁,0,0)` on both sides). The contraction at that rank-one corner is nonzero exactly when both
rows are (`MoritaLines.corner_contract`). -/
theorem fullRowOfL_tensor_ne_zero_iff (hsize : ∀ b, 0 < M.size b) (hA : TwistLaws R A act)
    (hT : TwistsLetters A T laws) (hR : TwistsReaders A T readers hreaders) (hS : T.ActsOnSorts readers hreaders act)
    (ρ : H) {u v u' v' : List (Fin n)} (f : Expr S u v) (g : Expr S u' v')
    (ℓ : Expr.Labels R.Perms readers (Expr.tensor f g))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (Expr.tensor f g) ℓ)
    (hsf : T.KeepsSelL readers hreaders couponOutL laws mat A act f)
    (hsg : T.KeepsSelL readers hreaders couponOutL laws mat A act g) (tu : TSel readers)
    (eu : tu.letters = u ++ u') (e₁ : TSel.letters (tu.take u.length) = u)
    (e₂ : TSel.letters (tu.drop u.length) = u')
    (e₁' : (T.moveSel readers hreaders (Expr.top g ℓ.2.2 * act (nodeTwist T.σ u' v' ρ) 1)
      (leftLift T.σ u (leftLift T.σ v' ρ)) (tu.take u.length)).letters = u)
    (f₁ : (T.outSelL readers hreaders couponOutL (leftLift T.σ v' ρ) f ℓ.2.1
      (T.moveSel readers hreaders (Expr.top g ℓ.2.2 * act (nodeTwist T.σ u' v' ρ) 1)
        (leftLift T.σ u (leftLift T.σ v' ρ)) (tu.take u.length))).letters = v)
    (f₂ : (T.outSelL readers hreaders couponOutL ρ g ℓ.2.2
      (T.moveSel readers hreaders 1 (leftLift T.σ u' ρ) (tu.drop u.length))).letters = v')
    (ev : (T.outSelL readers hreaders couponOutL ρ (Expr.tensor f g) ℓ
      (T.moveSel readers hreaders 1 (leftLift T.σ (u ++ u') ρ) tu)).letters = v ++ v')
    (hlu : ∀ x ∈ T.selWord readers hreaders (tu.take u.length) (leftLift T.σ (u ++ u') ρ * 1), M.isLine x.1)
    (hlm₁ : ∀ x ∈ T.selWord readers hreaders (T.moveSel readers hreaders
      (Expr.top g ℓ.2.2 * act (nodeTwist T.σ u' v' ρ) 1) (leftLift T.σ u (leftLift T.σ v' ρ)) (tu.take u.length))
        (leftLift T.σ u (leftLift T.σ v' ρ)), M.isLine x.1)
    (hl₁ : ∀ x ∈ T.selWord readers hreaders (T.outSelL readers hreaders couponOutL (leftLift T.σ v' ρ) f ℓ.2.1
      (T.moveSel readers hreaders (Expr.top g ℓ.2.2 * act (nodeTwist T.σ u' v' ρ) 1)
        (leftLift T.σ u (leftLift T.σ v' ρ)) (tu.take u.length))) (leftLift T.σ v (leftLift T.σ v' ρ)), M.isLine x.1)
    (hl₂ : ∀ x ∈ T.selWord readers hreaders (T.outSelL readers hreaders couponOutL ρ g ℓ.2.2
      (T.moveSel readers hreaders 1 (leftLift T.σ u' ρ) (tu.drop u.length))) (leftLift T.σ v' ρ), M.isLine x.1)
    (c : Fin M.blocks) :
    W.fullRowOfL T readers hreaders mat A hsize ρ (Expr.tensor f g) ℓ 1 1 tu _ eu ev c ≠ 0 ↔
      W.fullRowOfL T readers hreaders mat A hsize ρ g ℓ.2.2 1 1 (tu.drop u.length) _ e₂ f₂ c ≠ 0 ∧
        ∃ c₁, M.leftOf (T.selWord readers hreaders (T.outSelL readers hreaders couponOutL ρ g ℓ.2.2
            (T.moveSel readers hreaders 1 (leftLift T.σ u' ρ) (tu.drop u.length))) (leftLift T.σ v' ρ)) c = some c₁ ∧
          W.fullRowOfL T readers hreaders mat A hsize (leftLift T.σ v' ρ) f ℓ.2.1 1 1
            (T.moveSel readers hreaders (Expr.top g ℓ.2.2 * act (nodeTwist T.σ u' v' ρ) 1)
              (leftLift T.σ u (leftLift T.σ v' ρ)) (tu.take u.length)) _ e₁' f₁ c₁ ≠ 0 := by
  classical
  -- the list of the second branch: multiplicative and invertible, so it permutes the blocks
  have hψm : (R.slotAction (Expr.top g ℓ.2.2 * act (nodeTwist T.σ u' v' ρ) 1) * A (nodeTwist T.σ u' v' ρ * 1)) *
      R.mul = R.mul * ((R.slotAction (Expr.top g ℓ.2.2 * act (nodeTwist T.σ u' v' ρ) 1) *
        A (nodeTwist T.σ u' v' ρ * 1)) ⊗ₖ (R.slotAction (Expr.top g ℓ.2.2 * act (nodeTwist T.σ u' v' ρ) 1) *
          A (nodeTwist T.σ u' v' ρ * 1))) :=
    R.mulHom_mul (R.slotAction_mul_eq laws _) (hA.mul_hom _)
  have hinv : (R.slotAction (Expr.top g ℓ.2.2 * act (nodeTwist T.σ u' v' ρ) 1) * A (nodeTwist T.σ u' v' ρ * 1)) *
      (A (nodeTwist T.σ u' v' ρ * 1)⁻¹ * R.slotAction (Expr.top g ℓ.2.2 * act (nodeTwist T.σ u' v' ρ) 1)⁻¹) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (A _), ← hA.mul, mul_inv_cancel, hA.one, Matrix.one_mul,
      ← laws.slotAction_mul, mul_inv_cancel, laws.slotAction_one]
  have hinv' : (A (nodeTwist T.σ u' v' ρ * 1)⁻¹ * R.slotAction (Expr.top g ℓ.2.2 * act (nodeTwist T.σ u' v' ρ) 1)⁻¹) *
      (R.slotAction (Expr.top g ℓ.2.2 * act (nodeTwist T.σ u' v' ρ) 1) * A (nodeTwist T.σ u' v' ρ * 1)) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (R.slotAction _), ← laws.slotAction_mul, inv_mul_cancel,
      laws.slotAction_one, Matrix.one_mul, ← hA.mul, inv_mul_cancel, hA.one]
  have hmul := R.mulVec_prod_of_mul_eq laws hψm
  obtain ⟨τ, hτ⟩ := M.exists_blockPerm (laws := laws) hmul hinv hinv'
  -- the list of the second branch is the stored list of g
  have hact1 : R.slotAction (act (nodeTwist T.σ u' v' ρ) 1) = 1 := by
    have h := hA.slotAction (nodeTwist T.σ u' v' ρ) 1
    rw [laws.slotAction_one, Matrix.mul_one] at h
    calc R.slotAction (act (nodeTwist T.σ u' v' ρ) 1)
        = R.slotAction (act (nodeTwist T.σ u' v' ρ) 1) *
            (A (nodeTwist T.σ u' v' ρ) * A (nodeTwist T.σ u' v' ρ)⁻¹) := by
          rw [← hA.mul, mul_inv_cancel, hA.one, Matrix.mul_one]
      _ = 1 := by rw [← Matrix.mul_assoc, ← h, ← hA.mul, mul_inv_cancel, hA.one]
  have hψg : (R.slotAction (Expr.top g ℓ.2.2) * A (nodeTwist T.σ u' v' ρ)) * (R.slotAction 1 * A 1) =
      R.slotAction (Expr.top g ℓ.2.2 * act (nodeTwist T.σ u' v' ρ) 1) * A (nodeTwist T.σ u' v' ρ * 1) := by
    rw [laws.slotAction_mul, hact1, Matrix.mul_one, mul_one, laws.slotAction_one, hA.one, Matrix.one_mul,
      Matrix.mul_one]
  -- the corners of the second branch lie in the moved block
  have hQd : ∀ (c₁ : Fin M.blocks) (j k : Fin (M.size c₁)), R.prod (M.blockUnit (τ c₁))
      ((R.slotAction (Expr.top g ℓ.2.2 * act (nodeTwist T.σ u' v' ρ) 1) * A (nodeTwist T.σ u' v' ρ * 1)) *ᵥ
        M.unit c₁ j k) = (R.slotAction (Expr.top g ℓ.2.2 * act (nodeTwist T.σ u' v' ρ) 1) *
          A (nodeTwist T.σ u' v' ρ * 1)) *ᵥ M.unit c₁ j k :=
    fun c₁ j k => M.prod_blockUnit_mulVec_unit hmul (hτ c₁) j k
  -- the row of f at the list of the second branch and its row at 1 on the moved input
  have hluF : ∀ x ∈ T.selWord readers hreaders (tu.take u.length)
      (leftLift T.σ u (leftLift T.σ v' ρ) * (nodeTwist T.σ u' v' ρ * 1)), M.isLine x.1 := by
    rw [mul_one, leftLift_mul_nodeTwist T.σ u u' v' ρ]
    simpa using hlu
  have ev'F : (T.outSelL readers hreaders couponOutL (leftLift T.σ v' ρ) f ℓ.2.1
      (T.moveSel readers hreaders 1 (leftLift T.σ u (leftLift T.σ v' ρ))
        (T.moveSel readers hreaders (Expr.top g ℓ.2.2 * act (nodeTwist T.σ u' v' ρ) 1)
          (leftLift T.σ u (leftLift T.σ v' ρ)) (tu.take u.length)))).letters = v := by
    rw [T.moveSel_one readers hreaders]
    exact f₁
  have hmov : ∀ c₁ : Fin M.blocks,
      W.fullRowOfL T readers hreaders mat A hsize (leftLift T.σ v' ρ) f ℓ.2.1
          (Expr.top g ℓ.2.2 * act (nodeTwist T.σ u' v' ρ) 1) (nodeTwist T.σ u' v' ρ * 1) (tu.take u.length) _ e₁ f₁
          c₁ ≠ 0 ↔
        W.fullRowOfL T readers hreaders mat A hsize (leftLift T.σ v' ρ) f ℓ.2.1 1 1
          (T.moveSel readers hreaders (Expr.top g ℓ.2.2 * act (nodeTwist T.σ u' v' ρ) 1)
            (leftLift T.σ u (leftLift T.σ v' ρ)) (tu.take u.length)) _ e₁' f₁ (τ c₁) ≠ 0 := by
    intro c₁
    rw [W.fullRowOfL_ne_zero_iff_moved T readers hreaders hsize hA hT hR (leftLift T.σ v' ρ) f ℓ.2.1 hc.1 hsf
      (Expr.top g ℓ.2.2 * act (nodeTwist T.σ u' v' ρ) 1) (nodeTwist T.σ u' v' ρ * 1) (tu.take u.length) e₁ f₁ hl₁
      hluF hlm₁ τ hτ ev'F c₁]
    rw [W.fullRowOfL_congr_out T readers hreaders hsize _ f ℓ.2.1 1 1 _ _ _ _ (by rw [T.moveSel_one readers hreaders])]
  -- the right blocks of the row of f at the list of the second branch
  have hFright : ∀ (c₁ b : Fin M.blocks) (j : Fin (M.size b)) (b'' c'' : Fin M.blocks) (j' : Fin (M.size b''))
      (m : Fin (M.size c'')),
      W.trueRowL T readers hreaders mat A hsize (leftLift T.σ v' ρ) f ℓ.2.1
          (Expr.top g ℓ.2.2 * act (nodeTwist T.σ u' v' ρ) 1) (nodeTwist T.σ u' v' ρ * 1) (tu.take u.length) _ e₁ f₁
          b c₁ j b'' c'' j' m ≠ 0 → c'' = τ c₁ := by
    intro c₁ b j b'' c'' j' m hne
    by_contra hcc
    apply hne
    unfold trueRowL
    rcases W.coefOfL_image_corners T readers hreaders hA hT hR (leftLift T.σ v' ρ) f ℓ.2.1 hc.1 hsf
        (Expr.top g ℓ.2.2 * act (nodeTwist T.σ u' v' ρ) 1) (nodeTwist T.σ u' v' ρ * 1) (tu.take u.length) e₁ f₁ hl₁ b
        c₁ j ⟨0, hsize c₁⟩ with h0 | ⟨μ, b₀, p, c₀, r, hμ⟩
    · exact h0 _ _ _ _
    · rw [hμ]
      have hz : (if hc' : c₀ = c'' then M.coord ((R.slotAction (Expr.top g ℓ.2.2 * act (nodeTwist T.σ u' v' ρ) 1) *
          A (nodeTwist T.σ u' v' ρ * 1)) *ᵥ M.unit c₁ ⟨0, hsize c₁⟩ ⟨0, hsize c₁⟩) c'' (hc' ▸ r) m else 0) = 0 := by
        split_ifs with hc'
        · exact M.coord_eq_zero_of_blockUnit (laws := laws) (fun h => hcc h.symm) (hQd c₁ _ _) _ _
        · rfl
      rw [hz, mul_zero, mul_zero]
  -- the left blocks of the output of g
  have hGleft : ∀ (c₁ : Fin M.blocks) (j₀ : Fin (M.size c₁)) (b₁ c₂ : Fin M.blocks) (j₁ : Fin (M.size b₁))
      (k₁ : Fin (M.size c₂)),
      W.trueRowL T readers hreaders mat A hsize ρ g ℓ.2.2 1 1 (tu.drop u.length) _ e₂ f₂ c₁ c j₀ b₁ c₂ j₁ k₁ ≠ 0 →
        b₁ = τ c₁ := by
    intro c₁ j₀ b₁ c₂ j₁ k₁ hne
    by_contra hbb
    apply hne
    unfold trueRowL
    rcases W.coefOfL_image_corners T readers hreaders hA hT hR ρ g ℓ.2.2 hc.2.1 hsg 1 1 (tu.drop u.length) e₂ f₂ hl₂
        c₁ c j₀ ⟨0, hsize c⟩ with h0 | ⟨μ, b₀, p, c₀, r, hμ⟩
    · exact h0 _ _ _ _
    · rw [hμ, hψg]
      have hz : (if hb : b₀ = b₁ then M.coord ((R.slotAction (Expr.top g ℓ.2.2 * act (nodeTwist T.σ u' v' ρ) 1) *
          A (nodeTwist T.σ u' v' ρ * 1)) *ᵥ M.unit c₁ j₀ j₀) b₁ j₁ (hb ▸ p) else 0) = 0 := by
        split_ifs with hb
        · exact M.coord_eq_zero_of_blockUnit (laws := laws) (fun h => hbb h.symm) (hQd c₁ _ _) _ _
        · rfl
      rw [hz, zero_mul, mul_zero]
  cases hcase : M.leftOf (T.selWord readers hreaders (tu.drop u.length) (leftLift T.σ u' ρ * 1)) c with
  | none =>
      -- no left block at c: both rows vanish
      have hsu : ∀ b, M.leftOf (T.selWord readers hreaders tu (leftLift T.σ (u ++ u') ρ * 1)) c ≠ some b := by
        intro b hs'
        have hsplit : T.selWord readers hreaders tu (leftLift T.σ (u ++ u') ρ * 1) =
            T.selWord readers hreaders (tu.take u.length) (leftLift T.σ (u ++ u') ρ * 1) ++
              T.selWord readers hreaders (tu.drop u.length) (leftLift T.σ u' ρ * 1) := by
          conv_lhs => rw [← List.take_append_drop u.length tu]
          exact T.selWord_append readers hreaders _ _ _ _ (by rw [e₁, ← mul_assoc, wordPerm_mul_leftLift_append])
        rw [hsplit, MoritaLines.leftOf_append, hcase] at hs'
        simp at hs'
      have hT0 : W.fullRowOfL T readers hreaders mat A hsize ρ (Expr.tensor f g) ℓ 1 1 tu _ eu ev c = 0 := by
        funext q
        unfold fullRowOfL
        rw [W.trueRowL_input_off T readers hreaders hsize ρ _ ℓ 1 1 tu _ eu ev q.1.1 c (hsu q.1.1)]
        rfl
      have hG0 : W.fullRowOfL T readers hreaders mat A hsize ρ g ℓ.2.2 1 1 (tu.drop u.length) _ e₂ f₂ c = 0 := by
        funext q
        unfold fullRowOfL
        rw [W.trueRowL_input_off T readers hreaders hsize ρ g ℓ.2.2 1 1 _ _ e₂ f₂ q.1.1 c (by rw [hcase]; simp)]
        rfl
      simp only [hT0, hG0, ne_eq, not_true_eq_false, false_and]
  | some c₁ =>
      have hten := fun (b : Fin M.blocks) (j : Fin (M.size b)) (b'' c'' : Fin M.blocks) (j' : Fin (M.size b''))
          (k : Fin (M.size c'')) => W.trueRowL_tensor T readers hreaders hsize hA hT hR hS ρ f g ℓ hc hsf hsg 1 1 tu
        eu e₁ e₂ f₁ f₂ ev hlu hl₁ hl₂ b c c₁ hcase j b'' c'' j' k
      constructor
      · intro hne
        obtain ⟨q, hq⟩ := Function.ne_iff.mp hne
        unfold fullRowOfL at hq
        simp only [Pi.zero_apply] at hq
        obtain ⟨⟨b, j⟩, ⟨b'', j'⟩, ⟨c'', k⟩⟩ := q
        rw [hten b j b'' c'' j' k] at hq
        obtain ⟨c₁', -, hc₁'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
        by_cases hg' : M.leftOf (T.selWord readers hreaders (T.outSelL readers hreaders couponOutL ρ g ℓ.2.2
            (T.moveSel readers hreaders 1 (leftLift T.σ u' ρ) (tu.drop u.length))) (leftLift T.σ v' ρ)) c'' =
            some c₁'
        · rw [ite_eq_left hg'] at hc₁'
          obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc₁'
          have hF := left_ne_zero_of_mul hm
          have hG := right_ne_zero_of_mul hm
          have hck : c'' = c ∧ k.val = 0 := by
            by_contra hoff
            exact hG (W.trueRowL_right_off T readers hreaders hsize hA hT hR ρ g ℓ.2.2 hc.2.1 hsg _ e₂ f₂ hl₂ _ _ _ _ _
              _ _ hoff)
          obtain ⟨hc'', -⟩ := hck
          subst c''
          have hτ₁ : c₁' = τ c₁ := hFright c₁ b j b'' c₁' j' m hF
          refine ⟨fun h0 => hG ?_, c₁', hg', ?_⟩
          · have h1 := congrFun h0 (⟨c₁, ⟨0, hsize c₁⟩⟩, (⟨c₁', m⟩, ⟨c, k⟩))
            unfold fullRowOfL at h1
            simp only [Pi.zero_apply] at h1
            exact h1
          · rw [hτ₁, ← hmov c₁]
            intro h0
            apply hF
            have h1 := congrFun h0 (⟨b, j⟩, (⟨b'', j'⟩, ⟨c₁', m⟩))
            unfold fullRowOfL at h1
            simp only [Pi.zero_apply] at h1
            exact h1
        · rw [ite_eq_right hg'] at hc₁'
          exact absurd rfl hc₁'
      · rintro ⟨hGne, c₁', hg', hFne⟩ h0
        -- a nonzero entry of the row of g: its input block is c₁, its output pair (τ c₁, c), at the index 0
        obtain ⟨q, hq⟩ := Function.ne_iff.mp hGne
        unfold fullRowOfL at hq
        simp only [Pi.zero_apply] at hq
        obtain ⟨⟨b₀, j₀⟩, ⟨b₁, j₁⟩, ⟨c₂, k₁⟩⟩ := q
        have hb₀ : b₀ = c₁ := by
          by_contra hne'
          exact hq (W.trueRowL_input_off T readers hreaders hsize ρ g ℓ.2.2 1 1 _ _ e₂ f₂ b₀ c
            (by rw [hcase]; exact fun h => hne' (Option.some.inj h).symm) _ _ _ _ _)
        subst b₀
        have hb₁ : b₁ = τ c₁ := hGleft c₁ j₀ b₁ c₂ j₁ k₁ hq
        have hck : c₂ = c ∧ k₁.val = 0 := by
          by_contra hoff
          exact hq (W.trueRowL_right_off T readers hreaders hsize hA hT hR ρ g ℓ.2.2 hc.2.1 hsg _ e₂ f₂ hl₂ _ _ _ _ _ _
            _ hoff)
        obtain ⟨hc₂, hk₁⟩ := hck
        subst c₂
        have hk₁' : k₁ = ⟨0, hsize c⟩ := Fin.ext hk₁
        subst k₁
        have hqo : M.leftOf (T.selWord readers hreaders (T.outSelL readers hreaders couponOutL ρ g ℓ.2.2
            (T.moveSel readers hreaders 1 (leftLift T.σ u' ρ) (tu.drop u.length))) (leftLift T.σ v' ρ)) c =
            some b₁ := by
          by_contra hne'
          exact hq (W.trueRowL_output_off T readers hreaders hsize ρ g ℓ.2.2 1 1 _ _ e₂ f₂ _ c _ _ _ hne' _ _)
        rw [hg', hb₁] at hqo
        have hτ₁ : c₁' = τ c₁ := Option.some.inj hqo
        subst c₁' b₁
        -- the row of g at the input index 0 is nonzero
        have hYne : ∃ m, W.trueRowL T readers hreaders mat A hsize ρ g ℓ.2.2 1 1 (tu.drop u.length) _ e₂ f₂ c₁ c
            ⟨0, hsize c₁⟩ (τ c₁) c m ⟨0, hsize c⟩ ≠ 0 := by
          rw [W.trueRowL_left_move T readers hreaders hsize hA hT hR ρ g ℓ.2.2 hc.2.1 hsg 1 1 _ e₂ f₂ hl₂ c₁ c j₀
            ⟨0, hsize c₁⟩] at hq
          obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
          exact ⟨m, right_ne_zero_of_mul hm⟩
        obtain ⟨mY, hmY⟩ := hYne
        -- a nonzero entry of the row of f at c₁: its right block is τ c₁
        obtain ⟨p, hp⟩ := Function.ne_iff.mp ((hmov c₁).mpr hFne)
        unfold fullRowOfL at hp
        simp only [Pi.zero_apply] at hp
        obtain ⟨⟨b, j⟩, ⟨b'', j'⟩, ⟨c'', m₀⟩⟩ := p
        have hc'' : c'' = τ c₁ := hFright c₁ b j b'' c'' j' m₀ hp
        subst c''
        -- the tensor entry at (b, j), (b'', j') over (c, 0) is the contraction at the corner
        have hent := congrFun h0 (⟨b, j⟩, (⟨b'', j'⟩, ⟨c, ⟨0, hsize c⟩⟩))
        unfold fullRowOfL at hent
        simp only [Pi.zero_apply] at hent
        rw [hten b j b'' c j' ⟨0, hsize c⟩, Finset.sum_eq_single (τ c₁)] at hent
        · rw [ite_eq_left hg'] at hent
          have hX : ∀ m, W.trueRowL T readers hreaders mat A hsize (leftLift T.σ v' ρ) f ℓ.2.1
              (Expr.top g ℓ.2.2 * act (nodeTwist T.σ u' v' ρ) 1) (nodeTwist T.σ u' v' ρ * 1) (tu.take u.length) _ e₁
              f₁ b c₁ j b'' (τ c₁) j' m =
              ∑ n, W.trueRowL T readers hreaders mat A hsize (leftLift T.σ v' ρ) f ℓ.2.1
                (Expr.top g ℓ.2.2 * act (nodeTwist T.σ u' v' ρ) 1) (nodeTwist T.σ u' v' ρ * 1) (tu.take u.length) _
                e₁ f₁ b c₁ j b'' (τ c₁) j' n *
              M.coord ((R.slotAction (Expr.top g ℓ.2.2 * act (nodeTwist T.σ u' v' ρ) 1) *
                A (nodeTwist T.σ u' v' ρ * 1)) *ᵥ M.corner c₁) (τ c₁) n m := fun m =>
            W.trueRowL_right_corner T readers hreaders hsize hA hT hR (leftLift T.σ v' ρ) f ℓ.2.1 hc.1 hsf
              (Expr.top g ℓ.2.2 * act (nodeTwist T.σ u' v' ρ) 1) (nodeTwist T.σ u' v' ρ * 1) (tu.take u.length) e₁ f₁
              hl₁ b c₁ j b'' (τ c₁) j' m
          have hY : ∀ m, W.trueRowL T readers hreaders mat A hsize ρ g ℓ.2.2 1 1 (tu.drop u.length) _ e₂ f₂ c₁ c
              ⟨0, hsize c₁⟩ (τ c₁) c m ⟨0, hsize c⟩ =
              ∑ n, M.coord ((R.slotAction (Expr.top g ℓ.2.2 * act (nodeTwist T.σ u' v' ρ) 1) *
                A (nodeTwist T.σ u' v' ρ * 1)) *ᵥ M.corner c₁) (τ c₁) m n *
              W.trueRowL T readers hreaders mat A hsize ρ g ℓ.2.2 1 1 (tu.drop u.length) _ e₂ f₂ c₁ c
                ⟨0, hsize c₁⟩ (τ c₁) c n ⟨0, hsize c⟩ := by
            intro m
            rw [W.trueRowL_left_move T readers hreaders hsize hA hT hR ρ g ℓ.2.2 hc.2.1 hsg 1 1 _ e₂ f₂ hl₂ c₁ c
              ⟨0, hsize c₁⟩ ⟨0, hsize c₁⟩, hψg]
          exact MoritaLines.corner_contract (laws := laws) hψm hinv c₁ (τ c₁) (hQd c₁ _ _)
            (fun m => W.trueRowL T readers hreaders mat A hsize (leftLift T.σ v' ρ) f ℓ.2.1
              (Expr.top g ℓ.2.2 * act (nodeTwist T.σ u' v' ρ) 1) (nodeTwist T.σ u' v' ρ * 1) (tu.take u.length) _ e₁
              f₁ b c₁ j b'' (τ c₁) j' m)
            (fun m => W.trueRowL T readers hreaders mat A hsize ρ g ℓ.2.2 1 1 (tu.drop u.length) _ e₂ f₂ c₁ c
              ⟨0, hsize c₁⟩ (τ c₁) c m ⟨0, hsize c⟩)
            hX hY (fun h => hp (congrFun h m₀)) (fun h => hmY (congrFun h mY)) hent
        · intro c₁'' _ hne''
          exact ite_eq_right (by rw [hg']; exact fun h => hne'' (Option.some.inj h).symm)
        · intro h
          exact absurd (Finset.mem_univ _) h

end WordLines

end SymPlGH.Evaluation.Odd.Record
