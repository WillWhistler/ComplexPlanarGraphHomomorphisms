module

public import SymPlGH.Evaluation.Odd.Record.RowsCast
public import SymPlGH.Evaluation.Odd.Record.SelectedComplete

/-!
# The selected words of the nodes of an expression

Lemmas 14.34, 14.37, 14.24 and 13.27. The input of a labelled expression is
read at the positions of a selected word. The output positions of each node follow from these (`outSel`):
- the identity keeps the positions;
- a reader writes its slot;
- a composite chains its two children;
- a tensor product moves the positions of the first input part by the list of the second branch;
- a coupon writes the positions of its table (`couponOut`).

Only the coupons that carry positions (`carries`: gates, transports, junctions, Lemma 14.24) keep the
selected parts from their input positions to the positions of `couponOut` (`CouponSel`). At an
occurrence of kind `F` the output ports start new strands with their own variables (Lemma 14.34): the
occurrence is read by a reader layer at its output (`Expr.IsReads`), and a reader layer keeps the
selected parts from every input position (`selAll_reads`), so it absorbs its own selection
(`selAt_mul_absorb`, from `sum_selAt`) and the composite keeps them whatever the occurrence does
(`keepsSel_comp_reads`). An expression all of whose coupons carry positions or are so read
(`Expr.SelNodes`) keeps the selected parts at every node (`keepsSel_of_selNodes`, `KeepsSel`).

The same layer is built over the untyped letters of lifted letters `T` (Lemmas 13.25 and 13.27): the output
selected words at a right lift (`LiftedLetters.outSelL`; a tensor product reads its first child at the left lift of
the output of the second, on its part of the input moved by the top label of the second, `moveSel`), the nodes keeping
the selected parts at lifts (`LiftedLetters.KeepsSelL`, `keepsSelL_of_selNodes`), and the rows of a node at a right
lift, a label `h` and a twist `s` of the input line (`WordLines.trueRowL`) with their recursion at composites and
tensor products (`trueRowL_comp`, `trueRowL_tensor`: the first arm of a tensor product is read at the left lift of the
output of the second arm, at the label `top g · act t h` and the twist `t s`, `t` the twist of the second arm). The
statements of the datum are these at the trivial lifts (`outSelL_trivial`, `keepsSel_iff_trivial`,
`trueRowL_trivial`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

variable (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)

/-- **The output selected word of a labelled expression** read at the input positions of `su`. -/
def outSel : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.Labels R.Perms R.readerCount e →
    SelWord R → SelWord R
  | _, _, .coupon k, g, su => couponOut k g su
  | _, _, .id _, _, su => su
  | _, _, .read a, ℓ, _ => [⟨a,ℓ.2⟩]
  | _, _, .comp f g, ℓ, su => outSel g ℓ.2.2 (outSel f ℓ.2.1 su)
  | _, _, .tensor (u := u) f g, ℓ, su =>
      outSel f ℓ.2.1 (SelWord.move (R.topLabel g ℓ.2.2) (su.take u.length)) ++ outSel g ℓ.2.2 (su.drop u.length)

variable {couponOut}

/-! ## Nodes keeping the selected parts -/

section Keeps

variable (laws couponOut) in
/-- **A node keeps the selected parts**: at every consistent label and input selected word, its value at
the unit keeps the selected parts from the input positions to the positions of its output selected word. -/
def KeepsSel {u v : List (Fin R.letters)} (e : Expr R.signature u v) : Prop :=
  ∀ (ℓ : Expr.Labels R.Perms R.readerCount e) (su : SelWord R), su.letters = u → R.ConsistentNode laws e ℓ →
    R.SelMap laws (R.unitOf laws e ℓ) (R.posOf su) (R.posOf (outSel couponOut e ℓ su))

end Keeps

/-- **A reader layer**: a tensor product of readers (and of the empty identity), such as `readsOn`. -/
def Expr.IsReads {n : ℕ} {S : CouponSignature n} : ∀ {u v : List (Fin n)}, Expr S u v → Prop
  | _, _, .coupon _ => False
  | _, _, .id w => w = []
  | _, _, .read _ => True
  | _, _, .comp _ _ => False
  | _, _, .tensor f g => Expr.IsReads f ∧ Expr.IsReads g

/-- **An occurrence at the head**: a coupon that does not carry positions. -/
def Expr.occHead {n : ℕ} {S : CouponSignature n} (carries : Fin S.coupons → Bool) :
    ∀ {u v : List (Fin n)}, Expr S u v → Bool
  | _, _, .coupon k => !carries k
  | _, _, _ => false

/-- **The selected parts are kept at every node** (Lemmas 14.24 and 14.34): every coupon carries positions,
or is an occurrence read at its output by a reader layer. -/
def Expr.SelNodes {n : ℕ} {S : CouponSignature n} (carries : Fin S.coupons → Bool) :
    ∀ {u v : List (Fin n)}, Expr S u v → Prop
  | _, _, .coupon k => carries k = true
  | _, _, .id _ => True
  | _, _, .read _ => True
  | _, _, .comp f g =>
      (Expr.occHead carries f = true ∧ Expr.IsReads g) ∨ (Expr.SelNodes carries f ∧ Expr.SelNodes carries g)
  | _, _, .tensor f g => Expr.SelNodes carries f ∧ Expr.SelNodes carries g

/-! ## The selected words of the nodes at lifts -/

section LiftedSel

variable {n : ℕ} {H : Type} [Group H] {readers : Fin n → ℕ}

/-- The letters of a prefix of a selection are the prefix of its letters. -/
theorem TSel.letters_take (k : ℕ) (tw : TSel readers) : TSel.letters (tw.take k) = tw.letters.take k :=
  List.map_take ..

/-- The letters of a suffix of a selection are the suffix of its letters. -/
theorem TSel.letters_drop (k : ℕ) (tw : TSel readers) : TSel.letters (tw.drop k) = tw.letters.drop k :=
  List.map_drop ..

/-- The letters of a concatenation of selections are the concatenation of their letters. -/
theorem TSel.letters_append (tw₁ tw₂ : TSel readers) : TSel.letters (tw₁ ++ tw₂) = tw₁.letters ++ tw₂.letters :=
  List.map_append ..

/-- The positions of a concatenation, after any word of the length of the first part. -/
theorem TSel.pos_append (tw₁ tw₂ : TSel readers) (w : List (Fin R.letters)) (hw : w.length = tw₁.length) :
    TSel.pos (tw₁ ++ tw₂) = R.appendPos w tw₁.pos tw₂.pos := by
  funext k
  unfold RecordDatum.appendPos TSel.pos
  rw [hw]
  by_cases hk : k < tw₁.length
  · simp [hk, List.getElem?_append_left hk]
  · simp [hk, List.getElem?_append_right (Nat.le_of_not_lt hk)]

/-- The positions of an input of a tensor product are those of its two parts appended. -/
theorem TSel.pos_split (tu : TSel readers) {u u' : List (Fin n)} (h : tu.letters = u ++ u')
    (w : List (Fin R.letters)) (hw : w.length = u.length) :
    TSel.pos tu = R.appendPos w (TSel.pos (tu.take u.length)) (TSel.pos (tu.drop u.length)) := by
  have hl : (tu.take u.length).length = u.length := by
    have := congrArg List.length h
    simp only [TSel.letters, List.length_map, List.length_append] at this
    simp [this]
  conv_lhs => rw [← List.take_append_drop u.length tu]
  rw [TSel.pos_append _ _ w (by rw [hw, hl])]

namespace LiftedLetters

variable (T : LiftedLetters R n H) (readers) (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)
  {S : CouponSignature n} (couponOutL : H → Fin S.coupons → R.Perms → TSel readers → TSel readers)

/-- **The output selected word of a labelled expression at a right lift** read at the input positions (Lemma 14.34 in
the labelled frame, Lemma 13.25): a composite chains its two children at the lift; a tensor product reads its first
child at the left lift of the output of the second, on its part of the input moved by the top label of the second to
the left lift of that part. -/
def outSelL : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels R.Perms readers e → TSel readers →
    TSel readers
  | ρ, _, _, .coupon k, g, tu => couponOutL ρ k g tu
  | _, _, _, .id _, _, tu => tu
  | _, _, _, .read a, ℓ, _ => [⟨a, ℓ.2⟩]
  | ρ, _, _, .comp f g, ℓ, tu => outSelL ρ g ℓ.2.2 (outSelL ρ f ℓ.2.1 tu)
  | ρ, _, _, .tensor (u := u) (v' := v') f g, ℓ, tu =>
      outSelL (leftLift T.σ v' ρ) f ℓ.2.1
          (T.moveSel readers hreaders (Expr.top g ℓ.2.2) (leftLift T.σ u (leftLift T.σ v' ρ)) (tu.take u.length)) ++
        outSelL ρ g ℓ.2.2 (tu.drop u.length)

variable {readers hreaders couponOutL}

/-- **The output words at lifts have the output letters** when the coupons' do. -/
theorem letters_outSelL (couponLetters : ∀ ρ k g (tu : TSel readers), tu.letters = S.input k →
      (couponOutL ρ k g tu).letters = S.output k) :
    ∀ (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels R.Perms readers e) (tu : TSel readers),
      tu.letters = u → (T.outSelL readers hreaders couponOutL ρ e ℓ tu).letters = v
  | ρ, _, _, .coupon k, g, tu, h => couponLetters ρ k g tu h
  | _, _, _, .id _, _, _, h => h
  | _, _, _, .read _, _, _, _ => rfl
  | ρ, _, _, .comp f g, ℓ, tu, h =>
      letters_outSelL couponLetters ρ g ℓ.2.2 _ (letters_outSelL couponLetters ρ f ℓ.2.1 tu h)
  | ρ, _, _, .tensor (u := u) (u' := u') (v' := v') f g, ℓ, tu, h => by
      have h₁ : TSel.letters (T.moveSel readers hreaders (Expr.top g ℓ.2.2) (leftLift T.σ u (leftLift T.σ v' ρ))
          (tu.take u.length)) = u := by
        rw [T.letters_moveSel, TSel.letters_take, h, List.take_left' rfl]
      have h₂ : TSel.letters (tu.drop u.length) = u' := by
        rw [TSel.letters_drop, h, List.drop_left' rfl]
      change TSel.letters (T.outSelL readers hreaders couponOutL _ f ℓ.2.1 _ ++
        T.outSelL readers hreaders couponOutL ρ g ℓ.2.2 _) = _
      rw [TSel.letters_append, letters_outSelL couponLetters _ f ℓ.2.1 _ h₁,
        letters_outSelL couponLetters ρ g ℓ.2.2 _ h₂]

/-- The moved part of a cut is the cut of the moved word. -/
theorem moveSel_take (h : R.Perms) : ∀ (k : ℕ) (l : H) (tw : TSel readers),
    T.moveSel readers hreaders h l (tw.take k) = (T.moveSel readers hreaders h l tw).take k
  | 0, _, tw => by cases tw <;> rfl
  | _ + 1, _, [] => rfl
  | k + 1, l, ⟨a, i⟩ :: rest => by
      change _ :: T.moveSel readers hreaders h (T.σ a * l) (rest.take k) =
        _ :: (T.moveSel readers hreaders h (T.σ a * l) rest).take k
      rw [moveSel_take h k (T.σ a * l) rest]

/-- **The rest of a moved word after `k` letters is moved at the lift after them.** -/
theorem moveSel_drop (h : R.Perms) : ∀ (k : ℕ) (l : H) (tw : TSel readers),
    (T.moveSel readers hreaders h l tw).drop k =
      T.moveSel readers hreaders h (wordPerm T.σ (TSel.letters (tw.take k)) * l) (tw.drop k)
  | 0, l, tw => by simp
  | _ + 1, _, [] => rfl
  | k + 1, l, ⟨a, i⟩ :: rest => by
      change (T.moveSel readers hreaders h (T.σ a * l) rest).drop k =
        T.moveSel readers hreaders h (wordPerm T.σ (a :: TSel.letters (rest.take k)) * l) (rest.drop k)
      rw [moveSel_drop h k (T.σ a * l) rest, wordPerm_cons, mul_assoc]

/-- The transported readers of a word at a lift sum to the identity over the slot assignments of its typed word. -/
theorem sum_selAtL (laws : R.Laws) (u : List (Fin n)) (l : H) :
    ∑ c : R.SlotChoice (T.word u l), T.selAtL laws u l c.pos = 1 := by
  have h := R.sum_selAt laws (T.word u l)
  ext x y
  have hxy := congrFun (congrFun h (Prod.map id (T.wordEquiv u l).symm x)) (Prod.map id (T.wordEquiv u l).symm y)
  simp only [Matrix.sum_apply] at hxy ⊢
  simp only [selAtL, Matrix.submatrix_apply]
  rw [hxy]
  obtain ⟨x₁, x₂⟩ := x
  obtain ⟨y₁, y₂⟩ := y
  simp [Matrix.one_apply, Prod.ext_iff]

/-- **A map keeping the selected parts from every input position absorbs its output selection** (`sum_selAtL`). -/
theorem selAtL_mul_absorb (laws : R.Laws) {u v : List (Fin n)}
    (G : Matrix (R.Reg × WordIdx T.dim v) (R.Reg × WordIdx T.dim u) L.K) {l l' : H} {r : ℕ → ℕ}
    (hG : ∀ p, T.SelMapL laws G l p l' r) : T.selAtL laws v l' r * G = G := by
  have h1 : G = ∑ c : R.SlotChoice (T.word u l), G * T.selAtL laws u l c.pos := by
    rw [← Matrix.mul_sum, T.sum_selAtL laws u l, Matrix.mul_one]
  conv_lhs => rw [h1]
  rw [Matrix.mul_sum]
  conv_rhs => rw [h1]
  exact Finset.sum_congr rfl fun c _ => hG c.pos

variable {laws : R.Laws} {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms}

variable (readers hreaders couponOutL laws mat A act) in
/-- **A node at lifts keeps the selected parts** (Lemma 13.27 in the labelled frame): at every right lift, consistent
label and input selected word, its value at the unit keeps the selected parts from the input positions at the left lift
of its input to the positions of its output selected word at the left lift of its output. -/
def KeepsSelL {u v : List (Fin n)} (e : Expr S u v) : Prop :=
  ∀ (ρ : H) (ℓ : Expr.Labels R.Perms readers e) (tu : TSel readers), tu.letters = u →
    R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ e ℓ →
    T.SelMapL laws (T.unitL laws mat A readers hreaders ρ e ℓ) (leftLift T.σ u ρ) tu.pos (leftLift T.σ v ρ)
      (T.outSelL readers hreaders couponOutL ρ e ℓ tu).pos

variable (readers hreaders couponOutL laws mat A act) in
/-- **The coupons that carry positions keep the selected parts at lifts** (Lemma 14.24). -/
def CouponSelL (carries : Fin S.coupons → Bool) : Prop :=
  ∀ k, carries k = true → ∀ (ρ : H) (g : R.Perms) (tu : TSel readers), tu.letters = S.input k →
    R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (Expr.coupon k) g →
    T.SelMapL laws (T.unitL laws mat A readers hreaders ρ (Expr.coupon k) g) (leftLift T.σ (S.input k) ρ) tu.pos
      (leftLift T.σ (S.output k) ρ) (couponOutL ρ k g tu).pos

/-- Identities keep the selected parts at lifts. -/
theorem keepsSelL_id (hA : TwistLaws R A act) (w : List (Fin n)) :
    T.KeepsSelL readers hreaders couponOutL laws mat A act (Expr.id (S := S) w) :=
  fun ρ g tu _ hc => by
    rw [T.unitL_id hA ρ w g hc]
    exact T.selMapL_one laws w _ _

/-- Composites of nodes keeping the selected parts at lifts keep them. -/
theorem keepsSelL_comp (couponLetters : ∀ ρ k g (tu : TSel readers), tu.letters = S.input k →
      (couponOutL ρ k g tu).letters = S.output k) (hA : TwistLaws R A act)
    {u v w : List (Fin n)} {f : Expr S u v} {g : Expr S v w}
    (hf : T.KeepsSelL readers hreaders couponOutL laws mat A act f)
    (hg : T.KeepsSelL readers hreaders couponOutL laws mat A act g) :
    T.KeepsSelL readers hreaders couponOutL laws mat A act (Expr.comp f g) :=
  fun ρ ℓ tu h hc => T.selMapL_comp hA ρ f g ℓ hc (hf ρ ℓ.2.1 tu h hc.1)
    (hg ρ ℓ.2.2 _ (T.letters_outSelL couponLetters ρ f ℓ.2.1 tu h) hc.2.1)

/-- The positions of the output of a tensor product at lifts are appended. -/
theorem pos_outSelL_tensor (couponLetters : ∀ ρ k g (tu : TSel readers), tu.letters = S.input k →
      (couponOutL ρ k g tu).letters = S.output k)
    (ρ : H) {u v u' v' : List (Fin n)} (f : Expr S u v) (g : Expr S u' v')
    (ℓ : Expr.Labels R.Perms readers (Expr.tensor f g)) (tu : TSel readers) (h : tu.letters = u ++ u')
    (w : List (Fin R.letters)) (hw : w.length = v.length) :
    (T.outSelL readers hreaders couponOutL ρ (Expr.tensor f g) ℓ tu).pos =
      R.appendPos w (T.outSelL readers hreaders couponOutL (leftLift T.σ v' ρ) f ℓ.2.1
          (T.moveSel readers hreaders (Expr.top g ℓ.2.2) (leftLift T.σ u (leftLift T.σ v' ρ)) (tu.take u.length))).pos
        (T.outSelL readers hreaders couponOutL ρ g ℓ.2.2 (tu.drop u.length)).pos := by
  have h₁ : TSel.letters (T.moveSel readers hreaders (Expr.top g ℓ.2.2) (leftLift T.σ u (leftLift T.σ v' ρ))
      (tu.take u.length)) = u := by
    rw [T.letters_moveSel, TSel.letters_take, h, List.take_left' rfl]
  have hl := congrArg List.length
    (T.letters_outSelL (hreaders := hreaders) couponLetters (leftLift T.σ v' ρ) f ℓ.2.1 _ h₁)
  simp only [TSel.letters, List.length_map] at hl
  change TSel.pos (_ ++ _) = _
  rw [TSel.pos_append _ _ w (hw.trans hl.symm)]

/-- Tensor products of nodes keeping the selected parts at lifts keep them (`selMapL_tensor`). -/
theorem keepsSelL_tensor (couponLetters : ∀ ρ k g (tu : TSel readers), tu.letters = S.input k →
      (couponOutL ρ k g tu).letters = S.output k) (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hR : TwistsReaders A T readers hreaders) {u v u' v' : List (Fin n)} {f : Expr S u v} {g : Expr S u' v'}
    (hsf : T.KeepsSelL readers hreaders couponOutL laws mat A act f)
    (hsg : T.KeepsSelL readers hreaders couponOutL laws mat A act g) :
    T.KeepsSelL readers hreaders couponOutL laws mat A act (Expr.tensor f g) := by
  intro ρ ℓ tu h hc
  have h₀ : TSel.letters (tu.take u.length) = u := by rw [TSel.letters_take, h, List.take_left' rfl]
  have h₁ : TSel.letters (T.moveSel readers hreaders (Expr.top g ℓ.2.2) (leftLift T.σ u (leftLift T.σ v' ρ))
      (tu.take u.length)) = u := by
    rw [T.letters_moveSel, h₀]
  have h₂ : TSel.letters (tu.drop u.length) = u' := by rw [TSel.letters_drop, h, List.drop_left' rfl]
  have hf := hsf (leftLift T.σ v' ρ) ℓ.2.1 _ h₁ hc.1
  have hg := hsg ρ ℓ.2.2 _ h₂ hc.2.1
  rw [T.pos_moveSel readers hreaders _ _ _ h₀] at hf
  have key := T.selMapL_tensor hA hT hR ρ f g ℓ hc hf hg
  rw [TSel.pos_split tu h _ (T.length_word u _),
    T.pos_outSelL_tensor couponLetters ρ f g ℓ tu h _ (T.length_word v _)]
  exact key

/-- **A reader layer keeps the selected parts at lifts from every input position** (`selMapL_liftedReader`,
`selMapL_tensor`). -/
theorem selAllL_reads (couponLetters : ∀ ρ k g (tu : TSel readers), tu.letters = S.input k →
      (couponOutL ρ k g tu).letters = S.output k) (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hR : TwistsReaders A T readers hreaders) :
    ∀ (ρ : H) {u v : List (Fin n)} (e : Expr S u v), Expr.IsReads e →
      ∀ (ℓ : Expr.Labels R.Perms readers e),
        R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ e ℓ →
      ∀ (tu : TSel readers), tu.letters = u → ∀ p : ℕ → ℕ,
        T.SelMapL laws (T.unitL laws mat A readers hreaders ρ e ℓ) (leftLift T.σ u ρ) p (leftLift T.σ v ρ)
          (T.outSelL readers hreaders couponOutL ρ e ℓ tu).pos
  | _, _, _, .coupon _, hr, _, _, _, _, _ => hr.elim
  | _, _, _, .comp _ _, hr, _, _, _, _, _ => hr.elim
  | ρ, _, _, .id w, hr, g, hc, tu, _, p => by
      have hw : w = [] := hr
      subst hw
      rw [T.unitL_id hA ρ [] g hc]
      unfold SelMapL
      rw [T.selAtL_nil, T.selAtL_nil]
      simp
  | ρ, _, _, .read a, _, ℓ, hc, tu, _, p => by
      rw [T.unitL_read hA ρ a ℓ hc]
      exact T.selMapL_liftedReader laws readers hreaders _ a ℓ.2 _ _ (by simp [outSelL, TSel.pos])
  | ρ, _, _, .tensor (u := u) (u' := u') (v := v) (v' := v') f g, hr, ℓ, hc, tu, h, p => by
      have h₀ : TSel.letters (tu.take u.length) = u := by rw [TSel.letters_take, h, List.take_left' rfl]
      have h₁ : TSel.letters (T.moveSel readers hreaders (Expr.top g ℓ.2.2) (leftLift T.σ u (leftLift T.σ v' ρ))
          (tu.take u.length)) = u := by
        rw [T.letters_moveSel, h₀]
      have h₂ : TSel.letters (tu.drop u.length) = u' := by rw [TSel.letters_drop, h, List.drop_left' rfl]
      have hf := selAllL_reads couponLetters hA hT hR _ f hr.1 ℓ.2.1 hc.1 _ h₁
        (R.movePos (Expr.top g ℓ.2.2) (T.word u (leftLift T.σ u (leftLift T.σ v' ρ))) p)
      have hg := selAllL_reads couponLetters hA hT hR ρ g hr.2 ℓ.2.2 hc.2.1 _ h₂ (fun k => p (k + u.length))
      have key := T.selMapL_tensor hA hT hR ρ f g ℓ hc hf hg
      have hp : R.appendPos (T.word u (leftLift T.σ (u ++ u') ρ)) p (fun k => p (k + u.length)) = p := by
        funext k
        unfold RecordDatum.appendPos
        rw [T.length_word]
        split_ifs with hk
        · rfl
        · show p (k - u.length + u.length) = p k
          rw [Nat.sub_add_cancel (Nat.le_of_not_lt hk)]
      rw [hp] at key
      rw [T.pos_outSelL_tensor couponLetters ρ f g ℓ tu h _ (T.length_word v _)]
      exact key

/-- **A composite read by a reader layer keeps the selected parts at lifts** whatever its first arm. -/
theorem keepsSelL_comp_reads (couponLetters : ∀ ρ k g (tu : TSel readers), tu.letters = S.input k →
      (couponOutL ρ k g tu).letters = S.output k) (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hR : TwistsReaders A T readers hreaders) {u v w : List (Fin n)} (f : Expr S u v) (g : Expr S v w)
    (hr : Expr.IsReads g) : T.KeepsSelL readers hreaders couponOutL laws mat A act (Expr.comp f g) := by
  intro ρ ℓ tu h hc
  have hv := T.letters_outSelL (hreaders := hreaders) couponLetters ρ f ℓ.2.1 tu h
  have hab := T.selAtL_mul_absorb laws _
    (selAllL_reads (T := T) couponLetters hA hT hR ρ g hr ℓ.2.2 hc.2.1 _ hv)
  unfold SelMapL
  rw [T.unitL_comp hA ρ f g ℓ hc]
  change T.selAtL laws w (leftLift T.σ w ρ)
      (T.outSelL readers hreaders couponOutL ρ g ℓ.2.2 (T.outSelL readers hreaders couponOutL ρ f ℓ.2.1 tu)).pos *
    (T.unitL laws mat A readers hreaders ρ g ℓ.2.2 * T.unitL laws mat A readers hreaders ρ f ℓ.2.1 *
      T.selAtL laws u (leftLift T.σ u ρ) tu.pos) = _
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ (T.unitL laws mat A readers hreaders ρ g ℓ.2.2), hab]

end LiftedLetters

end LiftedSel

/-! ## The rows of the nodes at lifts -/

section LiftedRows

/-- The left lift of the first input part of a tensor product, read at the left lift of the second output part, times
the twist of the second arm, is the left lift of the whole input. -/
theorem leftLift_mul_nodeTwist {n : ℕ} {H : Type} [Group H] (σ : Fin n → H) (u u' v' : List (Fin n)) (ρ : H) :
    leftLift σ u (leftLift σ v' ρ) * nodeTwist σ u' v' ρ = leftLift σ (u ++ u') ρ := by
  rw [leftLift_append, nodeTwist, ← mul_assoc]
  show (wordPerm σ u)⁻¹ * leftLift σ v' ρ * (leftLift σ v' ρ)⁻¹ * leftLift σ u' ρ =
    (wordPerm σ u)⁻¹ * leftLift σ u' ρ
  rw [mul_inv_cancel_right]

namespace WordLines

variable {M : MoritaLines R laws} (W : WordLines M) {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  (readers : Fin n → ℕ) (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms}
  {couponOutL : H → Fin S.coupons → R.Perms → TSel readers → TSel readers}

/-- The cast lines of equal selections agree. -/
theorem castLineL_congr {tw tw' : TSel readers} (hs : tw = tw') (l : H) {u : List (Fin n)} (e : tw.letters = u)
    (e' : tw'.letters = u) : W.castLineL T readers hreaders tw l e = W.castLineL T readers hreaders tw' l e' := by
  subst hs
  rfl

/-- The coefficients of equal selections agree. -/
theorem coefOfL_congr {tw tw' : TSel readers} (hs : tw = tw') (l : H) {u : List (Fin n)} (e : tw.letters = u)
    (e' : tw'.letters = u) : W.coefOfL T readers hreaders tw l e = W.coefOfL T readers hreaders tw' l e' := by
  subst hs
  rfl

/-- **A line at a lift `b₀`, moved by `α_h A_t`, is selected at the lift `d`** at the positions moved by `h`,
`t = d⁻¹ b₀` (`selAtL_twist`). -/
theorem twist_castLineL_sel (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hR : TwistsReaders A T readers hreaders) (h : R.Perms) (t : H) (tu : TSel readers) (b₀ d : H)
    (hbd : d⁻¹ * b₀ = t) {u : List (Fin n)} (eu : tu.letters = u) (b c : Fin M.blocks) (j : Fin (M.size b))
    (k : Fin (M.size c)) :
    T.selAtL laws u d (T.moveSel readers hreaders h d tu).pos *ᵥ
        (((R.slotAction h * A t) ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) *ᵥ
          W.castLineL T readers hreaders tu b₀ eu b c j k) =
      ((R.slotAction h * A t) ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) *ᵥ
        W.castLineL T readers hreaders tu b₀ eu b c j k := by
  have hs := W.castLineL_sel T readers hreaders tu b₀ eu b c j k
  have hm : T.selAtL laws u d (T.moveSel readers hreaders h d tu).pos *
      (((R.slotAction h * A t) ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) *
        T.selAtL laws u b₀ tu.pos) =
      ((R.slotAction h * A t) ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) *
        T.selAtL laws u b₀ tu.pos := by
    rw [T.selAtL_twist hA hT hR h t u b₀ d hbd tu.pos, T.pos_moveSel readers hreaders h d tu eu, ← Matrix.mul_assoc,
      T.selAtL_idem]
  rw [← hs, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, hm, ← Matrix.mulVec_mulVec]

variable (mat A) in
/-- **The row of a node at lifts** (Lemma 14.37 in the labelled frame, Lemma 13.25): the coefficients of the image of
a line of the input word at the lift `(left lift) · s`, moved by `α_h A_s`, under the value at the unit, in the lines
of the output word at its left lift. -/
def trueRowL (hsize : ∀ b, 0 < M.size b) (ρ : H) {u v : List (Fin n)} (e : Expr S u v)
    (ℓ : Expr.Labels R.Perms readers e) (h : R.Perms) (s : H) (tu tv : TSel readers) (eu : tu.letters = u)
    (ev : tv.letters = v) (b c : Fin M.blocks) (j : Fin (M.size b)) (b' c' : Fin M.blocks) (j' : Fin (M.size b'))
    (k' : Fin (M.size c')) : L.K :=
  W.coefOfL T readers hreaders tv (leftLift T.σ v ρ) ev (T.unitL laws mat A readers hreaders ρ e ℓ *ᵥ
    (((R.slotAction h * A s) ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) *ᵥ
      W.castLineL T readers hreaders tu (leftLift T.σ u ρ * s) eu b c j ⟨0, hsize c⟩)) b' c' j' k'

/-- **The image of a line at lifts is the combination of the output lines with the row** (Section 14). -/
theorem image_expandL (hsize : ∀ b, 0 < M.size b) (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hR : TwistsReaders A T readers hreaders) (ρ : H) {u v : List (Fin n)} (e : Expr S u v)
    (ℓ : Expr.Labels R.Perms readers e)
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ e ℓ)
    (hs : T.KeepsSelL readers hreaders couponOutL laws mat A act e) (h : R.Perms) (s : H) (tu : TSel readers)
    (eu : tu.letters = u)
    (ev : (T.outSelL readers hreaders couponOutL ρ e ℓ
      (T.moveSel readers hreaders h (leftLift T.σ u ρ) tu)).letters = v)
    (hl : ∀ x ∈ T.selWord readers hreaders (T.outSelL readers hreaders couponOutL ρ e ℓ
      (T.moveSel readers hreaders h (leftLift T.σ u ρ) tu)) (leftLift T.σ v ρ), M.isLine x.1)
    (b c : Fin M.blocks) (j : Fin (M.size b)) :
    T.unitL laws mat A readers hreaders ρ e ℓ *ᵥ
        (((R.slotAction h * A s) ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) *ᵥ
          W.castLineL T readers hreaders tu (leftLift T.σ u ρ * s) eu b c j ⟨0, hsize c⟩) =
      ∑ b', ∑ c', ∑ j', ∑ k', W.trueRowL T readers hreaders mat A hsize ρ e ℓ h s tu _ eu ev b c j b' c' j' k' •
        W.castLineL T readers hreaders (T.outSelL readers hreaders couponOutL ρ e ℓ
          (T.moveSel readers hreaders h (leftLift T.σ u ρ) tu)) (leftLift T.σ v ρ) ev b' c' j' k' := by
  have hm : (T.moveSel readers hreaders h (leftLift T.σ u ρ) tu).letters = u := by
    rw [T.letters_moveSel, eu]
  have sm := hs ρ ℓ _ hm hc
  have hy := W.twist_castLineL_sel T readers hreaders hA hT hR h s tu (leftLift T.σ u ρ * s) (leftLift T.σ u ρ)
    (by rw [inv_mul_cancel_left]) eu b c j ⟨0, hsize c⟩
  have hsel : T.selAtL laws v (leftLift T.σ v ρ) (T.outSelL readers hreaders couponOutL ρ e ℓ
      (T.moveSel readers hreaders h (leftLift T.σ u ρ) tu)).pos *ᵥ
      (T.unitL laws mat A readers hreaders ρ e ℓ *ᵥ
        (((R.slotAction h * A s) ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) *ᵥ
          W.castLineL T readers hreaders tu (leftLift T.σ u ρ * s) eu b c j ⟨0, hsize c⟩)) =
      T.unitL laws mat A readers hreaders ρ e ℓ *ᵥ
        (((R.slotAction h * A s) ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) *ᵥ
          W.castLineL T readers hreaders tu (leftLift T.σ u ρ * s) eu b c j ⟨0, hsize c⟩) := by
    rw [← hy, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, sm, ← Matrix.mulVec_mulVec]
  exact W.expand_coefOfL T readers hreaders _ _ hl ev _ hsel

/-- **The row of a composite at lifts** (Section 14): the row of the second map applied to the left index of the row of
the first, both at the right lift of the composite. -/
theorem trueRowL_comp (hsize : ∀ b, 0 < M.size b) (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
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
      (T.moveSel readers hreaders h (leftLift T.σ u ρ) tu)) (leftLift T.σ w ρ), M.isLine x.1)
    (b c : Fin M.blocks) (j : Fin (M.size b)) (b' c' : Fin M.blocks) (j' : Fin (M.size b')) (k' : Fin (M.size c')) :
    W.trueRowL T readers hreaders mat A hsize ρ (Expr.comp f g) ℓ h s tu _ eu ew b c j b' c' j' k' =
      ∑ b₀, ∑ j₀, W.rowOfL T readers hreaders hsize
          (T.outSelL readers hreaders couponOutL ρ f ℓ.2.1 (T.moveSel readers hreaders h (leftLift T.σ u ρ) tu))
          (T.outSelL readers hreaders couponOutL ρ (Expr.comp f g) ℓ
            (T.moveSel readers hreaders h (leftLift T.σ u ρ) tu))
          (leftLift T.σ v ρ) (leftLift T.σ w ρ) em ew (T.unitL laws mat A readers hreaders ρ g ℓ.2.2)
          b₀ b' c' j' j₀ *
        W.trueRowL T readers hreaders mat A hsize ρ f ℓ.2.1 h s tu _ eu em b c j b₀ c' j₀ k' := by
  have hf := W.image_expandL T readers hreaders hsize hA hT hR ρ f ℓ.2.1 hc.1 hsf h s tu eu em hlm b c j
  have hcomp := W.unitL_comp_castLinesL T readers hreaders hsize hA ρ f g ℓ hc
    (T.outSelL readers hreaders couponOutL ρ f ℓ.2.1 (T.moveSel readers hreaders h (leftLift T.σ u ρ) tu))
    (T.outSelL readers hreaders couponOutL ρ (Expr.comp f g) ℓ (T.moveSel readers hreaders h (leftLift T.σ u ρ) tu))
    hlw em ew (hsg ρ ℓ.2.2 _ em hc.2.1) _ _ hf
  unfold trueRowL
  rw [hcomp]
  by_cases hb : M.leftOf (T.selWord readers hreaders (T.outSelL readers hreaders couponOutL ρ (Expr.comp f g) ℓ
      (T.moveSel readers hreaders h (leftLift T.σ u ρ) tu)) (leftLift T.σ w ρ)) c' = some b'
  · rw [W.coefOfL_expansion T readers hreaders _ _ hlw ew _ b' c' hb j' k']
    rfl
  · rw [W.coefOfL_off T readers hreaders _ _ ew _ b' c' hb j' k']
    symm
    refine Finset.sum_eq_zero fun b₀ _ => Finset.sum_eq_zero fun j₀ _ => ?_
    unfold rowOfL
    rw [W.coefOfL_off T readers hreaders _ _ ew _ b' c' hb j' _, zero_mul]

/-- **The row of a tensor product at lifts** (Lemmas 14.37 and 13.25): at the left block `c₁` of the second input
part, the contraction of the right index of the row of the first map, read at the left lift of the second output part
with the label `top g · act t h` and the twist `t s` (`t` the twist of the second arm), with the left index of the row
of the second map, at the left block of the second output part. -/
theorem trueRowL_tensor (hsize : ∀ b, 0 < M.size b) (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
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
    (b c c₁ : Fin M.blocks)
    (hc₁ : M.leftOf (T.selWord readers hreaders (tu.drop u.length) (leftLift T.σ u' ρ * s)) c = some c₁)
    (j : Fin (M.size b)) (b'' c'' : Fin M.blocks) (j' : Fin (M.size b'')) (k : Fin (M.size c'')) :
    W.trueRowL T readers hreaders mat A hsize ρ (Expr.tensor f g) ℓ h s tu _ eu ev b c j b'' c'' j' k =
      ∑ c₁', if M.leftOf (T.selWord readers hreaders (T.outSelL readers hreaders couponOutL ρ g ℓ.2.2
          (T.moveSel readers hreaders h (leftLift T.σ u' ρ) (tu.drop u.length))) (leftLift T.σ v' ρ)) c'' = some c₁'
        then ∑ m, W.trueRowL T readers hreaders mat A hsize (leftLift T.σ v' ρ) f ℓ.2.1
            (Expr.top g ℓ.2.2 * act (nodeTwist T.σ u' v' ρ) h) (nodeTwist T.σ u' v' ρ * s) (tu.take u.length) _ e₁
            f₁ b c₁ j b'' c₁' j' m *
          W.trueRowL T readers hreaders mat A hsize ρ g ℓ.2.2 h s (tu.drop u.length) _ e₂ f₂ c₁ c ⟨0, hsize c₁⟩ c₁'
            c'' m k
        else 0 := by
  have hlift := leftLift_mul_nodeTwist T.σ u u' v' ρ
  have hv₁ : leftLift T.σ v (leftLift T.σ v' ρ) = leftLift T.σ (v ++ v') ρ := (leftLift_append T.σ v v' ρ).symm
  have htake : T.moveSel readers hreaders (Expr.top g ℓ.2.2) (leftLift T.σ u (leftLift T.σ v' ρ))
      ((T.moveSel readers hreaders h (leftLift T.σ (u ++ u') ρ) tu).take u.length) =
      T.moveSel readers hreaders (Expr.top g ℓ.2.2 * act (nodeTwist T.σ u' v' ρ) h)
        (leftLift T.σ u (leftLift T.σ v' ρ)) (tu.take u.length) := by
    rw [← T.moveSel_take h u.length]
    exact T.moveSel_moveSel readers hreaders hS (Expr.top g ℓ.2.2) h (nodeTwist T.σ u' v' ρ) _ _ _
      (by rw [← hlift, inv_mul_cancel_left])
  have hdrop : (T.moveSel readers hreaders h (leftLift T.σ (u ++ u') ρ) tu).drop u.length =
      T.moveSel readers hreaders h (leftLift T.σ u' ρ) (tu.drop u.length) := by
    rw [T.moveSel_drop h u.length, e₁, wordPerm_mul_leftLift_append]
  have hout : T.outSelL readers hreaders couponOutL ρ (Expr.tensor f g) ℓ
      (T.moveSel readers hreaders h (leftLift T.σ (u ++ u') ρ) tu) =
      T.outSelL readers hreaders couponOutL (leftLift T.σ v' ρ) f ℓ.2.1
        (T.moveSel readers hreaders (Expr.top g ℓ.2.2 * act (nodeTwist T.σ u' v' ρ) h)
          (leftLift T.σ u (leftLift T.σ v' ρ)) (tu.take u.length)) ++
      T.outSelL readers hreaders couponOutL ρ g ℓ.2.2
        (T.moveSel readers hreaders h (leftLift T.σ u' ρ) (tu.drop u.length)) := by
    change T.outSelL readers hreaders couponOutL (leftLift T.σ v' ρ) f ℓ.2.1
        (T.moveSel readers hreaders (Expr.top g ℓ.2.2) (leftLift T.σ u (leftLift T.σ v' ρ))
          ((T.moveSel readers hreaders h (leftLift T.σ (u ++ u') ρ) tu).take u.length)) ++
      T.outSelL readers hreaders couponOutL ρ g ℓ.2.2
        ((T.moveSel readers hreaders h (leftLift T.σ (u ++ u') ρ) tu).drop u.length) = _
    rw [htake, hdrop]
  have hsplit : tu = tu.take u.length ++ tu.drop u.length := (List.take_append_drop _ _).symm
  have eu' : TSel.letters (tu.take u.length ++ tu.drop u.length) = u ++ u' := by
    rw [TSel.letters_append, e₁, e₂]
  have ev' : TSel.letters (T.outSelL readers hreaders couponOutL (leftLift T.σ v' ρ) f ℓ.2.1
      (T.moveSel readers hreaders (Expr.top g ℓ.2.2 * act (nodeTwist T.σ u' v' ρ) h)
        (leftLift T.σ u (leftLift T.σ v' ρ)) (tu.take u.length)) ++
      T.outSelL readers hreaders couponOutL ρ g ℓ.2.2
        (T.moveSel readers hreaders h (leftLift T.σ u' ρ) (tu.drop u.length))) = v ++ v' := by
    rw [TSel.letters_append, f₁, f₂]
  have hlv : ∀ x ∈ T.selWord readers hreaders (T.outSelL readers hreaders couponOutL (leftLift T.σ v' ρ) f ℓ.2.1
      (T.moveSel readers hreaders (Expr.top g ℓ.2.2 * act (nodeTwist T.σ u' v' ρ) h)
        (leftLift T.σ u (leftLift T.σ v' ρ)) (tu.take u.length))) (leftLift T.σ (v ++ v') ρ), M.isLine x.1 := by
    rw [← hv₁]
    exact hl₁
  have hZ := W.image_expandL T readers hreaders hsize hA hT hR (leftLift T.σ v' ρ) f ℓ.2.1 hc.1 hsf
    (Expr.top g ℓ.2.2 * act (nodeTwist T.σ u' v' ρ) h) (nodeTwist T.σ u' v' ρ * s) (tu.take u.length) e₁ f₁ hl₁
    b c₁ j
  rw [← mul_assoc, hlift, hv₁] at hZ
  have hX := W.image_expandL T readers hreaders hsize hA hT hR ρ g ℓ.2.2 hc.2.1 hsg h s (tu.drop u.length) e₂ f₂
    hl₂ c₁ c ⟨0, hsize c₁⟩
  have key := W.unitL_tensor_castLinesL T readers hreaders hsize hA hT ρ f g ℓ hc (tu.take u.length)
    (tu.drop u.length) _ _ e₁ e₂ f₁ f₂ eu' ev' s hlu hlv h b c c₁ hc₁ j _ _ hZ hX
  have hsel : T.selWord readers hreaders (T.outSelL readers hreaders couponOutL (leftLift T.σ v' ρ) f ℓ.2.1
      (T.moveSel readers hreaders (Expr.top g ℓ.2.2 * act (nodeTwist T.σ u' v' ρ) h)
        (leftLift T.σ u (leftLift T.σ v' ρ)) (tu.take u.length)) ++
      T.outSelL readers hreaders couponOutL ρ g ℓ.2.2
        (T.moveSel readers hreaders h (leftLift T.σ u' ρ) (tu.drop u.length))) (leftLift T.σ (v ++ v') ρ) =
      T.selWord readers hreaders (T.outSelL readers hreaders couponOutL (leftLift T.σ v' ρ) f ℓ.2.1
        (T.moveSel readers hreaders (Expr.top g ℓ.2.2 * act (nodeTwist T.σ u' v' ρ) h)
          (leftLift T.σ u (leftLift T.σ v' ρ)) (tu.take u.length))) (leftLift T.σ (v ++ v') ρ) ++
      T.selWord readers hreaders (T.outSelL readers hreaders couponOutL ρ g ℓ.2.2
        (T.moveSel readers hreaders h (leftLift T.σ u' ρ) (tu.drop u.length))) (leftLift T.σ v' ρ) :=
    T.selWord_append readers hreaders _ _ _ _ (by rw [f₁, wordPerm_mul_leftLift_append])
  have hlines : ∀ x ∈ T.selWord readers hreaders (T.outSelL readers hreaders couponOutL (leftLift T.σ v' ρ) f ℓ.2.1
      (T.moveSel readers hreaders (Expr.top g ℓ.2.2 * act (nodeTwist T.σ u' v' ρ) h)
        (leftLift T.σ u (leftLift T.σ v' ρ)) (tu.take u.length)) ++
      T.outSelL readers hreaders couponOutL ρ g ℓ.2.2
        (T.moveSel readers hreaders h (leftLift T.σ u' ρ) (tu.drop u.length))) (leftLift T.σ (v ++ v') ρ),
      M.isLine x.1 := by
    rw [hsel]
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hlv x hx
    · exact hl₂ x hx
  unfold trueRowL
  rw [W.castLineL_congr T readers hreaders hsplit _ eu eu', key, W.coefOfL_congr T readers hreaders hout _ ev ev']
  by_cases hb : M.leftOf (T.selWord readers hreaders (T.outSelL readers hreaders couponOutL (leftLift T.σ v' ρ) f ℓ.2.1
      (T.moveSel readers hreaders (Expr.top g ℓ.2.2 * act (nodeTwist T.σ u' v' ρ) h)
        (leftLift T.σ u (leftLift T.σ v' ρ)) (tu.take u.length)) ++
      T.outSelL readers hreaders couponOutL ρ g ℓ.2.2
        (T.moveSel readers hreaders h (leftLift T.σ u' ρ) (tu.drop u.length))) (leftLift T.σ (v ++ v') ρ)) c'' =
      some b''
  · rw [W.coefOfL_expansion T readers hreaders _ _ hlines ev' _ b'' c'' hb j' k]
    rfl
  · rw [W.coefOfL_off T readers hreaders _ _ ev' _ b'' c'' hb j' k]
    symm
    refine Finset.sum_eq_zero fun c₁' _ => ?_
    split_ifs with h₂
    · refine Finset.sum_eq_zero fun m _ => ?_
      have hb₁ : M.leftOf (T.selWord readers hreaders (T.outSelL readers hreaders couponOutL (leftLift T.σ v' ρ) f
          ℓ.2.1 (T.moveSel readers hreaders (Expr.top g ℓ.2.2 * act (nodeTwist T.σ u' v' ρ) h)
            (leftLift T.σ u (leftLift T.σ v' ρ)) (tu.take u.length))) (leftLift T.σ v (leftLift T.σ v' ρ))) c₁' ≠
          some b'' := by
        intro e
        apply hb
        rw [hsel, MoritaLines.leftOf_append, h₂, ← hv₁]
        exact e
      rw [W.coefOfL_off T readers hreaders _ _ f₁ _ b'' c₁' hb₁ j' m, zero_mul]
    · rfl

end WordLines

end LiftedRows

/-! ## The selected words and the rows of the datum: the trivial lifts -/

section Datum

/-- The letters of a prefix of a selected word are the prefix of its letters. -/
theorem SelWord.letters_take (n : ℕ) (sw : SelWord R) : SelWord.letters (sw.take n) = sw.letters.take n :=
  TSel.letters_take n sw

/-- The letters of a suffix of a selected word are the suffix of its letters. -/
theorem SelWord.letters_drop (n : ℕ) (sw : SelWord R) : SelWord.letters (sw.drop n) = sw.letters.drop n :=
  TSel.letters_drop n sw

/-- The positions of a concatenation. -/
theorem posOf_append (s₁ s₂ : SelWord R) :
    R.posOf (s₁ ++ s₂) = R.appendPos s₁.letters (R.posOf s₁) (R.posOf s₂) :=
  TSel.pos_append s₁ s₂ s₁.letters (by simp [SelWord.letters])

open RecordDatum in
/-- **At the trivial lifts the output selected words at lifts are those of the datum.** -/
theorem outSelL_trivial : ∀ (l : Unit) {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) (su : SelWord R),
    R.trivialLetters.outSelL R.readerCount trivialLetters_readerCount (fun _ => couponOut) l e ℓ su =
      outSel couponOut e ℓ su
  | _, _, _, .coupon _, _, _ => rfl
  | _, _, _, .id _, _, _ => rfl
  | _, _, _, .read _, _, _ => rfl
  | l, _, _, .comp f g, ℓ, su => by
      change R.trivialLetters.outSelL R.readerCount trivialLetters_readerCount (fun _ => couponOut) l g ℓ.2.2
          (R.trivialLetters.outSelL R.readerCount trivialLetters_readerCount (fun _ => couponOut) l f ℓ.2.1 su) =
        outSel couponOut g ℓ.2.2 (outSel couponOut f ℓ.2.1 su)
      rw [outSelL_trivial l f, outSelL_trivial l g]
  | l, _, _, .tensor (u := u) (v' := v') f g, ℓ, su => by
      change R.trivialLetters.outSelL R.readerCount trivialLetters_readerCount (fun _ => couponOut)
          (leftLift R.trivialLetters.σ v' l) f ℓ.2.1
          (R.trivialLetters.moveSel R.readerCount trivialLetters_readerCount (Expr.top g ℓ.2.2)
            (leftLift R.trivialLetters.σ u (leftLift R.trivialLetters.σ v' l)) (su.take u.length)) ++
        R.trivialLetters.outSelL R.readerCount trivialLetters_readerCount (fun _ => couponOut) l g ℓ.2.2
          (su.drop u.length) =
        outSel couponOut f ℓ.2.1 (SelWord.move (R.topLabel g ℓ.2.2) (su.take u.length)) ++
          outSel couponOut g ℓ.2.2 (su.drop u.length)
      rw [outSelL_trivial _ f, outSelL_trivial l g, moveSel_trivial, R.topLabel_eq_top]

open RecordDatum in
/-- **At the trivial lifts keeping the selected parts at lifts is keeping them.** -/
theorem keepsSel_iff_trivial {u v : List (Fin R.letters)} (e : Expr R.signature u v) :
    KeepsSel laws couponOut e ↔ R.trivialLetters.KeepsSelL R.readerCount trivialLetters_readerCount
      (fun _ => couponOut) laws R.signatureMat (fun _ => 1) (fun _ g => g) e := by
  constructor
  · intro hs _ ℓ tu h hc
    have key := hs ℓ tu h ((R.consistentNode_iff_lift laws e ℓ).mpr hc)
    rw [R.selMap_iff_trivial, R.unitOf_eq_unitL_trivial, ← outSelL_trivial ()] at key
    exact key
  · intro hs ℓ su h hc
    rw [R.selMap_iff_trivial, R.unitOf_eq_unitL_trivial, ← outSelL_trivial ()]
    exact hs () ℓ su h ((R.consistentNode_iff_lift laws e ℓ).mp hc)

open RecordDatum in
/-- **The output words have the output letters** when the coupons' do. -/
theorem letters_outSel (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
      (couponOut k g su).letters = R.signature.output k) :
    ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v) (ℓ : Expr.Labels R.Perms R.readerCount e)
      (su : SelWord R), su.letters = u → (outSel couponOut e ℓ su).letters = v := fun e ℓ su h => by
  rw [← outSelL_trivial ()]
  exact R.trivialLetters.letters_outSelL (hreaders := trivialLetters_readerCount) (couponOutL := fun _ => couponOut)
    (fun _ => couponLetters) () e ℓ su h

open RecordDatum in
/-- The positions of the output of a tensor product are appended. -/
theorem posOf_outSel_tensor (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
      (couponOut k g su).letters = R.signature.output k)
    {u v u' v' : List (Fin R.letters)} (f : Expr R.signature u v) (g : Expr R.signature u' v')
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.tensor f g)) (su : SelWord R) (h : su.letters = u ++ u') :
    R.posOf (outSel couponOut (Expr.tensor f g) ℓ su) =
      R.appendPos v (R.posOf (outSel couponOut f ℓ.2.1 (SelWord.move (R.topLabel g ℓ.2.2) (su.take u.length))))
        (R.posOf (outSel couponOut g ℓ.2.2 (su.drop u.length))) := by
  have key := R.trivialLetters.pos_outSelL_tensor (hreaders := trivialLetters_readerCount)
    (couponOutL := fun _ => couponOut) (fun _ => couponLetters) () f g ℓ su h v rfl
  simp only [outSelL_trivial, moveSel_trivial, ← R.topLabel_eq_top] at key
  exact key

/-- The positions of an input of a tensor product are those of its two parts appended. -/
theorem posOf_split (su : SelWord R) {u u' : List (Fin R.letters)} (h : su.letters = u ++ u') :
    R.posOf su = R.appendPos u (R.posOf (su.take u.length)) (R.posOf (su.drop u.length)) :=
  TSel.pos_split su h u rfl

open RecordDatum in
/-- **A reader layer keeps the selected parts from every input position** (`selAllL_reads`). -/
theorem selAll_reads (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
      (couponOut k g su).letters = R.signature.output k) :
    ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.IsReads e →
      ∀ (ℓ : Expr.Labels R.Perms R.readerCount e), R.ConsistentNode laws e ℓ → ∀ (su : SelWord R), su.letters = u →
      ∀ p : ℕ → ℕ, R.SelMap laws (R.unitOf laws e ℓ) p (R.posOf (outSel couponOut e ℓ su)) := by
  intro u v e hr ℓ hc su h p
  rw [R.selMap_iff_trivial, R.unitOf_eq_unitL_trivial, ← outSelL_trivial ()]
  exact R.trivialLetters.selAllL_reads (hreaders := trivialLetters_readerCount) (couponOutL := fun _ => couponOut)
    (mat := R.signatureMat) (fun _ => couponLetters) (twistLaws_one R) (twistsLetters_trivial (R := R) laws)
    (twistsReaders_trivial (R := R)) () e hr ℓ ((R.consistentNode_iff_lift laws e ℓ).mp hc) su h p

open RecordDatum in
/-- **A composite read by a reader layer keeps the selected parts** whatever its first arm (Lemma 14.34:
the output ports of an occurrence start new strands with their own variables). -/
theorem keepsSel_comp_reads (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
      (couponOut k g su).letters = R.signature.output k)
    {u v w : List (Fin R.letters)} (f : Expr R.signature u v) (g : Expr R.signature v w) (hr : Expr.IsReads g) :
    KeepsSel laws couponOut (Expr.comp f g) :=
  (keepsSel_iff_trivial _).mpr (R.trivialLetters.keepsSelL_comp_reads (fun _ => couponLetters) (twistLaws_one R)
    (twistsLetters_trivial (R := R) laws) (twistsReaders_trivial (R := R)) f g hr)

open RecordDatum in
/-- Identities keep the selected parts. -/
theorem keepsSel_id (w : List (Fin R.letters)) : KeepsSel laws couponOut (Expr.id (S := R.signature) w) :=
  (keepsSel_iff_trivial _).mpr (R.trivialLetters.keepsSelL_id (twistLaws_one R) w)

open RecordDatum in
/-- Composites of nodes keeping the selected parts keep them. -/
theorem keepsSel_comp (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
      (couponOut k g su).letters = R.signature.output k)
    {u v w : List (Fin R.letters)} {f : Expr R.signature u v} {g : Expr R.signature v w}
    (hf : KeepsSel laws couponOut f) (hg : KeepsSel laws couponOut g) : KeepsSel laws couponOut (Expr.comp f g) :=
  (keepsSel_iff_trivial _).mpr (R.trivialLetters.keepsSelL_comp (fun _ => couponLetters) (twistLaws_one R)
    ((keepsSel_iff_trivial f).mp hf) ((keepsSel_iff_trivial g).mp hg))

open RecordDatum in
/-- Tensor products of nodes keeping the selected parts keep them. -/
theorem keepsSel_tensor (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
      (couponOut k g su).letters = R.signature.output k)
    {u v u' v' : List (Fin R.letters)} {f : Expr R.signature u v} {g : Expr R.signature u' v'}
    (hsf : KeepsSel laws couponOut f) (hsg : KeepsSel laws couponOut g) :
    KeepsSel laws couponOut (Expr.tensor f g) :=
  (keepsSel_iff_trivial _).mpr (R.trivialLetters.keepsSelL_tensor (fun _ => couponLetters) (twistLaws_one R)
    (twistsLetters_trivial (R := R) laws) (twistsReaders_trivial (R := R)) ((keepsSel_iff_trivial f).mp hsf)
    ((keepsSel_iff_trivial g).mp hsg))

open RecordDatum in
/-- Moving a selected word commutes with taking prefixes. -/
theorem SelWord.move_take (h : R.Perms) (n : ℕ) : ∀ sw : SelWord R,
    SelWord.move h (sw.take n) = (SelWord.move h sw).take n := fun sw => by
  have key := R.trivialLetters.moveSel_take (hreaders := trivialLetters_readerCount) h n () sw
  simp only [moveSel_trivial] at key
  exact key

open RecordDatum in
/-- Moving a selected word commutes with dropping prefixes. -/
theorem SelWord.move_drop (h : R.Perms) (n : ℕ) : ∀ sw : SelWord R,
    SelWord.move h (sw.drop n) = (SelWord.move h sw).drop n := fun sw => by
  have key := R.trivialLetters.moveSel_drop (hreaders := trivialLetters_readerCount) h n () sw
  simp only [moveSel_trivial] at key
  exact key.symm

open RecordDatum in
/-- Moving by a product is moving twice. -/
theorem SelWord.move_mul (h' h : R.Perms) : ∀ sw : SelWord R,
    SelWord.move (h' * h) sw = SelWord.move h' (SelWord.move h sw) := fun sw => by
  have key := R.trivialLetters.moveSel_moveSel R.readerCount trivialLetters_readerCount actsOnSorts_trivial h' h ()
    sw () () rfl
  simp only [moveSel_trivial] at key
  exact key.symm

/-- The slot actions of `h'` and `h`, tensored with the identity, compose to that of `h' * h`. -/
theorem slotAction_mul_kron (hlaws : R.Laws) (h' h : R.Perms) {Y : Type} [Fintype Y] [DecidableEq Y]
    (x : R.Reg × Y → L.K) :
    (R.slotAction h' ⊗ₖ (1 : Matrix Y Y L.K)) *ᵥ ((R.slotAction h ⊗ₖ (1 : Matrix Y Y L.K)) *ᵥ x) =
      (R.slotAction (h' * h) ⊗ₖ (1 : Matrix Y Y L.K)) *ᵥ x := by
  rw [Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hlaws.slotAction_mul]

namespace WordLines

variable {M : MoritaLines R laws} (W : WordLines M)

open RecordDatum in
/-- A line of a word moved by `α_h ⊗ I` is selected at the moved positions. -/
theorem slot_castLine_sel (h : R.Perms) (su : SelWord R) {u : List (Fin R.letters)} (eu : su.letters = u)
    (b c : Fin M.blocks) (j : Fin (M.size b)) (k : Fin (M.size c)) :
    R.selAt laws u (R.posOf (SelWord.move h su)) *ᵥ
        ((R.slotAction h ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) *ᵥ
          W.castLine su eu b c j k) =
      (R.slotAction h ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) *ᵥ
        W.castLine su eu b c j k := by
  have key := W.twist_castLineL_sel R.trivialLetters R.readerCount trivialLetters_readerCount (twistLaws_one R)
    (twistsLetters_trivial (R := R) laws) (twistsReaders_trivial (R := R)) h () su () () rfl eu b c j k
  simp only [selAtL_trivial, moveSel_trivial, Matrix.mul_one, castLineL_trivial] at key
  exact key

/-- **The row of a twisted node**: the coefficients of the image of a line of the input word under the
value at the unit after `α_h ⊗ I`, in the lines of the output word. -/
def trueRow (hsize : ∀ b, 0 < M.size b) {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) (h : R.Perms) (su sv : SelWord R) (eu : su.letters = u)
    (ev : sv.letters = v) (b c : Fin M.blocks) (j : Fin (M.size b)) (b' c' : Fin M.blocks)
    (j' : Fin (M.size b')) (k' : Fin (M.size c')) : L.K :=
  W.coefOf sv ev (R.unitOf laws e ℓ *ᵥ
    ((R.slotAction h ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) *ᵥ
      W.castLine su eu b c j ⟨0,hsize c⟩)) b' c' j' k'

open RecordDatum in
/-- **At the trivial lifts the rows at lifts are the rows of the datum.** -/
theorem trueRowL_trivial (hsize : ∀ b, 0 < M.size b) (l s : Unit) {u v : List (Fin R.letters)}
    (e : Expr R.signature u v) (ℓ : Expr.Labels R.Perms R.readerCount e) (h : R.Perms) (su sv : SelWord R)
    (eu : su.letters = u) (ev : sv.letters = v) (b c : Fin M.blocks) (j : Fin (M.size b)) (b' c' : Fin M.blocks)
    (j' : Fin (M.size b')) (k' : Fin (M.size c')) :
    W.trueRowL R.trivialLetters R.readerCount trivialLetters_readerCount R.signatureMat (fun _ => 1) hsize l e ℓ h s
      su sv eu ev b c j b' c' j' k' = W.trueRow hsize e ℓ h su sv eu ev b c j b' c' j' k' := by
  unfold trueRowL trueRow
  rw [W.coefOfL_trivial, W.castLineL_trivial, Matrix.mul_one, ← R.unitOf_eq_unitL_trivial]

end WordLines

end Datum

end SymPlGH.Evaluation.Odd.Record
