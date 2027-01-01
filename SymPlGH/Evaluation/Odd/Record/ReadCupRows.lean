module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenReadTurnDiag
public import SymPlGH.Evaluation.Odd.Record.Row.RowUnions
public import SymPlGH.Evaluation.Odd.Record.LiftedReadRows

@[expose] public section

attribute [local simp] Function.swap

/-!
# The rows of the read cups and the read caps of words

Lemma 12.9 (at a node of kind O the cap pairs the two inverse lines
nondegenerately), Lemma 15.23 (the cup of `U` has at the right block `u(c)` only the component on the pair
`(u(c), c)`, a nonzero multiple of an isomorphism), Lemma 13.23
(the caps at fixed labels: the dual corner is the inverse partial Morita line, the restricted cap is a nonzero multiple
of an isomorphism, and composites of such caps are injective on their supports, by induction on the word).

Over the datum, the rules of the rows of the nodes at the trivial lifts: a composite is nonzero exactly when both
children are (`WordLines.fullRowOf_comp_ne_zero_iff`), a tensor product exactly when its second child is nonzero at the
column and its first child at the left block of the output word of the second child there
(`WordLines.fullRowOf_tensor_ne_zero_iff`), and the identity of a word exactly when its selected word has a left block
at the column (`WordLines.fullRowOf_id_ne_zero_iff`). A map with an empty input or an empty output inserted between two
identities is read at the block to which the right identity carries the column (`fullRowOf_insert_ne_zero_iff`,
`fullRowOf_insertCap_ne_zero_iff`), and a map out of the empty word that is nonzero at a column returns the column
(`leftOf_eq_of_fullRowOf_nil`).

When the dual of every line letter has at the same slot the transposed lines (`MoritaLines.DualLinesAt`), a diagonal
turn `w wᵛ` and a diagonal cap turn `wᵛ w` return every column at which their second half is defined
(`DualLinesAt.leftOf_turn`, `DualLinesAt.leftOf_capTurn`). Splitting a read cup at its first letter
(`readCupSplit`) and a read cap at its innermost pair (`readCapSplit`), the rows of the read cups and read caps of all
words follow from those of the letters by induction on the word: (G1) `readCupRows_of_letters`, (G2)
`readCapRows_of_letters`. Reading a datum word as the forward names of its positions (`MoritaLines.wordLo`,
`wordNames`), the rows of the turns and the cap turns of all datum words follow from those of the single letters
(`MoritaLines.cupVecRows_of_letters`, `WordLines.capVecRows_of_letters`), the statements the rows at lifts are read
from (`cupRows_of_cupVecRows`, `capRows_of_capVecRows`). The transposed lines of the duals themselves follow from the
read cups of the letters (`MoritaLines.dualLines_of_cupVecRows`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-! ## The rules of the rows over the datum -/

namespace WordLines

variable {M : MoritaLines R laws} (W : WordLines M)
  {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}

open RecordDatum in
/-- **The composite rule over the datum** (Lemma 12.9 at a node of kind O): the composite rule at lifts
(`fullRowOfL_comp_ne_zero_iff`) at the trivial lifts. -/
theorem fullRowOf_comp_ne_zero_iff (hsize : ∀ b, 0 < M.size b)
    {u v w : List (Fin R.letters)} (f : Expr R.signature u v) (g : Expr R.signature v w)
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp f g)) (hc : R.ConsistentNode laws (Expr.comp f g) ℓ)
    (hsf : KeepsSel laws couponOut f) (hsg : KeepsSel laws couponOut g) (su : SelWord R)
    (eu : su.letters = u)
    (em : (outSel couponOut f ℓ.2.1 (SelWord.move 1 su)).letters = v)
    (ew : (outSel couponOut (Expr.comp f g) ℓ (SelWord.move 1 su)).letters = w)
    (hlm : ∀ s ∈ outSel couponOut f ℓ.2.1 (SelWord.move 1 su), M.isLine s.1)
    (hlw : ∀ s ∈ outSel couponOut (Expr.comp f g) ℓ (SelWord.move 1 su), M.isLine s.1) (c : Fin M.blocks) :
    W.fullRowOf hsize (Expr.comp f g) ℓ 1 su _ eu ew c ≠ 0 ↔
      W.fullRowOf hsize f ℓ.2.1 1 su _ eu em c ≠ 0 ∧
        W.fullRowOf hsize g ℓ.2.2 1 (outSel couponOut f ℓ.2.1 (SelWord.move 1 su))
          (outSel couponOut (Expr.comp f g) ℓ (SelWord.move 1 su)) em ew c ≠ 0 := by
  have hM : outSel couponOut f ℓ.2.1 (SelWord.move 1 su) = R.trivialLetters.outSelL R.readerCount
      trivialLetters_readerCount (fun _ => couponOut) () f ℓ.2.1 (R.trivialLetters.moveSel R.readerCount
        trivialLetters_readerCount 1 (leftLift R.trivialLetters.σ u ()) su) := by
    rw [moveSel_trivial, outSelL_trivial]
  have hW : outSel couponOut (Expr.comp f g) ℓ (SelWord.move 1 su) = R.trivialLetters.outSelL R.readerCount
      trivialLetters_readerCount (fun _ => couponOut) () (Expr.comp f g) ℓ (R.trivialLetters.moveSel R.readerCount
        trivialLetters_readerCount 1 (leftLift R.trivialLetters.σ u ()) su) := by
    rw [moveSel_trivial, outSelL_trivial]
  generalize hX : outSel couponOut f ℓ.2.1 (SelWord.move 1 su) = X at em hlm ⊢
  generalize hZ : outSel couponOut (Expr.comp f g) ℓ (SelWord.move 1 su) = Z at ew hlw ⊢
  obtain rfl : X = _ := hX.symm.trans hM
  obtain rfl : Z = _ := hZ.symm.trans hW
  have key := W.fullRowOfL_comp_ne_zero_iff R.trivialLetters R.readerCount trivialLetters_readerCount hsize
    (twistLaws_one R) (twistsLetters_trivial (R := R) laws) (twistsReaders_trivial (R := R)) () f g ℓ
    ((R.consistentNode_iff_lift laws _ ℓ).mp hc) ((keepsSel_iff_trivial f).mp hsf) ((keepsSel_iff_trivial g).mp hsg)
    su eu em ew (by rw [selWord_trivial]; exact hlm) (by rw [selWord_trivial]; exact hlw) c
  simp only [W.fullRowOfL_trivial] at key
  exact key

open RecordDatum in
/-- **The tensor rule over the datum** (Lemma 12.9 at a node of kind O; Lemma 15.23): the tensor rule at lifts
(`fullRowOfL_tensor_ne_zero_iff`) at the trivial lifts. -/
theorem fullRowOf_tensor_ne_zero_iff (hsize : ∀ b, 0 < M.size b)
    {u v u' v' : List (Fin R.letters)} (f : Expr R.signature u v) (g : Expr R.signature u' v')
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.tensor f g)) (hc : R.ConsistentNode laws (Expr.tensor f g) ℓ)
    (hsf : KeepsSel laws couponOut f) (hsg : KeepsSel laws couponOut g) (su : SelWord R)
    (eu : su.letters = u ++ u')
    (e₁ : SelWord.letters (su.take u.length) = u) (e₂ : SelWord.letters (su.drop u.length) = u')
    (e₁' : SelWord.letters (SelWord.move (Expr.top g ℓ.2.2 * 1) (su.take u.length)) = u)
    (f₁ : (outSel couponOut f ℓ.2.1 (SelWord.move (Expr.top g ℓ.2.2 * 1) (su.take u.length))).letters = v)
    (f₂ : (outSel couponOut g ℓ.2.2 (SelWord.move 1 (su.drop u.length))).letters = v')
    (ev : (outSel couponOut (Expr.tensor f g) ℓ (SelWord.move 1 su)).letters = v ++ v')
    (hlu : ∀ s ∈ su.take u.length, M.isLine s.1)
    (hlm₁ : ∀ s ∈ SelWord.move (Expr.top g ℓ.2.2 * 1) (su.take u.length), M.isLine s.1)
    (hl₁ : ∀ s ∈ outSel couponOut f ℓ.2.1 (SelWord.move (Expr.top g ℓ.2.2 * 1) (su.take u.length)), M.isLine s.1)
    (hl₂ : ∀ s ∈ outSel couponOut g ℓ.2.2 (SelWord.move 1 (su.drop u.length)), M.isLine s.1) (c : Fin M.blocks) :
    W.fullRowOf hsize (Expr.tensor f g) ℓ 1 su _ eu ev c ≠ 0 ↔
      W.fullRowOf hsize g ℓ.2.2 1 (su.drop u.length) _ e₂ f₂ c ≠ 0 ∧
        ∃ c₁, M.leftOf (outSel couponOut g ℓ.2.2 (SelWord.move 1 (su.drop u.length))) c = some c₁ ∧
          W.fullRowOf hsize f ℓ.2.1 1 (SelWord.move (Expr.top g ℓ.2.2 * 1) (su.take u.length)) _ e₁' f₁ c₁ ≠ 0 := by
  have hY : SelWord.move (Expr.top g ℓ.2.2 * 1) (su.take u.length) =
      R.trivialLetters.moveSel R.readerCount trivialLetters_readerCount (Expr.top g ℓ.2.2 * 1)
        (leftLift R.trivialLetters.σ u (leftLift R.trivialLetters.σ v' ())) (su.take u.length) := by
    rw [moveSel_trivial]
  generalize hY' : SelWord.move (Expr.top g ℓ.2.2 * 1) (su.take u.length) = Y at e₁' f₁ hlm₁ hl₁ ⊢
  obtain rfl : Y = _ := hY'.symm.trans hY
  have h₁ : outSel couponOut f ℓ.2.1 (R.trivialLetters.moveSel R.readerCount trivialLetters_readerCount
      (Expr.top g ℓ.2.2 * 1) (leftLift R.trivialLetters.σ u (leftLift R.trivialLetters.σ v' ())) (su.take u.length)) =
      R.trivialLetters.outSelL R.readerCount trivialLetters_readerCount (fun _ => couponOut)
        (leftLift R.trivialLetters.σ v' ()) f ℓ.2.1 (R.trivialLetters.moveSel R.readerCount trivialLetters_readerCount
          (Expr.top g ℓ.2.2 * 1) (leftLift R.trivialLetters.σ u (leftLift R.trivialLetters.σ v' ()))
          (su.take u.length)) := by
    rw [outSelL_trivial]
  have h₂ : outSel couponOut g ℓ.2.2 (SelWord.move 1 (su.drop u.length)) =
      R.trivialLetters.outSelL R.readerCount trivialLetters_readerCount (fun _ => couponOut) () g ℓ.2.2
        (R.trivialLetters.moveSel R.readerCount trivialLetters_readerCount 1 (leftLift R.trivialLetters.σ u' ())
          (su.drop u.length)) := by
    rw [moveSel_trivial, outSelL_trivial]
  have hv : outSel couponOut (Expr.tensor f g) ℓ (SelWord.move 1 su) =
      R.trivialLetters.outSelL R.readerCount trivialLetters_readerCount (fun _ => couponOut) () (Expr.tensor f g) ℓ
        (R.trivialLetters.moveSel R.readerCount trivialLetters_readerCount 1
          (leftLift R.trivialLetters.σ (u ++ u') ()) su) := by
    rw [moveSel_trivial, outSelL_trivial]
  generalize hX₁ : outSel couponOut f ℓ.2.1 (R.trivialLetters.moveSel R.readerCount trivialLetters_readerCount
      (Expr.top g ℓ.2.2 * 1) (leftLift R.trivialLetters.σ u (leftLift R.trivialLetters.σ v' ())) (su.take u.length)) =
    X₁ at f₁ hl₁ ⊢
  generalize hX₂ : outSel couponOut g ℓ.2.2 (SelWord.move 1 (su.drop u.length)) = X₂ at f₂ hl₂ ⊢
  generalize hXv : outSel couponOut (Expr.tensor f g) ℓ (SelWord.move 1 su) = Xv at ev ⊢
  obtain rfl : X₁ = _ := hX₁.symm.trans h₁
  obtain rfl : X₂ = _ := hX₂.symm.trans h₂
  obtain rfl : Xv = _ := hXv.symm.trans hv
  have key := W.fullRowOfL_tensor_ne_zero_iff R.trivialLetters R.readerCount trivialLetters_readerCount hsize
    (twistLaws_one R) (twistsLetters_trivial (R := R) laws) (twistsReaders_trivial (R := R)) actsOnSorts_trivial ()
    f g ℓ ((R.consistentNode_iff_lift laws _ ℓ).mp hc) ((keepsSel_iff_trivial f).mp hsf)
    ((keepsSel_iff_trivial g).mp hsg) su eu e₁ e₂ e₁' f₁ f₂ ev (by rw [selWord_trivial]; exact hlu)
    (by rw [selWord_trivial]; exact hlm₁) (by rw [selWord_trivial]; exact hl₁) (by rw [selWord_trivial]; exact hl₂) c
  simp only [W.fullRowOfL_trivial, selWord_trivial] at key
  exact key

open RecordDatum in
/-- **The identity of a word over the datum is nonzero at a column exactly when its selected word has a left block
there** (`fullRowOfL_id_ne_zero_iff` at the trivial lifts). -/
theorem fullRowOf_id_ne_zero_iff (hsize : ∀ b, 0 < M.size b) (w : List (Fin R.letters)) (su : SelWord R)
    (eu : su.letters = w) (hl : ∀ s ∈ su, M.isLine s.1) (c : Fin M.blocks) :
    W.fullRowOf hsize (Expr.id (S := R.signature) w) (1 : R.Perms) 1 su su eu eu c ≠ 0 ↔ (M.leftOf su c).isSome := by
  have key := W.fullRowOfL_id_ne_zero_iff R.trivialLetters R.readerCount trivialLetters_readerCount
    (S := R.signature) (mat := R.signatureMat) hsize (twistLaws_one R) () w su eu
    (by rw [selWord_trivial]; exact hl) c
  simp only [W.fullRowOfL_trivial, selWord_trivial] at key
  exact key

end WordLines

/-! ## The return of a turn of a word through its dual -/

namespace MoritaLines

open SymPlGH.Record.Direct (Letter dualLetter)

variable (M : MoritaLines R laws)

/-- **The dual of a line letter has at the same slot the transposed lines** (Lemma 13.23: the
dual corner `z_w F(Y^dual) z_u` is the inverse partial Morita line). -/
def DualLinesAt (lo : Letter → Fin R.letters) : Prop :=
  ∀ (x : Letter) (i : Fin (R.readerCount (lo x))) (i' : Fin (R.readerCount (lo (dualLetter x)))), i.val = i'.val →
    M.isLine (lo x) → M.isLine (lo (dualLetter x)) →
    ∀ b c : Fin M.blocks, 0 < M.mult (lo (dualLetter x)) i' c b ↔ 0 < M.mult (lo x) i b c

variable {M}

/-- **A letter and its dual at the same slot return a block to itself**: the dual carries `c` to `c₁` exactly when
the letter carries `c₁` to `c`. -/
theorem DualLinesAt.leftOf_pair {lo : Letter → Fin R.letters} (hDL : M.DualLinesAt lo) (x : Letter)
    (i : Fin (R.readerCount (lo x))) (i' : Fin (R.readerCount (lo (dualLetter x)))) (hii : i.val = i'.val)
    (hx : M.isLine (lo x)) (hxv : M.isLine (lo (dualLetter x))) {c c₁ : Fin M.blocks}
    (h : M.leftOf [⟨lo (dualLetter x), i'⟩] c = some c₁) : M.leftOf [⟨lo x, i⟩] c₁ = some c :=
  M.leftOf_single hx i ((hDL x i i' hii hx hxv c c₁).mp (M.mult_of_leftOf_single h))

end MoritaLines

/-- **A selected word in three parts** along a decomposition of its letters. -/
theorem SelWord.split3 (s : SelWord R) (A B C : List (Fin R.letters)) (h : s.letters = (A ++ B) ++ C) :
    s = (s.take A.length ++ (s.drop A.length).take B.length) ++ s.drop (A.length + B.length) ∧
      SelWord.letters (s.take A.length) = A ∧ SelWord.letters ((s.drop A.length).take B.length) = B ∧
      SelWord.letters (s.drop (A.length + B.length)) = C := by
  obtain ⟨t1, t2, t3⟩ := take_drop_split3 A B C
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
  · rw [SelWord.letters_take, h, t1]
  · rw [SelWord.letters_take, SelWord.letters_drop, h, t2]
  · rw [SelWord.letters_drop, h, t3]

/-- **The diagonal of a turn of a word split at its first letter**: the turn `a w wᵛ aᵛ` is diagonal exactly when the
two legs of `a` are and the turn of `w` is. -/
theorem turnDiag_split (A B C : SelWord R) (m : ℕ) (hA : A.length = 1) (hB : B.length = m + m) :
    TurnDiag (m + 1) (R.posOf ((A ++ B) ++ C)) ↔ TurnDiag 1 (R.posOf (A ++ C)) ∧ TurnDiag m (R.posOf B) := by
  have hAl : A.letters.length = 1 := by rw [List.length_map, hA]
  have hABl : (A ++ B).letters.length = 1 + (m + m) := by
    rw [SelWord.letters_append, List.length_append, hAl, List.length_map, hB]
  have e : ∀ k, R.posOf ((A ++ B) ++ C) k =
      if k < 1 + (m + m) then (if k < 1 then R.posOf A k else R.posOf B (k - 1))
        else R.posOf C (k - (1 + (m + m))) := by
    intro k
    rw [posOf_append, posOf_append]
    unfold RecordDatum.appendPos
    rw [hABl, hAl]
  have e' : ∀ k, R.posOf (A ++ C) k = if k < 1 then R.posOf A k else R.posOf C (k - 1) := by
    intro k
    rw [posOf_append]
    unfold RecordDatum.appendPos
    rw [hAl]
  constructor
  · intro h
    refine ⟨fun k hk => ?_, fun j hj => ?_⟩
    · obtain rfl : k = 0 := by omega
      have h0 := h 0 (by omega)
      rw [e, e] at h0
      rw [e', e']
      simp only [show (0 : ℕ) < 1 + (m + m) by omega, show (0 : ℕ) < 1 by omega, ite_true,
        show ¬ (m + 1 + (m + 1) - 1 - 0 < 1 + (m + m)) by omega, ite_false] at h0
      simp only [show (0 : ℕ) < 1 by omega, ite_true, show ¬ (1 + 1 - 1 - 0 < 1) by omega, ite_false]
      rw [h0]
      congr 1
      omega
    · have h1 := h (j + 1) (by omega)
      rw [e, e] at h1
      simp only [show j + 1 < 1 + (m + m) by omega, show ¬ (j + 1 < 1) by omega, ite_true, ite_false,
        show m + 1 + (m + 1) - 1 - (j + 1) < 1 + (m + m) by omega,
        show ¬ (m + 1 + (m + 1) - 1 - (j + 1) < 1) by omega] at h1
      rw [show j + 1 - 1 = j by omega] at h1
      rw [h1]
      congr 1
      omega
  · rintro ⟨h1, h2⟩ k hk
    rw [e, e]
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · have h0 := h1 0 (by omega)
      rw [e', e'] at h0
      simp only [show (0 : ℕ) < 1 by omega, ite_true, show ¬ (1 + 1 - 1 - 0 < 1) by omega, ite_false] at h0
      simp only [show (0 : ℕ) < 1 + (m + m) by omega, show (0 : ℕ) < 1 by omega, ite_true,
        show ¬ (m + 1 + (m + 1) - 1 - 0 < 1 + (m + m)) by omega, ite_false]
      rw [h0]
      congr 1
      omega
    · have hj := h2 (k - 1) (by omega)
      simp only [show k < 1 + (m + m) by omega, show ¬ (k < 1) by omega, ite_true, ite_false,
        show m + 1 + (m + 1) - 1 - k < 1 + (m + m) by omega, show ¬ (m + 1 + (m + 1) - 1 - k < 1) by omega]
      rw [hj]
      congr 1
      omega

/-- A selected word with one letter. -/
theorem SelWord.eq_single {s : SelWord R} {a : Fin R.letters} (h : s.letters = [a]) :
    ∃ i : Fin (R.readerCount a), s = [⟨a, i⟩] := by
  match s, h with
  | [⟨b, i⟩], h =>
      have hb : b = a := by simpa using h
      subst hb
      exact ⟨i, rfl⟩

/-- **A selected word in three parts**, as three selected words. -/
theorem SelWord.exists_split3 (s : SelWord R) (A B C : List (Fin R.letters)) (h : s.letters = (A ++ B) ++ C) :
    ∃ sA sB sC : SelWord R, s = (sA ++ sB) ++ sC ∧ sA.letters = A ∧ sB.letters = B ∧ sC.letters = C := by
  obtain ⟨h1, h2, h3, h4⟩ := SelWord.split3 s A B C h
  exact ⟨_, _, _, h1, h2, h3, h4⟩

open SymPlGH.NativeOwner in
open SymPlGH.Record.Direct (Letter Word dualLetter) in
/-- **A diagonal turn of a word returns every column at which its second half is defined** (Lemma 13.23: the inner
pairs return segment by segment, each letter followed by its dual at the same slot). -/
theorem MoritaLines.DualLinesAt.leftOf_turn {M : MoritaLines R laws} {lo : Letter → Fin R.letters}
    (hDL : M.DualLinesAt lo) :
    ∀ (u : Word) (s : SelWord R), s.letters = (u ++ WordNode.dualWord u).map lo →
      TurnDiag u.length (R.posOf s) → (∀ y ∈ s, M.isLine y.1) → ∀ c : Fin M.blocks,
      (M.leftOf (s.drop u.length) c).isSome → M.leftOf s c = some c
  | [], s, hs, _, _, c, _ => by
      have h0 : s = [] := by simpa [WordNode.dualWord] using hs
      subst h0
      rfl
  | x :: u', s, hs, hd, hl, c, hc => by
      have hs' : s.letters = ([lo x] ++ (u' ++ WordNode.dualWord u').map lo) ++ [lo (dualLetter x)] := by
        rw [hs, SymPlGH.Record.Direct.dualWord_cons]
        simp
      obtain ⟨sA, sB, sC, rfl, hA, hB, hC⟩ := SelWord.exists_split3 s _ _ _ hs'
      obtain ⟨i, rfl⟩ := SelWord.eq_single hA
      obtain ⟨i', rfl⟩ := SelWord.eq_single hC
      have hBl : sB.length = u'.length + u'.length := by
        rw [← List.length_map (f := Sigma.fst), ← SelWord.letters, hB]
        simp [SymPlGH.Record.Direct.length_dualWord]
      obtain ⟨hd1, hd2⟩ := (turnDiag_split [⟨lo x, i⟩] sB [⟨lo (dualLetter x), i'⟩] u'.length rfl hBl).mp
        (by simpa using hd)
      have hii : i.val = i'.val := by
        have := hd1 0 (by omega)
        simpa [RecordDatum.posOf] using this
      have hlx : M.isLine (lo x) := hl ⟨lo x, i⟩ (by simp)
      have hlxv : M.isLine (lo (dualLetter x)) := hl ⟨lo (dualLetter x), i'⟩ (by simp)
      have hlB : ∀ y ∈ sB, M.isLine y.1 := fun y hy => hl y (by simp [hy])
      have hdrop : (([⟨lo x, i⟩] ++ sB) ++ [⟨lo (dualLetter x), i'⟩] : SelWord R).drop (x :: u').length =
          sB.drop u'.length ++ [⟨lo (dualLetter x), i'⟩] := by
        rw [List.length_cons, List.append_assoc, show u'.length + 1 = 1 + u'.length by omega, ← List.drop_drop]
        simp [List.drop_append_of_le_length (by omega : u'.length ≤ sB.length)]
      rw [hdrop, MoritaLines.leftOf_append] at hc
      cases hc₁ : M.leftOf [⟨lo (dualLetter x), i'⟩] c with
      | none => rw [hc₁] at hc; exact absurd hc (by simp)
      | some c₁ =>
          rw [hc₁, Option.bind_some] at hc
          have hret := MoritaLines.DualLinesAt.leftOf_turn hDL u' sB hB hd2 hlB c₁ hc
          have hx₁ := hDL.leftOf_pair x i i' hii hlx hlxv hc₁
          rw [MoritaLines.leftOf_append, hc₁, Option.bind_some, MoritaLines.leftOf_append, hret, Option.bind_some,
            hx₁]

/-! ## A map with an empty input inserted between two identities -/

namespace WordLines

variable {M : MoritaLines R laws} (W : WordLines M)
  {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}

/-- Full rows along equalities of the input and the output selected words. -/
theorem fullRowOf_sel_congr (hsize : ∀ b, 0 < M.size b) {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) (h : R.Perms) {su su' sv sv' : SelWord R} (hsu : su = su')
    (hsv : sv = sv') (eu : su.letters = u) (ev : sv.letters = v) (c : Fin M.blocks) :
    W.fullRowOf hsize e ℓ h su sv eu ev c = W.fullRowOf hsize e ℓ h su' sv' (hsu ▸ eu) (hsv ▸ ev) c := by
  subst hsu hsv
  rfl

/-- The identity rule along an equality of the output selected word with the input. -/
theorem fullRowOf_id_ne_zero_iff' (hsize : ∀ b, 0 < M.size b) (w : List (Fin R.letters)) {su sv : SelWord R}
    (hs : sv = su) (eu : su.letters = w) (ev : sv.letters = w) (hl : ∀ s ∈ su, M.isLine s.1) (c : Fin M.blocks) :
    W.fullRowOf hsize (Expr.id (S := R.signature) w) (1 : R.Perms) 1 su sv eu ev c ≠ 0 ↔
      (M.leftOf su c).isSome := by
  subst hs
  exact W.fullRowOf_id_ne_zero_iff hsize w _ eu hl c

open RecordDatum in
/-- **A map with an empty input inserted between two identities** (the inner read cup of a split, Lemma 15.23): nonzero
at the column `c` exactly when the right identity carries `c` to a block `c₁`, the map is nonzero at `c₁`, and the left
identity is defined at the left block `c₂` of the output word of the map at `c₁`. -/
theorem fullRowOf_insert_ne_zero_iff (hsize : ∀ b, 0 < M.size b)
    (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
      (couponOut k g su).letters = R.signature.output k)
    {w₁ w₂ v : List (Fin R.letters)} (X : Expr R.signature [] v)
    (ℓX : Expr.Labels R.Perms R.readerCount X) (hcX : R.ConsistentNode laws X ℓX) (htop : R.topLabel X ℓX = 1)
    (hsX : KeepsSel laws couponOut X) (s₁ s₂ : SelWord R) (e₁ : s₁.letters = w₁) (e₂ : s₂.letters = w₂)
    (eX : (outSel couponOut X ℓX []).letters = v)
    (hl₁ : ∀ s ∈ s₁, M.isLine s.1) (hl₂ : ∀ s ∈ s₂, M.isLine s.1)
    (hlX : ∀ s ∈ outSel couponOut X ℓX [], M.isLine s.1)
    (eu : SelWord.letters (s₁ ++ s₂) = (w₁ ++ []) ++ w₂)
    (ev : (outSel couponOut (Expr.tensor (Expr.tensor (Expr.id w₁) X) (Expr.id w₂))
      ((1 : R.Perms), ((1 : R.Perms), (1 : R.Perms), ℓX), (1 : R.Perms)) (SelWord.move 1 (s₁ ++ s₂))).letters =
        (w₁ ++ v) ++ w₂)
    (c : Fin M.blocks) :
    W.fullRowOf hsize (Expr.tensor (Expr.tensor (Expr.id w₁) X) (Expr.id w₂))
        ((1 : R.Perms), ((1 : R.Perms), (1 : R.Perms), ℓX), (1 : R.Perms)) 1 (s₁ ++ s₂) _ eu ev c ≠ 0 ↔
      ∃ c₁, M.leftOf s₂ c = some c₁ ∧ W.fullRowOf hsize X ℓX 1 [] _ rfl eX c₁ ≠ 0 ∧
        ∃ c₂, M.leftOf (outSel couponOut X ℓX []) c₁ = some c₂ ∧ (M.leftOf s₁ c₂).isSome := by
  -- the consistency and the selections of the nodes
  have hcT1 : R.ConsistentNode laws (Expr.tensor (Expr.id (S := R.signature) w₁) X)
      ((1 : R.Perms), (1 : R.Perms), ℓX) :=
    ⟨rfl, hcX, by change (1 : R.Perms) = 1 * R.topLabel X ℓX; rw [htop, one_mul]⟩
  have hcG : R.ConsistentNode laws (Expr.tensor (Expr.tensor (Expr.id (S := R.signature) w₁) X) (Expr.id w₂))
      ((1 : R.Perms), ((1 : R.Perms), (1 : R.Perms), ℓX), (1 : R.Perms)) :=
    ⟨hcT1, rfl, by change (1 : R.Perms) = 1 * 1; rw [one_mul]⟩
  have ksT1 := keepsSel_tensor couponLetters (keepsSel_id (laws := laws) (couponOut := couponOut) w₁) hsX
  have hlen₁ : s₁.length = (w₁ ++ []).length := by rw [List.append_nil, ← e₁, List.length_map]
  have hlen₁' : s₁.length = w₁.length := by rw [← e₁, List.length_map]
  have hA : (s₁ ++ s₂).take (w₁ ++ []).length = s₁ := List.take_left' hlen₁
  have hB : (s₁ ++ s₂).drop (w₁ ++ []).length = s₂ := List.drop_left' hlen₁
  have hm₁ : SelWord.move ((1 : R.Perms) * 1)
      ((s₁ ++ s₂).take (w₁ ++ []).length) = s₁ := by
    rw [hA]
    rw [mul_one, SelWord.move_one]
  have hm₂ : SelWord.move 1 ((s₁ ++ s₂).drop (w₁ ++ []).length) = s₂ := by rw [hB, SelWord.move_one]
  have hF : outSel couponOut (Expr.tensor (Expr.id (S := R.signature) w₁) X) ((1 : R.Perms), (1 : R.Perms), ℓX) s₁ =
      s₁ ++ outSel couponOut X ℓX [] := by
    change outSel couponOut (Expr.id (S := R.signature) w₁) (1 : R.Perms)
        (SelWord.move (R.topLabel X ℓX) (s₁.take w₁.length)) ++ outSel couponOut X ℓX (s₁.drop w₁.length) = _
    rw [htop, SelWord.move_one, List.take_of_length_le (by omega), List.drop_of_length_le (by omega)]
    rfl
  have e₁o : SelWord.letters ((s₁ ++ s₂).take (w₁ ++ []).length) = w₁ ++ [] := by rw [hA, e₁, List.append_nil]
  have e₂o : SelWord.letters ((s₁ ++ s₂).drop (w₁ ++ []).length) = w₂ := by rw [hB, e₂]
  have e₁'o : SelWord.letters (SelWord.move ((1 : R.Perms) * 1)
      ((s₁ ++ s₂).take (w₁ ++ []).length)) = w₁ ++ [] := by rw [hm₁, e₁, List.append_nil]
  have f₁o := letters_outSel couponLetters (Expr.tensor (Expr.id (S := R.signature) w₁) X)
    ((1 : R.Perms), (1 : R.Perms), ℓX) _ e₁'o
  have f₂o : (outSel couponOut (Expr.id (S := R.signature) w₂) (1 : R.Perms)
      (SelWord.move 1 ((s₁ ++ s₂).drop (w₁ ++ []).length))).letters = w₂ := by
    show (SelWord.move 1 ((s₁ ++ s₂).drop (w₁ ++ []).length)).letters = w₂
    rw [hm₂, e₂]
  have hluo : ∀ s ∈ (s₁ ++ s₂).take (w₁ ++ []).length, M.isLine s.1 := by rw [hA]; exact hl₁
  have hlm₁o : ∀ s ∈ SelWord.move ((1 : R.Perms) * 1)
      ((s₁ ++ s₂).take (w₁ ++ []).length), M.isLine s.1 := by rw [hm₁]; exact hl₁
  have hl₁o : ∀ s ∈ outSel couponOut (Expr.tensor (Expr.id (S := R.signature) w₁) X)
      ((1 : R.Perms), (1 : R.Perms), ℓX) (SelWord.move ((1 : R.Perms) * 1)
        ((s₁ ++ s₂).take (w₁ ++ []).length)), M.isLine s.1 := by
    rw [hm₁, hF]
    intro s hs
    rcases List.mem_append.mp hs with h | h
    · exact hl₁ s h
    · exact hlX s h
  have hl₂o : ∀ s ∈ outSel couponOut (Expr.id (S := R.signature) w₂) (1 : R.Perms)
      (SelWord.move 1 ((s₁ ++ s₂).drop (w₁ ++ []).length)), M.isLine s.1 := by
    show ∀ s ∈ SelWord.move 1 ((s₁ ++ s₂).drop (w₁ ++ []).length), M.isLine s.1
    rw [hm₂]
    exact hl₂
  rw [W.fullRowOf_tensor_ne_zero_iff hsize _ _ _ hcG ksT1 (keepsSel_id w₂) (s₁ ++ s₂) eu e₁o e₂o e₁'o f₁o f₂o ev hluo
    hlm₁o hl₁o hl₂o c]
  -- the right identity
  have hI : W.fullRowOf hsize (Expr.id (S := R.signature) w₂) (1 : R.Perms) 1 ((s₁ ++ s₂).drop (w₁ ++ []).length) _
      e₂o f₂o c ≠ 0 ↔ (M.leftOf s₂ c).isSome :=
    (W.fullRowOf_id_ne_zero_iff' hsize w₂ (SelWord.move_one _) e₂o f₂o (by rw [hB]; exact hl₂) c).trans
      (by rw [hB])
  have hleft : M.leftOf (outSel couponOut (Expr.id (S := R.signature) w₂) (1 : R.Perms)
      (SelWord.move 1 ((s₁ ++ s₂).drop (w₁ ++ []).length))) c = M.leftOf s₂ c :=
    congrArg (fun x => M.leftOf x c) hm₂
  -- the inner tensor product
  have hmX : SelWord.move (Expr.top X ℓX * 1) (s₁.take w₁.length) = s₁ := by
    rw [← R.topLabel_eq_top, htop, mul_one, SelWord.move_one, List.take_of_length_le (by omega)]
  have hd₁ : s₁.drop w₁.length = [] := List.drop_of_length_le (by omega)
  have eu₁ : s₁.letters = w₁ ++ [] := by rw [e₁, List.append_nil]
  have e₁i : SelWord.letters (s₁.take w₁.length) = w₁ := by rw [List.take_of_length_le (by omega), e₁]
  have e₂i : SelWord.letters (s₁.drop w₁.length) = [] := by rw [hd₁]; rfl
  have e₁'i : SelWord.letters (SelWord.move (Expr.top X ℓX * 1) (s₁.take w₁.length)) = w₁ := by rw [hmX, e₁]
  have f₁i : (outSel couponOut (Expr.id (S := R.signature) w₁) (1 : R.Perms)
      (SelWord.move (Expr.top X ℓX * 1) (s₁.take w₁.length))).letters = w₁ := e₁'i
  have f₂i : (outSel couponOut X ℓX (SelWord.move 1 (s₁.drop w₁.length))).letters = v := by
    rw [hd₁]
    exact eX
  have evi := letters_outSel couponLetters (Expr.tensor (Expr.id (S := R.signature) w₁) X)
    ((1 : R.Perms), (1 : R.Perms), ℓX) (SelWord.move 1 s₁) (by rw [SelWord.move_one]; exact eu₁)
  have hlui : ∀ s ∈ s₁.take w₁.length, M.isLine s.1 := by rw [List.take_of_length_le (by omega)]; exact hl₁
  have hlm₁i : ∀ s ∈ SelWord.move (Expr.top X ℓX * 1) (s₁.take w₁.length), M.isLine s.1 := by
    rw [hmX]; exact hl₁
  have hl₁i : ∀ s ∈ outSel couponOut (Expr.id (S := R.signature) w₁) (1 : R.Perms)
      (SelWord.move (Expr.top X ℓX * 1) (s₁.take w₁.length)), M.isLine s.1 := hlm₁i
  have hl₂i : ∀ s ∈ outSel couponOut X ℓX (SelWord.move 1 (s₁.drop w₁.length)), M.isLine s.1 := by
    rw [hd₁]; exact hlX
  have hsvX : outSel couponOut X ℓX (SelWord.move 1 (s₁.drop w₁.length)) = outSel couponOut X ℓX [] := by
    rw [hd₁]
    rfl
  have keyF : ∀ c₁, W.fullRowOf hsize (Expr.tensor (Expr.id (S := R.signature) w₁) X)
      ((1 : R.Perms), (1 : R.Perms), ℓX) 1
      (SelWord.move ((1 : R.Perms) * 1) ((s₁ ++ s₂).take (w₁ ++ []).length))
      _ e₁'o f₁o c₁ ≠ 0 ↔
      (W.fullRowOf hsize X ℓX 1 [] _ rfl eX c₁ ≠ 0 ∧
        ∃ c₂, M.leftOf (outSel couponOut X ℓX []) c₁ = some c₂ ∧ (M.leftOf s₁ c₂).isSome) := by
    intro c₁
    rw [W.fullRowOf_sel_congr hsize _ _ _ hm₁
      (congrArg (outSel couponOut (Expr.tensor (Expr.id (S := R.signature) w₁) X) ((1 : R.Perms), (1 : R.Perms), ℓX))
        (hm₁.trans (SelWord.move_one s₁).symm)) e₁'o f₁o c₁]
    rw [W.fullRowOf_tensor_ne_zero_iff hsize (Expr.id (S := R.signature) w₁) X ((1 : R.Perms), (1 : R.Perms), ℓX)
      hcT1 (keepsSel_id w₁) hsX s₁ eu₁ e₁i e₂i e₁'i f₁i f₂i evi hlui hlm₁i hl₁i hl₂i c₁]
    have hXrow := W.fullRowOf_sel_congr hsize X ℓX 1 hd₁ hsvX e₂i f₂i c₁
    have hleftX : M.leftOf (outSel couponOut X ℓX (SelWord.move 1 (s₁.drop w₁.length))) c₁ =
        M.leftOf (outSel couponOut X ℓX []) c₁ := congrArg (fun x => M.leftOf x c₁) hsvX
    have hid : ∀ c₂, W.fullRowOf hsize (Expr.id (S := R.signature) w₁) (1 : R.Perms) 1
        (SelWord.move (Expr.top X ℓX * 1) (s₁.take w₁.length)) _ e₁'i f₁i c₂ ≠ 0 ↔ (M.leftOf s₁ c₂).isSome :=
      fun c₂ => (W.fullRowOf_id_ne_zero_iff' hsize w₁ rfl e₁'i f₁i hlm₁i c₂).trans (by rw [hmX])
    constructor
    · rintro ⟨h1, c₂, h2, h3⟩
      rw [hXrow] at h1
      exact ⟨h1, c₂, hleftX.symm.trans h2, (hid c₂).mp h3⟩
    · rintro ⟨h1, c₂, h2, h3⟩
      refine ⟨?_, c₂, hleftX.trans h2, (hid c₂).mpr h3⟩
      rw [hXrow]
      exact h1
  constructor
  · rintro ⟨-, c₁, h1, h2⟩
    exact ⟨c₁, hleft.symm.trans h1, (keyF c₁).mp h2⟩
  · rintro ⟨c₁, h1, h2⟩
    exact ⟨hI.mpr (by rw [h1]; rfl), c₁, hleft.trans h1, (keyF c₁).mpr h2⟩

open RecordDatum in
/-- **A map with an empty output inserted between two identities** (the inner read cap of a split, Lemma 15.23):
nonzero at the column `c` exactly when the right identity carries `c` to a block `c₁`, the map is nonzero at `c₁`, and
the left identity is defined at `c₁`. -/
theorem fullRowOf_insertCap_ne_zero_iff (hsize : ∀ b, 0 < M.size b)
    (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
      (couponOut k g su).letters = R.signature.output k)
    {w₁ w₂ v : List (Fin R.letters)} (X : Expr R.signature v [])
    (ℓX : Expr.Labels R.Perms R.readerCount X) (hcX : R.ConsistentNode laws X ℓX) (htop : R.topLabel X ℓX = 1)
    (hsX : KeepsSel laws couponOut X) (s₁ sm s₂ : SelWord R) (e₁ : s₁.letters = w₁) (em : sm.letters = v)
    (e₂ : s₂.letters = w₂) (eX : (outSel couponOut X ℓX (SelWord.move 1 sm)).letters = [])
    (hl₁ : ∀ s ∈ s₁, M.isLine s.1) (hlm : ∀ s ∈ sm, M.isLine s.1) (hl₂ : ∀ s ∈ s₂, M.isLine s.1)
    (eu : SelWord.letters ((s₁ ++ sm) ++ s₂) = (w₁ ++ v) ++ w₂)
    (ev : (outSel couponOut (Expr.tensor (Expr.tensor (Expr.id w₁) X) (Expr.id w₂))
      ((1 : R.Perms), ((1 : R.Perms), (1 : R.Perms), ℓX), (1 : R.Perms)) (SelWord.move 1 ((s₁ ++ sm) ++ s₂))).letters =
        (w₁ ++ []) ++ w₂)
    (c : Fin M.blocks) :
    W.fullRowOf hsize (Expr.tensor (Expr.tensor (Expr.id w₁) X) (Expr.id w₂))
        ((1 : R.Perms), ((1 : R.Perms), (1 : R.Perms), ℓX), (1 : R.Perms)) 1 ((s₁ ++ sm) ++ s₂) _ eu ev c ≠ 0 ↔
      ∃ c₁, M.leftOf s₂ c = some c₁ ∧ W.fullRowOf hsize X ℓX 1 sm _ em eX c₁ ≠ 0 ∧ (M.leftOf s₁ c₁).isSome := by
  have hcT1 : R.ConsistentNode laws (Expr.tensor (Expr.id (S := R.signature) w₁) X)
      ((1 : R.Perms), (1 : R.Perms), ℓX) :=
    ⟨rfl, hcX, by change (1 : R.Perms) = 1 * R.topLabel X ℓX; rw [htop, one_mul]⟩
  have hcG : R.ConsistentNode laws (Expr.tensor (Expr.tensor (Expr.id (S := R.signature) w₁) X) (Expr.id w₂))
      ((1 : R.Perms), ((1 : R.Perms), (1 : R.Perms), ℓX), (1 : R.Perms)) :=
    ⟨hcT1, rfl, by change (1 : R.Perms) = 1 * 1; rw [one_mul]⟩
  have ksT1 := keepsSel_tensor couponLetters (keepsSel_id (laws := laws) (couponOut := couponOut) w₁) hsX
  have hlen₁ : s₁.length = w₁.length := by rw [← e₁, List.length_map]
  have hlenm : sm.length = v.length := by rw [← em, List.length_map]
  have hlen : (s₁ ++ sm).length = (w₁ ++ v).length := by simp [hlen₁, hlenm]
  have hA : ((s₁ ++ sm) ++ s₂).take (w₁ ++ v).length = s₁ ++ sm := List.take_left' hlen
  have hB : ((s₁ ++ sm) ++ s₂).drop (w₁ ++ v).length = s₂ := List.drop_left' hlen
  have hm₁ : SelWord.move ((1 : R.Perms) * 1) (((s₁ ++ sm) ++ s₂).take (w₁ ++ v).length) = s₁ ++ sm := by
    rw [hA, mul_one, SelWord.move_one]
  have hm₂ : SelWord.move 1 (((s₁ ++ sm) ++ s₂).drop (w₁ ++ v).length) = s₂ := by rw [hB, SelWord.move_one]
  have hX0 : outSel couponOut X ℓX sm = [] := by
    have h := List.map_eq_nil_iff.mp eX
    rwa [SelWord.move_one] at h
  have hF : outSel couponOut (Expr.tensor (Expr.id (S := R.signature) w₁) X) ((1 : R.Perms), (1 : R.Perms), ℓX)
      (s₁ ++ sm) = s₁ := by
    change outSel couponOut (Expr.id (S := R.signature) w₁) (1 : R.Perms)
        (SelWord.move (R.topLabel X ℓX) ((s₁ ++ sm).take w₁.length)) ++
      outSel couponOut X ℓX ((s₁ ++ sm).drop w₁.length) = _
    rw [htop, SelWord.move_one, List.take_left' hlen₁, List.drop_left' hlen₁, hX0, List.append_nil]
    rfl
  have e₁o : SelWord.letters (((s₁ ++ sm) ++ s₂).take (w₁ ++ v).length) = w₁ ++ v := by
    rw [hA, SelWord.letters_append, e₁, em]
  have e₂o : SelWord.letters (((s₁ ++ sm) ++ s₂).drop (w₁ ++ v).length) = w₂ := by rw [hB, e₂]
  have e₁'o : SelWord.letters (SelWord.move ((1 : R.Perms) * 1)
      (((s₁ ++ sm) ++ s₂).take (w₁ ++ v).length)) = w₁ ++ v := by rw [hm₁, SelWord.letters_append, e₁, em]
  have f₁o := letters_outSel couponLetters (Expr.tensor (Expr.id (S := R.signature) w₁) X)
    ((1 : R.Perms), (1 : R.Perms), ℓX) _ e₁'o
  have f₂o : (outSel couponOut (Expr.id (S := R.signature) w₂) (1 : R.Perms)
      (SelWord.move 1 (((s₁ ++ sm) ++ s₂).drop (w₁ ++ v).length))).letters = w₂ := by
    show (SelWord.move 1 (((s₁ ++ sm) ++ s₂).drop (w₁ ++ v).length)).letters = w₂
    rw [hm₂, e₂]
  have hluo : ∀ s ∈ ((s₁ ++ sm) ++ s₂).take (w₁ ++ v).length, M.isLine s.1 := by
    rw [hA]
    intro s hs
    rcases List.mem_append.mp hs with h | h
    · exact hl₁ s h
    · exact hlm s h
  have hlm₁o : ∀ s ∈ SelWord.move ((1 : R.Perms) * 1)
      (((s₁ ++ sm) ++ s₂).take (w₁ ++ v).length), M.isLine s.1 := by
    rw [hm₁]
    intro s hs
    rcases List.mem_append.mp hs with h | h
    · exact hl₁ s h
    · exact hlm s h
  have hl₁o : ∀ s ∈ outSel couponOut (Expr.tensor (Expr.id (S := R.signature) w₁) X)
      ((1 : R.Perms), (1 : R.Perms), ℓX) (SelWord.move ((1 : R.Perms) * 1)
        (((s₁ ++ sm) ++ s₂).take (w₁ ++ v).length)), M.isLine s.1 := by
    rw [hm₁, hF]
    exact hl₁
  have hl₂o : ∀ s ∈ outSel couponOut (Expr.id (S := R.signature) w₂) (1 : R.Perms)
      (SelWord.move 1 (((s₁ ++ sm) ++ s₂).drop (w₁ ++ v).length)), M.isLine s.1 := by
    show ∀ s ∈ SelWord.move 1 (((s₁ ++ sm) ++ s₂).drop (w₁ ++ v).length), M.isLine s.1
    rw [hm₂]
    exact hl₂
  rw [W.fullRowOf_tensor_ne_zero_iff hsize _ _ _ hcG ksT1 (keepsSel_id w₂) ((s₁ ++ sm) ++ s₂) eu e₁o e₂o e₁'o f₁o f₂o ev
    hluo hlm₁o hl₁o hl₂o c]
  -- the right identity
  have hI : W.fullRowOf hsize (Expr.id (S := R.signature) w₂) (1 : R.Perms) 1
      (((s₁ ++ sm) ++ s₂).drop (w₁ ++ v).length) _ e₂o f₂o c ≠ 0 ↔ (M.leftOf s₂ c).isSome :=
    (W.fullRowOf_id_ne_zero_iff' hsize w₂ (SelWord.move_one _) e₂o f₂o (by rw [hB]; exact hl₂) c).trans
      (by rw [hB])
  have hleft : M.leftOf (outSel couponOut (Expr.id (S := R.signature) w₂) (1 : R.Perms)
      (SelWord.move 1 (((s₁ ++ sm) ++ s₂).drop (w₁ ++ v).length))) c = M.leftOf s₂ c :=
    congrArg (fun x => M.leftOf x c) hm₂
  -- the inner tensor product
  have hmX : SelWord.move (Expr.top X ℓX * 1) ((s₁ ++ sm).take w₁.length) = s₁ := by
    rw [← R.topLabel_eq_top, htop, mul_one, SelWord.move_one, List.take_left' hlen₁]
  have hd₁ : (s₁ ++ sm).drop w₁.length = sm := List.drop_left' hlen₁
  have eu₁ : SelWord.letters (s₁ ++ sm) = w₁ ++ v := by rw [SelWord.letters_append, e₁, em]
  have e₁i : SelWord.letters ((s₁ ++ sm).take w₁.length) = w₁ := by rw [List.take_left' hlen₁, e₁]
  have e₂i : SelWord.letters ((s₁ ++ sm).drop w₁.length) = v := by rw [hd₁, em]
  have e₁'i : SelWord.letters (SelWord.move (Expr.top X ℓX * 1) ((s₁ ++ sm).take w₁.length)) = w₁ := by
    rw [hmX, e₁]
  have f₁i : (outSel couponOut (Expr.id (S := R.signature) w₁) (1 : R.Perms)
      (SelWord.move (Expr.top X ℓX * 1) ((s₁ ++ sm).take w₁.length))).letters = w₁ := e₁'i
  have f₂i : (outSel couponOut X ℓX (SelWord.move 1 ((s₁ ++ sm).drop w₁.length))).letters = [] := by
    rw [hd₁]
    exact eX
  have evi := letters_outSel couponLetters (Expr.tensor (Expr.id (S := R.signature) w₁) X)
    ((1 : R.Perms), (1 : R.Perms), ℓX) (SelWord.move 1 (s₁ ++ sm)) (by rw [SelWord.move_one]; exact eu₁)
  have hlui : ∀ s ∈ (s₁ ++ sm).take w₁.length, M.isLine s.1 := by rw [List.take_left' hlen₁]; exact hl₁
  have hlm₁i : ∀ s ∈ SelWord.move (Expr.top X ℓX * 1) ((s₁ ++ sm).take w₁.length), M.isLine s.1 := by
    rw [hmX]; exact hl₁
  have hl₁i : ∀ s ∈ outSel couponOut (Expr.id (S := R.signature) w₁) (1 : R.Perms)
      (SelWord.move (Expr.top X ℓX * 1) ((s₁ ++ sm).take w₁.length)), M.isLine s.1 := hlm₁i
  have hl₂i : ∀ s ∈ outSel couponOut X ℓX (SelWord.move 1 ((s₁ ++ sm).drop w₁.length)), M.isLine s.1 := by
    rw [hd₁, SelWord.move_one, hX0]
    intro s hs
    exact absurd hs List.not_mem_nil
  have hsvX : outSel couponOut X ℓX (SelWord.move 1 ((s₁ ++ sm).drop w₁.length)) =
      outSel couponOut X ℓX (SelWord.move 1 sm) := by rw [hd₁]
  have keyF : ∀ c₁, W.fullRowOf hsize (Expr.tensor (Expr.id (S := R.signature) w₁) X)
      ((1 : R.Perms), (1 : R.Perms), ℓX) 1
      (SelWord.move ((1 : R.Perms) * 1) (((s₁ ++ sm) ++ s₂).take (w₁ ++ v).length))
      _ e₁'o f₁o c₁ ≠ 0 ↔ (W.fullRowOf hsize X ℓX 1 sm _ em eX c₁ ≠ 0 ∧ (M.leftOf s₁ c₁).isSome) := by
    intro c₁
    rw [W.fullRowOf_sel_congr hsize _ _ _ hm₁
      (congrArg (outSel couponOut (Expr.tensor (Expr.id (S := R.signature) w₁) X) ((1 : R.Perms), (1 : R.Perms), ℓX))
        (hm₁.trans (SelWord.move_one (s₁ ++ sm)).symm)) e₁'o f₁o c₁]
    rw [W.fullRowOf_tensor_ne_zero_iff hsize (Expr.id (S := R.signature) w₁) X ((1 : R.Perms), (1 : R.Perms), ℓX)
      hcT1 (keepsSel_id w₁) hsX (s₁ ++ sm) eu₁ e₁i e₂i e₁'i f₁i f₂i evi hlui hlm₁i hl₁i hl₂i c₁]
    have hXrow := W.fullRowOf_sel_congr hsize X ℓX 1 hd₁ hsvX e₂i f₂i c₁
    have hleftX : M.leftOf (outSel couponOut X ℓX (SelWord.move 1 ((s₁ ++ sm).drop w₁.length))) c₁ = some c₁ := by
      rw [hsvX, List.map_eq_nil_iff.mp eX]
      rfl
    have hid : ∀ c₂, W.fullRowOf hsize (Expr.id (S := R.signature) w₁) (1 : R.Perms) 1
        (SelWord.move (Expr.top X ℓX * 1) ((s₁ ++ sm).take w₁.length)) _ e₁'i f₁i c₂ ≠ 0 ↔
          (M.leftOf s₁ c₂).isSome :=
      fun c₂ => (W.fullRowOf_id_ne_zero_iff' hsize w₁ rfl e₁'i f₁i hlm₁i c₂).trans (by rw [hmX])
    constructor
    · rintro ⟨h1, c₂, h2, h3⟩
      rw [hXrow] at h1
      rw [hleftX] at h2
      obtain rfl : c₁ = c₂ := Option.some_inj.mp h2
      exact ⟨h1, (hid c₁).mp h3⟩
    · rintro ⟨h1, h3⟩
      refine ⟨?_, c₁, hleftX, (hid c₁).mpr h3⟩
      rw [hXrow]
      exact h1
  constructor
  · rintro ⟨-, c₁, h1, h2⟩
    exact ⟨c₁, hleft.symm.trans h1, (keyF c₁).mp h2⟩
  · rintro ⟨c₁, h1, h2⟩
    exact ⟨hI.mpr (by rw [h1]; rfl), c₁, hleft.trans h1, (keyF c₁).mpr h2⟩

end WordLines

open SymPlGH.NativeOwner in
open SymPlGH.Record.Direct (Letter Word dualLetter) in
/-- **The split of a diagonal turn at its first letter, read at a column** (Lemma 13.23): the turn
`a w wᵛ aᵛ` is diagonal with a defined second half at `c` exactly when the legs of `a` are diagonal with `aᵛ` defined
at `c`, carrying it to `c₁`, and the turn of `w` is diagonal with a defined second half at `c₁`; then the turn of `w`
returns `c₁` and `a` is defined there. -/
theorem MoritaLines.DualLinesAt.turn_split_iff {M : MoritaLines R laws} {lo : Letter → Fin R.letters}
    (hDL : M.DualLinesAt lo) (a : Letter) (y : Word) (s₁ sy s₂ : SelWord R)
    (h₁ : s₁.letters = [lo a]) (hy : sy.letters = (y ++ WordNode.dualWord y).map lo)
    (h₂ : s₂.letters = [lo (dualLetter a)]) (hl : ∀ t ∈ (s₁ ++ sy) ++ s₂, M.isLine t.1) (c : Fin M.blocks) :
    ((TurnDiag 1 (R.posOf (s₁ ++ s₂)) ∧ (M.leftOf ((s₁ ++ s₂).drop 1) c).isSome) ∧
      ∃ c₁, M.leftOf s₂ c = some c₁ ∧ (TurnDiag y.length (R.posOf sy) ∧ (M.leftOf (sy.drop y.length) c₁).isSome) ∧
        ∃ c₂, M.leftOf sy c₁ = some c₂ ∧ (M.leftOf s₁ c₂).isSome) ↔
      TurnDiag (y.length + 1) (R.posOf ((s₁ ++ sy) ++ s₂)) ∧
        (M.leftOf (((s₁ ++ sy) ++ s₂).drop (y.length + 1)) c).isSome := by
  obtain ⟨i, rfl⟩ := SelWord.eq_single h₁
  obtain ⟨i', rfl⟩ := SelWord.eq_single h₂
  have hyl : sy.length = y.length + y.length := by
    rw [← List.length_map (f := Sigma.fst), ← SelWord.letters, hy]
    simp [SymPlGH.Record.Direct.length_dualWord]
  have hdrop : (([⟨lo a, i⟩] ++ sy) ++ [⟨lo (dualLetter a), i'⟩] : SelWord R).drop (y.length + 1) =
      sy.drop y.length ++ [⟨lo (dualLetter a), i'⟩] := by
    rw [List.append_assoc, show y.length + 1 = 1 + y.length by omega, ← List.drop_drop]
    simp [List.drop_append_of_le_length (by omega : y.length ≤ sy.length)]
  have hlx : M.isLine (lo a) := hl ⟨lo a, i⟩ (by simp)
  have hlxv : M.isLine (lo (dualLetter a)) := hl ⟨lo (dualLetter a), i'⟩ (by simp)
  have hlB : ∀ t ∈ sy, M.isLine t.1 := fun t ht => hl t (by simp [ht])
  have hdrop1 : (([⟨lo a, i⟩] ++ [⟨lo (dualLetter a), i'⟩]) : SelWord R).drop 1 = [⟨lo (dualLetter a), i'⟩] := rfl
  rw [turnDiag_split [⟨lo a, i⟩] sy [⟨lo (dualLetter a), i'⟩] y.length rfl hyl, hdrop, hdrop1,
    MoritaLines.leftOf_append]
  constructor
  · rintro ⟨⟨hd1, -⟩, c₁, hc₁, ⟨hd2, hs⟩, -⟩
    refine ⟨⟨hd1, hd2⟩, ?_⟩
    rw [hc₁, Option.bind_some]
    exact hs
  · rintro ⟨⟨hd1, hd2⟩, hs⟩
    cases hc₁ : M.leftOf [⟨lo (dualLetter a), i'⟩] c with
    | none => rw [hc₁] at hs; exact absurd hs (by simp)
    | some c₁ =>
        rw [hc₁, Option.bind_some] at hs
        have hii : i.val = i'.val := by
          have := hd1 0 (by omega)
          simpa [RecordDatum.posOf] using this
        refine ⟨⟨hd1, rfl⟩, c₁, rfl, ⟨hd2, hs⟩, c₁, hDL.leftOf_turn y sy hy hd2 hlB c₁ hs, ?_⟩
        rw [hDL.leftOf_pair a i i' hii hlx hlxv hc₁]
        rfl

/-! ## The read cups of words over the datum -/

namespace WordLines

open SymPlGH.NativeOwner
open SymPlGH.Record.Direct (OExpr Letter Word Forced readsOn readsPos wordCup readCup readCupSplit dualLetter
  castSource castTarget wordCupSplit_target wordCupSplit_source cupRep)

variable {M : MoritaLines R laws} (W : WordLines M) (hsize : ∀ b, 0 < M.size b)
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R) (lo : Letter → Fin R.letters)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [lo a, lo (dualLetter a)])

/-- **The rows of the read cup of a word over the datum** (U5c; Lemma 12.9 at a node of kind O; Lemma 13.23): at
consistent labels, with line letters, the read cup is nonzero at the column `c` exactly when its slots are diagonal
and the second half of its selected word has a left block at `c`. -/
def ReadCupRows (u : Word) : Prop :=
  ∀ (ℓ : Expr.Labels R.Perms R.readerCount (readCup lo letterCup u)), R.ConsistentNode laws (readCup lo letterCup u) ℓ →
    ∀ (ev : (outSel couponOut (readCup lo letterCup u) ℓ []).letters = (u ++ WordNode.dualWord u).map lo),
    (∀ s ∈ outSel couponOut (readCup lo letterCup u) ℓ [], M.isLine s.1) →
    ∀ c : Fin M.blocks,
    W.fullRowOf hsize (readCup lo letterCup u) ℓ 1 [] _ rfl ev c ≠ 0 ↔
      TurnDiag u.length (R.posOf (outSel couponOut (readCup lo letterCup u) ℓ [])) ∧
      (M.leftOf ((outSel couponOut (readCup lo letterCup u) ℓ []).drop u.length) c).isSome

/-- **The read cup of the empty word is the identity of the empty word**, nonzero at every column. -/
theorem readCupRows_nil : W.ReadCupRows hsize couponOut lo letterCup [] := by
  intro ℓ hc ev hl c
  have hU : R.unitOf laws (readCup lo letterCup []) ℓ =
      R.unitOf laws (Expr.id (S := R.signature) []) (1 : R.Perms) := by
    refine (R.unitOf_comp laws (wordCup lo letterCup []) (readsOn _) ℓ hc).trans ?_
    erw [R.unitOf_id laws [] ℓ.2.1 hc.1, R.unitOf_id laws [] ℓ.2.2 hc.2.1, R.unitOf_id laws [] (1 : R.Perms) rfl]
    exact Matrix.one_mul _
  have hne : W.fullRowOf hsize (Expr.id (S := R.signature) []) (1 : R.Perms) 1 [] [] rfl rfl c ≠ 0 :=
    (W.fullRowOf_id_ne_zero_iff' hsize [] (su := []) (sv := []) rfl rfl rfl
      (fun s hs' => absurd hs' List.not_mem_nil) c).mpr rfl
  rw [W.fullRowOf_congr hsize hU]
  exact ⟨fun _ => ⟨fun k hk => absurd hk (Nat.not_lt_zero k), rfl⟩, fun _ => hne⟩

variable {couponOut lo letterCup}

open RecordDatum in
/-- **The read cup of a word split at its first letter** (Lemma 12.9 at a node of kind O; Lemma 13.23, the
induction on the word): the read cup of `a y` has the value of the read cup of `a` followed by the read cup of `y`
inserted between `a` and `aᵛ` (`unitOf_readSplit`), so it is nonzero at `c` exactly when the read cup of `a` is, and
the inserted read cup is nonzero at the block to which `aᵛ` carries `c`. -/
theorem readCupRows_cons
    (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
      (couponOut k g su).letters = R.signature.output k)
    (hF : ∀ a, Forced R laws (letterCup a))
    (cups : ∀ a, SymPlGH.Record.Direct.MapRep R.letterDim R.signatureMat (letterCup a) (cupRep 1))
    (hDL : M.DualLinesAt lo) (a : Letter) (y : Word)
    (ha : W.ReadCupRows hsize couponOut lo letterCup [a]) (hy : W.ReadCupRows hsize couponOut lo letterCup y) :
    W.ReadCupRows hsize couponOut lo letterCup ([a] ++ y) := by
  intro ℓ hc ev hl c
  generalize hsdef' : outSel couponOut (readCup lo letterCup ([a] ++ y)) ℓ [] = s at ev hl ⊢
  have hsdef := hsdef'.symm
  have hL := wordCupSplit_target lo [a] y
  -- the slot word and its three parts
  have hsl : SelWord.letters s =
      ([a].map lo ++ (y ++ WordNode.dualWord y).map lo) ++ (WordNode.dualWord [a]).map lo := by
    rw [hsdef, letters_outSel couponLetters _ ℓ [] rfl, hL]
  have lx : ([a].map lo).length = [a].length := List.length_map _
  have ly : ((y ++ WordNode.dualWord y).map lo).length = y.length + y.length := by
    simp [SymPlGH.Record.Direct.length_dualWord]
  obtain ⟨t1, t2, t3⟩ := take_drop_split3 ([a].map lo) ((y ++ WordNode.dualWord y).map lo)
    ((WordNode.dualWord [a]).map lo)
  rw [lx] at t1
  rw [lx, ly] at t2 t3
  have hsx : SelWord.letters (s.take [a].length) = [a].map lo := by rw [SelWord.letters_take, hsl, t1]
  have hsy : SelWord.letters ((s.drop [a].length).take (y.length + y.length)) =
      (y ++ WordNode.dualWord y).map lo := by
    rw [SelWord.letters_take, SelWord.letters_drop, hsl, t2]
  have hsxv : SelWord.letters (s.drop ([a].length + (y.length + y.length))) = (WordNode.dualWord [a]).map lo := by
    rw [SelWord.letters_drop, hsl, t3]
  have hsplit : s = (s.take [a].length ++ (s.drop [a].length).take (y.length + y.length)) ++
      s.drop ([a].length + (y.length + y.length)) := by
    rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
  have hsxx : SelWord.letters (s.take [a].length ++ s.drop ([a].length + (y.length + y.length))) =
      ([a] ++ WordNode.dualWord [a]).map lo := by
    rw [SelWord.letters_append, hsx, hsxv, List.map_append]
  have lsx : (s.take [a].length).length = [a].length := by
    rw [← List.length_map (f := Sigma.fst), ← SelWord.letters, hsx, lx]
  have hlS : ∀ t, t ∈ s.take [a].length ∨ t ∈ (s.drop [a].length).take (y.length + y.length) ∨
      t ∈ s.drop ([a].length + (y.length + y.length)) → M.isLine t.1 := by
    intro t ht
    apply hl
    rw [hsplit, List.mem_append, List.mem_append]
    rcases ht with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  -- the labels of the split
  let ℓx := readCupLabels (laws := laws) lo letterCup hF [a] _ hsxx
  have hcx : R.ConsistentNode laws (readCup lo letterCup [a]) ℓx :=
    consistent_readCupLabels lo letterCup hF [a] _ hsxx
  let ℓy := readCupLabels (laws := laws) lo letterCup hF y _ hsy
  have hcy : R.ConsistentNode laws (readCup lo letterCup y) ℓy := consistent_readCupLabels lo letterCup hF y _ hsy
  have topy : R.topLabel (readCup lo letterCup y) ℓy = 1 := topLabel_readCup lo letterCup hF y ℓy hcy
  have topx : R.topLabel (readCup lo letterCup [a]) ℓx = 1 := topLabel_readCup lo letterCup hF [a] ℓx hcx
  let ℓG : Expr.Labels R.Perms R.readerCount (Expr.tensor (Expr.tensor (Expr.id (S := R.signature) ([a].map lo))
      (readCup lo letterCup y)) (Expr.id ((WordNode.dualWord [a]).map lo))) :=
    ((1 : R.Perms), ((1 : R.Perms), (1 : R.Perms), ℓy), (1 : R.Perms))
  have hcT1 : R.ConsistentNode laws (Expr.tensor (Expr.id (S := R.signature) ([a].map lo)) (readCup lo letterCup y))
      ℓG.2.1 := ⟨rfl, hcy, by change (1 : R.Perms) = 1 * R.topLabel (readCup lo letterCup y) ℓy; rw [topy, one_mul]⟩
  have hcG : R.ConsistentNode laws (Expr.tensor (Expr.tensor (Expr.id (S := R.signature) ([a].map lo))
      (readCup lo letterCup y)) (Expr.id ((WordNode.dualWord [a]).map lo))) ℓG :=
    ⟨hcT1, rfl, by change (1 : R.Perms) = 1 * 1; rw [one_mul]⟩
  obtain ⟨ℓG', hqG, hcGi⟩ := castSource_labels_rev (laws := laws) (wordCupSplit_source lo [a]) _ ℓG
  obtain ⟨ℓG0, hqG0, houtG0, hcG0i, htopG0⟩ := castSource_labels (laws := laws) (couponOut := couponOut)
    (wordCupSplit_source lo [a]) _ ℓG'
  have eG0 : ℓG0 = ℓG := eq_of_heq (hqG0.symm.trans hqG)
  subst eG0
  let ℓB : Expr.Labels R.Perms R.readerCount (Expr.comp (readCup lo letterCup [a])
      (castSource (wordCupSplit_source lo [a]) (Expr.tensor (Expr.tensor (Expr.id (S := R.signature) ([a].map lo))
        (readCup lo letterCup y)) (Expr.id ((WordNode.dualWord [a]).map lo))))) := ((1 : R.Perms), ℓx, ℓG')
  have hcB : R.ConsistentNode laws (Expr.comp (readCup lo letterCup [a]) (castSource (wordCupSplit_source lo [a])
      (Expr.tensor (Expr.tensor (Expr.id (S := R.signature) ([a].map lo)) (readCup lo letterCup y))
        (Expr.id ((WordNode.dualWord [a]).map lo))))) ℓB := by
    refine ⟨hcx, hcGi.mpr hcG, ?_⟩
    change (1 : R.Perms) = R.topLabel _ ℓG' * R.topLabel (readCup lo letterCup [a]) ℓx
    rw [htopG0, topx, mul_one]
    rfl
  obtain ⟨ℓS, hqS, hcSi⟩ := castTarget_labels_rev (laws := laws) hL _ ℓB
  have hcS := hcSi.mpr hcB
  have hposL : readsPos _ ℓ.2.2 = R.posOf s := by
    rw [hsdef]
    exact RecordDatum.readsPos_eq_posOf couponOut _ ℓ.2.2 _ (letters_outSel couponLetters _ ℓ.2.1 [] rfl)
  have hposX : readsPos (([a] ++ WordNode.dualWord [a]).map lo) ℓB.2.1.2.2 =
      R.posOf (s.take [a].length ++ s.drop ([a].length + (y.length + y.length))) :=
    (RecordDatum.readsPos_eq_posOf couponOut _ (RecordDatum.readsLabelsOf _ _ hsxx) _ hsxx).trans
      (by rw [RecordDatum.outSel_readsLabelsOf couponOut _ _ hsxx _ hsxx])
  have hU : R.unitOf laws (readCup lo letterCup ([a] ++ y)) ℓ =
      R.unitOf laws (readCupSplit lo letterCup [a] y) ℓS := by
    refine RecordDatum.unitOf_readSplit laws hL (wordCupSplit_source lo [a]) (wordCup lo letterCup ([a] ++ y))
      (wordCup lo letterCup [a]) (wordCup lo letterCup y) (forced_wordCup_of lo letterCup hF _)
      (forced_wordCup_of lo letterCup hF _) (forced_wordCup_of lo letterCup hF _)
      (SymPlGH.Record.Direct.value_wordCup_append cups [a] y) ℓ hc ℓS hcS
      (R.posOf ((s.drop [a].length).take (y.length + y.length))) ?_
    intro ℓB' hq
    have e : ℓB' = ℓB := eq_of_heq (hq.symm.trans hqS)
    subst e
    refine ⟨fun ℓG2 hq2 => ?_, ?_⟩
    · have e2 : ℓG2 = ℓG := eq_of_heq (hq2.symm.trans hqG)
      subst e2
      exact (RecordDatum.readsPos_eq_posOf couponOut _ (RecordDatum.readsLabelsOf _ _ hsy) _ hsy).trans
        (by rw [RecordDatum.outSel_readsLabelsOf couponOut _ _ hsy _ hsy])
    · rw [hposL, hposX]
      intro k _
      have e3 := appendPos_reassoc ([a].map lo) ((y ++ WordNode.dualWord y).map lo) (R.posOf (s.take [a].length))
        (R.posOf ((s.drop [a].length).take (y.length + y.length)))
        (R.posOf (s.drop ([a].length + (y.length + y.length))))
      rw [posOf_append, hsx]
      rw [← e3, ← hsx, ← hsy, ← SelWord.letters_append, ← posOf_append, ← posOf_append, ← hsplit]
  rw [W.fullRowOf_congr hsize hU]
  rw [show W.fullRowOf hsize (readCupSplit lo letterCup [a] y) ℓS 1 [] s rfl ev c = _ from
    W.fullRowOf_cast_target hsize hL _ ℓB ℓS hqS 1 [] s rfl ev c]
  -- the output selected words
  have hsx0 : outSel couponOut (readCup lo letterCup [a]) ℓx [] =
      s.take [a].length ++ s.drop ([a].length + (y.length + y.length)) :=
    outSel_readCupLabels lo letterCup hF couponLetters [a] _ hsxx [] rfl
  have hsy0 : outSel couponOut (readCup lo letterCup y) ℓy [] = (s.drop [a].length).take (y.length + y.length) :=
    outSel_readCupLabels lo letterCup hF couponLetters y _ hsy [] rfl
  have hdrop : SelWord.letters
      (((s.take [a].length ++ s.drop ([a].length + (y.length + y.length))).take ([a].map lo ++ []).length).drop
        ([a].map lo).length) = [] := by
    simp
  have houtB : outSel couponOut (Expr.comp (readCup lo letterCup [a]) (castSource (wordCupSplit_source lo [a])
      (Expr.tensor (Expr.tensor (Expr.id (S := R.signature) ([a].map lo)) (readCup lo letterCup y))
        (Expr.id ((WordNode.dualWord [a]).map lo))))) ℓB (SelWord.move 1 []) = s := by
    change outSel couponOut _ ℓG' (outSel couponOut (readCup lo letterCup [a]) ℓx []) = s
    rw [houtG0, hsx0]
    change (outSel couponOut (Expr.id (S := R.signature) ([a].map lo)) (1 : R.Perms)
        (SelWord.move (R.topLabel (readCup lo letterCup y) ℓy)
          ((SelWord.move (1 : R.Perms) ((s.take [a].length ++ s.drop ([a].length + (y.length + y.length))).take
            ([a].map lo ++ []).length)).take ([a].map lo).length)) ++
        outSel couponOut (readCup lo letterCup y) ℓy
          ((SelWord.move (1 : R.Perms) ((s.take [a].length ++ s.drop ([a].length + (y.length + y.length))).take
            ([a].map lo ++ []).length)).drop ([a].map lo).length)) ++
      (s.take [a].length ++ s.drop ([a].length + (y.length + y.length))).drop ([a].map lo ++ []).length = s
    rw [topy, SelWord.move_one, SelWord.move_one,
      outSel_readCupLabels lo letterCup hF couponLetters y _ hsy _ hdrop]
    conv_rhs => rw [hsplit]
    obtain ⟨i₀, hi₀⟩ := SelWord.eq_single (show SelWord.letters (s.take 1) = [lo a] by simpa using hsx)
    simp [outSel, hi₀]
  rw [W.fullRowOf_sv_congr _ ℓB 1 [] houtB.symm rfl _ c]
  -- the composite rule at the split
  have ksx := keepsSel_readCup lo letterCup (couponOut := couponOut) (laws := laws) couponLetters [a]
  have ksy := keepsSel_readCup lo letterCup (couponOut := couponOut) (laws := laws) couponLetters y
  have ksT1 := keepsSel_tensor couponLetters (keepsSel_id (laws := laws) (couponOut := couponOut) ([a].map lo)) ksy
  have ksG := keepsSel_tensor couponLetters ksT1
    (keepsSel_id (laws := laws) (couponOut := couponOut) ((WordNode.dualWord [a]).map lo))
  have ksG' := (keepsSel_castSource (wordCupSplit_source lo [a]) _).mpr ksG
  have em : (outSel couponOut (readCup lo letterCup [a]) ℓx (SelWord.move 1 [])).letters =
      ([a] ++ WordNode.dualWord [a]).map lo := letters_outSel couponLetters _ ℓx _ rfl
  have hlm : ∀ t ∈ outSel couponOut (readCup lo letterCup [a]) ℓx (SelWord.move 1 []), M.isLine t.1 := by
    intro t ht
    change t ∈ outSel couponOut (readCup lo letterCup [a]) ℓx [] at ht
    rw [hsx0, List.mem_append] at ht
    rcases ht with h | h
    · exact hlS t (Or.inl h)
    · exact hlS t (Or.inr (Or.inr h))
  have hlw : ∀ t ∈ outSel couponOut (Expr.comp (readCup lo letterCup [a]) (castSource (wordCupSplit_source lo [a])
      (Expr.tensor (Expr.tensor (Expr.id (S := R.signature) ([a].map lo)) (readCup lo letterCup y))
        (Expr.id ((WordNode.dualWord [a]).map lo))))) ℓB (SelWord.move 1 []), M.isLine t.1 := by
    rw [houtB]
    exact hl
  have ew : (outSel couponOut (Expr.comp (readCup lo letterCup [a]) (castSource (wordCupSplit_source lo [a])
      (Expr.tensor (Expr.tensor (Expr.id (S := R.signature) ([a].map lo)) (readCup lo letterCup y))
        (Expr.id ((WordNode.dualWord [a]).map lo))))) ℓB (SelWord.move 1 [])).letters =
      ([a].map lo ++ (y ++ WordNode.dualWord y).map lo) ++ (WordNode.dualWord [a]).map lo := by
    rw [houtB]
    exact hsl
  rw [W.fullRowOf_comp_ne_zero_iff hsize _ _ ℓB hcB ksx ksG' [] rfl em ew hlm hlw c]
  -- the read cup of the first letter
  have hP1 : W.fullRowOf hsize (readCup lo letterCup [a]) ℓx 1 [] _ rfl em c ≠ 0 ↔
      TurnDiag 1 (R.posOf (s.take [a].length ++ s.drop ([a].length + (y.length + y.length)))) ∧
        (M.leftOf ((s.take [a].length ++ s.drop ([a].length + (y.length + y.length))).drop 1) c).isSome :=
    (ha ℓx hcx em hlm c).trans (by rw [hsx0]; rfl)
  -- the inserted read cup
  have eX : (outSel couponOut (readCup lo letterCup y) ℓy []).letters = (y ++ WordNode.dualWord y).map lo :=
    letters_outSel couponLetters _ ℓy [] rfl
  have hlX : ∀ t ∈ outSel couponOut (readCup lo letterCup y) ℓy [], M.isLine t.1 := by
    rw [hsy0]
    exact fun t ht => hlS t (Or.inr (Or.inl ht))
  have hsu : outSel couponOut (readCup lo letterCup [a]) ℓx (SelWord.move 1 []) =
      s.take [a].length ++ s.drop ([a].length + (y.length + y.length)) := hsx0
  have hsvG : outSel couponOut (Expr.comp (readCup lo letterCup [a]) (castSource (wordCupSplit_source lo [a])
      (Expr.tensor (Expr.tensor (Expr.id (S := R.signature) ([a].map lo)) (readCup lo letterCup y))
        (Expr.id ((WordNode.dualWord [a]).map lo))))) ℓB (SelWord.move 1 []) =
      outSel couponOut (Expr.tensor (Expr.tensor (Expr.id (S := R.signature) ([a].map lo)) (readCup lo letterCup y))
        (Expr.id ((WordNode.dualWord [a]).map lo))) ℓG
        (SelWord.move 1 (s.take [a].length ++ s.drop ([a].length + (y.length + y.length)))) := by
    change outSel couponOut _ ℓG' (outSel couponOut (readCup lo letterCup [a]) ℓx []) = _
    rw [houtG0, hsx0, SelWord.move_one]
  have hP2 : W.fullRowOf hsize (castSource (wordCupSplit_source lo [a])
      (Expr.tensor (Expr.tensor (Expr.id (S := R.signature) ([a].map lo)) (readCup lo letterCup y))
        (Expr.id ((WordNode.dualWord [a]).map lo)))) ℓG' 1
        (outSel couponOut (readCup lo letterCup [a]) ℓx (SelWord.move 1 []))
        (outSel couponOut (Expr.comp (readCup lo letterCup [a]) (castSource (wordCupSplit_source lo [a])
          (Expr.tensor (Expr.tensor (Expr.id (S := R.signature) ([a].map lo)) (readCup lo letterCup y))
            (Expr.id ((WordNode.dualWord [a]).map lo))))) ℓB (SelWord.move 1 [])) em ew c ≠ 0 ↔
      ∃ c₁, M.leftOf (s.drop ([a].length + (y.length + y.length))) c = some c₁ ∧
        (TurnDiag y.length (R.posOf ((s.drop [a].length).take (y.length + y.length))) ∧
          (M.leftOf (((s.drop [a].length).take (y.length + y.length)).drop y.length) c₁).isSome) ∧
        ∃ c₂, M.leftOf ((s.drop [a].length).take (y.length + y.length)) c₁ = some c₂ ∧
          (M.leftOf (s.take [a].length) c₂).isSome := by
    erw [W.fullRowOf_cast_source hsize (wordCupSplit_source lo [a]) _ ℓG ℓG' hqG 1 _ _ em _ c]
    rw [W.fullRowOf_sel_congr hsize _ ℓG 1 hsu hsvG _ _ c]
    rw [W.fullRowOf_insert_ne_zero_iff hsize couponLetters (readCup lo letterCup y) ℓy hcy topy ksy _ _ hsx hsxv eX
      (fun t ht => hlS t (Or.inl ht)) (fun t ht => hlS t (Or.inr (Or.inr ht))) hlX]
    refine exists_congr fun c₁ => and_congr Iff.rfl (and_congr ((hy ℓy hcy eX hlX c₁).trans (by rw [hsy0]))
      (by rw [hsy0]))
  rw [hP1, hP2]
  have key := hDL.turn_split_iff a y (s.take [a].length) ((s.drop [a].length).take (y.length + y.length))
    (s.drop ([a].length + (y.length + y.length))) hsx hsy (by simpa [WordNode.dualWord] using hsxv)
    (by rw [← hsplit]; exact hl) c
  rw [← hsplit] at key
  exact key

/-- **(G1) The rows of the read cups of all words** (U5c; Lemma 13.23, by induction on the word):
from the read cups of the letters and the transposed lines of the duals. -/
theorem readCupRows_of_letters
    (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
      (couponOut k g su).letters = R.signature.output k)
    (hF : ∀ a, Forced R laws (letterCup a))
    (cups : ∀ a, SymPlGH.Record.Direct.MapRep R.letterDim R.signatureMat (letterCup a) (cupRep 1))
    (hDL : M.DualLinesAt lo) (h1 : ∀ a, W.ReadCupRows hsize couponOut lo letterCup [a]) :
    ∀ u, W.ReadCupRows hsize couponOut lo letterCup u
  | [] => W.readCupRows_nil hsize couponOut lo letterCup
  | a :: y => W.readCupRows_cons hsize couponLetters hF cups hDL a y (h1 a)
      (readCupRows_of_letters couponLetters hF cups hDL h1 y)

end WordLines

/-! ## The read caps of the words of the datum -/

/-- **The diagonal of a cap turn split at its middle pair**: the turn `yᵛ aᵛ a y` is diagonal exactly when the middle
pair is and the turn of `y` is. -/
theorem turnDiag_split_mid (A B C : SelWord R) (m : ℕ) (hA : A.length = m) (hB : B.length = 2) :
    TurnDiag (m + 1) (R.posOf ((A ++ B) ++ C)) ↔ TurnDiag 1 (R.posOf B) ∧ TurnDiag m (R.posOf (A ++ C)) := by
  have hAl : A.letters.length = m := by rw [List.length_map, hA]
  have hABl : (A ++ B).letters.length = m + 2 := by
    rw [SelWord.letters_append, List.length_append, hAl, List.length_map, hB]
  have e : ∀ k, R.posOf ((A ++ B) ++ C) k =
      if k < m + 2 then (if k < m then R.posOf A k else R.posOf B (k - m)) else R.posOf C (k - (m + 2)) := by
    intro k
    rw [posOf_append, posOf_append]
    unfold RecordDatum.appendPos
    rw [hABl, hAl]
  have e' : ∀ k, R.posOf (A ++ C) k = if k < m then R.posOf A k else R.posOf C (k - m) := by
    intro k
    rw [posOf_append]
    unfold RecordDatum.appendPos
    rw [hAl]
  constructor
  · intro h
    refine ⟨fun k hk => ?_, fun j hj => ?_⟩
    · obtain rfl : k = 0 := by omega
      have h0 := h m (by omega)
      rw [e, e] at h0
      simp only [show m < m + 2 by omega, show ¬ (m < m) by omega, ite_true, ite_false,
        show m + 1 + (m + 1) - 1 - m < m + 2 by omega, show ¬ (m + 1 + (m + 1) - 1 - m < m) by omega] at h0
      rw [show m - m = 0 by omega, show m + 1 + (m + 1) - 1 - m - m = 1 by omega] at h0
      simpa using h0
    · have h1 := h j (by omega)
      rw [e, e] at h1
      rw [e', e']
      simp only [show j < m + 2 by omega, show j < m by omega, ite_true,
        show ¬ (m + 1 + (m + 1) - 1 - j < m + 2) by omega, ite_false] at h1
      simp only [show j < m by omega, ite_true, show ¬ (m + m - 1 - j < m) by omega, ite_false]
      rw [h1]
      congr 1
      omega
  · rintro ⟨h1, h2⟩ k hk
    rw [e, e]
    rcases Nat.lt_or_ge k m with hkm | hkm
    · have hj := h2 k hkm
      rw [e', e'] at hj
      simp only [hkm, ite_true, show ¬ (m + m - 1 - k < m) by omega, ite_false] at hj
      simp only [show k < m + 2 by omega, hkm, ite_true, show ¬ (m + 1 + (m + 1) - 1 - k < m + 2) by omega,
        ite_false]
      rw [hj]
      congr 1
      omega
    · have hk : k = m := by omega
      rw [hk]
      have h0 := h1 0 (by omega)
      simp only [show m < m + 2 by omega, show ¬ (m < m) by omega, ite_true, ite_false,
        show m + 1 + (m + 1) - 1 - m < m + 2 by omega, show ¬ (m + 1 + (m + 1) - 1 - m < m) by omega]
      rw [show m - m = 0 by omega, show m + 1 + (m + 1) - 1 - m - m = 1 by omega]
      simpa using h0

open SymPlGH.NativeOwner in
open SymPlGH.Record.Direct (Letter Word dualLetter) in
/-- **A diagonal cap turn of a word returns every column at which its second half is defined**: the cap turn `wᵛ w` is
the cup turn of `wᵛ`. -/
theorem MoritaLines.DualLinesAt.leftOf_capTurn {M : MoritaLines R laws} {lo : Letter → Fin R.letters}
    (hDL : M.DualLinesAt lo) (u : Word) (s : SelWord R) (hs : s.letters = (WordNode.dualWord u ++ u).map lo)
    (hd : TurnDiag u.length (R.posOf s)) (hl : ∀ y ∈ s, M.isLine y.1) (c : Fin M.blocks)
    (hc : (M.leftOf (s.drop u.length) c).isSome) : M.leftOf s c = some c := by
  have hlen : (WordNode.dualWord u).length = u.length := SymPlGH.Record.Direct.length_dualWord u
  refine hDL.leftOf_turn (WordNode.dualWord u) s ?_ (by rw [hlen]; exact hd) hl c (by rw [hlen]; exact hc)
  rw [hs, SymPlGH.Record.Direct.dualWord_dualWord]

namespace WordLines

open SymPlGH.NativeOwner
open SymPlGH.Record.Direct (OExpr Letter Word Forced readsOn readsPos wordCap readCap readCapSplit dualLetter
  castSource wordCapSplit_source wordCapSplit_mid capRep)

variable {M : MoritaLines R laws} (W : WordLines M) (hsize : ∀ b, 0 < M.size b)
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R) (lo : Letter → Fin R.letters)
  (letterCap : ∀ a : Letter, OExpr R.signature [lo (dualLetter a), lo a] [])

/-- **The rows of the read cap of a word over the datum** (U5d; Lemma 12.9 at a node of kind O; Lemma 13.23): at
consistent labels, on an input selected word of line letters, the read cap is nonzero at the column `c` exactly when
its readers read the slots of the input, these are diagonal, and the second half of the input has a
left block at `c`. -/
def ReadCapRows (u : Word) : Prop :=
  ∀ (ℓ : Expr.Labels R.Perms R.readerCount (readCap lo letterCap u)), R.ConsistentNode laws (readCap lo letterCap u) ℓ →
    ∀ (su : SelWord R) (eu : su.letters = (WordNode.dualWord u ++ u).map lo)
      (ev : (outSel couponOut (readCap lo letterCap u) ℓ (SelWord.move 1 su)).letters = []),
    (∀ s ∈ su, M.isLine s.1) → ∀ c : Fin M.blocks,
    W.fullRowOf hsize (readCap lo letterCap u) ℓ 1 su _ eu ev c ≠ 0 ↔
      R.Agree ((WordNode.dualWord u ++ u).map lo) (readsPos _ ℓ.2.1) (R.posOf su) ∧ TurnDiag u.length (R.posOf su) ∧
      (M.leftOf (su.drop u.length) c).isSome

/-- **The read cap of the empty word is the identity of the empty word**, nonzero at every column. -/
theorem readCapRows_nil : W.ReadCapRows hsize couponOut lo letterCap [] := by
  intro ℓ hc su eu ev hl c
  have hsu : su = [] := List.map_eq_nil_iff.mp eu
  subst hsu
  have hU : R.unitOf laws (readCap lo letterCap []) ℓ =
      R.unitOf laws (Expr.id (S := R.signature) []) (1 : R.Perms) := by
    refine (R.unitOf_comp laws (readsOn _) (wordCap lo letterCap []) ℓ hc).trans ?_
    erw [R.unitOf_id laws [] ℓ.2.1 hc.1, R.unitOf_id laws [] ℓ.2.2 hc.2.1, R.unitOf_id laws [] (1 : R.Perms) rfl]
    exact Matrix.one_mul _
  have hne : W.fullRowOf hsize (Expr.id (S := R.signature) []) (1 : R.Perms) 1 [] [] rfl rfl c ≠ 0 :=
    (W.fullRowOf_id_ne_zero_iff' hsize [] (su := []) (sv := []) rfl rfl rfl
      (fun s hs' => absurd hs' List.not_mem_nil) c).mpr rfl
  rw [W.fullRowOf_congr hsize hU]
  exact ⟨fun _ => ⟨fun k hk => absurd hk (Nat.not_lt_zero k), fun k hk => absurd hk (Nat.not_lt_zero k), rfl⟩,
    fun _ => hne⟩

variable {couponOut lo letterCap}

/-- Two selected words on one word agree at their positions exactly when they are equal. -/
theorem agree_posOf_iff {w : List (Fin R.letters)} {s s' : SelWord R} (h : s.letters = w) (h' : s'.letters = w) :
    R.Agree w (R.posOf s) (R.posOf s') ↔ s = s' :=
  ⟨selWord_eq_of_agree s s' h h', fun e => e ▸ fun _ _ => rfl⟩

open RecordDatum in
/-- **The read cap of a word split at its first letter** (Lemma 12.9 at a node of kind O; Lemma 13.23, the
induction on the word): the read cap of `a y` has the value of the read cap of `a` inserted between `yᵛ` and `y`,
followed by the read cap of `y` (`unitOf_readCapSplit`); so it is nonzero at `c` exactly when the inner read cap is
nonzero at the block to which `y` carries `c` and the read cap of `y` is nonzero at `c`, and the readers of both read
the slots of the input. -/
theorem readCapRows_cons
    (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
      (couponOut k g su).letters = R.signature.output k)
    (hF : ∀ a, Forced R laws (letterCap a))
    (caps : ∀ a, SymPlGH.Record.Direct.MapRep R.letterDim R.signatureMat (letterCap a) (capRep 1))
    (hDL : M.DualLinesAt lo) (a : Letter) (y : Word)
    (ha : W.ReadCapRows hsize couponOut lo letterCap [a]) (hy : W.ReadCapRows hsize couponOut lo letterCap y) :
    W.ReadCapRows hsize couponOut lo letterCap ([a] ++ y) := by
  intro ℓ hc su eu ev hl c
  have hL := wordCapSplit_source lo [a] y
  have hM := wordCapSplit_mid lo y
  -- the words and their lengths
  have ly' : ((WordNode.dualWord y).map lo).length = y.length := by simp [SymPlGH.Record.Direct.length_dualWord]
  have lx' : ((WordNode.dualWord [a] ++ [a]).map lo).length = [a].length + [a].length := by
    simp [SymPlGH.Record.Direct.length_dualWord]
  obtain ⟨t1, t2, t3⟩ := take_drop_split3 ((WordNode.dualWord y).map lo) ((WordNode.dualWord [a] ++ [a]).map lo)
    (y.map lo)
  rw [ly'] at t1
  rw [ly', lx'] at t2 t3
  -- the slot word of the readers and its three parts
  obtain ⟨s, hsdef⟩ : ∃ s, s = outSel couponOut (readsOn (S := R.signature)
      ((WordNode.dualWord ([a] ++ y) ++ ([a] ++ y)).map lo)) ℓ.2.1 su := ⟨_, rfl⟩
  have hsl : SelWord.letters s =
      ((WordNode.dualWord y).map lo ++ (WordNode.dualWord [a] ++ [a]).map lo) ++ y.map lo := by
    rw [hsdef, letters_outSel couponLetters _ ℓ.2.1 su eu, hL]
  have hsy1 : SelWord.letters (s.take y.length) = (WordNode.dualWord y).map lo := by
    rw [SelWord.letters_take, hsl, t1]
  have hsx : SelWord.letters ((s.drop y.length).take ([a].length + [a].length)) =
      (WordNode.dualWord [a] ++ [a]).map lo := by
    rw [SelWord.letters_take, SelWord.letters_drop, hsl, t2]
  have hsy2 : SelWord.letters (s.drop (y.length + ([a].length + [a].length))) = y.map lo := by
    rw [SelWord.letters_drop, hsl, t3]
  have hsplit : s = (s.take y.length ++ (s.drop y.length).take ([a].length + [a].length)) ++
      s.drop (y.length + ([a].length + [a].length)) := by
    rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
  have hsyy : SelWord.letters (s.take y.length ++ s.drop (y.length + ([a].length + [a].length))) =
      (WordNode.dualWord y ++ y).map lo := by
    rw [SelWord.letters_append, hsy1, hsy2, List.map_append]
  -- the input word and its three parts
  have hsuL : SelWord.letters su =
      ((WordNode.dualWord y).map lo ++ (WordNode.dualWord [a] ++ [a]).map lo) ++ y.map lo := eu.trans hL.symm
  have huy1 : SelWord.letters (su.take y.length) = (WordNode.dualWord y).map lo := by
    rw [SelWord.letters_take, hsuL, t1]
  have hux : SelWord.letters ((su.drop y.length).take ([a].length + [a].length)) =
      (WordNode.dualWord [a] ++ [a]).map lo := by
    rw [SelWord.letters_take, SelWord.letters_drop, hsuL, t2]
  have huy2 : SelWord.letters (su.drop (y.length + ([a].length + [a].length))) = y.map lo := by
    rw [SelWord.letters_drop, hsuL, t3]
  have husplit : su = (su.take y.length ++ (su.drop y.length).take ([a].length + [a].length)) ++
      su.drop (y.length + ([a].length + [a].length)) := by
    rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
  have huyy : SelWord.letters (su.take y.length ++ su.drop (y.length + ([a].length + [a].length))) =
      (WordNode.dualWord y ++ y).map lo := by
    rw [SelWord.letters_append, huy1, huy2, List.map_append]
  have lu1 : (su.take y.length).length = y.length := by
    rw [← List.length_map (f := Sigma.fst), ← SelWord.letters, huy1, ly']
  have lux : ((su.drop y.length).take ([a].length + [a].length)).length = 2 := by
    rw [← List.length_map (f := Sigma.fst), ← SelWord.letters, hux, lx']
    rfl
  have ls1 : (s.take y.length).length = y.length := by
    rw [← List.length_map (f := Sigma.fst), ← SelWord.letters, hsy1, ly']
  have lsx : ((s.drop y.length).take ([a].length + [a].length)).length = 2 := by
    rw [← List.length_map (f := Sigma.fst), ← SelWord.letters, hsx, lx']
    rfl
  -- lines
  have hlS : ∀ t, t ∈ su.take y.length ∨ t ∈ (su.drop y.length).take ([a].length + [a].length) ∨
      t ∈ su.drop (y.length + ([a].length + [a].length)) → M.isLine t.1 := by
    intro t ht
    apply hl
    rw [husplit, List.mem_append, List.mem_append]
    rcases ht with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  -- the labels of the split
  let ℓx := readCapLabels (laws := laws) lo letterCap hF [a] _ hsx
  have hcx : R.ConsistentNode laws (readCap lo letterCap [a]) ℓx := consistent_readCapLabels lo letterCap hF [a] _ hsx
  let ℓy := readCapLabels (laws := laws) lo letterCap hF y _ hsyy
  have hcy : R.ConsistentNode laws (readCap lo letterCap y) ℓy := consistent_readCapLabels lo letterCap hF y _ hsyy
  have topx : R.topLabel (readCap lo letterCap [a]) ℓx = 1 := topLabel_readCap lo letterCap hF [a] ℓx hcx
  let ℓT : Expr.Labels R.Perms R.readerCount (Expr.tensor (Expr.tensor
      (Expr.id (S := R.signature) ((WordNode.dualWord y).map lo)) (readCap lo letterCap [a])) (Expr.id (y.map lo))) :=
    ((1 : R.Perms), ((1 : R.Perms), (1 : R.Perms), ℓx), (1 : R.Perms))
  have hcT1 : R.ConsistentNode laws (Expr.tensor (Expr.id (S := R.signature) ((WordNode.dualWord y).map lo))
      (readCap lo letterCap [a])) ℓT.2.1 :=
    ⟨rfl, hcx, by change (1 : R.Perms) = 1 * R.topLabel (readCap lo letterCap [a]) ℓx; rw [topx, one_mul]⟩
  have hcT : R.ConsistentNode laws (Expr.tensor (Expr.tensor
      (Expr.id (S := R.signature) ((WordNode.dualWord y).map lo)) (readCap lo letterCap [a])) (Expr.id (y.map lo)))
      ℓT := ⟨hcT1, rfl, by change (1 : R.Perms) = 1 * 1; rw [one_mul]⟩
  obtain ⟨ℓY', hqY, hcYi⟩ := castSource_labels_rev (laws := laws) hM.symm _ ℓy
  obtain ⟨ℓY0, hqY0, houtY0, _, htopY0⟩ := castSource_labels (laws := laws) (couponOut := couponOut) hM.symm _ ℓY'
  have eY0 : ℓY0 = ℓy := eq_of_heq (hqY0.symm.trans hqY)
  subst eY0
  let ℓB : Expr.Labels R.Perms R.readerCount (Expr.comp (Expr.tensor (Expr.tensor
      (Expr.id (S := R.signature) ((WordNode.dualWord y).map lo)) (readCap lo letterCap [a])) (Expr.id (y.map lo)))
      (castSource hM.symm (readCap lo letterCap y))) := ((1 : R.Perms), ℓT, ℓY')
  have hcB : R.ConsistentNode laws (Expr.comp (Expr.tensor (Expr.tensor
      (Expr.id (S := R.signature) ((WordNode.dualWord y).map lo)) (readCap lo letterCap [a])) (Expr.id (y.map lo)))
      (castSource hM.symm (readCap lo letterCap y))) ℓB := by
    refine ⟨hcT, hcYi.mpr hcy, ?_⟩
    change (1 : R.Perms) = R.topLabel _ ℓY' * 1
    rw [htopY0, topLabel_readCap lo letterCap hF y _ hcy, one_mul]
  obtain ⟨ℓS, hqS, hcSi⟩ := castSource_labels_rev (laws := laws) hL _ ℓB
  have hcS := hcSi.mpr hcB
  have hposL : readsPos _ ℓ.2.1 = R.posOf s := by
    rw [hsdef]
    exact RecordDatum.readsPos_eq_posOf couponOut _ ℓ.2.1 _ eu
  have hposX : readsPos _ ℓx.2.1 = R.posOf ((s.drop y.length).take ([a].length + [a].length)) :=
    (RecordDatum.readsPos_eq_posOf couponOut _ (RecordDatum.readsLabelsOf _ _ hsx) _ hsx).trans
      (by rw [RecordDatum.outSel_readsLabelsOf couponOut _ _ hsx _ hsx])
  have hposY : readsPos _ ℓy.2.1 = R.posOf (s.take y.length ++ s.drop (y.length + ([a].length + [a].length))) :=
    (RecordDatum.readsPos_eq_posOf couponOut _ (RecordDatum.readsLabelsOf _ _ hsyy) _ hsyy).trans
      (by rw [RecordDatum.outSel_readsLabelsOf couponOut _ _ hsyy _ hsyy])
  have hU : R.unitOf laws (readCap lo letterCap ([a] ++ y)) ℓ = R.unitOf laws (readCapSplit lo letterCap [a] y) ℓS := by
    refine RecordDatum.unitOf_readCapSplit laws hL hM (wordCap lo letterCap ([a] ++ y))
      (wordCap lo letterCap [a]) (wordCap lo letterCap y) (forced_wordCap_of lo letterCap hF _)
      (forced_wordCap_of lo letterCap hF _) (forced_wordCap_of lo letterCap hF _)
      (SymPlGH.Record.Direct.value_wordCap_append caps [a] y) ℓ hc ℓS hcS
      (R.posOf ((s.drop y.length).take ([a].length + [a].length))) ?_
    intro ℓB' hq
    have e : ℓB' = ℓB := eq_of_heq (hq.symm.trans hqS)
    subst e
    refine ⟨hposX, fun ℓY2 hq2 => ?_⟩
    have e2 : ℓY2 = ℓy := eq_of_heq (hq2.symm.trans hqY)
    subst e2
    change R.Agree _ (readsPos _ ℓ.2.1) (R.appendPos _ (R.appendPos _ (readsPos _ ℓy.2.1) _)
      (fun k => readsPos _ ℓy.2.1 (k + ((WordNode.dualWord y).map lo).length)))
    rw [hposL, hposY]
    intro k _
    have e3 := appendPos_reassoc ((WordNode.dualWord y).map lo) ((WordNode.dualWord [a] ++ [a]).map lo)
      (R.posOf (s.take y.length)) (R.posOf ((s.drop y.length).take ([a].length + [a].length)))
      (R.posOf (s.drop (y.length + ([a].length + [a].length))))
    rw [posOf_append, hsy1]
    rw [← e3, ← hsy1, ← hsx, ← SelWord.letters_append, ← posOf_append, ← posOf_append, ← hsplit]
  rw [W.fullRowOf_congr hsize hU]
  rw [show W.fullRowOf hsize (readCapSplit lo letterCap [a] y) ℓS 1 su _ eu ev c = _ from
    W.fullRowOf_cast_source hsize hL _ ℓB ℓS hqS 1 su _ eu ev c]
  -- the output selected words
  have hu : SelWord.letters (SelWord.move 1 su) =
      ((WordNode.dualWord y).map lo ++ (WordNode.dualWord [a] ++ [a]).map lo) ++ y.map lo := by
    rw [SelWord.move_one, hsuL]
  have hmid : outSel couponOut (Expr.tensor (Expr.tensor (Expr.id (S := R.signature) ((WordNode.dualWord y).map lo))
      (readCap lo letterCap [a])) (Expr.id (y.map lo))) ℓT (SelWord.move 1 su) =
      su.take y.length ++ su.drop (y.length + ([a].length + [a].length)) := by
    rw [SelWord.move_one]
    have l1 : SelWord.letters (((su.take ((WordNode.dualWord y).map lo ++
        (WordNode.dualWord [a] ++ [a]).map lo).length)).drop ((WordNode.dualWord y).map lo).length) =
          (WordNode.dualWord [a] ++ [a]).map lo := by
      rw [SelWord.letters_drop, SelWord.letters_take, hsuL, List.take_left' rfl, List.drop_left' rfl]
    change (outSel couponOut (Expr.id (S := R.signature) ((WordNode.dualWord y).map lo)) (1 : R.Perms)
        (SelWord.move (R.topLabel (readCap lo letterCap [a]) ℓx)
          ((SelWord.move (1 : R.Perms) (su.take ((WordNode.dualWord y).map lo ++
            (WordNode.dualWord [a] ++ [a]).map lo).length)).take ((WordNode.dualWord y).map lo).length)) ++
        outSel couponOut (readCap lo letterCap [a]) ℓx
          ((SelWord.move (1 : R.Perms) (su.take ((WordNode.dualWord y).map lo ++
            (WordNode.dualWord [a] ++ [a]).map lo).length)).drop ((WordNode.dualWord y).map lo).length)) ++
      su.drop ((WordNode.dualWord y).map lo ++ (WordNode.dualWord [a] ++ [a]).map lo).length = _
    rw [topx, SelWord.move_one, SelWord.move_one, outSel_nil_target couponLetters _ _ _ l1]
    simp [ly', outSel, List.take_take, SymPlGH.Record.Direct.length_dualWord]
  have hsvB : outSel couponOut (readCap lo letterCap ([a] ++ y)) ℓ (SelWord.move 1 su) =
      outSel couponOut (Expr.comp (Expr.tensor (Expr.tensor
        (Expr.id (S := R.signature) ((WordNode.dualWord y).map lo)) (readCap lo letterCap [a])) (Expr.id (y.map lo)))
        (castSource hM.symm (readCap lo letterCap y))) ℓB (SelWord.move 1 su) := by
    rw [List.map_eq_nil_iff.mp ev, outSel_nil_target couponLetters _ _ _ hu]
  rw [W.fullRowOf_sv_congr _ ℓB 1 su hsvB _ _ c]
  -- keeping the selected parts
  have ksT1 := keepsSel_tensor couponLetters
    (keepsSel_id (laws := laws) (couponOut := couponOut) ((WordNode.dualWord y).map lo))
    (keepsSel_readCap lo letterCap (couponOut := couponOut) (laws := laws) couponLetters [a])
  have ksT := keepsSel_tensor couponLetters ksT1 (keepsSel_id (laws := laws) (couponOut := couponOut) (y.map lo))
  have ksY' := (keepsSel_castSource hM.symm _).mpr
    (keepsSel_readCap lo letterCap (couponOut := couponOut) (laws := laws) couponLetters y)
  have em := letters_outSel couponLetters (Expr.tensor (Expr.tensor
    (Expr.id (S := R.signature) ((WordNode.dualWord y).map lo)) (readCap lo letterCap [a])) (Expr.id (y.map lo))) ℓT
    (SelWord.move 1 su) hu
  have ew := letters_outSel couponLetters (Expr.comp (Expr.tensor (Expr.tensor
    (Expr.id (S := R.signature) ((WordNode.dualWord y).map lo)) (readCap lo letterCap [a])) (Expr.id (y.map lo)))
    (castSource hM.symm (readCap lo letterCap y))) ℓB (SelWord.move 1 su) hu
  have hlm : ∀ t ∈ outSel couponOut (Expr.tensor (Expr.tensor
      (Expr.id (S := R.signature) ((WordNode.dualWord y).map lo)) (readCap lo letterCap [a])) (Expr.id (y.map lo))) ℓT
      (SelWord.move 1 su), M.isLine t.1 := by
    rw [hmid]
    intro t ht
    rcases List.mem_append.mp ht with h | h
    · exact hlS t (Or.inl h)
    · exact hlS t (Or.inr (Or.inr h))
  have hlw : ∀ t ∈ outSel couponOut (Expr.comp (Expr.tensor (Expr.tensor
      (Expr.id (S := R.signature) ((WordNode.dualWord y).map lo)) (readCap lo letterCap [a])) (Expr.id (y.map lo)))
      (castSource hM.symm (readCap lo letterCap y))) ℓB (SelWord.move 1 su), M.isLine t.1 := by
    rw [outSel_nil_target couponLetters _ _ _ hu]
    intro t ht
    exact absurd ht List.not_mem_nil
  rw [W.fullRowOf_comp_ne_zero_iff hsize _ _ ℓB hcB ksT ksY' su (eu.trans hL.symm) em ew hlm hlw c]
  -- the inserted read cap of the first letter
  have eX : (outSel couponOut (readCap lo letterCap [a]) ℓx
      (SelWord.move 1 ((su.drop y.length).take ([a].length + [a].length)))).letters = [] :=
    letters_outSel couponLetters _ ℓx _ (by rw [SelWord.move_one]; exact hux)
  have evT : (outSel couponOut (Expr.tensor (Expr.tensor (Expr.id (S := R.signature) ((WordNode.dualWord y).map lo))
      (readCap lo letterCap [a])) (Expr.id (y.map lo))) ℓT (SelWord.move 1 ((su.take y.length ++
        (su.drop y.length).take ([a].length + [a].length)) ++
          su.drop (y.length + ([a].length + [a].length))))).letters =
      ((WordNode.dualWord y).map lo ++ []) ++ y.map lo := by
    rw [← husplit]
    exact em
  have hP1 : W.fullRowOf hsize (Expr.tensor (Expr.tensor (Expr.id (S := R.signature) ((WordNode.dualWord y).map lo))
      (readCap lo letterCap [a])) (Expr.id (y.map lo))) ℓT 1 su _ (eu.trans hL.symm) em c ≠ 0 ↔
      ∃ c₁, M.leftOf (su.drop (y.length + ([a].length + [a].length))) c = some c₁ ∧
        (R.Agree ((WordNode.dualWord [a] ++ [a]).map lo) (readsPos _ ℓx.2.1)
            (R.posOf ((su.drop y.length).take ([a].length + [a].length))) ∧
          TurnDiag [a].length (R.posOf ((su.drop y.length).take ([a].length + [a].length))) ∧
          (M.leftOf (((su.drop y.length).take ([a].length + [a].length)).drop [a].length) c₁).isSome) ∧
        (M.leftOf (su.take y.length) c₁).isSome := by
    rw [W.fullRowOf_sel_congr hsize _ ℓT 1 husplit (congrArg (fun x => outSel couponOut _ ℓT (SelWord.move 1 x))
      husplit) _ _ c]
    rw [W.fullRowOf_insertCap_ne_zero_iff hsize couponLetters (readCap lo letterCap [a]) ℓx hcx topx
      (keepsSel_readCap lo letterCap (couponOut := couponOut) (laws := laws) couponLetters [a]) _ _ _ huy1 hux huy2 eX
      (fun t ht => hlS t (Or.inl ht)) (fun t ht => hlS t (Or.inr (Or.inl ht))) (fun t ht => hlS t (Or.inr (Or.inr ht)))]
    refine exists_congr fun c₁ => and_congr Iff.rfl (and_congr ?_ Iff.rfl)
    exact ha ℓx hcx _ hux eX (fun t ht => hlS t (Or.inr (Or.inl ht))) c₁
  -- the read cap of the rest
  have hmidl : SelWord.letters (su.take y.length ++ su.drop (y.length + ([a].length + [a].length))) =
      ((WordNode.dualWord y).map lo ++ []) ++ y.map lo := by
    rw [SelWord.letters_append, huy1, huy2, List.append_nil]
  have hsvY : outSel couponOut (Expr.comp (Expr.tensor (Expr.tensor
      (Expr.id (S := R.signature) ((WordNode.dualWord y).map lo)) (readCap lo letterCap [a])) (Expr.id (y.map lo)))
      (castSource hM.symm (readCap lo letterCap y))) ℓB (SelWord.move 1 su) =
      outSel couponOut (readCap lo letterCap y) ℓy
        (SelWord.move 1 (su.take y.length ++ su.drop (y.length + ([a].length + [a].length)))) := by
    rw [outSel_nil_target couponLetters _ _ _ hu, outSel_nil_target couponLetters _ _ _
      (by rw [SelWord.move_one]; exact huyy)]
  have evY : (outSel couponOut (readCap lo letterCap y) ℓy
      (SelWord.move 1 (su.take y.length ++ su.drop (y.length + ([a].length + [a].length))))).letters = [] := by
    rw [← hsvY]
    exact ew
  have hP2 : W.fullRowOf hsize (castSource hM.symm (readCap lo letterCap y)) ℓY' 1
      (outSel couponOut (Expr.tensor (Expr.tensor (Expr.id (S := R.signature) ((WordNode.dualWord y).map lo))
        (readCap lo letterCap [a])) (Expr.id (y.map lo))) ℓT (SelWord.move 1 su))
      (outSel couponOut (Expr.comp (Expr.tensor (Expr.tensor
        (Expr.id (S := R.signature) ((WordNode.dualWord y).map lo)) (readCap lo letterCap [a])) (Expr.id (y.map lo)))
        (castSource hM.symm (readCap lo letterCap y))) ℓB (SelWord.move 1 su)) em ew c ≠ 0 ↔
      R.Agree ((WordNode.dualWord y ++ y).map lo) (readsPos _ ℓy.2.1)
          (R.posOf (su.take y.length ++ su.drop (y.length + ([a].length + [a].length)))) ∧
        TurnDiag y.length (R.posOf (su.take y.length ++ su.drop (y.length + ([a].length + [a].length)))) ∧
        (M.leftOf (su.drop (y.length + ([a].length + [a].length))) c).isSome := by
    erw [W.fullRowOf_cast_source hsize hM.symm _ ℓy ℓY' hqY 1 _ _ em ew c]
    rw [W.fullRowOf_sel_congr hsize _ ℓy 1 hmid hsvY _ _ c]
    rw [hy ℓy hcy _ huyy evY (fun t ht => by
      rcases List.mem_append.mp ht with h | h
      · exact hlS t (Or.inl h)
      · exact hlS t (Or.inr (Or.inr h))) c]
    have hd : (su.take y.length ++ su.drop (y.length + ([a].length + [a].length))).drop y.length =
        su.drop (y.length + ([a].length + [a].length)) := List.drop_left' lu1
    rw [hd]
  rw [hP1, hP2]
  -- the conditions of the whole word
  have hAg : R.Agree ((WordNode.dualWord ([a] ++ y) ++ ([a] ++ y)).map lo) (readsPos _ ℓ.2.1) (R.posOf su) ↔
      R.Agree ((WordNode.dualWord [a] ++ [a]).map lo) (readsPos _ ℓx.2.1)
          (R.posOf ((su.drop y.length).take ([a].length + [a].length))) ∧
        R.Agree ((WordNode.dualWord y ++ y).map lo) (readsPos _ ℓy.2.1)
          (R.posOf (su.take y.length ++ su.drop (y.length + ([a].length + [a].length)))) := by
    rw [hposL, hposX, hposY, agree_posOf_iff (hsl.trans hL) eu, agree_posOf_iff hsx hux, agree_posOf_iff hsyy huyy]
    constructor
    · intro e
      rw [e]
      exact ⟨rfl, rfl⟩
    · rintro ⟨e2, e13⟩
      obtain ⟨e1, e3⟩ := List.append_inj e13 (by rw [ls1, lu1])
      rw [hsplit, husplit, e1, e2, e3]
  have hlen : ([a] ++ y).length = y.length + 1 := by simp
  have hTD : TurnDiag ([a] ++ y).length (R.posOf su) ↔
      TurnDiag [a].length (R.posOf ((su.drop y.length).take ([a].length + [a].length))) ∧
        TurnDiag y.length (R.posOf (su.take y.length ++ su.drop (y.length + ([a].length + [a].length)))) := by
    have key := turnDiag_split_mid (su.take y.length) ((su.drop y.length).take ([a].length + [a].length))
      (su.drop (y.length + ([a].length + [a].length))) y.length lu1 lux
    rw [← husplit] at key
    rw [hlen]
    exact key
  have hdrop : su.drop ([a] ++ y).length =
      ((su.drop y.length).take ([a].length + [a].length)).drop [a].length ++
        su.drop (y.length + ([a].length + [a].length)) := by
    have hux1 : [a].length ≤ ((su.drop y.length).take ([a].length + [a].length)).length := by rw [lux]; simp
    conv_lhs => rw [husplit]
    rw [hlen, List.append_assoc, List.drop_append, List.drop_eq_nil_of_le (by rw [lu1]; omega), List.nil_append, lu1,
      show y.length + 1 - y.length = [a].length by simp, List.drop_append_of_le_length hux1]
  have hIS : (M.leftOf (su.drop ([a] ++ y).length) c).isSome ↔
      ∃ c₁, M.leftOf (su.drop (y.length + ([a].length + [a].length))) c = some c₁ ∧
        (M.leftOf (((su.drop y.length).take ([a].length + [a].length)).drop [a].length) c₁).isSome := by
    rw [hdrop, MoritaLines.leftOf_append]
    cases hc₁ : M.leftOf (su.drop (y.length + ([a].length + [a].length))) c with
    | none => simp
    | some c₁ => simp
  rw [hAg, hTD, hIS]
  have hlY : ∀ t ∈ su.take y.length ++ su.drop (y.length + ([a].length + [a].length)), M.isLine t.1 := by
    intro t ht
    rcases List.mem_append.mp ht with h | h
    · exact hlS t (Or.inl h)
    · exact hlS t (Or.inr (Or.inr h))
  constructor
  · rintro ⟨⟨c₁, h1, ⟨hAx, hTx, hIx⟩, -⟩, ⟨hAy, hTy, -⟩⟩
    exact ⟨⟨hAx, hAy⟩, ⟨hTx, hTy⟩, c₁, h1, hIx⟩
  · rintro ⟨⟨hAx, hAy⟩, ⟨hTx, hTy⟩, c₁, h1, hIx⟩
    have hret := hDL.leftOf_capTurn y _ huyy hTy hlY c (by rw [List.drop_left' lu1, h1]; rfl)
    rw [MoritaLines.leftOf_append, h1, Option.bind_some] at hret
    exact ⟨⟨c₁, h1, ⟨hAx, hTx, hIx⟩, by rw [hret]; rfl⟩, ⟨hAy, hTy, by rw [h1]; rfl⟩⟩

/-- **(G2) The rows of the read caps of all words** (U5d; Lemma 13.23, by induction on the word):
from the read caps of the letters and the transposed lines of the duals. -/
theorem readCapRows_of_letters
    (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
      (couponOut k g su).letters = R.signature.output k)
    (hF : ∀ a, Forced R laws (letterCap a))
    (caps : ∀ a, SymPlGH.Record.Direct.MapRep R.letterDim R.signatureMat (letterCap a) (capRep 1))
    (hDL : M.DualLinesAt lo) (h1 : ∀ a, W.ReadCapRows hsize couponOut lo letterCap [a]) :
    ∀ u, W.ReadCapRows hsize couponOut lo letterCap u
  | [] => W.readCapRows_nil hsize couponOut lo letterCap
  | a :: y => W.readCapRows_cons hsize couponLetters hF caps hDL a y (h1 a)
      (readCapRows_of_letters couponLetters hF caps hDL h1 y)

end WordLines

/-! ## The read cups of all words of the datum from those of its letters -/

section DatumTurns

open SymPlGH.NativeOwner
open SymPlGH.Record.Direct (OExpr Letter Word Forced readCup readCap dualLetter letterCupOf letterCapOf CupsGenuine
  CapsGenuine cupRep capRep)

namespace MoritaLines

variable (M : MoritaLines R laws)

/-- **The dual of every line letter has at the same slot the transposed lines** (Lemma 13.23: the
dual corner `z_w F(Y^dual) z_u` is the inverse partial Morita line), at every letter of the datum. -/
def DualLines : Prop :=
  ∀ (a : Fin R.letters) (i : Fin (R.readerCount a)) (i' : Fin (R.readerCount (R.dual a))), i.val = i'.val →
    M.isLine a → M.isLine (R.dual a) → ∀ b c : Fin M.blocks, 0 < M.mult (R.dual a) i' c b ↔ 0 < M.mult a i b c

variable {M}

/-- The letters of a datum word as a letter map: the name `k` is the `k`-th letter, its dual orientation the dual. -/
def wordLo (Wd : List (Fin R.letters)) (d₀ : Fin R.letters) : Letter → Fin R.letters :=
  fun x => if x.2 then R.dual (Wd.getD x.1 d₀) else Wd.getD x.1 d₀

/-- For an involutive duality, the lowered dual letter is the dual of the lowered letter. -/
theorem wordLo_dual (hdd : ∀ a, R.dual (R.dual a) = a) (Wd : List (Fin R.letters)) (d₀ : Fin R.letters)
    (x : Letter) : wordLo Wd d₀ (dualLetter x) = R.dual (wordLo Wd d₀ x) := by
  rcases x with ⟨k, _ | _⟩ <;> simp [wordLo, hdd]

/-- The word of the first `m` names, in the forward orientation. -/
def wordNames (m : ℕ) : Word := (List.range m).map fun k => (k, false)

/-- The word names of length `m` form a list of length `m`. -/
theorem length_wordNames (m : ℕ) : (wordNames m).length = m := by simp [wordNames]

/-- Lowering the word names of `Wd` recovers `Wd`. -/
theorem map_wordNames (Wd : List (Fin R.letters)) (d₀ : Fin R.letters) :
    (wordNames Wd.length).map (wordLo Wd d₀) = Wd := by
  apply List.ext_getElem (by simp [wordNames])
  intro k h₁ h₂
  simp [wordNames, wordLo, List.getElem?_eq_getElem h₂]

/-- Lowering the dual word of the word names of `Wd` gives the reversed dual of `Wd`. -/
theorem map_dualWord_wordNames (Wd : List (Fin R.letters)) (d₀ : Fin R.letters) :
    (WordNode.dualWord (wordNames Wd.length)).map (wordLo Wd d₀) = R.revDual Wd := by
  have h : (WordNode.dualWord (wordNames Wd.length)).map (wordLo Wd d₀) =
      (((wordNames Wd.length).map (wordLo Wd d₀)).map R.dual).reverse := by
    simp [WordNode.dualWord, wordNames, wordLo, List.map_reverse, Function.comp_def]
  rw [h, map_wordNames]
  rfl

/-- The transposed lines of the duals at every letter give them along a letter map that reads the dual letters as the
duals. -/
theorem DualLines.dual_lines_at (hDL : M.DualLines) (lo : Letter → Fin R.letters)
    (hdual : ∀ a, lo (dualLetter a) = R.dual (lo a)) : M.DualLinesAt lo := by
  intro x i
  have e := hdual x
  revert e
  generalize lo (dualLetter x) = d
  intro e
  subst e
  exact hDL (lo x) i

/-- **The read cup of the empty word** is nonzero at every column: the turn of the empty word is empty. -/
theorem cupVecRows_nil : M.CupVecRows [] := by
  intro w₀ hw₀ sv hsv hl c
  have hw : w₀ = [] := hw₀
  subst hw
  have hsv' : sv = [] := List.map_eq_nil_iff.mp hsv
  subst hsv'
  refine ⟨fun _ => ⟨fun k hk => absurd hk (Nat.not_lt_zero k), rfl⟩, fun _ h0 => ?_⟩
  apply M.unit_ne c ⟨0, M.size_pos c⟩ ⟨0, M.size_pos c⟩
  funext r
  have := congrFun h0 (r, ())
  simpa [RecordDatum.selAt, cupRep, SymPlGH.Record.Direct.idxList] using this

/-- **The read cups of the turn of a datum word** (U5c over the datum; Lemma 13.23, the induction on
the word): the word is read as the forward names of its positions (`wordLo`, `wordNames`), whose read cups have the
rows of (G1) from those of the letters and the transposed lines of the duals; the read cup at a selected word has the
labels of its slots (`readCupLabels`). -/
theorem cupVecRows_of_default (W : WordLines M) (hpos : ∀ a, 0 < R.readerCount a) (hdd : ∀ a, R.dual (R.dual a) = a)
    (genuine : CupsGenuine R) (hDL : M.DualLines) (h1 : ∀ a, M.CupVecRows [a]) (Wd : List (Fin R.letters))
    (d₀ : Fin R.letters) : M.CupVecRows Wd := by
  intro w₀ hw₀ sv hsv hl c
  have hdual' : ∀ x, wordLo Wd d₀ (dualLetter x) = R.dual (wordLo Wd d₀ x) := wordLo_dual hdd Wd d₀
  have hU : (wordNames Wd.length ++ WordNode.dualWord (wordNames Wd.length)).map (wordLo Wd d₀) = w₀ := by
    rw [List.map_append, map_wordNames, map_dualWord_wordNames, hw₀]
  have hs : sv.letters = (wordNames Wd.length ++ WordNode.dualWord (wordNames Wd.length)).map (wordLo Wd d₀) :=
    hsv.trans hU.symm
  have hF := forced_letterCupOf laws (wordLo Wd d₀) hdual'
  have cups := mapRep_letterCupOf (wordLo Wd d₀) hdual' genuine
  let couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R :=
    fun k _ _ => (R.signature.output k).map fun a => ⟨a, ⟨0, hpos a⟩⟩
  have couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
      (couponOut k g su).letters = R.signature.output k := fun k _ _ _ => by
    simp only [couponOut, SelWord.letters, List.map_map]
    exact List.map_id _
  have h1' : ∀ x, W.ReadCupRows M.size_pos couponOut (wordLo Wd d₀) (letterCupOf (wordLo Wd d₀) hdual') [x] := by
    intro x ℓ hc ev hl' c'
    rw [W.readCupRow_ne_zero_iff M.size_pos couponLetters (wordLo Wd d₀) (letterCupOf (wordLo Wd d₀) hdual') hF cups
      [x] ℓ hc ev hl' c' _ rfl]
    exact h1 (wordLo Wd d₀ x) _ (by simp [WordNode.dualWord, RecordDatum.revDual, hdual']) _ ev hl' c'
  have hG := W.readCupRows_of_letters M.size_pos couponLetters hF cups (hDL.dual_lines_at _ hdual') h1'
    (wordNames Wd.length)
  have hc := consistent_readCupLabels (wordLo Wd d₀) (letterCupOf (wordLo Wd d₀) hdual') hF (wordNames Wd.length) sv
    hs
  have houts := outSel_readCupLabels (wordLo Wd d₀) (letterCupOf (wordLo Wd d₀) hdual') hF couponLetters
    (wordNames Wd.length) sv hs [] rfl
  have ev : (outSel couponOut (readCup (wordLo Wd d₀) (letterCupOf (wordLo Wd d₀) hdual') (wordNames Wd.length))
      (readCupLabels (wordLo Wd d₀) (letterCupOf (wordLo Wd d₀) hdual') hF (wordNames Wd.length) sv hs) []).letters =
        (wordNames Wd.length ++ WordNode.dualWord (wordNames Wd.length)).map (wordLo Wd d₀) := by
    rw [houts]
    exact hs
  have hl' : ∀ s ∈ outSel couponOut (readCup (wordLo Wd d₀) (letterCupOf (wordLo Wd d₀) hdual') (wordNames Wd.length))
      (readCupLabels (wordLo Wd d₀) (letterCupOf (wordLo Wd d₀) hdual') hF (wordNames Wd.length) sv hs) [],
        M.isLine s.1 := by
    rw [houts]
    exact hl
  have k := (W.readCupRow_ne_zero_iff M.size_pos couponLetters _ _ hF cups _ _ hc ev hl' c w₀ hU).symm.trans
    (hG _ hc ev hl' c)
  rw [houts, length_wordNames] at k
  exact k

/-- **The read cups of the turns of all datum words** (U5c over the datum), from those of the letters and the
transposed lines of the duals. -/
theorem cupVecRows_of_letters (W : WordLines M) (hpos : ∀ a, 0 < R.readerCount a)
    (hdd : ∀ a, R.dual (R.dual a) = a) (genuine : CupsGenuine R) (hDL : M.DualLines) (h1 : ∀ a, M.CupVecRows [a]) :
    ∀ Wd, M.CupVecRows Wd
  | [] => cupVecRows_nil
  | d₀ :: Wt => cupVecRows_of_default W hpos hdd genuine hDL h1 (d₀ :: Wt) d₀

end MoritaLines

namespace WordLines

variable {M : MoritaLines R laws} (W : WordLines M)

open MoritaLines in
/-- **The read cap of the empty word** is nonzero at every column: the cap turn of the empty word is empty. -/
theorem capVecRows_nil : W.CapVecRows [] := by
  intro w₀ hw₀ sv e hl c
  have hw : w₀ = [] := hw₀
  subst hw
  have hsv' : sv = [] := List.map_eq_nil_iff.mp e
  subst hsv'
  refine ⟨fun _ => ⟨fun k hk => absurd hk (Nat.not_lt_zero k), rfl⟩, fun _ => ⟨c, rfl, fun h0 => ?_⟩⟩
  apply M.unit_ne c ⟨0, M.size_pos c⟩ ⟨0, M.size_pos c⟩
  funext r
  have := congrFun h0 r
  simpa [WordLines.capVec, WordLines.castLine, W.line_nil, capRep, SymPlGH.Record.Direct.idxList] using this

open MoritaLines in
/-- **The read caps of the cap turn of a datum word** (U5d over the datum; Lemma 13.23): the word is
read as the forward names of its positions, whose read caps have the rows of (G2) from those of the letters and the
transposed lines of the duals; the read cap at a selected word has the labels of its slots (`readCapLabels`). -/
theorem capVecRows_of_default (hpos : ∀ a, 0 < R.readerCount a) (hdd : ∀ a, R.dual (R.dual a) = a)
    (genuine : CapsGenuine R) (hDL : M.DualLines) (h1 : ∀ a, W.CapVecRows [a]) (Wd : List (Fin R.letters))
    (d₀ : Fin R.letters) : W.CapVecRows Wd := by
  intro w₀ hw₀ sv e hl c
  have hdual' : ∀ x, wordLo Wd d₀ (dualLetter x) = R.dual (wordLo Wd d₀ x) := wordLo_dual hdd Wd d₀
  have hU : (WordNode.dualWord (wordNames Wd.length) ++ wordNames Wd.length).map (wordLo Wd d₀) = w₀ := by
    rw [List.map_append, map_wordNames, map_dualWord_wordNames, hw₀]
  have hs : sv.letters = (WordNode.dualWord (wordNames Wd.length) ++ wordNames Wd.length).map (wordLo Wd d₀) :=
    e.trans hU.symm
  have hF := forced_letterCapOf (laws := laws) (wordLo Wd d₀) hdual'
  have caps := mapRep_letterCapOf (wordLo Wd d₀) hdual' genuine
  let couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R :=
    fun k _ _ => (R.signature.output k).map fun a => ⟨a, ⟨0, hpos a⟩⟩
  have couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
      (couponOut k g su).letters = R.signature.output k := fun k _ _ _ => by
    simp only [couponOut, SelWord.letters, List.map_map]
    exact List.map_id _
  have h1' : ∀ x, W.ReadCapRows M.size_pos couponOut (wordLo Wd d₀) (letterCapOf (wordLo Wd d₀) hdual') [x] := by
    intro x ℓ hc su eu ev hl' c'
    rw [W.readCapRow_ne_zero_iff M.size_pos couponLetters (wordLo Wd d₀) (letterCapOf (wordLo Wd d₀) hdual') hF caps
      [x] ℓ hc su eu ev c']
    refine and_congr Iff.rfl ?_
    exact h1 (wordLo Wd d₀ x) _ (by simp [WordNode.dualWord, RecordDatum.revDual, hdual']) su eu hl' c'
  have hG := W.readCapRows_of_letters M.size_pos couponLetters hF caps (hDL.dual_lines_at _ hdual') h1'
    (wordNames Wd.length)
  have hc := consistent_readCapLabels (wordLo Wd d₀) (letterCapOf (wordLo Wd d₀) hdual') hF (wordNames Wd.length) sv
    hs
  have ev : (outSel couponOut (readCap (wordLo Wd d₀) (letterCapOf (wordLo Wd d₀) hdual') (wordNames Wd.length))
      (readCapLabels (wordLo Wd d₀) (letterCapOf (wordLo Wd d₀) hdual') hF (wordNames Wd.length) sv hs)
      (SelWord.move 1 sv)).letters = [] :=
    letters_outSel couponLetters _ _ _ (by rw [SelWord.move_one]; exact hs)
  have hAg : R.Agree ((WordNode.dualWord (wordNames Wd.length) ++ wordNames Wd.length).map (wordLo Wd d₀))
      (SymPlGH.Record.Direct.readsPos _
        (readCapLabels (wordLo Wd d₀) (letterCapOf (wordLo Wd d₀) hdual') hF (wordNames Wd.length) sv hs).2.1)
      (R.posOf sv) := by
    change R.Agree _ (SymPlGH.Record.Direct.readsPos _ (RecordDatum.readsLabelsOf _ sv hs)) (R.posOf sv)
    rw [RecordDatum.readsPos_eq_posOf couponOut _ _ sv hs, RecordDatum.outSel_readsLabelsOf couponOut _ sv hs sv hs]
    exact fun _ _ => rfl
  have k := (W.readCapRow_ne_zero_iff M.size_pos couponLetters _ _ hF caps _ _ hc sv hs ev c).symm.trans
    (hG _ hc sv hs ev hl c)
  rw [and_iff_right hAg, and_iff_right hAg, length_wordNames] at k
  have hcv : ∀ b, W.capVec Wd.length _ sv hs b c = W.capVec Wd.length w₀ sv e b c :=
    fun b => W.capVec_congr₂ Wd.length hU rfl hs e b c
  simp only [hcv] at k
  exact k

open MoritaLines in
/-- **The read caps of the cap turns of all datum words** (U5d over the datum), from those of the letters and the
transposed lines of the duals. -/
theorem capVecRows_of_letters (hpos : ∀ a, 0 < R.readerCount a) (hdd : ∀ a, R.dual (R.dual a) = a)
    (genuine : CapsGenuine R) (hDL : M.DualLines) (h1 : ∀ a, W.CapVecRows [a]) : ∀ Wd, W.CapVecRows Wd
  | [] => W.capVecRows_nil
  | d₀ :: Wt => W.capVecRows_of_default hpos hdd genuine hDL h1 (d₀ :: Wt) d₀

variable {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}

open RecordDatum in
/-- **A map out of the empty word that is nonzero at a column returns the column** (Lemma 15.23: a bimodule map keeps
the pair of blocks; the empty word at the column is the pair `(c, c)`): its output selected word carries `c` to `c`. -/
theorem leftOf_eq_of_fullRowOf_nil (hsize : ∀ b, 0 < M.size b) {v : List (Fin R.letters)} (e : Expr R.signature [] v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) (hc : R.ConsistentNode laws e ℓ) (htop : R.topLabel e ℓ = 1)
    (hs : KeepsSel laws couponOut e) (ev : (outSel couponOut e ℓ (SelWord.move 1 [])).letters = v)
    (hl : ∀ s ∈ outSel couponOut e ℓ (SelWord.move 1 []), M.isLine s.1) (c : Fin M.blocks)
    (hne : W.fullRowOf hsize e ℓ 1 [] _ rfl ev c ≠ 0) :
    M.leftOf (outSel couponOut e ℓ (SelWord.move 1 [])) c = some c := by
  obtain ⟨⟨⟨b, j⟩, ⟨⟨b', j'⟩, ⟨c', k'⟩⟩⟩, hq⟩ := Function.ne_iff.mp hne
  have hq' : W.trueRow hsize e ℓ 1 [] _ rfl ev b c j b' c' j' k' ≠ 0 := hq
  have hb : c = b := by
    by_contra hbc
    exact hq' (W.trueRow_input_off hsize e ℓ 1 [] _ rfl ev b c (fun h => hbc (Option.some_inj.mp h)) j b' c' j' k')
  subst hb
  have hout : M.leftOf (outSel couponOut e ℓ (SelWord.move 1 [])) c' = some b' := by
    by_contra h
    exact hq' (W.trueRow_output_off hsize e ℓ 1 [] _ rfl ev c c j b' c' h j' k')
  have hM : outSel couponOut e ℓ (SelWord.move 1 []) = R.trivialLetters.outSelL R.readerCount trivialLetters_readerCount
      (fun _ => couponOut) () e ℓ
        (R.trivialLetters.moveSel R.readerCount trivialLetters_readerCount 1 (leftLift R.trivialLetters.σ [] ())
          []) := by
    rw [moveSel_trivial, outSelL_trivial]
  generalize hX : outSel couponOut e ℓ (SelWord.move 1 []) = X at ev hl hout hq' ⊢
  obtain rfl : X = _ := hX.symm.trans hM
  rw [← W.trueRowL_trivial hsize () ()] at hq'
  have hc_l := (R.consistentNode_iff_lift laws e ℓ).mp hc
  have hsL := (keepsSel_iff_trivial e).mp hs
  have hlL : ∀ x ∈ R.trivialLetters.selWord R.readerCount trivialLetters_readerCount
      (R.trivialLetters.outSelL R.readerCount trivialLetters_readerCount (fun _ => couponOut) () e ℓ
        (R.trivialLetters.moveSel R.readerCount trivialLetters_readerCount 1 (leftLift R.trivialLetters.σ [] ()) []))
      (leftLift R.trivialLetters.σ v ()), M.isLine x.1 := by
    rw [selWord_trivial]
    exact hl
  have hc' : c = c' := by
    by_contra h
    exact hq' (W.trueRowL_right_off R.trivialLetters R.readerCount trivialLetters_readerCount hsize (twistLaws_one R)
      (twistsLetters_trivial (R := R) laws) (twistsReaders_trivial (R := R)) () e ℓ hc_l hsL [] rfl ev hlL c c j b' c' j'
      k' (fun h' => h h'.1.symm))
  subst hc'
  have hb' : b' = c := by
    by_contra hbb
    apply hq'
    unfold trueRowL
    rcases W.coefOfL_image_corners R.trivialLetters R.readerCount trivialLetters_readerCount (twistLaws_one R)
      (twistsLetters_trivial (R := R) laws) (twistsReaders_trivial (R := R)) () e ℓ hc_l hsL 1 () [] rfl ev hlL c c j
      ⟨0, hsize c⟩ with h0 | ⟨μ, b₀, p, c₀, r, hμ⟩
    · exact h0 b' c j' k'
    · rw [hμ b' c j' k']
      have hz : (if hb : b₀ = b' then M.coord (((R.slotAction (Expr.top e ℓ) * (fun _ => (1 : Matrix R.Reg R.Reg L.K))
          (nodeTwist R.trivialLetters.σ [] v ())) * (R.slotAction 1 * (fun _ => (1 : Matrix R.Reg R.Reg L.K)) ())) *ᵥ
            M.unit c j j) b' j' (hb ▸ p) else 0) = 0 := by
        split_ifs with hb
        · rw [← R.topLabel_eq_top, htop, laws.slotAction_one, Matrix.one_mul, Matrix.one_mul, Matrix.one_mulVec,
            M.coord_unit]
          split_ifs with h <;> first | exact absurd h.symm hbb | rfl
        · rfl
      rw [hz, zero_mul, mul_zero]
  rw [hb'] at hout
  exact hout

end WordLines

namespace MoritaLines

variable {M : MoritaLines R laws}

open RecordDatum in
/-- **The dual of a line letter has the transposed lines from the read cups of the letters** (Lemma 13.23): the read
cup of `a` at the slots `(i, i)` is nonzero at the right block `b` of `(aᵛ, i)`, so its output returns `b`
(`leftOf_eq_of_fullRowOf_nil`) and `(a, i)` carries the left block of `(aᵛ, i)` back to `b`. -/
theorem dualLines_forward (W : WordLines M) (hpos : ∀ a, 0 < R.readerCount a) (hdd : ∀ a, R.dual (R.dual a) = a)
    (genuine : CupsGenuine R) (h1 : ∀ a, M.CupVecRows [a]) (a : Fin R.letters) (i : Fin (R.readerCount a))
    (i' : Fin (R.readerCount (R.dual a))) (hii : i.val = i'.val) (ha : M.isLine a) (hav : M.isLine (R.dual a))
    (b c : Fin M.blocks) (hm : 0 < M.mult (R.dual a) i' c b) : 0 < M.mult a i b c := by
  have hdual' : ∀ x, wordLo [a] a (dualLetter x) = R.dual (wordLo [a] a x) := wordLo_dual hdd [a] a
  let couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R :=
    fun k _ _ => (R.signature.output k).map fun a => ⟨a, ⟨0, hpos a⟩⟩
  have couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
      (couponOut k g su).letters = R.signature.output k := fun k _ _ _ => by
    simp only [couponOut, SelWord.letters, List.map_map]
    exact List.map_id _
  have hF := forced_letterCupOf laws (wordLo [a] a) hdual'
  have cups := mapRep_letterCupOf (wordLo [a] a) hdual' genuine
  let sv : SelWord R := [⟨a, i⟩, ⟨R.dual a, i'⟩]
  have hU : (wordNames [a].length ++ WordNode.dualWord (wordNames [a].length)).map (wordLo [a] a) =
      [a] ++ R.revDual [a] := by
    rw [List.map_append, map_wordNames, map_dualWord_wordNames]
  have hs : sv.letters = (wordNames [a].length ++ WordNode.dualWord (wordNames [a].length)).map (wordLo [a] a) := by
    rw [hU]
    rfl
  have hc := consistent_readCupLabels (wordLo [a] a) (letterCupOf (wordLo [a] a) hdual') hF (wordNames [a].length) sv hs
  have houts := outSel_readCupLabels (wordLo [a] a) (letterCupOf (wordLo [a] a) hdual') hF couponLetters
    (wordNames [a].length) sv hs [] rfl
  have ev : (outSel couponOut (readCup (wordLo [a] a) (letterCupOf (wordLo [a] a) hdual') (wordNames [a].length))
      (readCupLabels (wordLo [a] a) (letterCupOf (wordLo [a] a) hdual') hF (wordNames [a].length) sv hs)
        (SelWord.move 1 [])).letters =
      (wordNames [a].length ++ WordNode.dualWord (wordNames [a].length)).map (wordLo [a] a) := by
    change (outSel couponOut _ _ []).letters = _
    rw [houts]
    exact hs
  have hlv : ∀ t ∈ sv, M.isLine t.1 := by
    intro t ht
    simp only [sv, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact ha
    · exact hav
  have hl' : ∀ t ∈ outSel couponOut (readCup (wordLo [a] a) (letterCupOf (wordLo [a] a) hdual') (wordNames [a].length))
      (readCupLabels (wordLo [a] a) (letterCupOf (wordLo [a] a) hdual') hF (wordNames [a].length) sv hs)
        (SelWord.move 1 []), M.isLine t.1 := by
    change ∀ t ∈ outSel couponOut _ _ [], M.isLine t.1
    rw [houts]
    exact hlv
  have hleft : M.leftOf [⟨R.dual a, i'⟩] b = some c := M.leftOf_single hav i' hm
  have hvec := (h1 a _ rfl sv (hs.trans hU) hlv b).mpr ⟨fun k hk => by
    obtain rfl : k = 0 := by simpa using hk
    simpa [sv, RecordDatum.posOf] using hii, by
    change (M.leftOf [⟨R.dual a, i'⟩] b).isSome
    rw [hleft]
    rfl⟩
  have hrow := (W.readCupRow_ne_zero_iff M.size_pos couponLetters (wordLo [a] a) (letterCupOf (wordLo [a] a) hdual') hF
    cups (wordNames [a].length) _ hc ev hl' b _ hU).mpr (by
      rw [houts]
      exact hvec)
  have hret := W.leftOf_eq_of_fullRowOf_nil M.size_pos _ _ hc
    (topLabel_readCup (wordLo [a] a) (letterCupOf (wordLo [a] a) hdual') hF _ _ hc)
    (keepsSel_readCup (wordLo [a] a) (letterCupOf (wordLo [a] a) hdual') (couponOut := couponOut) (laws := laws)
      couponLetters _) ev hl' b hrow
  change M.leftOf (outSel couponOut _ _ []) b = some b at hret
  rw [houts] at hret
  change M.leftOf ([⟨a, i⟩] ++ [⟨R.dual a, i'⟩]) b = some b at hret
  rw [MoritaLines.leftOf_append, hleft, Option.bind_some] at hret
  exact M.mult_of_leftOf_single hret

/-- **The transposed lines of the duals from the read cups of the letters** (Lemma 13.23: the dual
corner `z_w F(Y^dual) z_u` is the inverse partial Morita line): one direction from the read cup of `a`, the other from
the read cup of `aᵛ`, whose dual is `a`. -/
theorem dualLines_of_cupVecRows (W : WordLines M) (hpos : ∀ a, 0 < R.readerCount a)
    (hdd : ∀ a, R.dual (R.dual a) = a) (genuine : CupsGenuine R) (h1 : ∀ a, M.CupVecRows [a]) : M.DualLines := by
  intro a i i' hii ha hav b c
  refine ⟨dualLines_forward W hpos hdd genuine h1 a i i' hii ha hav b c, fun hm => ?_⟩
  have key : ∀ (a'' : Fin R.letters) (h : a'' = a) (i'' : Fin (R.readerCount a'')), i''.val = i.val →
      M.mult a'' i'' b c = M.mult a i b c := by
    intro a'' h i'' hi
    subst h
    rw [Fin.ext hi]
  have hla : M.isLine (R.dual (R.dual a)) := by rw [hdd]; exact ha
  refine dualLines_forward W hpos hdd genuine h1 (R.dual a) i' (Fin.cast (by rw [hdd]) i) (by simp [hii]) hav hla c b ?_
  rw [key (R.dual (R.dual a)) (hdd a) _ (by simp)]
  exact hm

end MoritaLines

end DatumTurns

end SymPlGH.Evaluation.Odd.Record
