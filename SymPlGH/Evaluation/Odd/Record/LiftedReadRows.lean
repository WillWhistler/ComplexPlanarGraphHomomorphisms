module

public import SymPlGH.Evaluation.Odd.Record.LoopTransport
public import SymPlGH.Evaluation.Odd.Record.SelectedNodes
public import SymPlGH.Evaluation.Odd.Record.Lift.LiftAdjoint
public import SymPlGH.Evaluation.Odd.Record.Bent.BentCoupon
public import SymPlGH.Even.Direct.RecordCompressed
public import SymPlGH.Even.Direct.ReadCap
public import SymPlGH.Even.Direct.Compile.CompileWordCaps
public import SymPlGH.Evaluation.Odd.Record.TypeLift
public import SymPlGH.Evaluation.Odd.Record.ProbeLines
public import SymPlGH.Evaluation.Odd.Record.Even.EvenReadTurnDiag

/-!
# The rows of the read cups and the read caps of words at lifts

Sections 12 and 14 (the cup is followed by its output reader layer; for a cap the two inputs are read and then the cap
is applied; at a consistent label the value of the cup is `1 ⊗ cup` by their passage squares; the bent disk is
composed with the cup of `U`, whose only component at the right block `u(c)` is the one on the pair `(u(c), c)`; the
duals have the inverse permutation).

At a lift a consistent layer of readers is the transported readers of its typed word at the slots of its labels
(`unitL_readsOn`), and the genuine cup and cap of a word, trees of natural untwisted coupons, are `1 ⊗` their values
(`unitL_wordCup`, `unitL_wordCap`). So the image of the unit line under a read cup at a lift is the transported
readers of the typed output word, at the slots of the output selected word, applied to the first matrix unit of the
column beside the genuine pairing (`readCup_image`), and the full row of the read cup at the column is nonzero exactly
when that vector is (`readCupRowL_ne_zero_iff`). The readers of a read cap kill a line of its input unless they read
its slots (`selAtL_mulVec_castLineL`), and then the genuine cap is applied to the line (`capImage_apply`): the full
row of the read cap is nonzero exactly when the readers read the input slots and the cap does not kill the line of the
input at a left block (`readCapRowL_ne_zero_iff`). At the trivial lifts these are the same statements over the datum
(`readCupRow_ne_zero_iff`, `readCapRow_ne_zero_iff`).

When each dual letter undoes the permutation of its letter and the lifted dual letter is the dual of the lifted letter,
the typed words of the turn and of the cap turn are `W Wᵛ` and `Wᵛ W` for the typed word `W` (`word_turn`,
`word_capTurn`). The rows of the read cups and caps at lifts therefore follow from the statements over the datum for the
turns of its words (`MoritaLines.CupVecRows`, `cupRows_of_cupVecRows`; `WordLines.CapVecRows`,
`capRows_of_capVecRows`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (OExpr Letter Word readsOn wordCup readCup dualLetter castTarget ForcedBy MapRep cupRep
  wordCup_eq wordCap readCap castSource capRep)
open SymPlGH.NativeOwner
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace LiftedLetters

variable {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H) {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms} (readers : Fin n → ℕ)
  (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)

/-- The slots of the labels of a layer of readers. -/
def readsPosL : ∀ (ls : List (Fin n)), Expr.Labels R.Perms readers (readsOn (S := S) ls) → ℕ → ℕ
  | [], _ => fun _ => 0
  | _ :: w, ℓ => fun k => match k with
    | 0 => ℓ.2.1.2.val
    | k + 1 => readsPosL w ℓ.2.2 k

/-- The unit reading of a reader tensored with the readers of `w` is the selection at the lift of `a :: w`, given that
of `w`. -/
theorem unitL_readsOn_cons_aux (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H) (a : Fin n)
    (w : List (Fin n)) (k : R.Perms) (ℓr : R.Perms × Fin (readers a))
    (ℓw : Expr.Labels R.Perms readers (readsOn (S := S) w))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
      (Expr.tensor (Expr.read (S := S) a) (readsOn w)) (k, ℓr, ℓw))
    (ih : T.unitL laws mat A readers hreaders ρ (readsOn w) ℓw =
      T.selAtL laws w (leftLift T.σ w ρ) (readsPosL readers w ℓw)) :
    T.unitL laws mat A readers hreaders ρ (Expr.tensor (Expr.read (S := S) a) (readsOn w)) (k, ℓr, ℓw) =
      T.selAtL laws (a :: w) (leftLift T.σ (a :: w) ρ) (fun k' => match k' with
        | 0 => ℓr.2.val
        | k' + 1 => readsPosL readers w ℓw k') := by
  have hl : leftLift T.σ [a] (leftLift T.σ w ρ) = leftLift T.σ (a :: w) ρ := (leftLift_append T.σ [a] w ρ).symm
  have hσ : T.σ a * leftLift T.σ (a :: w) ρ = leftLift T.σ w ρ := by
    rw [← hl]
    have := wordPerm_mul_leftLift T.σ [a] (leftLift T.σ w ρ)
    simpa [wordPerm] using this
  rw [T.unitL_tensor hA hT ρ _ _ _ hc, tensorConjAt_eq_val]
  change (tensorConjVal _ _ (T.unitL laws mat A readers hreaders (leftLift T.σ w ρ) (Expr.read (S := S) a) ℓr)
    (T.unitL laws mat A readers hreaders ρ (readsOn w) ℓw)).submatrix _ _ = _
  have hc1 : ℓr.1 = 1 := hc.1
  have hr := T.unitL_read_ite (S := S) (laws := laws) (mat := mat) (readers := readers) (hreaders := hreaders) hA
    (leftLift T.σ w ρ) a ℓr
  rw [hc1, ite_eq_left rfl] at hr
  rw [hr, ih, T.selAtL_cons, hσ]
  rw [show leftLift T.σ ([a] ++ w) ρ = leftLift T.σ (a :: w) ρ from rfl, hl]
  have hE : ∀ (l' : H) (x : Fin (T.dim a)), LoopCaps.wordE (T := T) l' a (x, ()) = (T.letterEquiv l' a).symm x :=
    fun _ _ => rfl
  have hRA : RecordDatum.readerAt (T.lo (leftLift T.σ (a :: w) ρ) a) ℓr.2.val =
      R.reader (T.lo (leftLift T.σ (a :: w) ρ) a) (Fin.cast (hreaders _ a).symm ℓr.2) := by
    unfold RecordDatum.readerAt
    rw [dite_eq_left (by rw [hreaders]; exact ℓr.2.isLt)]
    rfl
  ext ⟨i, ia, j⟩ ⟨b, ib, j'⟩
  simp only [Matrix.submatrix_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map, id]
  simp only [tensorConjVal, Matrix.of_apply, Matrix.mul_apply, firstOn, Fintype.sum_prod_type, Fintype.sum_unique,
    LoopCaps.liftedReader_eq_submatrix, LoopCaps.wordPassageAt_single_c,
    LoopCaps.wordPassageAt_single_cinv, LiftedLetters.readerAtL, LiftedLetters.passage, RefPassage.reindex,
    RecordDatum.refPassage]
  have hAE : ∀ (xa : Fin (T.dim a)) (xw : WordIdx T.dim w), appendEquiv T.dim [a] w (xa, xw) = ((xa, ()), xw) :=
    fun _ _ => rfl
  simp only [hAE, Matrix.submatrix_apply, Prod.map, id, hE, hRA]
  conv_rhs => simp only [passOn, passFirstInv, onSecond, passFirst, Matrix.mul_apply, Matrix.of_apply,
    Fintype.sum_prod_type, Matrix.submatrix_apply, Prod.map, id, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  conv_lhs => rw [RecordDatum.sum_five_comm, Finset.sum_comm]

/-- **A consistent layer of readers at a lift is the transported readers of its typed word at its slots** (Lemma 14.34
in the labelled frame): the reader of the first letter at its lift, then the passed selection of the rest. -/
theorem unitL_readsOn (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) :
    ∀ (ρ : H) (ls : List (Fin n)) (ℓ : Expr.Labels R.Perms readers (readsOn (S := S) ls)),
      R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (readsOn ls) ℓ →
      T.unitL laws mat A readers hreaders ρ (readsOn ls) ℓ =
        T.selAtL laws ls (leftLift T.σ ls ρ) (readsPosL readers ls ℓ)
  | ρ, [], ℓ, hc => by
      rw [T.selAtL_nil]
      exact T.unitL_id hA ρ [] ℓ hc
  | ρ, a :: w, ⟨k, ℓr, ℓw⟩, hc =>
      T.unitL_readsOn_cons_aux readers hreaders hA hT ρ a w k ℓr ℓw hc
        (unitL_readsOn hA hT ρ w ℓw hc.2.1)

/-- **Consistent labels of a tree of natural coupons carry the list `1` at every node.** -/
theorem isOnes_of_forcedBy (hA : TwistLaws R A act) :
    ∀ (ρ : H) {u v : List (Fin n)} (e : Expr S u v),
      ForcedBy (fun k => ∀ ρ, R.LiftNatural laws T.dim T.σ (T.passage laws) mat A ρ k) e →
      ∀ (ℓ : Expr.Labels R.Perms readers e),
        R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ e ℓ → Expr.IsOnes e ℓ
  | ρ, _, _, .coupon _, hF, _, hc => hc (hF ρ)
  | _, _, _, .id _, _, _, hc => hc
  | _, _, _, .read _, hF, _, _ => hF.elim
  | ρ, _, _, .comp f g, hF, ℓ, hc => by
      have hf := isOnes_of_forcedBy hA ρ f hF.1 ℓ.2.1 hc.1
      have hg := isOnes_of_forcedBy hA ρ g hF.2 ℓ.2.2 hc.2.1
      refine ⟨?_, hf, hg⟩
      rw [hc.2.2, Expr.top_of_isOnes g ℓ.2.2 hg, Expr.top_of_isOnes f ℓ.2.1 hf, RecordDatum.act_one_right laws hA,
        mul_one]
  | ρ, _, _, .tensor (v' := v') f g, hF, ℓ, hc => by
      have hf := isOnes_of_forcedBy hA (leftLift T.σ v' ρ) f hF.1 ℓ.2.1 hc.1
      have hg := isOnes_of_forcedBy hA ρ g hF.2 ℓ.2.2 hc.2.1
      refine ⟨?_, hf, hg⟩
      rw [hc.2.2, Expr.top_of_isOnes f ℓ.2.1 hf, Expr.top_of_isOnes g ℓ.2.2 hg, RecordDatum.act_one_right laws hA,
        mul_one]

end LiftedLetters

/-- The cup of a word is forced by `good` when the cup of every letter is. -/
theorem forcedBy_wordCup {n : ℕ} {S : CouponSignature n} {good : Fin S.coupons → Prop} (lo : Letter → Fin n)
    (letterCup : ∀ a : Letter, OExpr S [] [lo a, lo (dualLetter a)]) (hF : ∀ a, ForcedBy good (letterCup a)) :
    ∀ w : Word, ForcedBy good (wordCup lo letterCup w)
  | [] => trivial
  | a :: w => (SymPlGH.Record.Direct.forcedBy_castTarget _ _).mpr
      ⟨hF a, ⟨trivial, forcedBy_wordCup lo letterCup hF w⟩, trivial⟩

/-- The cup of a word is untwisted when the cup of every letter is. -/
theorem untwisted_wordCup {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] (σ : Fin n → H) (lo : Letter → Fin n)
    (letterCup : ∀ a : Letter, OExpr S [] [lo a, lo (dualLetter a)]) (hU : ∀ a, Expr.Untwisted σ (letterCup a)) :
    ∀ w : Word, Expr.Untwisted σ (wordCup lo letterCup w)
  | [] => trivial
  | a :: w => by
      have hcast : ∀ {v v' : List (Fin n)} (h : v = v') (e : OExpr S [] v), Expr.Untwisted σ e →
          Expr.Untwisted σ (castTarget h e) := by
        intro v v' h e he
        subst h
        exact he
      exact hcast _ _ ⟨hU a, ⟨trivial, untwisted_wordCup σ lo letterCup hU w⟩, trivial⟩

/-- Every expression is untwisted at the trivial lifts. -/
theorem untwisted_unit {n : ℕ} {S : CouponSignature n} (σ : Fin n → Unit) :
    ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Untwisted σ e
  | _, _, .coupon _ => Subsingleton.elim _ _
  | _, _, .id _ => trivial
  | _, _, .read _ => trivial
  | _, _, .comp f g => ⟨untwisted_unit σ f, untwisted_unit σ g⟩
  | _, _, .tensor f g => ⟨untwisted_unit σ f, untwisted_unit σ g⟩

/-- Being forced by `good` is monotone in `good`. -/
theorem forcedBy_mono {n : ℕ} {S : CouponSignature n} {good good' : Fin S.coupons → Prop}
    (h : ∀ k, good k → good' k) : ∀ {u v : List (Fin n)} (e : OExpr S u v), ForcedBy good e → ForcedBy good' e
  | _, _, .coupon k, hk => h k hk
  | _, _, .id _, _ => trivial
  | _, _, .read _, hf => hf.elim
  | _, _, .comp f g, hf => ⟨forcedBy_mono h f hf.1, forcedBy_mono h g hf.2⟩
  | _, _, .tensor f g, hf => ⟨forcedBy_mono h f hf.1, forcedBy_mono h g hf.2⟩

namespace LiftedLetters

variable {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H) {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms} (readers : Fin n → ℕ)
  (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)

/-- **The genuine cup of a word at every lift is `1 ⊗` its value** (a tree of natural coupons, untwisted). -/
theorem unitL_wordCup (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (lo : Letter → Fin n)
    (letterCup : ∀ a : Letter, OExpr S [] [lo a, lo (dualLetter a)])
    (hnat : ∀ a, ForcedBy (fun k => ∀ ρ, R.LiftNatural laws T.dim T.σ (T.passage laws) mat A ρ k) (letterCup a))
    (hut : ∀ a, Expr.Untwisted T.σ (letterCup a)) (ρ : H) (u : Word)
    (ℓ : Expr.Labels R.Perms readers (wordCup lo letterCup u))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (wordCup lo letterCup u) ℓ) :
    T.unitL laws mat A readers hreaders ρ (wordCup lo letterCup u) ℓ =
      (1 : Matrix R.Reg R.Reg L.K) ⊗ₖ Expr.value T.dim mat (wordCup lo letterCup u) := by
  rw [T.unitL_natural hA hT _ (forcedBy_wordCup lo letterCup hnat u) (untwisted_wordCup T.σ lo letterCup hut u) ρ ℓ,
    ite_eq_left (T.isOnes_of_forcedBy readers hA ρ _ (forcedBy_wordCup lo letterCup hnat u) ℓ hc)]

end LiftedLetters

namespace WordLines

variable {M : MoritaLines R laws} (W : WordLines M) {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  (readers : Fin n → ℕ) (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms}

/-- The line of the empty word at a lift is the matrix unit. -/
theorem castLineL_nil (l : H) (c : Fin M.blocks) (j k : Fin (M.size c)) :
    W.castLineL T readers hreaders [] l rfl c c j k = fun q => M.unit c j k q.1 := by
  funext q
  change W.line [] c c j k (q.1, _) = M.unit c j k q.1
  rw [W.line_nil, dite_eq_left rfl]

/-- **The image of the unit line under a read cup at a lift** (Section 14, the cup read at its output): the
transported
readers of the typed output word at the slots of the reader layer, applied to the first matrix unit of the column
beside
the genuine pairing of the word. -/
theorem readCup_image (hsize : ∀ b, 0 < M.size b) (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (lo : Letter → Fin n) (letterCup : ∀ a : Letter, OExpr S [] [lo a, lo (dualLetter a)])
    (hnat : ∀ a, ForcedBy (fun k => ∀ ρ, R.LiftNatural laws T.dim T.σ (T.passage laws) mat A ρ k) (letterCup a))
    (hut : ∀ a, Expr.Untwisted T.σ (letterCup a)) (ρ : H) (u : Word)
    (ℓ : Expr.Labels R.Perms readers (readCup lo letterCup u))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (readCup lo letterCup u) ℓ)
    (c : Fin M.blocks) :
    T.unitL laws mat A readers hreaders ρ (readCup lo letterCup u) ℓ *ᵥ
        W.castLineL T readers hreaders [] (leftLift T.σ [] ρ * 1) rfl c c ⟨0, hsize c⟩ ⟨0, hsize c⟩ =
      T.selAtL laws ((u ++ WordNode.dualWord u).map lo) (leftLift T.σ ((u ++ WordNode.dualWord u).map lo) ρ)
          (LiftedLetters.readsPosL readers _ ℓ.2.2) *ᵥ
        (fun p => M.unit c ⟨0, hsize c⟩ ⟨0, hsize c⟩ p.1 * Expr.value T.dim mat (wordCup lo letterCup u) p.2 ()) := by
  have hcomp := T.unitL_comp (hreaders := hreaders) hA ρ (wordCup lo letterCup u) (readsOn _) ℓ hc
  rw [show T.unitL laws mat A readers hreaders ρ (readCup lo letterCup u) ℓ = _ from hcomp,
    T.unitL_readsOn readers hreaders hA hT ρ _ ℓ.2.2 hc.2.1,
    T.unitL_wordCup readers hreaders hA hT lo letterCup hnat hut ρ u ℓ.2.1 hc.1, ← Matrix.mulVec_mulVec,
    W.castLineL_nil]
  congr 1
  funext p
  simp [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, mul_comm]

end WordLines

namespace LiftedLetters

variable {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)

/-- **The dual word undoes the permutation of the word**, when each dual letter undoes its letter. -/
theorem wordPerm_dualWord (lo : Letter → Fin n) (hσ : ∀ x, T.σ (lo (dualLetter x)) * T.σ (lo x) = 1) :
    ∀ w : Word, wordPerm T.σ ((WordNode.dualWord w).map lo) * wordPerm T.σ (w.map lo) = 1
  | [] => by simp [WordNode.dualWord]
  | x :: w => by
      rw [SymPlGH.Record.Direct.dualWord_cons, List.map_append, wordPerm_append, List.map_cons, wordPerm_cons]
      simp only [List.map_cons, List.map_nil, wordPerm_cons, wordPerm_nil, one_mul]
      rw [mul_assoc, ← mul_assoc (wordPerm T.σ _), wordPerm_dualWord lo hσ w, one_mul]
      exact hσ x

/-- **The typed dual word is the reversed dual of the typed word** (`routeLifted_dual` at the route). -/
theorem word_dualWord (lo : Letter → Fin n) (hσ : ∀ x, T.σ (lo (dualLetter x)) * T.σ (lo x) = 1)
    (hdualL : ∀ (l : H) (x : Letter), T.lo (T.σ (lo x) * l) (lo (dualLetter x)) = R.dual (T.lo l (lo x))) :
    ∀ (u : Word) (l : H),
      T.word ((WordNode.dualWord u).map lo) (wordPerm T.σ (u.map lo) * l) = R.revDual (T.word (u.map lo) l)
  | [], _ => rfl
  | x :: u, l => by
      rw [SymPlGH.Record.Direct.dualWord_cons, List.map_append, T.word_append]
      have e1 : wordPerm T.σ ((x :: u).map lo) * l = wordPerm T.σ (u.map lo) * (T.σ (lo x) * l) := by
        simp [mul_assoc]
      rw [e1, word_dualWord lo hσ hdualL u (T.σ (lo x) * l)]
      have e2 : wordPerm T.σ ((WordNode.dualWord u).map lo) * (wordPerm T.σ (u.map lo) * (T.σ (lo x) * l)) =
          T.σ (lo x) * l := by
        rw [← mul_assoc, wordPerm_dualWord T lo hσ u, one_mul]
      rw [e2]
      change _ = R.revDual (T.lo l (lo x) :: T.word (u.map lo) (T.σ (lo x) * l))
      rw [RecordDatum.revDual_cons]
      congr 1
      change [T.lo (T.σ (lo x) * l) (lo (dualLetter x))] = [R.dual (T.lo l (lo x))]
      rw [hdualL]

/-- **The typed turn of a word**: the typed word followed by its reversed dual. -/
theorem word_turn (lo : Letter → Fin n) (hσ : ∀ x, T.σ (lo (dualLetter x)) * T.σ (lo x) = 1)
    (hdualL : ∀ (l : H) (x : Letter), T.lo (T.σ (lo x) * l) (lo (dualLetter x)) = R.dual (T.lo l (lo x)))
    (u : Word) (l : H) :
    T.word ((u ++ WordNode.dualWord u).map lo) l = T.word (u.map lo) l ++ R.revDual (T.word (u.map lo) l) := by
  rw [List.map_append, T.word_append, T.word_dualWord lo hσ hdualL]

end LiftedLetters

namespace MoritaLines

variable (M : MoritaLines R laws)

/-- **The genuine cup of a word of the datum read at its output, at a column** (U5c over the datum): the transported
readers of the turn `W Wᵛ` at the slots of a selected word, applied to the first matrix unit of the column beside the
genuine pairing, are nonzero exactly when the slots are diagonal and the second half has a left block at the column. -/
def CupVecRows (Wd : List (Fin R.letters)) : Prop :=
  ∀ (w₀ : List (Fin R.letters)), w₀ = Wd ++ R.revDual Wd → ∀ (sv : SelWord R), sv.letters = w₀ →
    (∀ s ∈ sv, M.isLine s.1) → ∀ c : Fin M.blocks,
    R.selAt laws w₀ (R.posOf sv) *ᵥ (fun p => M.unit c ⟨0, M.size_pos c⟩ ⟨0, M.size_pos c⟩ p.1 *
      SymPlGH.Record.Direct.cupRep (K := L.K) Wd.length (SymPlGH.Record.Direct.idxList R.letterDim w₀ p.2) []) ≠
        0 ↔
    TurnDiag Wd.length (R.posOf sv) ∧ (M.leftOf (sv.drop Wd.length) c).isSome

end MoritaLines

namespace LiftedLetters

variable {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H) {S : CouponSignature n} (readers : Fin n → ℕ)
  (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)
  (couponOutL : H → Fin S.coupons → R.Perms → TSel readers → TSel readers)

/-- **The output slots of a layer of readers are the slots of its labels.** -/
theorem pos_outSelL_readsOn : ∀ (ρ : H) (ls : List (Fin n)) (ℓ : Expr.Labels R.Perms readers (readsOn (S := S) ls))
    (tw : TSel readers), tw.letters = ls →
    (T.outSelL readers hreaders couponOutL ρ (readsOn ls) ℓ tw).pos = readsPosL readers ls ℓ
  | _, [], _, tw, h => by
      have h0 : tw = [] := List.map_eq_nil_iff.mp h
      subst h0
      funext k
      simp [TSel.pos, readsPosL]
      rfl
  | ρ, a :: w, ⟨k, ℓr, ℓw⟩, tw, h => by
      have hd : TSel.letters (tw.drop 1) = w := by rw [TSel.letters_drop, h]; rfl
      have ih := pos_outSelL_readsOn ρ w ℓw (tw.drop 1) hd
      funext j
      change TSel.pos (([⟨a, ℓr.2⟩] : TSel readers) ++
        T.outSelL readers hreaders couponOutL ρ (readsOn w) ℓw (tw.drop [a].length)) j = _
      cases j with
      | zero => rfl
      | succ j => exact congrFun ih j

end LiftedLetters

namespace LiftedLetters

variable {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)

/-- **The transported readers at a lift kill a vector exactly when those of the typed word kill its typed view.** -/
theorem selAtL_mulVec_ne_zero_iff (u : List (Fin n)) (l : H) (p : ℕ → ℕ) (x : R.Reg × WordIdx T.dim u → L.K) :
    T.selAtL laws u l p *ᵥ x ≠ 0 ↔
      R.selAt laws (T.word u l) p *ᵥ (fun q => x (q.1, T.wordEquiv u l q.2)) ≠ 0 := by
  have e : T.selAtL laws u l p = (R.selAt laws (T.word u l) p).submatrix
      ((Equiv.refl R.Reg).prodCongr (T.wordEquiv u l).symm) ((Equiv.refl R.Reg).prodCongr (T.wordEquiv u l).symm) :=
    rfl
  rw [e, Matrix.submatrix_mulVec_equiv]
  have h1 : (x ∘ ⇑((Equiv.refl R.Reg).prodCongr (T.wordEquiv u l).symm).symm) =
      fun q => x (q.1, T.wordEquiv u l q.2) := by
    funext q
    rfl
  rw [h1]
  constructor
  · intro h h0
    apply h
    rw [h0]
    rfl
  · intro h h0
    apply h
    funext q
    have h2 := congrFun h0 (((Equiv.refl R.Reg).prodCongr (T.wordEquiv u l).symm).symm q)
    rw [Function.comp_apply, Equiv.apply_symm_apply] at h2
    exact h2

end LiftedLetters

namespace LiftedLetters

variable {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H) (readers : Fin n → ℕ)
  (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)

/-- **The selected word of a tail** is the tail of the selected word, at the lift after the dropped head. -/
theorem selWord_drop : ∀ (k : ℕ) (tw : TSel readers) (l : H),
    (T.selWord readers hreaders tw l).drop k =
      T.selWord readers hreaders (tw.drop k) (wordPerm T.σ (TSel.letters (tw.take k)) * l)
  | 0, tw, l => by simp
  | _ + 1, [], _ => rfl
  | k + 1, ⟨a, i⟩ :: rest, l => by
      change (T.selWord readers hreaders rest (T.σ a * l)).drop k = _
      rw [selWord_drop k rest (T.σ a * l)]
      change _ = T.selWord readers hreaders (rest.drop k) (wordPerm T.σ (a :: TSel.letters (rest.take k)) * l)
      rw [wordPerm_cons, mul_assoc]

end LiftedLetters

namespace WordLines

variable {M : MoritaLines R laws} (W : WordLines M) {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  (readers : Fin n → ℕ) (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms}
  {couponOutL : H → Fin S.coupons → R.Perms → TSel readers → TSel readers}

/-- **The row of a read cup at lifts is the image of the unit line** (Sections 12 and 14): at a column it is nonzero
exactly when the transported readers of the typed output word, at the slots of the output selected word, do not kill
the first matrix unit of the column beside the genuine pairing of the word. -/
theorem readCupRowL_ne_zero_iff (hsize : ∀ b, 0 < M.size b) (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hR : TwistsReaders A T readers hreaders)
    (couponLetters : ∀ ρ k g (tu : TSel readers), tu.letters = S.input k →
      (couponOutL ρ k g tu).letters = S.output k)
    (lo : Letter → Fin n) (letterCup : ∀ a : Letter, OExpr S [] [lo a, lo (dualLetter a)])
    (hnat : ∀ a, ForcedBy (fun k => ∀ ρ, R.LiftNatural laws T.dim T.σ (T.passage laws) mat A ρ k) (letterCup a))
    (hut : ∀ a, Expr.Untwisted T.σ (letterCup a)) (hcups : ∀ a, MapRep T.dim mat (letterCup a) (cupRep 1))
    (u : Word) (ρ : H) (ℓ : Expr.Labels R.Perms readers (readCup lo letterCup u))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (readCup lo letterCup u) ℓ)
    (ev : (T.outSelL readers hreaders couponOutL ρ (readCup lo letterCup u) ℓ
      (T.moveSel readers hreaders 1 (leftLift T.σ [] ρ) [])).letters = (u ++ WordNode.dualWord u).map lo)
    (hl : ∀ x ∈ T.selWord readers hreaders (T.outSelL readers hreaders couponOutL ρ (readCup lo letterCup u) ℓ
      (T.moveSel readers hreaders 1 (leftLift T.σ [] ρ) [])) (leftLift T.σ ((u ++ WordNode.dualWord u).map lo) ρ),
        M.isLine x.1)
    (c : Fin M.blocks) (w₀ : List (Fin R.letters))
    (hw : T.word ((u ++ WordNode.dualWord u).map lo) (leftLift T.σ ((u ++ WordNode.dualWord u).map lo) ρ) = w₀) :
    W.fullRowOfL T readers hreaders mat A hsize ρ (readCup lo letterCup u) ℓ 1 1 [] _ rfl ev c ≠ 0 ↔
      R.selAt laws w₀ (TSel.pos (T.outSelL readers hreaders couponOutL ρ (readCup lo letterCup u) ℓ
          (T.moveSel readers hreaders 1 (leftLift T.σ [] ρ) []))) *ᵥ
        (fun p => M.unit c ⟨0, M.size_pos c⟩ ⟨0, M.size_pos c⟩ p.1 *
          cupRep (K := L.K) u.length (SymPlGH.Record.Direct.idxList R.letterDim w₀ p.2) []) ≠ 0 := by
  subst hw
  have hks : T.KeepsSelL readers hreaders couponOutL laws mat A act (readCup lo letterCup u) :=
    T.keepsSelL_comp_reads couponLetters hA hT hR _ _ (isReads_readsOn _)
  have hmid : (T.outSelL readers hreaders couponOutL ρ (wordCup lo letterCup u) ℓ.2.1
      (T.moveSel readers hreaders 1 (leftLift T.σ [] ρ) [])).letters = (u ++ WordNode.dualWord u).map lo :=
    T.letters_outSelL couponLetters ρ _ ℓ.2.1 _ rfl
  have hpos : LiftedLetters.readsPosL readers _ ℓ.2.2 = TSel.pos (T.outSelL readers hreaders couponOutL ρ
      (readCup lo letterCup u) ℓ (T.moveSel readers hreaders 1 (leftLift T.σ [] ρ) [])) :=
    (T.pos_outSelL_readsOn readers hreaders couponOutL ρ _ ℓ.2.2 _ hmid).symm
  have hcupv : ∀ y x, Expr.value T.dim mat (wordCup lo letterCup u) y x =
      cupRep u.length (SymPlGH.Record.Direct.idxList T.dim _ y) (SymPlGH.Record.Direct.idxList T.dim [] x) :=
    SymPlGH.Record.Direct.mapRep_wordCup hcups u
  have himg := W.readCup_image T readers hreaders hsize hA hT lo letterCup hnat hut ρ u ℓ hc c
  have hex : (∃ b, M.leftOf (T.selWord readers hreaders [] (leftLift T.σ [] ρ * 1)) c = some b ∧
      T.unitL laws mat A readers hreaders ρ (readCup lo letterCup u) ℓ *ᵥ
        W.castLineL T readers hreaders [] (leftLift T.σ [] ρ * 1) rfl b c ⟨0, M.size_pos b⟩ ⟨0, hsize c⟩ ≠ 0) ↔
      T.unitL laws mat A readers hreaders ρ (readCup lo letterCup u) ℓ *ᵥ
        W.castLineL T readers hreaders [] (leftLift T.σ [] ρ * 1) rfl c c ⟨0, hsize c⟩ ⟨0, hsize c⟩ ≠ 0 := by
    constructor
    · rintro ⟨b, hb, hne⟩
      have hb' : c = b := Option.some_inj.mp hb
      subst hb'
      exact hne
    · intro h
      exact ⟨c, rfl, h⟩
  rw [W.fullRowOfL_ne_zero_iff T readers hreaders hsize hA hT hR ρ _ ℓ hc hks 1 1 [] rfl ev hl c]
  simp only [laws.slotAction_one, hA.one, one_mul, Matrix.one_kronecker_one, Matrix.one_mulVec]
  refine hex.trans ?_
  rw [himg, T.selAtL_mulVec_ne_zero_iff (laws := laws), hpos]
  simp only [hcupv, T.idxList_wordEquiv, SymPlGH.Record.Direct.idxList]

/-- **The row of a read cup at lifts** (Lemma 14.36, U5c at lifts): over a datum whose read cups have the rows of the
turn, the full row at a column of the genuine cup of a word read at its output is nonzero exactly when the slots of
the output selected word are diagonal and its second half has a left block at the column. -/
theorem cupRows_of_cupVecRows (hsize : ∀ b, 0 < M.size b) (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hR : TwistsReaders A T readers hreaders)
    (couponLetters : ∀ ρ k g (tu : TSel readers), tu.letters = S.input k →
      (couponOutL ρ k g tu).letters = S.output k)
    (lo : Letter → Fin n) (letterCup : ∀ a : Letter, OExpr S [] [lo a, lo (dualLetter a)])
    (hnat : ∀ a, ForcedBy (fun k => ∀ ρ, R.LiftNatural laws T.dim T.σ (T.passage laws) mat A ρ k) (letterCup a))
    (hut : ∀ a, Expr.Untwisted T.σ (letterCup a)) (hcups : ∀ a, MapRep T.dim mat (letterCup a) (cupRep 1))
    (hσ : ∀ x, T.σ (lo (dualLetter x)) * T.σ (lo x) = 1)
    (hdualL : ∀ (l : H) (x : Letter), T.lo (T.σ (lo x) * l) (lo (dualLetter x)) = R.dual (T.lo l (lo x)))
    (hCV : ∀ Wd, M.CupVecRows Wd) (u : Word) (ρ : H) (ℓ : Expr.Labels R.Perms readers (readCup lo letterCup u))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (readCup lo letterCup u) ℓ)
    (ev : (T.outSelL readers hreaders couponOutL ρ (readCup lo letterCup u) ℓ
      (T.moveSel readers hreaders 1 (leftLift T.σ [] ρ) [])).letters = (u ++ WordNode.dualWord u).map lo)
    (hl : ∀ x ∈ T.selWord readers hreaders (T.outSelL readers hreaders couponOutL ρ (readCup lo letterCup u) ℓ
      (T.moveSel readers hreaders 1 (leftLift T.σ [] ρ) [])) (leftLift T.σ ((u ++ WordNode.dualWord u).map lo) ρ),
        M.isLine x.1)
    (c : Fin M.blocks) :
    W.fullRowOfL T readers hreaders mat A hsize ρ (readCup lo letterCup u) ℓ 1 1 [] _ rfl ev c ≠ 0 ↔
      TurnDiag u.length (T.outSelL readers hreaders couponOutL ρ (readCup lo letterCup u) ℓ
        (T.moveSel readers hreaders 1 (leftLift T.σ [] ρ) [])).pos ∧
      (M.leftOf (T.selWord readers hreaders ((T.outSelL readers hreaders couponOutL ρ (readCup lo letterCup u) ℓ
        (T.moveSel readers hreaders 1 (leftLift T.σ [] ρ) [])).drop u.length)
          (leftLift T.σ ((WordNode.dualWord u).map lo) ρ)) c).isSome := by
  have hlen : (T.word (u.map lo) (leftLift T.σ ((u ++ WordNode.dualWord u).map lo) ρ)).length = u.length := by
    rw [T.length_word, List.length_map]
  have hsv := T.letters_selWord readers hreaders _ (leftLift T.σ ((u ++ WordNode.dualWord u).map lo) ρ) ev
  have key := hCV (T.word (u.map lo) (leftLift T.σ ((u ++ WordNode.dualWord u).map lo) ρ)) _
    (T.word_turn lo hσ hdualL u _) _ hsv hl c
  have hlift : wordPerm T.σ (TSel.letters ((T.outSelL readers hreaders couponOutL ρ (readCup lo letterCup u) ℓ
      (T.moveSel readers hreaders 1 (leftLift T.σ [] ρ) [])).take u.length)) *
        leftLift T.σ ((u ++ WordNode.dualWord u).map lo) ρ = leftLift T.σ ((WordNode.dualWord u).map lo) ρ := by
    rw [TSel.letters_take, ev, List.map_append, List.take_left' (by simp), wordPerm_mul_leftLift_append]
  rw [T.posOf_selWord readers hreaders, hlen, T.selWord_drop readers hreaders, hlift] at key
  rw [W.readCupRowL_ne_zero_iff T readers hreaders hsize hA hT hR couponLetters lo letterCup hnat hut hcups u ρ ℓ hc
    ev hl c _ rfl]
  exact key

end WordLines

namespace WordLines

variable {M : MoritaLines R laws} (W : WordLines M)
  {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}

open RecordDatum in
/-- **The row of a read cup over the datum is the image of the unit line** (`readCupRowL_ne_zero_iff` at the trivial
lifts). -/
theorem readCupRow_ne_zero_iff (hsize : ∀ b, 0 < M.size b)
    (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
      (couponOut k g su).letters = R.signature.output k)
    (lo : Letter → Fin R.letters) (letterCup : ∀ a : Letter, OExpr R.signature [] [lo a, lo (dualLetter a)])
    (hF : ∀ a, SymPlGH.Record.Direct.Forced R laws (letterCup a))
    (cups : ∀ a, MapRep R.letterDim R.signatureMat (letterCup a) (cupRep 1))
    (u : Word) (ℓ : Expr.Labels R.Perms R.readerCount (readCup lo letterCup u))
    (hc : R.ConsistentNode laws (readCup lo letterCup u) ℓ)
    (ev : (outSel couponOut (readCup lo letterCup u) ℓ []).letters = (u ++ WordNode.dualWord u).map lo)
    (hl : ∀ s ∈ outSel couponOut (readCup lo letterCup u) ℓ [], M.isLine s.1) (c : Fin M.blocks)
    (w₀ : List (Fin R.letters)) (hw : (u ++ WordNode.dualWord u).map lo = w₀) :
    W.fullRowOf hsize (readCup lo letterCup u) ℓ 1 [] _ rfl ev c ≠ 0 ↔
      R.selAt laws w₀ (R.posOf (outSel couponOut (readCup lo letterCup u) ℓ [])) *ᵥ
        (fun p => M.unit c ⟨0, M.size_pos c⟩ ⟨0, M.size_pos c⟩ p.1 *
          cupRep (K := L.K) u.length (SymPlGH.Record.Direct.idxList R.letterDim w₀ p.2) []) ≠ 0 := by
  have hM : outSel couponOut (readCup lo letterCup u) ℓ [] = R.trivialLetters.outSelL R.readerCount
      trivialLetters_readerCount (fun _ => couponOut) () (readCup lo letterCup u) ℓ
        (R.trivialLetters.moveSel R.readerCount trivialLetters_readerCount 1 (leftLift R.trivialLetters.σ [] ())
          []) := by
    rw [moveSel_trivial, outSelL_trivial]
    rfl
  generalize hX : outSel couponOut (readCup lo letterCup u) ℓ [] = X at ev hl ⊢
  obtain rfl : X = _ := hX.symm.trans hM
  have hnat : ∀ a, ForcedBy (fun k => ∀ ρ, R.LiftNatural laws R.trivialLetters.dim R.trivialLetters.σ
      (R.trivialLetters.passage laws) R.signatureMat (fun _ => 1) ρ k) (letterCup a) := fun a =>
    forcedBy_mono (fun k hk _ => (R.naturalCoupon_iff_lift laws k).mp hk) _
      ((SymPlGH.Record.Direct.forced_iff_forcedBy laws _).mp (hF a))
  have key := W.readCupRowL_ne_zero_iff R.trivialLetters R.readerCount trivialLetters_readerCount
    (couponOutL := fun _ => couponOut) hsize (twistLaws_one R) (twistsLetters_trivial (R := R) laws)
    (twistsReaders_trivial (R := R)) (fun _ => couponLetters) lo letterCup hnat (fun a => untwisted_unit _ _) cups u
    () ℓ ((R.consistentNode_iff_lift laws _ ℓ).mp hc) ev (by rw [selWord_trivial]; exact hl) c w₀
    ((trivialLetters_word _ _).trans hw)
  rw [W.fullRowOfL_trivial] at key
  exact key

end WordLines

/-! ## The read caps of words at lifts -/

/-- The cap of a word is forced by `good` when the cap of every letter is. -/
theorem forcedBy_wordCap {n : ℕ} {S : CouponSignature n} {good : Fin S.coupons → Prop} (lo : Letter → Fin n)
    (letterCap : ∀ a : Letter, OExpr S [lo (dualLetter a), lo a] []) (hF : ∀ a, ForcedBy good (letterCap a)) :
    ∀ w : Word, ForcedBy good (wordCap lo letterCap w)
  | [] => trivial
  | a :: w => (SymPlGH.Record.Direct.forcedBy_castSource _ _).mpr
      ⟨⟨⟨trivial, hF a⟩, trivial⟩,
        (SymPlGH.Record.Direct.forcedBy_castSource _ _).mpr (forcedBy_wordCap lo letterCap hF w)⟩

/-- The cap of a word is untwisted when the cap of every letter is. -/
theorem untwisted_wordCap {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] (σ : Fin n → H) (lo : Letter → Fin n)
    (letterCap : ∀ a : Letter, OExpr S [lo (dualLetter a), lo a] []) (hU : ∀ a, Expr.Untwisted σ (letterCap a)) :
    ∀ w : Word, Expr.Untwisted σ (wordCap lo letterCap w)
  | [] => trivial
  | a :: w => by
      have hcast : ∀ {u u' : List (Fin n)} (h : u = u') (e : OExpr S u []), Expr.Untwisted σ e →
          Expr.Untwisted σ (castSource h e) := by
        intro u u' h e he
        subst h
        exact he
      exact hcast _ _ ⟨⟨⟨trivial, hU a⟩, trivial⟩, hcast _ _ (untwisted_wordCap σ lo letterCap hU w)⟩

namespace LiftedLetters

variable {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H) {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms} (readers : Fin n → ℕ)
  (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)

/-- **The genuine cap of a word at every lift is `1 ⊗` its value** (a tree of natural coupons, untwisted). -/
theorem unitL_wordCap (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (lo : Letter → Fin n)
    (letterCap : ∀ a : Letter, OExpr S [lo (dualLetter a), lo a] [])
    (hnat : ∀ a, ForcedBy (fun k => ∀ ρ, R.LiftNatural laws T.dim T.σ (T.passage laws) mat A ρ k) (letterCap a))
    (hut : ∀ a, Expr.Untwisted T.σ (letterCap a)) (ρ : H) (u : Word)
    (ℓ : Expr.Labels R.Perms readers (wordCap lo letterCap u))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (wordCap lo letterCap u) ℓ) :
    T.unitL laws mat A readers hreaders ρ (wordCap lo letterCap u) ℓ =
      (1 : Matrix R.Reg R.Reg L.K) ⊗ₖ Expr.value T.dim mat (wordCap lo letterCap u) := by
  rw [T.unitL_natural hA hT _ (forcedBy_wordCap lo letterCap hnat u) (untwisted_wordCap T.σ lo letterCap hut u) ρ ℓ,
    ite_eq_left (T.isOnes_of_forcedBy readers hA ρ _ (forcedBy_wordCap lo letterCap hnat u) ℓ hc)]

/-- **A selected word is fixed by the readers of its own slots**: two selected words with the same letters and the same
slots are equal. -/
theorem _root_.SymPlGH.Evaluation.Odd.Record.TSel.eq_of_pos {readers : Fin n → ℕ} :
    ∀ (tw tw' : TSel readers), tw.letters = tw'.letters → tw.pos = tw'.pos → tw = tw'
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => absurd h (by simp)
  | _ :: _, [], h, _ => absurd h (by simp)
  | ⟨a, i⟩ :: rest, ⟨a', i'⟩ :: rest', h, hp => by
      have ha : a = a' := (List.cons.inj h).1
      subst ha
      have hi : i = i' := Fin.ext (by simpa [TSel.pos] using congrFun hp 0)
      subst hi
      have hrest := eq_of_pos rest rest' (List.cons.inj h).2 (funext fun k => by
        simpa [TSel.pos] using congrFun hp (k + 1))
      rw [hrest]

/-- The slots of a layer of readers vanish past its word. -/
theorem readsPosL_of_le : ∀ (ls : List (Fin n)) (ℓ : Expr.Labels R.Perms readers (readsOn (S := S) ls)) (k : ℕ),
    ls.length ≤ k → readsPosL readers ls ℓ k = 0
  | [], _, _, _ => rfl
  | _ :: w, ℓ, k, hk => by
      obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp at hk; omega⟩
      exact readsPosL_of_le w ℓ.2.2 k (by simpa using hk)

/-- The position of a selection beyond its length is zero. -/
theorem _root_.SymPlGH.Evaluation.Odd.Record.TSel.pos_of_le {readers : Fin n → ℕ} (tw : TSel readers) (k : ℕ)
    (hk : tw.length ≤ k) : tw.pos k = 0 := by
  simp [TSel.pos, List.getElem?_eq_none hk]

/-- The output selected word of a layer of readers has the letters of the layer. -/
theorem letters_outSelL_readsOn (couponOutL : H → Fin S.coupons → R.Perms → TSel readers → TSel readers) :
    ∀ (ρ : H) (ls : List (Fin n)) (ℓ : Expr.Labels R.Perms readers (readsOn (S := S) ls)) (tw : TSel readers),
      tw.letters = ls → (T.outSelL readers hreaders couponOutL ρ (readsOn ls) ℓ tw).letters = ls
  | _, [], _, _, h => h
  | ρ, a :: w, ⟨_, ℓr, ℓw⟩, tw, h => by
      have hd : TSel.letters (tw.drop 1) = w := by rw [TSel.letters_drop, h]; rfl
      have ih := letters_outSelL_readsOn couponOutL ρ w ℓw (tw.drop 1) hd
      change a :: TSel.letters (T.outSelL readers hreaders couponOutL ρ (readsOn w) ℓw (tw.drop 1)) = a :: w
      rw [ih]

/-- **A layer of readers keeps its input exactly when its slots are those of the input.** -/
theorem outSelL_readsOn_eq_iff (couponOutL : H → Fin S.coupons → R.Perms → TSel readers → TSel readers) (ρ : H)
    (ls : List (Fin n)) (ℓ : Expr.Labels R.Perms readers (readsOn (S := S) ls)) (tw : TSel readers)
    (h : tw.letters = ls) :
    T.outSelL readers hreaders couponOutL ρ (readsOn ls) ℓ tw = tw ↔
      ∀ k < ls.length, readsPosL readers ls ℓ k = tw.pos k := by
  have hp := T.pos_outSelL_readsOn readers hreaders couponOutL ρ ls ℓ tw h
  have hlen : tw.length = ls.length := by rw [← h, TSel.letters, List.length_map]
  constructor
  · intro e k _
    rw [← hp, e]
  · intro hk
    refine TSel.eq_of_pos _ _ ?_ ?_
    · rw [h]
      exact T.letters_outSelL_readsOn readers hreaders couponOutL ρ ls ℓ tw h
    · rw [hp]
      funext k
      by_cases hk' : k < ls.length
      · exact hk k hk'
      · rw [readsPosL_of_le readers ls ℓ k (by omega), TSel.pos_of_le tw k (by omega)]

end LiftedLetters

namespace LiftedLetters

/-- At the trivial lifts the slots of a layer of readers are those of the datum. -/
theorem readsPosL_trivial : ∀ (ls : List (Fin R.letters))
    (ℓ : Expr.Labels R.Perms R.readerCount (readsOn (S := R.signature) ls)),
    readsPosL R.readerCount ls ℓ = SymPlGH.Record.Direct.readsPos ls ℓ
  | [], _ => rfl
  | _ :: w, ℓ => by
      funext k
      cases k with
      | zero => rfl
      | succ k => exact congrFun (readsPosL_trivial w ℓ.2.2) k

variable {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)

/-- **The typed cap turn of a word**: the reversed dual of the typed word followed by the typed word. -/
theorem word_capTurn (lo : Letter → Fin n) (hσ : ∀ x, T.σ (lo (dualLetter x)) * T.σ (lo x) = 1)
    (hdualL : ∀ (l : H) (x : Letter), T.lo (T.σ (lo x) * l) (lo (dualLetter x)) = R.dual (T.lo l (lo x)))
    (u : Word) (ρ : H) :
    T.word ((WordNode.dualWord u ++ u).map lo) (leftLift T.σ ((WordNode.dualWord u ++ u).map lo) ρ) =
      R.revDual (T.word (u.map lo) (leftLift T.σ (u.map lo) ρ)) ++ T.word (u.map lo) (leftLift T.σ (u.map lo) ρ) := by
  have h1 : wordPerm T.σ ((WordNode.dualWord u).map lo) * wordPerm T.σ (u.map lo) = 1 := T.wordPerm_dualWord lo hσ u
  have h2 := wordPerm_mul_leftLift_append T.σ ((WordNode.dualWord u).map lo) (u.map lo) ρ
  have hL : leftLift T.σ ((WordNode.dualWord u).map lo ++ u.map lo) ρ =
      wordPerm T.σ (u.map lo) * leftLift T.σ (u.map lo) ρ := by
    rw [← h2, ← mul_assoc, mul_eq_one_comm.mp h1, one_mul]
  rw [List.map_append, T.word_append, h2, hL, T.word_dualWord lo hσ hdualL]

end LiftedLetters

namespace WordLines

variable {M : MoritaLines R laws} (W : WordLines M)

/-- **The genuine cap of a datum word applied to the lines of a selected word of its cap turn**, at the first indices
of the two blocks. -/
def capVec (m : ℕ) (w₀ : List (Fin R.letters)) (sv : SelWord R) (e : sv.letters = w₀) (b c : Fin M.blocks) :
    R.Reg → L.K :=
  fun r => ∑ y : WordIdx R.letterDim w₀, capRep (K := L.K) m [] (SymPlGH.Record.Direct.idxList R.letterDim w₀ y) *
    W.castLine sv e b c ⟨0, M.size_pos b⟩ ⟨0, M.size_pos c⟩ (r, y)

/-- **The genuine cap of a word of the datum read at its input, at a column** (U5d over the datum): the genuine cap of
the cap turn `Wᵛ W` applied to the line of a selected word at its left block is nonzero exactly when the slots are
diagonal and the second half has a left block at the column. -/
def CapVecRows (Wd : List (Fin R.letters)) : Prop :=
  ∀ (w₀ : List (Fin R.letters)), w₀ = R.revDual Wd ++ Wd → ∀ (sv : SelWord R) (e : sv.letters = w₀),
    (∀ s ∈ sv, M.isLine s.1) → ∀ c : Fin M.blocks,
    (∃ b, M.leftOf sv c = some b ∧ W.capVec Wd.length w₀ sv e b c ≠ 0) ↔
      TurnDiag Wd.length (R.posOf sv) ∧ (M.leftOf (sv.drop Wd.length) c).isSome

variable {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  (readers : Fin n → ℕ) (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms}
  {couponOutL : H → Fin S.coupons → R.Perms → TSel readers → TSel readers}

open Classical in
/-- **The readers at other slots kill a line at a lift**; at its own slots they fix it. -/
theorem selAtL_mulVec_castLineL (tw : TSel readers) (l : H) {u : List (Fin n)} (e : tw.letters = u)
    (b c : Fin M.blocks) (j : Fin (M.size b)) (k : Fin (M.size c)) (p : ℕ → ℕ) :
    T.selAtL laws u l p *ᵥ W.castLineL T readers hreaders tw l e b c j k =
      if R.Agree (T.word u l) p tw.pos then W.castLineL T readers hreaders tw l e b c j k else 0 := by
  have h := W.castLineL_sel T readers hreaders tw l e b c j k
  by_cases hA : R.Agree (T.word u l) p tw.pos
  · simp only [hA, ↓reduceIte]
    have hs : T.selAtL laws u l p = T.selAtL laws u l tw.pos := by
      change (R.selAt laws (T.word u l) p).submatrix _ _ = (R.selAt laws (T.word u l) tw.pos).submatrix _ _
      rw [RecordDatum.selAt_congr laws _ hA]
    rw [hs, h]
  · simp only [hA, ↓reduceIte]
    have hz : T.selAtL laws u l p * T.selAtL laws u l tw.pos = 0 := by
      change (R.selAt laws (T.word u l) p).submatrix ((Equiv.refl R.Reg).prodCongr (T.wordEquiv u l).symm)
          ((Equiv.refl R.Reg).prodCongr (T.wordEquiv u l).symm) *
        (R.selAt laws (T.word u l) tw.pos).submatrix ((Equiv.refl R.Reg).prodCongr (T.wordEquiv u l).symm)
          ((Equiv.refl R.Reg).prodCongr (T.wordEquiv u l).symm) = 0
      rw [Matrix.submatrix_mul_equiv, RecordDatum.selAt_mul]
      simp only [hA, ↓reduceIte]
      ext x y
      rfl
    rw [← h, Matrix.mulVec_mulVec, hz, Matrix.zero_mulVec]

/-- A function on `X × Unit` is nonzero exactly when its restriction to `X` is. -/
theorem ne_zero_iff_unit {X : Type} (f : X × Unit → L.K) : f ≠ 0 ↔ (fun x => f (x, ())) ≠ 0 := by
  constructor
  · intro h h0
    apply h
    funext ⟨x, u⟩
    exact congrFun h0 x
  · intro h h0
    apply h
    funext x
    exact congrFun h0 (x, ())

/-- **The genuine cap at a lift on a line, in the typed view**: the cap pairing of the typed input word applied to the
datum line of the selected word. -/
theorem capImage_apply (lo : Letter → Fin n) (letterCap : ∀ a : Letter, OExpr S [lo (dualLetter a), lo a] [])
    (hcaps : ∀ a, MapRep T.dim mat (letterCap a) (capRep 1)) (u : Word) (tw : TSel readers) (l : H)
    (e : tw.letters = (WordNode.dualWord u ++ u).map lo) (b c : Fin M.blocks) (r : R.Reg) :
    (((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ Expr.value T.dim mat (wordCap lo letterCap u)) *ᵥ
        W.castLineL T readers hreaders tw l e b c ⟨0, M.size_pos b⟩ ⟨0, M.size_pos c⟩) (r, ()) =
      W.capVec u.length _ (T.selWord readers hreaders tw l) (T.letters_selWord readers hreaders tw l e) b c r := by
  have hcapv : ∀ y x, Expr.value T.dim mat (wordCap lo letterCap u) y x =
      capRep u.length (SymPlGH.Record.Direct.idxList T.dim [] y) (SymPlGH.Record.Direct.idxList T.dim _ x) :=
    SymPlGH.Record.Direct.mapRep_wordCap hcaps u
  unfold capVec
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [← (T.wordEquiv _ l).sum_comp]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [hcapv, T.idxList_wordEquiv ((WordNode.dualWord u ++ u).map lo) l y]
  unfold castLineL
  simp only [Equiv.symm_apply_apply]
  rfl

/-- The cap vector is unchanged by replacing the word and the selected word by equal ones. -/
theorem capVec_congr₂ (m : ℕ) {w₀ w₀' : List (Fin R.letters)} (hw : w₀ = w₀') {sv sv' : SelWord R} (hs : sv = sv')
    (e : sv.letters = w₀) (e' : sv'.letters = w₀') (b c : Fin M.blocks) :
    W.capVec m w₀ sv e b c = W.capVec m w₀' sv' e' b c := by
  subst hw hs
  rfl

open Classical in
/-- **The row of a read cap at lifts is the genuine cap on the input line** (Sections 12 and 14: for a cap the two
inputs are read and then the cap is applied): at a column it is nonzero exactly when the readers read the slots of the
input selected word and, at a left block of the input word, the genuine cap of the typed input word does not kill the
line of its selected word. -/
theorem readCapRowL_ne_zero_iff (hsize : ∀ b, 0 < M.size b) (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hR : TwistsReaders A T readers hreaders)
    (couponLetters : ∀ ρ k g (tu : TSel readers), tu.letters = S.input k →
      (couponOutL ρ k g tu).letters = S.output k)
    (lo : Letter → Fin n) (letterCap : ∀ a : Letter, OExpr S [lo (dualLetter a), lo a] [])
    (hnat : ∀ a, ForcedBy (fun k => ∀ ρ, R.LiftNatural laws T.dim T.σ (T.passage laws) mat A ρ k) (letterCap a))
    (hut : ∀ a, Expr.Untwisted T.σ (letterCap a)) (hcaps : ∀ a, MapRep T.dim mat (letterCap a) (capRep 1))
    (u : Word) (ρ : H) (ℓ : Expr.Labels R.Perms readers (readCap lo letterCap u))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (readCap lo letterCap u) ℓ)
    (tu : TSel readers) (eu : tu.letters = (WordNode.dualWord u ++ u).map lo)
    (ev : (T.outSelL readers hreaders couponOutL ρ (readCap lo letterCap u) ℓ
      (T.moveSel readers hreaders 1 (leftLift T.σ ((WordNode.dualWord u ++ u).map lo) ρ) tu)).letters = [])
    (c : Fin M.blocks) :
    W.fullRowOfL T readers hreaders mat A hsize ρ (readCap lo letterCap u) ℓ 1 1 tu _ eu ev c ≠ 0 ↔
      R.Agree (T.word ((WordNode.dualWord u ++ u).map lo) (leftLift T.σ ((WordNode.dualWord u ++ u).map lo) ρ))
          (LiftedLetters.readsPosL readers _ ℓ.2.1) tu.pos ∧
        ∃ b, M.leftOf (T.selWord readers hreaders tu (leftLift T.σ ((WordNode.dualWord u ++ u).map lo) ρ)) c = some b ∧
          W.capVec u.length _ (T.selWord readers hreaders tu (leftLift T.σ ((WordNode.dualWord u ++ u).map lo) ρ))
            (T.letters_selWord readers hreaders tu _ eu) b c ≠ 0 := by
  have hks : T.KeepsSelL readers hreaders couponOutL laws mat A act (readCap lo letterCap u) :=
    T.keepsSelL_comp couponLetters hA
      (fun ρ' ℓ' tw htw hc' => T.selAllL_reads couponLetters hA hT hR ρ' _ (isReads_readsOn _) ℓ' hc' tw htw tw.pos)
      (fun ρ' ℓ' tw htw hc' => by
        unfold LiftedLetters.SelMapL
        rw [T.selAtL_nil, Matrix.one_mul])
  have hout : T.outSelL readers hreaders couponOutL ρ (readCap lo letterCap u) ℓ
      (T.moveSel readers hreaders 1 (leftLift T.σ ((WordNode.dualWord u ++ u).map lo) ρ) tu) = [] :=
    List.map_eq_nil_iff.mp ev
  have hl : ∀ x ∈ T.selWord readers hreaders (T.outSelL readers hreaders couponOutL ρ (readCap lo letterCap u) ℓ
      (T.moveSel readers hreaders 1 (leftLift T.σ ((WordNode.dualWord u ++ u).map lo) ρ) tu)) (leftLift T.σ [] ρ),
        M.isLine x.1 := by
    rw [hout]
    intro x hx
    exact absurd hx List.not_mem_nil
  have himg : ∀ b, T.unitL laws mat A readers hreaders ρ (readCap lo letterCap u) ℓ *ᵥ
      W.castLineL T readers hreaders tu (leftLift T.σ ((WordNode.dualWord u ++ u).map lo) ρ) eu b c
        ⟨0, M.size_pos b⟩ ⟨0, hsize c⟩ =
      if R.Agree (T.word ((WordNode.dualWord u ++ u).map lo) (leftLift T.σ ((WordNode.dualWord u ++ u).map lo) ρ))
          (LiftedLetters.readsPosL readers _ ℓ.2.1) tu.pos then
        ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ Expr.value T.dim mat (wordCap lo letterCap u)) *ᵥ
          W.castLineL T readers hreaders tu (leftLift T.σ ((WordNode.dualWord u ++ u).map lo) ρ) eu b c
            ⟨0, M.size_pos b⟩ ⟨0, hsize c⟩
      else 0 := by
    intro b
    have hcomp := T.unitL_comp (hreaders := hreaders) hA ρ (readsOn _) (wordCap lo letterCap u) ℓ hc
    rw [show T.unitL laws mat A readers hreaders ρ (readCap lo letterCap u) ℓ = _ from hcomp,
      ← Matrix.mulVec_mulVec, T.unitL_readsOn readers hreaders hA hT ρ _ ℓ.2.1 hc.1,
      T.unitL_wordCap readers hreaders hA hT lo letterCap hnat hut ρ u ℓ.2.2 hc.2.1,
      W.selAtL_mulVec_castLineL T readers hreaders]
    split_ifs <;> simp
  have hvec : ∀ b, ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ Expr.value T.dim mat (wordCap lo letterCap u)) *ᵥ
      W.castLineL T readers hreaders tu (leftLift T.σ ((WordNode.dualWord u ++ u).map lo) ρ) eu b c
        ⟨0, M.size_pos b⟩ ⟨0, hsize c⟩ ≠ 0 ↔
      W.capVec u.length _ (T.selWord readers hreaders tu (leftLift T.σ ((WordNode.dualWord u ++ u).map lo) ρ))
        (T.letters_selWord readers hreaders tu _ eu) b c ≠ 0 := by
    intro b
    rw [ne_zero_iff_unit]
    have e : (fun r => (((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ Expr.value T.dim mat (wordCap lo letterCap u)) *ᵥ
        W.castLineL T readers hreaders tu (leftLift T.σ ((WordNode.dualWord u ++ u).map lo) ρ) eu b c
          ⟨0, M.size_pos b⟩ ⟨0, hsize c⟩) (r, ())) =
        W.capVec u.length _ (T.selWord readers hreaders tu (leftLift T.σ ((WordNode.dualWord u ++ u).map lo) ρ))
          (T.letters_selWord readers hreaders tu _ eu) b c :=
      funext fun r => W.capImage_apply T readers hreaders lo letterCap hcaps u tu _ eu b c r
    rw [e]
  rw [W.fullRowOfL_ne_zero_iff T readers hreaders hsize hA hT hR ρ _ ℓ hc hks 1 1 tu eu ev hl c]
  simp only [laws.slotAction_one, hA.one, mul_one, Matrix.one_kronecker_one, Matrix.one_mulVec]
  constructor
  · rintro ⟨b, hb, hne⟩
    rw [himg b] at hne
    by_cases hAg : R.Agree (T.word ((WordNode.dualWord u ++ u).map lo)
        (leftLift T.σ ((WordNode.dualWord u ++ u).map lo) ρ)) (LiftedLetters.readsPosL readers _ ℓ.2.1) tu.pos
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hAg)] at hne
      exact ⟨hAg, b, hb, (hvec b).mp hne⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hAg)] at hne
      exact absurd rfl hne
  · rintro ⟨hAg, b, hb, hne⟩
    refine ⟨b, hb, ?_⟩
    rw [himg b, ite_eq_left_of_eq_true _ _ (eq_true hAg)]
    exact (hvec b).mpr hne

/-- **The row of a read cap at lifts** (Lemma 14.36, U5d at lifts): over a datum whose read caps
have the rows of the cap
turn, the full row at a column of the genuine cap of a word read at its input is nonzero exactly when the readers read
the slots of the input selected word, these are diagonal, and its second half has a left block at the column. -/
theorem capRows_of_capVecRows (hsize : ∀ b, 0 < M.size b) (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hR : TwistsReaders A T readers hreaders)
    (couponLetters : ∀ ρ k g (tu : TSel readers), tu.letters = S.input k →
      (couponOutL ρ k g tu).letters = S.output k)
    (lo : Letter → Fin n) (letterCap : ∀ a : Letter, OExpr S [lo (dualLetter a), lo a] [])
    (hnat : ∀ a, ForcedBy (fun k => ∀ ρ, R.LiftNatural laws T.dim T.σ (T.passage laws) mat A ρ k) (letterCap a))
    (hut : ∀ a, Expr.Untwisted T.σ (letterCap a)) (hcaps : ∀ a, MapRep T.dim mat (letterCap a) (capRep 1))
    (hσ : ∀ x, T.σ (lo (dualLetter x)) * T.σ (lo x) = 1)
    (hdualL : ∀ (l : H) (x : Letter), T.lo (T.σ (lo x) * l) (lo (dualLetter x)) = R.dual (T.lo l (lo x)))
    (hCV : ∀ Wd, W.CapVecRows Wd) (u : Word) (ρ : H) (ℓ : Expr.Labels R.Perms readers (readCap lo letterCap u))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (readCap lo letterCap u) ℓ)
    (tu : TSel readers) (eu : tu.letters = (WordNode.dualWord u ++ u).map lo)
    (ev : (T.outSelL readers hreaders couponOutL ρ (readCap lo letterCap u) ℓ
      (T.moveSel readers hreaders 1 (leftLift T.σ ((WordNode.dualWord u ++ u).map lo) ρ) tu)).letters = [])
    (hl : ∀ x ∈ T.selWord readers hreaders tu (leftLift T.σ ((WordNode.dualWord u ++ u).map lo) ρ * 1), M.isLine x.1)
    (c : Fin M.blocks) :
    W.fullRowOfL T readers hreaders mat A hsize ρ (readCap lo letterCap u) ℓ 1 1 tu _ eu ev c ≠ 0 ↔
      T.outSelL readers hreaders couponOutL ρ (readsOn ((WordNode.dualWord u ++ u).map lo)) ℓ.2.1 tu = tu ∧
      TurnDiag u.length tu.pos ∧
      (M.leftOf (T.selWord readers hreaders (tu.drop u.length) (leftLift T.σ (u.map lo) ρ)) c).isSome := by
  rw [W.readCapRowL_ne_zero_iff T readers hreaders hsize hA hT hR couponLetters lo letterCap hnat hut hcaps u ρ ℓ hc tu
    eu ev c]
  have hlen : (T.word (u.map lo) (leftLift T.σ (u.map lo) ρ)).length = u.length := by
    rw [T.length_word, List.length_map]
  have hl' : ∀ s ∈ T.selWord readers hreaders tu (leftLift T.σ ((WordNode.dualWord u ++ u).map lo) ρ),
      M.isLine s.1 := by
    simpa only [mul_one] using hl
  have hlift : wordPerm T.σ (TSel.letters (tu.take u.length)) *
      leftLift T.σ ((WordNode.dualWord u ++ u).map lo) ρ = leftLift T.σ (u.map lo) ρ := by
    rw [TSel.letters_take, eu, List.map_append,
      List.take_left' (by simp [SymPlGH.Record.Direct.length_dualWord]), wordPerm_mul_leftLift_append]
  have key := hCV (T.word (u.map lo) (leftLift T.σ (u.map lo) ρ)) _ (T.word_capTurn lo hσ hdualL u ρ)
    (T.selWord readers hreaders tu (leftLift T.σ ((WordNode.dualWord u ++ u).map lo) ρ))
    (T.letters_selWord readers hreaders tu _ eu) hl' c
  rw [hlen, T.posOf_selWord readers hreaders, T.selWord_drop readers hreaders, hlift] at key
  rw [key, T.outSelL_readsOn_eq_iff readers hreaders couponOutL ρ _ ℓ.2.1 tu eu]
  unfold RecordDatum.Agree
  rw [T.length_word]

end WordLines

namespace WordLines

variable {M : MoritaLines R laws} (W : WordLines M)
  {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}

open RecordDatum in
/-- **The row of a read cap over the datum is the genuine cap on the input line** (`readCapRowL_ne_zero_iff` at the
trivial lifts). -/
theorem readCapRow_ne_zero_iff (hsize : ∀ b, 0 < M.size b)
    (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
      (couponOut k g su).letters = R.signature.output k)
    (lo : Letter → Fin R.letters) (letterCap : ∀ a : Letter, OExpr R.signature [lo (dualLetter a), lo a] [])
    (hF : ∀ a, SymPlGH.Record.Direct.Forced R laws (letterCap a))
    (caps : ∀ a, MapRep R.letterDim R.signatureMat (letterCap a) (capRep 1))
    (u : Word) (ℓ : Expr.Labels R.Perms R.readerCount (readCap lo letterCap u))
    (hc : R.ConsistentNode laws (readCap lo letterCap u) ℓ) (su : SelWord R)
    (eu : su.letters = (WordNode.dualWord u ++ u).map lo)
    (ev : (outSel couponOut (readCap lo letterCap u) ℓ (SelWord.move 1 su)).letters = []) (c : Fin M.blocks) :
    W.fullRowOf hsize (readCap lo letterCap u) ℓ 1 su _ eu ev c ≠ 0 ↔
      R.Agree ((WordNode.dualWord u ++ u).map lo) (SymPlGH.Record.Direct.readsPos _ ℓ.2.1) (R.posOf su) ∧
        ∃ b, M.leftOf su c = some b ∧ W.capVec u.length _ su eu b c ≠ 0 := by
  have hM : outSel couponOut (readCap lo letterCap u) ℓ (SelWord.move 1 su) = R.trivialLetters.outSelL R.readerCount
      trivialLetters_readerCount (fun _ => couponOut) () (readCap lo letterCap u) ℓ
        (R.trivialLetters.moveSel R.readerCount trivialLetters_readerCount 1
          (leftLift R.trivialLetters.σ ((WordNode.dualWord u ++ u).map lo) ()) su) := by
    rw [moveSel_trivial, outSelL_trivial]
  generalize hX : outSel couponOut (readCap lo letterCap u) ℓ (SelWord.move 1 su) = X at ev ⊢
  obtain rfl : X = _ := hX.symm.trans hM
  have hnat : ∀ a, ForcedBy (fun k => ∀ ρ, R.LiftNatural laws R.trivialLetters.dim R.trivialLetters.σ
      (R.trivialLetters.passage laws) R.signatureMat (fun _ => 1) ρ k) (letterCap a) := fun a =>
    forcedBy_mono (fun k hk _ => (R.naturalCoupon_iff_lift laws k).mp hk) _
      ((SymPlGH.Record.Direct.forced_iff_forcedBy laws _).mp (hF a))
  have key := W.readCapRowL_ne_zero_iff R.trivialLetters R.readerCount trivialLetters_readerCount
    (couponOutL := fun _ => couponOut) hsize (twistLaws_one R) (twistsLetters_trivial (R := R) laws)
    (twistsReaders_trivial (R := R)) (fun _ => couponLetters) lo letterCap hnat (fun a => untwisted_unit _ _) caps u
    () ℓ ((R.consistentNode_iff_lift laws _ ℓ).mp hc) su eu ev c
  rw [W.fullRowOfL_trivial] at key
  refine key.trans (and_congr ?_ (exists_congr fun b => and_congr ?_ ?_))
  · rw [trivialLetters_word, LiftedLetters.readsPosL_trivial]
    exact Iff.rfl
  · rw [selWord_trivial]
  · rw [W.capVec_congr₂ u.length (trivialLetters_word _ _) (selWord_trivial su ()) _ eu]

end WordLines

end SymPlGH.Evaluation.Odd.Record
