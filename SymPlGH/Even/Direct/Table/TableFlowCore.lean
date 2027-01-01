module

public import SymPlGH.Even.Direct.Table.TableFlowTransport
public import SymPlGH.Even.Direct.EntryLinks
public import SymPlGH.Even.Direct.RailPassSel
public import SymPlGH.Evaluation.Odd.Record.Even.EvenReadTurnDiag
public import SymPlGH.Evaluation.Odd.Record.RowsSkip

@[expose] public section

attribute [local simp] Function.swap

/-!
# The table rule at the coupons of the island cores and at COPY

Lemmas 14.34 and 14.37 (the coupons
of the enlarged island recipe), Theorem 14.1 (COPY of a physical strand), Lemma 14.23 with Lemma 13.23 (the
diagonal law of the
genuine cups).

* A consistent labelling reads any selected word of the reader letters of an expression
  (`exists_labels_of_readLetters`).
* A table all of whose target letters are summed satisfies the table rule with an explicit oracle value at which
  its entry is compatible (`tableFlow_summed`): its carried positions bear the letters of its target, and away
  from the summed letters these agree with every selected word of those letters. The enlarged COPY's unit and
  split, as well as a chart's closure, read no slot and take the empty value; COPY reads its legs, and it is
  compatible at the first slots because its unit states and duplications carry positions and output the first
  slots (`exprCompat_copyReadFold`).
* The read cup of a letter does not vanish on the diagonal (`selAt_cup_diag_ne_zero`,
  `unitOf_letterCupRead_ne_zero`): off the diagonal the transported readers of `b bᵛ` kill the genuine cup, summed over
  the second slot they are the reader `Θ_i` of `b`, and `Θ_i` does not vanish, the slot permutations carrying it to
  every reader of its sort (`reader_ne_zero`).
* Hence the leaf of the left rail is compatible where the four slots of every letter read the position of the letter
  at the input (`exprCompat_leftPass`, `exprCompat_leafFold_diag`), and a leaf satisfies the table rule with the
  decorated words of its target segments read at its slots (`leafTableVal`, `tableFlow_leaf`).

Through a reading of the members (`MemberReading`), every port read from its lift, the rule at a table onto summed
letters holds for the value read by the reader of the table (`tableFlowR_summed`), and the rule at a leaf holds when
the reader reads the four slots of every letter of the target at the lift of the letter in the source and its dual at
the lift after it (`MemberReading.leafRead`, `tableFlowR_leaf`; the dual of a lifted letter is the lifted dual at the
lift after it). At one datum, with one lift, these are the rules above.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker Matrix

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

section Summed

variable {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}
  (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
    (couponOut k g su).letters = R.signature.output k)
  {X : CompressedExpansion R.signature} {ws : WordProgram} {P : DecoProgram} {D : DecoReading R}
  {segs : ℕ → List (ℕ × Bool × Bool × ℕ)}
  {letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d)

variable {R₀ : RecordDatum L} {rd : MemberReading R₀ R} {PW : ℕ → DecoWord} {lw : ℕ × Bool → rd.Lift}

end Summed

/-! ## Labellings reading given slots -/

section Labels

/-- **A consistent labelling reads any selected word of the reader letters of an expression** (Lemma 14.34): the unit
at every node and the slot of the selected word at every reader, in the order of the reader slots. -/
theorem exists_labels_of_readLetters : ∀ {u v : List (Fin R.letters)} (e : OExpr R.signature u v) (z : SelWord R),
    SelWord.letters z = Expr.readLetters e →
      ∃ ℓ, R.ConsistentNode laws e ℓ ∧ R.topLabel e ℓ = 1 ∧ readVals e ℓ = z.map fun x => x.2.val
  | _, _, .coupon _, z, hz => by
      have : z = [] := List.map_eq_nil_iff.mp hz
      subst this
      exact ⟨1, fun _ => rfl, rfl, rfl⟩
  | _, _, .id _, z, hz => by
      have : z = [] := List.map_eq_nil_iff.mp hz
      subst this
      exact ⟨1, rfl, rfl, rfl⟩
  | _, _, .read a, z, hz => by
      match z, hz with
      | [], hz => exact absurd hz (by simp [SelWord.letters, Expr.readLetters])
      | [⟨a', i⟩], hz =>
          have ha : a' = a := by simpa [SelWord.letters, Expr.readLetters] using hz
          subst ha
          exact ⟨(1, i), rfl, rfl, rfl⟩
      | _ :: _ :: _, hz => exact absurd hz (by simp [SelWord.letters, Expr.readLetters])
  | _, _, .comp f g, z, hz => by
      have hl : SelWord.letters (z.take (Expr.readLetters f).length) = Expr.readLetters f := by
        rw [SelWord.letters_take, hz]
        simp [Expr.readLetters]
      have hr : SelWord.letters (z.drop (Expr.readLetters f).length) = Expr.readLetters g := by
        rw [SelWord.letters_drop, hz]
        simp [Expr.readLetters]
      obtain ⟨ℓf, hcf, htf, hvf⟩ := exists_labels_of_readLetters f _ hl
      obtain ⟨ℓg, hcg, htg, hvg⟩ := exists_labels_of_readLetters g _ hr
      refine ⟨(1, ℓf, ℓg), ⟨hcf, hcg, by rw [htf, htg, mul_one]⟩, rfl, ?_⟩
      change readVals f ℓf ++ readVals g ℓg = _
      rw [hvf, hvg, ← List.map_append, List.take_append_drop]
  | _, _, .tensor f g, z, hz => by
      have hl : SelWord.letters (z.take (Expr.readLetters f).length) = Expr.readLetters f := by
        rw [SelWord.letters_take, hz]
        simp [Expr.readLetters]
      have hr : SelWord.letters (z.drop (Expr.readLetters f).length) = Expr.readLetters g := by
        rw [SelWord.letters_drop, hz]
        simp [Expr.readLetters]
      obtain ⟨ℓf, hcf, htf, hvf⟩ := exists_labels_of_readLetters f _ hl
      obtain ⟨ℓg, hcg, htg, hvg⟩ := exists_labels_of_readLetters g _ hr
      refine ⟨(1, ℓf, ℓg), ⟨hcf, hcg, by rw [htf, htg, mul_one]⟩, rfl, ?_⟩
      change readVals f ℓf ++ readVals g ℓg = _
      rw [hvf, hvg, ← List.map_append, List.take_append_drop]

/-- The reader letters of an expression, one at each of its reader slots. -/
theorem length_readLetters : ∀ {u v : List (Fin R.letters)} (e : OExpr R.signature u v),
    (Expr.readLetters e).length = (readSlots e).length
  | _, _, .coupon _ => rfl
  | _, _, .id _ => rfl
  | _, _, .read _ => rfl
  | _, _, .comp f g => by
      simp only [Expr.readLetters, readSlots, List.length_append, List.length_map, length_readLetters f,
        length_readLetters g]
  | _, _, .tensor f g => by
      simp only [Expr.readLetters, readSlots, List.length_append, List.length_map, length_readLetters f,
        length_readLetters g]

end Labels

/-! ## COPY -/

section Copy

variable {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}
  {carries : Fin R.signature.coupons → Bool}

/-- A reader layer is not the reader layer of a read gate. -/
theorem not_isGateReads_readsOn : ∀ ls : List (Fin R.letters),
    ¬ Expr.IsGateReads (readsOn (S := R.signature) ls)
  | [] => fun h => h
  | [_] => fun h => h
  | _ :: _ :: _ => fun h => h

variable (P : Fin R.letters → Prop) (one : ∀ a, P a → Fin R.signature.coupons)
  (oneIn : ∀ a ha, R.signature.input (one a ha) = []) (oneOut : ∀ a ha, R.signature.output (one a ha) = [a])
  (dup : ∀ a b, P a → P b → Fin R.signature.coupons)
  (dupIn : ∀ a b ha hb, R.signature.input (dup a b ha hb) = [a])
  (dupOut : ∀ a b ha hb, R.signature.output (dup a b ha hb) = [a, b])

end Copy

/-! ## The read cup of a letter on the diagonal -/

section CupDiag

/-- **The slot permutations act transitively on the readers of a letter**: the legs of the readers are a bijection
onto the tuples of slots of the distinct sorts of the legs, so swapping, at every sort of a leg, the slots of two
readers carries the first reader to the second. -/
theorem exists_readerAct_eq (b : Fin R.letters) (i j : Fin (R.readerCount b)) :
    ∃ g : R.Perms, R.readerAct g b i = j := by
  classical
  let S := R.readerSys b
  let g : R.Perms := fun s =>
    if h : ∃ t : Fin S.w.length, S.w.get t = s then
      (finCongr (congrArg R.slots h.choose_spec)).permCongr (Equiv.swap (S.legs i h.choose) (S.legs j h.choose))
    else 1
  refine ⟨g, S.legs_injective (funext fun t => ?_)⟩
  rw [S.legs_act]
  have h : ∃ t' : Fin S.w.length, S.w.get t' = S.w.get t := ⟨t, rfl⟩
  have ht : h.choose = t := (S.w_nodup.get_inj_iff).mp h.choose_spec
  show (if h' : ∃ t' : Fin S.w.length, S.w.get t' = S.w.get t then
      (finCongr (congrArg R.slots h'.choose_spec)).permCongr (Equiv.swap (S.legs i h'.choose) (S.legs j h'.choose))
    else 1) (S.legs i t) = S.legs j t
  rw [dite_eq_left h]
  generalize h.choose_spec = e
  revert e
  rw [ht]
  intro e
  simp [Equiv.permCongr_apply]

variable (laws)

include laws in
/-- **The readers of a letter do not vanish** (Lemma 13.27): the slot permutations carry the reader of one slot to the
reader of every other slot of its sort, and the readers sum to the identity, which does not vanish when the regular
summand and the coordinates of the letter are not empty. -/
theorem reader_ne_zero (hreg : 0 < R.rdim) {b : Fin R.letters} (hdim : 0 < R.letterDim b)
    (i : Fin (R.readerCount b)) : R.reader b i ≠ 0 := by
  intro h0
  have hall : ∀ j, R.reader b j = 0 := by
    intro j
    obtain ⟨g, hg⟩ := exists_readerAct_eq (R := R) b i j
    have h := laws.reader_slotAction b i g
    rw [h0, Matrix.mul_zero, hg] at h
    have hu : (R.slotAction g ⊗ₖ (1 : Matrix (Fin (R.letterDim b)) (Fin (R.letterDim b)) L.K)) *
        (R.adj (R.slotAction g) ⊗ₖ (1 : Matrix (Fin (R.letterDim b)) (Fin (R.letterDim b)) L.K)) = 1 := by
      rw [← Matrix.mul_kronecker_mul, laws.slotAction_unitary, Matrix.mul_one, Matrix.one_kronecker_one]
    calc R.reader b j
        = R.reader b j * ((R.slotAction g ⊗ₖ (1 : Matrix (Fin (R.letterDim b)) (Fin (R.letterDim b)) L.K)) *
            (R.adj (R.slotAction g) ⊗ₖ (1 : Matrix (Fin (R.letterDim b)) (Fin (R.letterDim b)) L.K))) := by
          rw [hu, Matrix.mul_one]
      _ = (R.reader b j * (R.slotAction g ⊗ₖ (1 : Matrix (Fin (R.letterDim b)) (Fin (R.letterDim b)) L.K))) *
            (R.adj (R.slotAction g) ⊗ₖ (1 : Matrix (Fin (R.letterDim b)) (Fin (R.letterDim b)) L.K)) := by
          rw [Matrix.mul_assoc]
      _ = 0 := by rw [← h, Matrix.zero_mul]
  have hs := laws.reader_sum b
  simp only [hall, Finset.sum_const_zero] at hs
  have h1 := congrFun (congrFun hs (⟨0, hreg⟩, ⟨0, hdim⟩)) (⟨0, hreg⟩, ⟨0, hdim⟩)
  simp at h1

/-- **The transported readers of a cup word at one slot of the second letter, summed**, are the reader of the first
letter: the readers of the second letter sum to the identity, which the passage keeps. -/
theorem sum_selAt_pair (b c : Fin R.letters) (i : ℕ) :
    ∑ j ∈ Finset.range (R.readerCount c), R.selAt laws [b, c] (fun k => if k = 0 then i else j) =
      firstOn (R.readerAt b i) (WordIdx R.letterDim [c]) := by
  simp only [selAt_pair, Nat.one_ne_zero, ↓reduceIte, ← Finset.mul_sum]
  rw [← passOn_sum, ← firstOn_sum, Finset.sum_range (fun j => R.readerAt c j), sum_readerAt laws c,
    firstOn_one' (R := R) Unit, passOn_one, Matrix.mul_one]

variable (genuine : CupsGenuine R)

include genuine in
/-- **A matrix on the first letter of a cup word, applied to the genuine cup**, read at the coordinate `w` of the dual
letter: the matrix at the coordinate of `w` in the first letter. -/
theorem firstOn_mul_cup_apply {b : Fin R.letters} (hdd : R.letterDim (R.dual b) = R.letterDim b)
    (Θ : Matrix (R.Reg × Fin (R.letterDim b)) (R.Reg × Fin (R.letterDim b)) L.K) (r r' : R.Reg)
    (y : Fin (R.letterDim b)) (w : Fin (R.letterDim (R.dual b))) :
    (firstOn Θ (WordIdx R.letterDim [R.dual b]) *
      ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ (Matrix.of fun p q => R.cup b p q))) (r, (y, (w, ()))) (r', ()) =
      Θ (r, y) (r', Fin.cast hdd w) := by
  have hg : ∀ (x : Fin (R.letterDim b)) (z : Fin (R.letterDim (R.dual b))),
      R.cup b (x, (z, ())) () = if x.val = z.val then 1 else 0 := genuine b
  rw [Matrix.mul_apply, Finset.sum_eq_single (r', (Fin.cast hdd w, (w, ())))]
  · simp [firstOn, Matrix.kroneckerMap_apply, hg]
  · rintro ⟨r₁, y₁, w₁, ⟨⟩⟩ _ hx
    simp only [firstOn, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, hg]
    by_cases hw : w₁ = w
    · subst hw
      by_cases hr : r₁ = r'
      · subst hr
        have hy : y₁.val ≠ w₁.val := fun e => hx (by simp [Fin.ext_iff, e])
        simp [hy]
      · simp [hr]
    · have : ¬ ((w, ()) : Fin (R.letterDim (R.dual b)) × Unit) = (w₁, ()) := fun e => hw (by
        simp only [Prod.mk.injEq, and_true] at e; exact e.symm)
      simp [this]
  · simp

variable (cupDiagR : ∀ (b : Fin R.letters) (i j : ℕ), i ≠ j →
    R.selAt laws [b, R.dual b] (fun k => if k = 0 then i else j) *
      ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ (Matrix.of fun p q => R.cup b p q)) = 0)

include genuine cupDiagR in
/-- **The read cup of a letter does not vanish on the diagonal** (Lemmas 13.23 and 14.23): off the diagonal the
transported
readers of `b bᵛ` kill the genuine cup, and summed over the second slot they are the reader `Θ_i` of `b`; so on the
diagonal they act on the cup as `Θ_i`, which does not vanish, and the genuine cup is the identity pairing. -/
theorem selAt_cup_diag_ne_zero (hreg : 0 < R.rdim) {b : Fin R.letters} (hdim : 0 < R.letterDim b)
    (hdd : R.letterDim (R.dual b) = R.letterDim b) (hcount : R.readerCount (R.dual b) = R.readerCount b)
    {i : ℕ} (hi : i < R.readerCount b) :
    R.selAt laws [b, R.dual b] (fun k => if k = 0 then i else i) *
      ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ (Matrix.of fun p q => R.cup b p q)) ≠ 0 := by
  have hdiag : R.selAt laws [b, R.dual b] (fun k => if k = 0 then i else i) *
      ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ (Matrix.of fun p q => R.cup b p q)) =
      firstOn (R.readerAt b i) (WordIdx R.letterDim [R.dual b]) *
        ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ (Matrix.of fun p q => R.cup b p q)) := by
    rw [← sum_selAt_pair laws b (R.dual b) i, Matrix.sum_mul,
      Finset.sum_eq_single i (fun j _ hj => cupDiagR b i j (Ne.symm hj))
        (fun h => absurd (Finset.mem_range.mpr (hcount ▸ hi)) h)]
  rw [hdiag]
  have hΘ : R.readerAt b i = R.reader b ⟨i, hi⟩ := by simp [RecordDatum.readerAt, hi]
  rw [hΘ]
  intro h0
  apply reader_ne_zero laws hreg hdim ⟨i, hi⟩
  refine Matrix.ext fun p q => ?_
  obtain ⟨r, y⟩ := p
  obtain ⟨r', y'⟩ := q
  have h := congrFun (congrFun h0 (r, (y, (Fin.cast hdd.symm y', ())))) (r', ())
  rw [firstOn_mul_cup_apply genuine hdd] at h
  simpa using h

end CupDiag

/-! ## The leaf on the diagonal -/

section Converse

variable {laws : R.Laws} {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}
  {carries : Fin R.signature.coupons → Bool} {u v w : List (Fin R.letters)}

/-- **A composite that is not a read block is compatible when its factors are.** -/
theorem exprCompat_comp_of {f : OExpr R.signature u v} {g : OExpr R.signature v w}
    {ℓ : Expr.Labels R.Perms R.readerCount (SymPlGH.Evaluation.Odd.Record.Expr.comp f g)} {σ : SelWord R}
    (h₁ : ¬ (Expr.occHead carries f = true ∧ Expr.IsReads g)) (h₂ : ¬ (Expr.IsReads f ∧ Expr.IsCoupon g))
    (h₃ : ¬ (readSlots f = [] ∧ Expr.IsGateReads g)) (hf : ExprCompat laws couponOut carries f ℓ.2.1 σ)
    (hg : ExprCompat laws couponOut carries g ℓ.2.2 (outSel couponOut f ℓ.2.1 σ)) :
    ExprCompat laws couponOut carries (SymPlGH.Evaluation.Odd.Record.Expr.comp f g) ℓ σ := by
  simp only [ExprCompat, h₁, h₂, h₃, ↓reduceIte]
  split_ifs
  exact ⟨hf, hg⟩

/-- **An occurrence read at its output is compatible where it does not vanish.** -/
theorem exprCompat_occ_of {f : OExpr R.signature u v} {g : OExpr R.signature v w}
    {ℓ : Expr.Labels R.Perms R.readerCount (SymPlGH.Evaluation.Odd.Record.Expr.comp f g)} {σ : SelWord R}
    (h₁ : Expr.occHead carries f = true ∧ Expr.IsReads g)
    (h : R.unitOf laws (SymPlGH.Evaluation.Odd.Record.Expr.comp f g) ℓ * R.selAt laws u (R.posOf σ) ≠ 0) :
    ExprCompat laws couponOut carries (SymPlGH.Evaluation.Odd.Record.Expr.comp f g) ℓ σ := by
  simp only [ExprCompat, h₁, and_self, ↓reduceIte]
  exact h

/-- **A coupon read at its input is compatible when its readers read the input on the diagonal.** -/
theorem exprCompat_cap_of {f : OExpr R.signature u v} {g : OExpr R.signature v w}
    {ℓ : Expr.Labels R.Perms R.readerCount (SymPlGH.Evaluation.Odd.Record.Expr.comp f g)} {σ : SelWord R}
    (h₁ : ¬ (Expr.occHead carries f = true ∧ Expr.IsReads g)) (h₂ : Expr.IsReads f ∧ Expr.IsCoupon g)
    (h : ReadCapDiag f ℓ.2.1 σ) :
    ExprCompat laws couponOut carries (SymPlGH.Evaluation.Odd.Record.Expr.comp f g) ℓ σ := by
  simp only [ExprCompat, h₁, h₂, and_self, ↓reduceIte]
  exact h

end Converse

section LeafDiag

variable {lo : Letter → Fin R.letters} {A : ℕ}
  {rot : ∀ z : Letter, OExpr R.signature [lo z, lo (A, true)] [lo (A, true), lo z]}
  {cupC : ∀ b : Letter, OExpr R.signature [] [lo b, lo (dualLetter b)]}
  {capC : ∀ b : Letter, OExpr R.signature [lo (dualLetter b), lo b] []} {laws : R.Laws}
  {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}
  {carries : Fin R.signature.coupons → Bool}

variable (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
    (couponOut k g su).letters = R.signature.output k)
  (hcup_r : ∀ b, readSlots (cupC b) = [])
  (hcupPos : ∀ b (ℓ : Expr.Labels R.Perms R.readerCount (letterReadCup lo cupC b)),
    R.ConsistentNode laws (letterReadCup lo cupC b) ℓ →
    (readVals (letterReadCup lo cupC b) ℓ).getD 0 0 = (readVals (letterReadCup lo cupC b) ℓ).getD 1 0 →
    R.unitOf laws (letterReadCup lo cupC b) ℓ * R.selAt laws [] (R.posOf []) ≠ 0)
  (hrotE : ∀ z ℓ σ, ExprCompat laws couponOut carries (rot z) ℓ σ) (hrotF : ∀ z, Forced R laws (rot z))
  (hpass : ∀ z, PassLaw laws couponOut (rot z)) (hcapC : ∀ b, Expr.IsCoupon (capC b))
  (hcapR : ∀ b, readSlots (capC b) = [])

end LeafDiag

/-! ## The leaf of the left rail -/

section Leaf

variable {P : DecoProgram} {D : DecoReading R}

/-- The decorated letter of a segment of one letter. -/
def segDecoLetter (P : DecoProgram) (s : ℕ × Bool × Bool × ℕ) : DecoLetter := (decoWordAt P s.1 s.2.1).headD default

/-- The decorated word of a one-letter segment is its segment letter. -/
theorem decoWordAt_segDecoLetter {s : ℕ × Bool × Bool × ℕ} (h : P.len s.1 = 1) :
    decoWordAt P s.1 s.2.1 = [segDecoLetter P s] := by
  obtain ⟨t, ht⟩ := exists_decoWordAt_single (P := P) h
  simp [segDecoLetter, ht]

/-- The dual of a segment of one letter reads the dual letter. -/
theorem segDecoLetter_dual {s : ℕ × Bool × Bool × ℕ} (h : P.len s.1 = 1) :
    segDecoLetter P (s.1, !s.2.1, !s.2.2.1, s.2.2.2) = DecoLetter.dual (segDecoLetter P s) := by
  have h1 := decoWordAt_segDecoLetter (P := P) h
  obtain ⟨i, b, c, r⟩ := s
  cases b
  · have h1' : (P.word i).reverse.map DecoLetter.dual = [segDecoLetter P (i, false, c, r)] := h1
    obtain ⟨x, hx⟩ : ∃ x, P.word i = [x] := by
      have hlen := congrArg List.length h1'
      simp only [List.length_map, List.length_reverse, List.length_singleton] at hlen
      exact List.length_eq_one_iff.mp hlen
    rw [hx] at h1'
    simp only [List.reverse_singleton, List.map_singleton, List.cons.injEq, and_true] at h1'
    show (decoWordAt P i true).headD default = DecoLetter.dual (segDecoLetter P (i, false, c, r))
    rw [← h1', DecoLetter.dual_dual]
    simp [decoWordAt, hx]
  · have h1' : P.word i = [segDecoLetter P (i, true, c, r)] := h1
    show (decoWordAt P i false).headD default = DecoLetter.dual (segDecoLetter P (i, true, c, r))
    simp [decoWordAt, h1']

/-- The segment word of one-letter segments has one letter per segment. -/
theorem length_segDecoWord_of_single : ∀ {l : List (ℕ × Bool × Bool × ℕ)}, (∀ s ∈ l, P.len s.1 = 1) →
    (segDecoWord P l).length = l.length
  | [], _ => rfl
  | s :: l, h => by
      rw [segDecoWord_cons, List.length_append, length_decoWordAt, h s (by simp),
        length_segDecoWord_of_single (fun s' hs' => h s' (List.mem_cons_of_mem s hs'))]
      simp [Nat.add_comm]

/-- **The segments read by the slots of a leaf**: every segment of its target read by the four slots of its passage,
in the order of the letters of its read cup and its read cap: the segment, its dual twice, the segment. -/
def leafSegs (l : List (ℕ × Bool × Bool × ℕ)) : List (ℕ × Bool × Bool × ℕ) :=
  l.flatMap fun s => [s] ++ dualSegs [s] ++ dualSegs [s] ++ [s]

/-- The members of the slots of a leaf: the member of every segment of its target at its four slots. -/
def leafMems {G : Type} (ms : List G) : List G := ms.flatMap fun m => [m, m, m, m]

/-- **The oracle value of a leaf** (Lemmas 14.34 and 14.37): the decorated words of the segments of its target,
each read
by the four slots of its passage under its member. -/
def leafTableVal {G : Type} (l : List (ℕ × Bool × Bool × ℕ)) (ms : List G) : DecoSel R G :=
  segSel (leafSegs l) (leafMems ms)

/-- There are four leaf segments per segment. -/
theorem length_leafSegs (l : List (ℕ × Bool × Bool × ℕ)) : (leafSegs l).length = 4 * l.length := by
  induction l with
  | nil => rfl
  | cons s l ih =>
      simp only [leafSegs, List.flatMap_cons, List.length_append] at ih ⊢
      rw [ih]
      simp [dualSegs]
      ring

/-- There are four leaf members per member. -/
theorem length_leafMems {G : Type} (ms : List G) : (leafMems ms).length = 4 * ms.length := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
      simp only [leafMems, List.flatMap_cons, List.length_append] at ih ⊢
      rw [ih]
      simp
      ring

variable (hD : ∀ g t, ((D.selOf g (DecoLetter.dual t)).2 : ℕ) = (D.selOf g t).2)

end Leaf

/-! ## The leaf through a reading of the members -/

section LeafReading

/-- In a flattening of lists of length four, the entry at `4 * j + i` with `i < 4` is entry `i` of
    list `j`. -/
theorem getElem?_flatten_four {α : Type} : ∀ (L : List (List α)), (∀ x ∈ L, x.length = 4) → ∀ (j i : ℕ), i < 4 →
    L.flatten[4 * j + i]? = (L[j]?).bind (·[i]?)
  | [], _, _, _, _ => by simp
  | x :: L, h, 0, i, hi => by
      have hx : x.length = 4 := h x List.mem_cons_self
      simp only [List.flatten_cons, Nat.mul_zero, Nat.zero_add, List.getElem?_cons_zero, Option.bind_some]
      rw [List.getElem?_append_left (by omega)]
  | x :: L, h, j + 1, i, hi => by
      have hx : x.length = 4 := h x List.mem_cons_self
      simp only [List.flatten_cons, List.getElem?_cons_succ]
      rw [List.getElem?_append_right (by omega), hx, show 4 * (j + 1) + i - 4 = 4 * j + i by omega]
      exact getElem?_flatten_four L (fun y hy => h y (List.mem_cons_of_mem x hy)) j i hi

variable {R₀ : RecordDatum L} (rd : MemberReading R₀ R)

namespace MemberReading

/-- **The slots of a leaf at the lifts of its letters** (273: the dual of a lifted letter is
the lifted dual at the lift after it): for the segment `j`, of one letter, its decorated letter at the lift `lam j`
under its member, its dual at the lift after the letter twice, and the letter at `lam j` again. -/
def leafRead (P : DecoProgram) (lam : ℕ → rd.Lift) (l : List (ℕ × Bool × Bool × ℕ)) (ms : List rd.M) : SelWord R :=
  ((l.zip ms).mapIdx fun j sm =>
    [rd.sel (lam j) sm.2 (segDecoLetter P sm.1),
      rd.sel (rd.step (lam j) (rd.lo (segDecoLetter P sm.1).1)) sm.2 (DecoLetter.dual (segDecoLetter P sm.1)),
      rd.sel (rd.step (lam j) (rd.lo (segDecoLetter P sm.1).1)) sm.2 (DecoLetter.dual (segDecoLetter P sm.1)),
      rd.sel (lam j) sm.2 (segDecoLetter P sm.1)]).flatten

/-- The leaf read of segments headed by `s`, in closed form. -/
theorem leafRead_cons (P : DecoProgram) (lam : ℕ → rd.Lift) (s : ℕ × Bool × Bool × ℕ)
    (l : List (ℕ × Bool × Bool × ℕ)) (m : rd.M) (ms : List rd.M) :
    rd.leafRead P lam (s :: l) (m :: ms) =
      [rd.sel (lam 0) m (segDecoLetter P s),
        rd.sel (rd.step (lam 0) (rd.lo (segDecoLetter P s).1)) m (DecoLetter.dual (segDecoLetter P s)),
        rd.sel (rd.step (lam 0) (rd.lo (segDecoLetter P s).1)) m (DecoLetter.dual (segDecoLetter P s)),
        rd.sel (lam 0) m (segDecoLetter P s)] ++ rd.leafRead P (fun j => lam (j + 1)) l ms := by
  simp only [leafRead, List.zip_cons_cons, List.mapIdx_cons, List.flatten_cons]

/-- **The four slots of a letter of a leaf read the slot of the letter at its lift** (the dual law). -/
theorem posOf_leafRead (hDL : rd.DualLaw) (P : DecoProgram) (lam : ℕ → rd.Lift) (l : List (ℕ × Bool × Bool × ℕ))
    (ms : List rd.M) (hl : l.length = ms.length) {j i : ℕ} (hj : j < l.length) (hi : i < 4) :
    R.posOf (rd.leafRead P lam l ms) (4 * j + i) =
      ((rd.sel (lam j) (ms.getD j 1) (segDecoLetter P (l.getD j default))).2 : ℕ) := by
  have hjm : j < ms.length := hl ▸ hj
  have hz : j < (l.zip ms).length := by rw [List.length_zip, ← hl, Nat.min_self]; exact hj
  rw [RecordDatum.posOf, leafRead, getElem?_flatten_four _ (fun x hx => by
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
    simp) j i hi, List.getElem?_mapIdx, List.getElem?_eq_getElem hz]
  simp only [Option.map_some, Option.bind_some, List.getElem_zip]
  rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hjm]
  interval_cases i
  · rfl
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.getD_some]
    exact hDL _ _ _
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.getD_some]
    exact hDL _ _ _
  · rfl


/-- **The selected word of segments of one letter read from a lift**: the letter `j` is the decorated letter of the
segment `j` under its member, at the lift after the letters before it. -/
theorem getElem?_den_segSel_of_single (P : DecoProgram) (ev : AccTerm → rd.M) :
    ∀ (l0 : rd.Lift) (L : List (ℕ × Bool × Bool × ℕ)) (ms : List AccTerm), (∀ s ∈ L, P.len s.1 = 1) →
      L.length = ms.length → ∀ j < L.length,
        (rd.den P l0 ((segSel (R := R₀) L ms).map ev))[j]? =
          some (rd.sel (rd.after l0 (((segDecoWord P (L.take j)).map Prod.fst).map rd.lo)) (ev (ms.getD j .one))
            (segDecoLetter P (L.getD j default)))
  | _, [], _, _, _, j, hj => absurd hj (Nat.not_lt_zero _)
  | _, _ :: _, [], _, h, _, _ => by simp at h
  | l0, s :: L, m :: ms, h1, hl, j, hj => by
      have hs1 : P.len s.1 = 1 := h1 s List.mem_cons_self
      rw [rd.den_segSel_cons P l0 s L m ms ev, decoWordAt_segDecoLetter hs1]
      cases j with
      | zero =>
          simp [readWord, segDecoWord, after]
      | succ j =>
          rw [List.getElem?_append_right (by simp [readWord]),
            show j + 1 - (rd.readWord l0 (ev m) [segDecoLetter P s]).length = j by simp [readWord],
            getElem?_den_segSel_of_single P ev _ L ms (fun s' hs' => h1 s' (List.mem_cons_of_mem s hs'))
              (by simpa using hl) j (by simpa using hj)]
          simp [segDecoWord, decoWordAt_segDecoLetter hs1, after]

/-- The position at a letter of the selected word of segments of one letter read from a lift. -/
theorem posOf_den_segSel_of_single (P : DecoProgram) (ev : AccTerm → rd.M) (l0 : rd.Lift)
    (L : List (ℕ × Bool × Bool × ℕ)) (ms : List AccTerm) (h1 : ∀ s ∈ L, P.len s.1 = 1) (hl : L.length = ms.length)
    {j : ℕ} (hj : j < L.length) :
    R.posOf (rd.den P l0 ((segSel (R := R₀) L ms).map ev)) j =
      ((rd.sel (rd.after l0 (((segDecoWord P (L.take j)).map Prod.fst).map rd.lo)) (ev (ms.getD j .one))
        (segDecoLetter P (L.getD j default))).2 : ℕ) := by
  rw [RecordDatum.posOf, rd.getElem?_den_segSel_of_single P ev l0 L ms h1 hl j hj]
  rfl

end MemberReading

end LeafReading

section LeafRuleReading

variable {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}
  (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
    (couponOut k g su).letters = R.signature.output k)
  {X : CompressedExpansion R.signature} {ws : WordProgram} {P : DecoProgram}
  {segs : ℕ → List (ℕ × Bool × Bool × ℕ)}
  {letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d)
  {R₀ : RecordDatum L} {rd : MemberReading R₀ R} {PW : ℕ → DecoWord} {lw : ℕ × Bool → rd.Lift}

end LeafRuleReading

section LeafDeco

variable {P : DecoProgram}

end LeafDeco

section LeafRule

variable {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}
  (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
    (couponOut k g su).letters = R.signature.output k)
  {X : CompressedExpansion R.signature} {ws : WordProgram} {P : DecoProgram} {D : DecoReading R}
  {segs : ℕ → List (ℕ × Bool × Bool × ℕ)}
  {letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d)
  (hD : ∀ g t, ((D.selOf g (DecoLetter.dual t)).2 : ℕ) = (D.selOf g t).2)

end LeafRule

end SymPlGH.Record.Direct
