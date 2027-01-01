module

public import SymPlGH.Evaluation.Odd.Record.PermittedLoop
public import SymPlGH.Evaluation.Odd.Record.ExteriorSorts
public import SymPlGH.Evaluation.Odd.Record.LoopTransportForms
public import SymPlGH.Evaluation.Odd.Record.ReaderPrincipal

/-!
# The slots of a sort read at a lift are the support of a native test

Lemma 12.7 (the variables at ports and in the tests have their global sorts; when two pairs are
connected by selected old letters a closed test is transported by enclosing it in their nested loops with the specified
selections; the exterior variables keep their sorts and positions through the loops), Lemma 15.17 (a slot operation
of the frame keeps the positions of every code), read in the labelled frame of
Lemmas 13.25 and 13.27.

The test of the reader slots of a letter `a`: the selected loop of `a` around the constant test (the empty closed
expression), enclosed in the unselected loops of a word `W` (`LoopCaps.readTestE`). Its reader reads the typed letter
`T.lo l a` with `l = leftLift [a] (leftLift W 1)`. At the reader slot `i` its record is the sum over the blocks `c` of
the nonnegative weights of the loops of `W` times the weights of the lines of the reader `i` ending at `c`, a
nonnegative real, positive when the reader `i` has a line ending at every block. The legs of a reader are the global
numbers of its slots on the legs of the reader word (`RecordCodeLegs.ofSlots`), so when the record is zero or a scaled
member of a closed family, the slots of the sort of every leg are preserved by every operation preserving the supports
of the members; for a letter reading its principal slots, the slots of the sort of the letter.

* `ofSlots_reader_block`, `preserves_sortSlotsRel_of_test`: **the slots of the sort of every leg of a reader
  coordinate are preserved** when every reader occurs there at a nonzero labelling of a test whose record is zero or a
  scaled member; `preserves_sortSlotsRel_of_test_principal`: the sort of the letter, for a letter reading its
  principal slots;
* `LiftedLetters.liftKinds_couponCast`, `LoopCaps.liftKinds_loop1U`, `LoopCaps.liftKinds_loop1S`,
  `LoopCaps.liftKinds_loopU`: the kinds of the labels of the loops;
* `LoopCaps.readTestE`, `LoopCaps.readTestCoord`, `LoopCaps.liftKinds_readTest`, `LoopCaps.codeTuple_readTest`: the
  test, the coordinate of its reader slot, the kind and the code there;
* `LoopCaps.readTest_ne_zero`: **the record of the test is nonzero at every reader slot with a line ending at every
  block**;
* `LoopCaps.readSlots_preserved`: **the slots of the sort read by `a` at the lift `l` are preserved**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker ComplexOrder

/-! ## The slots of the sort of a reader coordinate -/

section Legs

open SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {q d : ℕ} (hq : R.slotWidth ≤ q)
  (code : R.Perms ↪ Fin d)

/-- The legs of a reader coordinate on the slot legs are the legs of the reader word of its letter. -/
theorem ofSlots_legWidth_of (laws : R.Laws) {σ : LabShape R.letters} {x : Fin R.letters}
    (hσ : σ = LabShape.reader x) : (RecordCodeLegs.ofSlots R hq laws).legWidth σ = (R.readerSys x).w.length := by
  subst hσ
  rfl

/-- **The block of a reader on the slot legs is the global number of its slot at every leg** of the reader word. -/
theorem ofSlots_reader_block {σ : LabShape R.letters} {x : Fin R.letters} (hσ : σ = LabShape.reader x) (v : Fin d)
    (b : Fin ((RecordCodeLegs.ofSlots R hq laws).legWidth σ) → Fin q)
    (h : (RecordCodeLegs.ofSlots R hq laws).atomBlock code σ v = some b) :
    ∃ hv : v.val < R.readerCount x, ∀ t : Fin (R.readerSys x).w.length,
      b (Fin.cast (ofSlots_legWidth_of hq laws hσ).symm t) =
        Fin.castLE hq (R.globalSlot ⟨(R.readerSys x).w.get t, (R.readerSys x).legs ⟨v.val, hv⟩ t⟩) := by
  subst hσ
  by_cases hv : v.val < R.readerCount x
  · refine ⟨hv, fun t => ?_⟩
    simp only [RecordCodeLegs.atomBlock, hv, ↓reduceDIte] at h
    rw [← Option.some.inj h]
    rfl
  · simp [RecordCodeLegs.atomBlock, hv] at h

/-- **The slots of the sort of a leg of a reader coordinate read off the support of a test** (Lemma 12.7: the
exterior variables keep their sorts and positions through the loops): when the block record of a closed expression
is zero or a scaled member of a closed family, a coordinate has the kind of a reader of the letter `x`, and every
reader of `x` occurs there at a nonzero labelling, the slots of the sort of every leg `t` of the reader word of `x` are
preserved by every operation preserving the supports of the members (the projection of the support onto the leg `t` of
the coordinate), when `x` has a reader or that sort has no slot. -/
theorem preserves_sortSlotsRel_of_test {fam : ClosedRecordFamily (L.toMatrixValuePresentation q)}
    {op : Fin q → Fin q → Fin q → Fin q}
    (hfam : ∀ m (F : (Fin m → Fin q) → L.K), F ∈ fam.functions m → PreservesRelation op (fun a => F a ≠ 0))
    {n : ℕ} {S : CouponSignature n} {readers : Fin n → ℕ} (hr : ∀ a, readers a ≤ d) (E : Expr S [] [])
    {σ : LabShape R.letters}
    (C : (RecordCodeLegs.ofSlots R hq laws).LegCoding code σ (Expr.Labels R.Perms readers E) (Expr.arity E))
    (hcodes : C.codes = Expr.codeTuple code hr E) (F : Expr.Labels R.Perms readers E → L.K)
    (hmem : blockRecord (fun j => (RecordCodeLegs.ofSlots R hq laws).legWidth (C.kind j))
        (fun j => (RecordCodeLegs.ofSlots R hq laws).atomBlock code (C.kind j)) (Expr.tupleRecord code F) = 0 ∨
      blockRecord (fun j => (RecordCodeLegs.ofSlots R hq laws).legWidth (C.kind j))
        (fun j => (RecordCodeLegs.ofSlots R hq laws).atomBlock code (C.kind j)) (Expr.tupleRecord code F) ∈
          fam.scaled.functions (∑ j, (RecordCodeLegs.ofSlots R hq laws).legWidth (C.kind j)))
    (j₀ : Fin (Expr.arity E)) (x : Fin R.letters) (hkind : C.kind j₀ = LabShape.reader x)
    (hsup : ∀ i : Fin (R.readerCount x), ∃ ℓ : Expr.Labels R.Perms readers E,
      (Expr.codeTuple code hr E ℓ j₀).val = i.val ∧ F ℓ ≠ 0)
    (t : Fin (R.readerSys x).w.length) (hn : 0 < R.readerCount x ∨ R.slots ((R.readerSys x).w.get t) = 0) :
    PreservesRelation op (SortSlotsRel R hq ((R.readerSys x).w.get t)) := by
  classical
  have hw := ofSlots_legWidth_of hq laws hkind
  let emb : Fin 1 → Fin (∑ j, (RecordCodeLegs.ofSlots R hq laws).legWidth (C.kind j)) :=
    fun _ => finSigmaFinEquiv ⟨j₀, Fin.cast hw.symm t⟩
  have hpres := (preserves_support_of_member fam hfam hmem).project emb
  have inj : ∀ j a a' y, (RecordCodeLegs.ofSlots R hq laws).atomBlock code (C.kind j) a = some y →
      (RecordCodeLegs.ofSlots R hq laws).atomBlock code (C.kind j) a' = some y → a = a' :=
    fun j => (RecordCodeLegs.ofSlots R hq laws).atomBlock_injective code (C.kind j)
  -- the leg `t` of a decoded tuple at the coordinate is the global number of the slot of its code at `t`
  have hblock : ∀ (ℓ : Expr.Labels R.Perms readers E)
      (y : Fin (∑ j, (RecordCodeLegs.ofSlots R hq laws).legWidth (C.kind j)) → Fin q),
      Decodes (fun j => (RecordCodeLegs.ofSlots R hq laws).legWidth (C.kind j))
        (fun j => (RecordCodeLegs.ofSlots R hq laws).atomBlock code (C.kind j)) (Expr.codeTuple code hr E ℓ) y →
      ∃ hv : (Expr.codeTuple code hr E ℓ j₀).val < R.readerCount x,
        y ∘ emb = ![Fin.castLE hq (R.globalSlot ⟨(R.readerSys x).w.get t,
          (R.readerSys x).legs ⟨(Expr.codeTuple code hr E ℓ j₀).val, hv⟩ t⟩)] := by
    intro ℓ y hd
    obtain ⟨hv, hb⟩ := ofSlots_reader_block hq code hkind _ _ (hd j₀)
    refine ⟨hv, funext fun p => ?_⟩
    rw [Fin.fin_one_eq_zero p]
    show blocksOf _ y j₀ (Fin.cast hw.symm t) = _
    exact hb t
  have hrel : (fun u => ∃ y, blockRecord (fun j => (RecordCodeLegs.ofSlots R hq laws).legWidth (C.kind j))
      (fun j => (RecordCodeLegs.ofSlots R hq laws).atomBlock code (C.kind j)) (Expr.tupleRecord code F) y ≠ 0 ∧
        u = y ∘ emb) = SortSlotsRel R hq ((R.readerSys x).w.get t) := by
    funext u
    apply propext
    constructor
    · rintro ⟨y, hy, rfl⟩
      unfold blockRecord at hy
      split_ifs at hy with hd
      · rw [Expr.tupleRecord_eq_sum code hr E F] at hy
        obtain ⟨ℓ, hℓ, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hℓ
        have hd' := Classical.choose_spec hd
        rw [← hℓ] at hd'
        obtain ⟨hv, he⟩ := hblock ℓ y hd'
        exact ⟨_, he⟩
      · exact absurd rfl hy
    · rintro ⟨l, rfl⟩
      obtain ⟨i, hil⟩ := (R.readerSys x).exists_legs_eq t hn l
      obtain ⟨ℓ, hi, hne⟩ := hsup i
      obtain ⟨hv, he⟩ := hblock ℓ (C.legTuple ℓ) (hcodes ▸ C.decodes_legTuple ℓ)
      refine ⟨C.legTuple ℓ, ?_, ?_⟩
      · rw [RecordCodeLegs.LegCoding.legTuple, blockRecord_expand inj, hcodes, Expr.tupleRecord_eq_sum code hr E F]
        have hs : Finset.univ.filter (fun ℓ' => Expr.codeTuple code hr E ℓ' = Expr.codeTuple code hr E ℓ) = {ℓ} := by
          ext ℓ'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h => Expr.codeTuple_injective code hr E h, fun h => h ▸ rfl⟩
        rw [hs, Finset.sum_singleton]
        exact hne
      · rw [he]
        have hii : (⟨(Expr.codeTuple code hr E ℓ j₀).val, hv⟩ : Fin (R.readerCount x)) = i := Fin.ext hi
        rw [hii, hil]
  rw [← hrel]
  exact hpres

/-- **The slots of the sort of a reader coordinate read off the support of a test**, for a letter reading its
principal slots: the leg of the principal slot has the sort of the letter (`preserves_sortSlotsRel_of_test` at that
leg). -/
theorem preserves_sortSlotsRel_of_test_principal {fam : ClosedRecordFamily (L.toMatrixValuePresentation q)}
    {op : Fin q → Fin q → Fin q → Fin q}
    (hfam : ∀ m (F : (Fin m → Fin q) → L.K), F ∈ fam.functions m → PreservesRelation op (fun a => F a ≠ 0))
    {n : ℕ} {S : CouponSignature n} {readers : Fin n → ℕ} (hr : ∀ a, readers a ≤ d) (E : Expr S [] [])
    {σ : LabShape R.letters}
    (C : (RecordCodeLegs.ofSlots R hq laws).LegCoding code σ (Expr.Labels R.Perms readers E) (Expr.arity E))
    (hcodes : C.codes = Expr.codeTuple code hr E) (F : Expr.Labels R.Perms readers E → L.K)
    (hmem : blockRecord (fun j => (RecordCodeLegs.ofSlots R hq laws).legWidth (C.kind j))
        (fun j => (RecordCodeLegs.ofSlots R hq laws).atomBlock code (C.kind j)) (Expr.tupleRecord code F) = 0 ∨
      blockRecord (fun j => (RecordCodeLegs.ofSlots R hq laws).legWidth (C.kind j))
        (fun j => (RecordCodeLegs.ofSlots R hq laws).atomBlock code (C.kind j)) (Expr.tupleRecord code F) ∈
          fam.scaled.functions (∑ j, (RecordCodeLegs.ofSlots R hq laws).legWidth (C.kind j)))
    (j₀ : Fin (Expr.arity E)) (x : Fin R.letters) (hkind : C.kind j₀ = LabShape.reader x)
    (hsup : ∀ i : Fin (R.readerCount x), ∃ ℓ : Expr.Labels R.Perms readers E,
      (Expr.codeTuple code hr E ℓ j₀).val = i.val ∧ F ℓ ≠ 0) (hP : (R.readerSys x).OnPrincipal) :
    PreservesRelation op (SortSlotsRel R hq (R.letterSort x)) := by
  obtain ⟨t, ht, -⟩ := hP.leg
  have hn : 0 < R.readerCount x ∨ R.slots ((R.readerSys x).w.get t) = 0 := by
    rw [ht]
    rcases Nat.eq_zero_or_pos (R.slots (R.letterSort x)) with h0 | h0
    · exact Or.inr h0
    · exact Or.inl (hP.pos_n h0)
  have h := preserves_sortSlotsRel_of_test hq code hfam hr E C hcodes F hmem j₀ x hkind hsup t hn
  rwa [ht] at h

end Legs

/-! ## The kinds of the labels of the loops -/

namespace LiftedLetters

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  {S : CouponSignature n}

/-- A cast coupon has the kind of a slot permutation. -/
theorem liftKinds_couponCast (ρ : H) (k : Fin S.coupons) {u v : List (Fin n)} (hu : S.input k = u)
    (hv : S.output k = v) : T.liftKinds ρ (Expr.couponCast k hu hv) = [LabShape.perm] := by
  subst hu hv
  rfl

end LiftedLetters

namespace LoopCaps

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} (K : LoopCaps R laws T S mat A)

/-- The kinds of the loop of an unselected letter: those of the inner expression at the left lift of the letter
between six and two slot permutations. -/
theorem liftKinds_loop1U (ρ : H) (a : Fin n) (D : Expr S [] []) :
    T.liftKinds ρ (K.loop1U a D) =
      List.replicate 6 LabShape.perm ++ T.liftKinds (leftLift T.σ [a] ρ) D ++ List.replicate 2 LabShape.perm := by
  unfold loop1U cupE capE
  simp only [LiftedLetters.liftKinds, LiftedLetters.liftKinds_couponCast, List.nil_append]
  simp [List.replicate_succ]

/-- The kinds of the loop of a selected letter: those of the inner expression at the left lift of the letter, then the
reader slot of the typed letter at that lift. -/
theorem liftKinds_loop1S (ρ : H) (a : Fin n) (D : Expr S [] []) :
    T.liftKinds ρ (K.loop1S a D) = List.replicate 6 LabShape.perm ++ T.liftKinds (leftLift T.σ [a] ρ) D ++
      [LabShape.perm, LabShape.reader (T.lo (leftLift T.σ [a] ρ) a), LabShape.perm] := by
  unfold loop1S cupE capE
  simp only [LiftedLetters.liftKinds, LiftedLetters.liftKinds_couponCast, List.nil_append]
  simp [List.replicate_succ]

/-- **The kinds of the nested unselected loops**: those of the inner expression at the left lift of the word. -/
theorem liftKinds_loopU : ∀ (W : List (Fin n)) (ρ : H) (D : Expr S [] []),
    T.liftKinds ρ (K.loopU W D) = List.replicate (6 * W.length) LabShape.perm ++
      T.liftKinds (leftLift T.σ W ρ) D ++ List.replicate (2 * W.length) LabShape.perm
  | [], ρ, D => by simp [loopU]
  | a :: W, ρ, D => by
      change T.liftKinds ρ (K.loopU W (K.loop1U a D)) = _
      rw [liftKinds_loopU W, K.liftKinds_loop1U, ← leftLift_append, List.singleton_append, List.length_cons,
        show 6 * (W.length + 1) = 6 * W.length + 6 by ring, show 2 * (W.length + 1) = 2 + 2 * W.length by ring,
        List.replicate_add, List.replicate_add]
      simp only [List.append_assoc]

/-- **The test of the reader slots of a letter** (Lemma 12.7): the selected loop of the letter around the constant
test, enclosed in the unselected loops of a word. -/
abbrev readTestE (a : Fin n) (W : List (Fin n)) : Expr S [] [] := K.loopU W (K.loop1S a (Expr.id []))

/-- The coordinate of the reader slot in the selected loop around the constant test. -/
def readLoopCoord (a : Fin n) : Fin (Expr.arity (K.loop1S a (Expr.id (S := S) []))) :=
  ⟨8, by
    rw [K.arity_loop1S]
    simp only [Expr.arity]
    omega⟩

/-- **The coordinate of the reader slot in the test of the reader slots.** -/
def readTestCoord (a : Fin n) (W : List (Fin n)) : Fin (Expr.arity (K.readTestE a W)) :=
  ⟨posE W (K.readLoopCoord a), by
    rw [K.arity_loopU]
    unfold posE
    have := (K.readLoopCoord a).isLt
    omega⟩

/-- **The kind at the reader slot of the test** is the reader slot of the typed letter of `a` at the lift
`leftLift [a] (leftLift W 1)`. -/
theorem liftKinds_readTest (a : Fin n) (W : List (Fin n)) :
    (T.liftKinds 1 (K.readTestE a W))[(K.readTestCoord a W).val]? =
      some (LabShape.reader (T.lo (leftLift T.σ [a] (leftLift T.σ W 1)) a)) := by
  rw [K.liftKinds_loopU, K.liftKinds_loop1S]
  have h1 : T.liftKinds (leftLift T.σ [a] (leftLift T.σ W 1)) (Expr.id (S := S) []) = [LabShape.perm] := rfl
  rw [h1]
  simp only [readTestCoord, readLoopCoord, posE]
  rw [List.append_assoc, List.getElem?_append_right (by simp only [List.length_replicate]; omega)]
  simp [List.replicate_succ]

variable {readers : Fin n → ℕ} {d : ℕ} (code : R.Perms ↪ Fin d)

/-- **The code at the reader slot of the test** at the labels of the loops with the reader slot `j`. -/
theorem codeTuple_readTest (hr : ∀ a, readers a ≤ d) (a : Fin n) (W : List (Fin n)) (j : Fin (readers a))
    (g : R.Perms) :
    Expr.codeTuple code hr (K.readTestE a W) (K.loopLU W (K.loop1LS a j g)) (K.readTestCoord a W) =
      Expr.readerLetter hr j := by
  rw [readTestCoord, K.codeTuple_loopU_posE code hr W _ _ (K.readLoopCoord a)]
  simp only [Expr.codeTuple, List.get_eq_getElem, K.encode_loop1S code hr]
  simp [readLoopCoord, Expr.encode, List.replicate_succ]

variable {act : H → R.Perms → R.Perms} {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a}
  (M : MoritaLines R laws)

/-- **The record of the test of the reader slots is nonzero at a reader slot with a line ending at every block**
(Lemma 12.7: each nonzero block of the carrier contributes a strictly positive weight): it is the reading at the
block of the reading, the sum over the blocks `c` of the nonnegative weights of the unselected loops of `W` times the
weights of the lines of the reader slot ending at `c`; the blocks reached by `W` are nonempty, and the weight at such a
block is positive. -/
theorem readTest_ne_zero (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (hdim : ∀ a, 0 < T.dim a)
    (a : Fin n) (W : List (Fin n)) (i : Fin (R.readerCount (T.lo (leftLift T.σ [a] (leftLift T.σ W 1)) a)))
    (hi : ∀ c : Fin M.blocks, ∃ b, 0 < M.mult (T.lo (leftLift T.σ [a] (leftLift T.σ W 1)) a) i b c) :
    twRecord R laws T mat A readers (T.liftedReader readers hreaders) (K.readTestE a W)
      (K.loopLU W (K.loop1LS a (Fin.cast (hreaders _ a) i) (1 : R.Perms))) ≠ 0 := by
  rw [T.twRecord_eq_twReadAt M hA _ _ (K.top_loopLU W _ rfl), K.twReadAt_loopU M hA hT W 1 _ _ rfl M.readingBlock]
  have hloop : ∀ c : Fin M.blocks,
      twReadAt R laws T mat A readers (T.liftedReader readers hreaders) M c (leftLift T.σ W 1)
          (K.loop1S a (Expr.id [])) (K.loop1LS a (Fin.cast (hreaders _ a) i) (1 : R.Perms)) =
        ∑ b, M.loopWeight (T.lo (leftLift T.σ [a] (leftLift T.σ W 1)) a) {i} b c :=
    fun c => K.twReadAt_loop1S_id M hA hT (leftLift T.σ W 1) _ a rfl i c
  rw [emb_sum_ne_zero_iff _ _ fun c _ => emb_mul_nonneg (T.unselWeight_nonneg M W 1 c _)
    (by rw [hloop]; exact emb_sum_nonneg _ _ fun b _ => M.loopWeight_nonneg _ _ _ _)]
  obtain ⟨c, hc⟩ := LiftedLetters.ExtClass.blocks_nonempty hdim
    (LiftedLetters.ExtClass.word W (LiftedLetters.ExtClass.root T M))
  obtain ⟨c', hc', hlink⟩ := (LiftedLetters.ExtClass.mem_blocks_word W _ c).mp hc
  rw [LiftedLetters.ExtClass.root_blocks, Finset.mem_singleton] at hc'
  subst hc'
  refine ⟨c, Finset.mem_univ _, mul_ne_zero ((T.unselWeight_ne_zero_iff M W 1 c _).mpr hlink) ?_⟩
  exact (K.twReadAt_loop1S_id_ne_zero_iff M hA hT (leftLift T.σ W 1) _ a rfl i c).mpr (hi c)

open SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen in
/-- **The slots of the sort read by a letter at a lift are preserved** (Lemmas 12.7 and 15.17): when the
record of the test of the reader slots of `a` in the loops of `W` is zero or a scaled member of a closed family, and
every reader slot of the typed letter of `a` at `l = leftLift [a] (leftLift W 1)` has a line ending at every block,
every operation preserving the supports of the members preserves the slots of the sort of that typed letter. -/
theorem readSlots_preserved {q : ℕ} (hq : R.slotWidth ≤ q) (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hdim : ∀ a, 0 < T.dim a) {fam : ClosedRecordFamily (L.toMatrixValuePresentation q)}
    {op : Fin q → Fin q → Fin q → Fin q}
    (hfam : ∀ m (F : (Fin m → Fin q) → L.K), F ∈ fam.functions m → PreservesRelation op (fun a => F a ≠ 0))
    (hr : ∀ a, readers a ≤ d) (a : Fin n) (W : List (Fin n))
    (hTot : ∀ (i : Fin (R.readerCount (T.lo (leftLift T.σ [a] (leftLift T.σ W 1)) a))) (c : Fin M.blocks),
      ∃ b, 0 < M.mult (T.lo (leftLift T.σ [a] (leftLift T.σ W 1)) a) i b c)
    (hmem : blockRecord (fun j => (RecordCodeLegs.ofSlots R hq laws).legWidth
          ((T.liftKinds 1 (K.readTestE a W)).get (Fin.cast (T.length_liftKinds 1 (K.readTestE a W)).symm j)))
        (fun j => (RecordCodeLegs.ofSlots R hq laws).atomBlock code
          ((T.liftKinds 1 (K.readTestE a W)).get (Fin.cast (T.length_liftKinds 1 (K.readTestE a W)).symm j)))
        (Expr.tupleRecord code fun ℓ => twRecord R laws T mat A readers (T.liftedReader readers hreaders)
          (K.readTestE a W) (Expr.twInvAt T.σ act 1 (K.readTestE a W) (fun _ => false) ℓ)) = 0 ∨
      blockRecord (fun j => (RecordCodeLegs.ofSlots R hq laws).legWidth
          ((T.liftKinds 1 (K.readTestE a W)).get (Fin.cast (T.length_liftKinds 1 (K.readTestE a W)).symm j)))
        (fun j => (RecordCodeLegs.ofSlots R hq laws).atomBlock code
          ((T.liftKinds 1 (K.readTestE a W)).get (Fin.cast (T.length_liftKinds 1 (K.readTestE a W)).symm j)))
        (Expr.tupleRecord code fun ℓ => twRecord R laws T mat A readers (T.liftedReader readers hreaders)
          (K.readTestE a W) (Expr.twInvAt T.σ act 1 (K.readTestE a W) (fun _ => false) ℓ)) ∈
        fam.scaled.functions (∑ j, (RecordCodeLegs.ofSlots R hq laws).legWidth
          ((T.liftKinds 1 (K.readTestE a W)).get (Fin.cast (T.length_liftKinds 1 (K.readTestE a W)).symm j))))
    [hP : R.PrincipalReaders] :
    PreservesRelation op (SortSlotsRel R hq (R.letterSort (T.lo (leftLift T.σ [a] (leftLift T.σ W 1)) a))) := by
  refine preserves_sortSlotsRel_of_test_principal hq code hfam hr (K.readTestE a W)
    (T.liftCoding (RecordCodeLegs.ofSlots R hq laws) code readers hreaders hr 1 (K.readTestE a W)) rfl
    _ hmem (K.readTestCoord a W) _ ?_ ?_ ?_
  · -- the reader coordinate has the kind of a reader slot of the typed letter
    have h := K.liftKinds_readTest a W
    change (T.liftKinds 1 (K.readTestE a W)).get _ = _
    rw [List.getElem?_eq_getElem (by rw [T.length_liftKinds]; exact (K.readTestCoord a W).isLt)] at h
    exact Option.some.inj h
  · -- every reader slot occurs at a nonzero record
    intro i
    refine ⟨K.loopLU W (K.loop1LS a (Fin.cast (hreaders _ a) i) (1 : R.Perms)), ?_, ?_⟩
    · rw [K.codeTuple_readTest code hr]
      rfl
    · rw [Expr.twInvAt_unmasked]
      exact K.readTest_ne_zero M hA hT hdim a W i (hTot i)
  · exact hP.onPrincipal _

end LoopCaps

end SymPlGH.Evaluation.Odd.Record
