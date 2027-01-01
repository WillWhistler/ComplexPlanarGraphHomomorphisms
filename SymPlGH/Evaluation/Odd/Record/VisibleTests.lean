module

public import SymPlGH.Evaluation.Odd.Record.VisibleClasses
public import SymPlGH.Evaluation.Odd.Record.ReaderSlotTest
public import SymPlGH.Evaluation.Odd.Record.LoopProbe

/-!
# The class of the image of a selected word is the support of a native test

Lemma 14.36 (given a word w of selected letters at their positions, leading
from the type of a block c in kappa to type a, together with a visible class H, the assignments with w(c) in H
form the support at c of T_H enclosed in the loop of w; hence a condition w(c) in H is a native support at c;
when the pair of c lies in C_0, it is read on the record through the positions), Section 14 (to test whether a
word lands in a specified visible class, enclose this product in its selected loop; the variables at the ports
and in the tests carry their global sorts).

A word `W` read from a right block `c` reached from the reading block by a selected word `U` of line letters: the test
`D` enclosed in the selected loops of `W`, enclosed in the selected loops of `U` (`LoopCaps.loopS`), has a record that
is nonzero exactly when the word carries `c` to a block where `D` is nonzero (`LoopCaps.loopTest_ne_zero_iff`). With
the reader slots of `U` and all other labels pinned, the record read on the reader slots of `W` is a relation on the
codes of the positions; when the record is zero or a scaled member of a closed family it is preserved by every
operation preserving the supports of the members and fixing every value (`preserves_posRel_of_test`,
`LoopCaps.loopTest_preserved`). The class of the image is cut out by the separating tests of the class, an intersection
of such relations (`LoopCaps.wordClassTest_preserved`).

* `preserves_posRel_of_test`: **the codes of the reader slots at the nonzero records of a test whose other labels are
  pinned are preserved**;
* `LiftedLetters.kindSuffixS`, `LoopCaps.liftKinds_loopS`, `LiftedLetters.getElem_kindSuffixS_reader`: the kinds of the
  nested selected loops, a reader slot of the typed letter at every reader;
* `LoopCaps.codeTuple_loopS_pos_congr`, `LoopCaps.codeTuple_loopS_inner_congr`: the codes that do not depend on the
  reader slots, or on the labels inside;
* `LiftedLetters.reach_of_leftOf`: a selected word of line letters is a chain of steps of line letters;
* `LoopCaps.loopTest_ne_zero_iff`, `LoopCaps.loopTest_preserved`: **the test enclosed in the loops of a word, read at a
  block reached from the reading block**;
* `LoopCaps.wordClassTest_preserved`: **the class of the image of the block under the selected word is the support of
  native tests** (Section 12), the condition of `wordTab_preserved`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH

/-- **A family of preserved relations has a preserved intersection.** -/
theorem PreservesRelation.iInter {D ι : Type*} {N : ℕ} {op : D → D → D → D} {rel : ι → (Fin N → D) → Prop}
    (h : ∀ y, PreservesRelation op (rel y)) : PreservesRelation op (fun t => ∀ y, rel y t) :=
  fun _ _ _ h₁ h₂ h₃ y => h y _ _ _ (h₁ y) (h₂ y) (h₃ y)

end SymPlGH

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker ComplexOrder

/-- A chain of steps relates the ends in the equivalence closure. -/
theorem eqvGen_of_reflTransGen {α : Type*} {r : α → α → Prop} {a b : α} (h : Relation.ReflTransGen r a b) :
    Relation.EqvGen r a b := by
  induction h with
  | refl => exact Relation.EqvGen.refl _
  | tail _ hbc ih => exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ hbc)

/-! ## The codes of reader slots at the nonzero records of a pinned test -/

section Legs

open SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {q d : ℕ} (hq : R.slotWidth ≤ q)
  (code : R.Perms ↪ Fin d)

/-- **The codes of reader slots at the nonzero records of a test with its other labels pinned are preserved**
(Lemma 14.36 and Section 14): when the block record of a closed expression is zero or a scaled member of a closed
family,
the coordinates `jc i` carry reader slots of the letters of a word `w`, and a family of labellings `Y pos` carries the
reader slot `pos i` at `jc i` and the same codes at every other coordinate, the global codes of the positions `pos` at
which the record is nonzero form a relation preserved by every operation preserving the supports of the members and
fixing every value (the support, intersected with the pinned values, projected onto the legs of the reader
coordinates). -/
theorem preserves_posRel_of_test {fam : ClosedRecordFamily (L.toMatrixValuePresentation q)}
    {op : Fin q → Fin q → Fin q → Fin q}
    (hfam : ∀ m (F : (Fin m → Fin q) → L.K), F ∈ fam.functions m → PreservesRelation op (fun a => F a ≠ 0))
    (hidem : ∀ v, op v v v = v) {n : ℕ} {S : CouponSignature n} {readers : Fin n → ℕ} (hr : ∀ a, readers a ≤ d)
    (E : Expr S [] []) {σ : LabShape R.letters}
    (C : (RecordCodeLegs.ofSlots R hq laws).LegCoding code σ (Expr.Labels R.Perms readers E) (Expr.arity E))
    (hcodes : C.codes = Expr.codeTuple code hr E) (F : Expr.Labels R.Perms readers E → L.K)
    (hmem : blockRecord (fun j => (RecordCodeLegs.ofSlots R hq laws).legWidth (C.kind j))
        (fun j => (RecordCodeLegs.ofSlots R hq laws).atomBlock code (C.kind j)) (Expr.tupleRecord code F) = 0 ∨
      blockRecord (fun j => (RecordCodeLegs.ofSlots R hq laws).legWidth (C.kind j))
        (fun j => (RecordCodeLegs.ofSlots R hq laws).atomBlock code (C.kind j)) (Expr.tupleRecord code F) ∈
          fam.scaled.functions (∑ j, (RecordCodeLegs.ofSlots R hq laws).legWidth (C.kind j)))
    (w : List (Fin R.letters)) (jc : Fin w.length → Fin (Expr.arity E))
    (hk : ∀ i, C.kind (jc i) = LabShape.reader (w.get i))
    (Y : ((i : Fin w.length) → Fin (R.readerCount (w.get i))) → Expr.Labels R.Perms readers E)
    (hY : ∀ pos i, (Expr.codeTuple code hr E (Y pos) (jc i)).val = (pos i).val)
    (hYc : ∀ pos pos' j, (∀ i, jc i ≠ j) →
      Expr.codeTuple code hr E (Y pos) j = Expr.codeTuple code hr E (Y pos') j) [hP : R.PrincipalReaders] :
    PreservesRelation op (fun t => ∃ pos, t = posCode hq w pos ∧ F (Y pos) ≠ 0) := by
  classical
  by_cases hne : Nonempty ((i : Fin w.length) → Fin (R.readerCount (w.get i)))
  swap
  · rintro _ _ _ ⟨pos, -, -⟩
    exact absurd ⟨pos⟩ hne
  obtain ⟨pos₀⟩ := hne
  have hw : ∀ i, (RecordCodeLegs.ofSlots R hq laws).legWidth (C.kind (jc i)) = (R.readerSys (w.get i)).w.length :=
    fun i => ofSlots_legWidth_of hq laws (hk i)
  -- the leg of the principal slot of the letter of each reader coordinate
  choose tl htl hll using fun i => (hP.onPrincipal (w.get i)).leg
  let emb : Fin w.length → Fin (∑ j, (RecordCodeLegs.ofSlots R hq laws).legWidth (C.kind j)) :=
    fun i => finSigmaFinEquiv ⟨jc i, Fin.cast (hw i).symm (tl i)⟩
  have inj : ∀ j a a' y, (RecordCodeLegs.ofSlots R hq laws).atomBlock code (C.kind j) a = some y →
      (RecordCodeLegs.ofSlots R hq laws).atomBlock code (C.kind j) a' = some y → a = a' :=
    fun j => (RecordCodeLegs.ofSlots R hq laws).atomBlock_injective code (C.kind j)
  have hpres := preserves_support_of_member fam hfam hmem
  have hpin : PreservesRelation op (fun y : Fin (∑ j, (RecordCodeLegs.ofSlots R hq laws).legWidth (C.kind j)) → Fin q =>
      ∀ k, (∀ i, (finSigmaFinEquiv.symm k).1 ≠ jc i) → y k = C.legTuple (Y pos₀) k) := by
    intro y₁ y₂ y₃ h₁ h₂ h₃ k hk'
    simp only [h₁ k hk', h₂ k hk', h₃ k hk', hidem]
  have hall := (hpres.inter hpin).project emb
  -- the leg of a reader coordinate of a decoded tuple
  have hread : ∀ (u : Fin (Expr.arity E) → Fin d)
      (y : Fin (∑ j, (RecordCodeLegs.ofSlots R hq laws).legWidth (C.kind j)) → Fin q),
      Decodes (fun j => (RecordCodeLegs.ofSlots R hq laws).legWidth (C.kind j))
        (fun j => (RecordCodeLegs.ofSlots R hq laws).atomBlock code (C.kind j)) u y → ∀ i,
      ∃ hv : (u (jc i)).val < R.readerCount (w.get i),
        y (emb i) = Fin.castLE hq (R.globalSlot ⟨R.letterSort (w.get i),
          R.readerSlot (w.get i) ⟨(u (jc i)).val, hv⟩⟩) := by
    intro u y hd i
    obtain ⟨hv, hb⟩ := ofSlots_reader_block hq code (hk i) _ _ (hd (jc i))
    exact ⟨hv, (hb (tl i)).trans (congrArg (fun z => Fin.castLE hq (R.globalSlot z))
      (ReaderSystem.OnPrincipal.sigma_legs (htl i) (hll i) _))⟩
  -- the coordinates of the legs of a coordinate other than the reader coordinates
  have hoff : ∀ (j : Fin (Expr.arity E)), (∀ i, jc i ≠ j) →
      ∀ p : Fin ((RecordCodeLegs.ofSlots R hq laws).legWidth (C.kind j)), ∀ i,
        (finSigmaFinEquiv.symm (finSigmaFinEquiv
          (⟨j, p⟩ : Σ j, Fin ((RecordCodeLegs.ofSlots R hq laws).legWidth (C.kind j))))).1 ≠ jc i := by
    intro j hj p i h
    simp only [Equiv.symm_apply_apply] at h
    exact hj i h.symm
  have hrel : (fun t => ∃ y, ((blockRecord (fun j => (RecordCodeLegs.ofSlots R hq laws).legWidth (C.kind j))
      (fun j => (RecordCodeLegs.ofSlots R hq laws).atomBlock code (C.kind j)) (Expr.tupleRecord code F) y ≠ 0) ∧
        ∀ k, (∀ i, (finSigmaFinEquiv.symm k).1 ≠ jc i) → y k = C.legTuple (Y pos₀) k) ∧ t = y ∘ emb) =
      (fun t => ∃ pos, t = posCode hq w pos ∧ F (Y pos) ≠ 0) := by
    funext t
    apply propext
    constructor
    · rintro ⟨y, ⟨hy, hpin'⟩, rfl⟩
      unfold blockRecord at hy
      split_ifs at hy with hd
      · rw [Expr.tupleRecord_eq_sum code hr E F] at hy
        obtain ⟨ℓ, hℓ, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hℓ
        have hd' := Classical.choose_spec hd
        rw [← hℓ] at hd'
        choose hv hyv using hread _ y hd'
        have hYℓ : Y (fun i => ⟨_, hv i⟩) = ℓ := by
          apply Expr.codeTuple_injective code hr E
          funext j
          by_cases hj : ∃ i, jc i = j
          · obtain ⟨i, rfl⟩ := hj
            exact Fin.ext (hY _ i)
          · push Not at hj
            rw [hYc _ pos₀ j hj]
            have h1 := hd' j
            have h2 := (hcodes ▸ C.decodes_legTuple (Y pos₀)) j
            have hb : blocksOf (fun j => (RecordCodeLegs.ofSlots R hq laws).legWidth (C.kind j)) y j =
                blocksOf (fun j => (RecordCodeLegs.ofSlots R hq laws).legWidth (C.kind j)) (C.legTuple (Y pos₀)) j :=
              funext fun p => hpin' _ (hoff j hj p)
            rw [hb] at h1
            exact inj j _ _ _ h2 h1
        refine ⟨fun i => ⟨_, hv i⟩, ?_, by rw [hYℓ]; exact hne⟩
        funext i
        exact hyv i
      · exact absurd rfl hy
    · rintro ⟨pos, rfl, hne⟩
      have hdec := hcodes ▸ C.decodes_legTuple (Y pos)
      refine ⟨C.legTuple (Y pos), ⟨?_, ?_⟩, ?_⟩
      · rw [RecordCodeLegs.LegCoding.legTuple, blockRecord_expand inj, hcodes, Expr.tupleRecord_eq_sum code hr E F]
        have hs : Finset.univ.filter (fun ℓ' => Expr.codeTuple code hr E ℓ' = Expr.codeTuple code hr E (Y pos)) =
            {Y pos} := by
          ext ℓ'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h => Expr.codeTuple_injective code hr E h, fun h => h ▸ rfl⟩
        rw [hs, Finset.sum_singleton]
        exact hne
      · intro k hk'
        obtain ⟨⟨j, p⟩, rfl⟩ := finSigmaFinEquiv.surjective k
        have hj : ∀ i, jc i ≠ j := by
          intro i hij
          apply hk' i
          simp only [Equiv.symm_apply_apply]
          exact hij.symm
        have h1 := hdec j
        have h2 := (hcodes ▸ C.decodes_legTuple (Y pos₀)) j
        rw [hYc pos pos₀ j hj, h2] at h1
        exact congrFun (Option.some.inj h1).symm p
      · funext i
        obtain ⟨hv, hb⟩ := hread _ _ hdec i
        rw [Function.comp_apply, hb]
        unfold posCode
        have e : pos i = ⟨_, hv⟩ := Fin.ext (hY pos i).symm
        rw [e]
  rw [← hrel]
  exact hall

end Legs

/-! ## The kinds and codes of the nested selected loops -/

namespace LiftedLetters

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)

/-- **The kinds after the inner expression in the nested selected loops**: for every letter from the innermost, a slot
permutation, the reader slot of its typed letter and a slot permutation. -/
def kindSuffixS : List (Fin n) → H → List (LabShape R.letters)
  | [], _ => []
  | a :: W, l => [LabShape.perm, LabShape.reader (T.lo l a), LabShape.perm] ++ kindSuffixS W (T.σ a * l)

/-- The kind suffix of a word has three entries per letter. -/
theorem length_kindSuffixS : ∀ (W : List (Fin n)) (l : H), (T.kindSuffixS W l).length = 3 * W.length
  | [], _ => rfl
  | a :: W, l => by
      simp only [kindSuffixS, List.length_append, List.length_cons, List.length_nil, length_kindSuffixS W]
      ring

/-- The kind at `3 i + 1` after the inner expression is the reader slot of the `i`-th typed letter. -/
theorem getElem_kindSuffixS_reader : ∀ (W : List (Fin n)) (l : H) (i : Fin (T.word W l).length) (m : ℕ)
    (h : m < (T.kindSuffixS W l).length), m = 3 * i.val + 1 →
    (T.kindSuffixS W l)[m]'h = LabShape.reader ((T.word W l).get i)
  | [], _, i, _, _, _ => i.elim0
  | a :: W, l, ⟨0, h0⟩, m, h, hm => by
      subst hm
      rfl
  | a :: W, l, ⟨i + 1, hi⟩, m, h, hm => by
      have hw := T.length_word (a :: W) l
      have hw' := T.length_word W (T.σ a * l)
      simp only [List.length_cons] at hw
      have hi' : i < (T.word W (T.σ a * l)).length := by omega
      have hm' : m = 3 * (i + 1) + 1 := hm
      have h' : m - 3 < (T.kindSuffixS W (T.σ a * l)).length := by
        rw [length_kindSuffixS]
        omega
      have e := getElem_kindSuffixS_reader W (T.σ a * l) ⟨i, hi'⟩ (m - 3) h' (show m - 3 = 3 * i + 1 by omega)
      simp only [kindSuffixS]
      rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd]
      exact e

end LiftedLetters

/-- Reading below the length of `A` does not depend on the rest. -/
theorem getElem_append_congr_of_lt {α : Type*} (A B B' : List α) (i : ℕ) (hi : i < A.length)
    (h : i < (A ++ B).length) (h' : i < (A ++ B').length) : (A ++ B)[i] = (A ++ B')[i] := by
  rw [List.getElem_append_left hi, List.getElem_append_left hi]

/-- Reading past `A` within `B` is unchanged when `B` is a prefix of `B'`. -/
theorem getElem_append_congr_of_le {α : Type*} (A B B' : List α) (i : ℕ) (hi : A.length ≤ i)
    (h : i < (A ++ B).length) (h' : i < (A ++ B').length)
    (hB : B[i - A.length]'(by rw [List.length_append] at h; omega) =
      B'[i - A.length]'(by rw [List.length_append] at h'; omega)) :
    (A ++ B)[i] = (A ++ B')[i] := by
  rw [List.getElem_append_right hi, List.getElem_append_right hi]
  exact hB

/-- Reading past parts of equal length gives the same entry of the common suffix. -/
theorem getElem_append_congr_of_length {α : Type*} (A A' C : List α) (hA : A.length = A'.length) (i : ℕ)
    (hi : A.length ≤ i) (h : i < (A ++ C).length) (h' : i < (A' ++ C).length) : (A ++ C)[i] = (A' ++ C)[i] := by
  rw [List.getElem_append_right hi, List.getElem_append_right (hA ▸ hi)]
  simp only [hA]

/-- Reading below the length of `A` in `A ++ B ++ C` does not depend on `B` and `C`. -/
theorem getElem_append₃_congr_of_lt {α : Type*} (A B B' C C' : List α) (i : ℕ) (hi : i < A.length)
    (h : i < (A ++ B ++ C).length) (h' : i < (A ++ B' ++ C').length) : (A ++ B ++ C)[i] = (A ++ B' ++ C')[i] := by
  rw [List.getElem_append_left (by rw [List.length_append]; omega), List.getElem_append_left hi,
    List.getElem_append_left (by rw [List.length_append]; omega), List.getElem_append_left hi]

namespace LoopCaps

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} (K : LoopCaps R laws T S mat A)

/-- **The kinds of the nested selected loops**: six slot permutations for every letter, the kinds of the inner
expression at the left lift of the word, then the kinds after it. -/
theorem liftKinds_loopS : ∀ (W : List (Fin n)) (ρ : H) (D : Expr S [] []),
    T.liftKinds ρ (K.loopS W D) = List.replicate (6 * W.length) LabShape.perm ++
      T.liftKinds (leftLift T.σ W ρ) D ++ T.kindSuffixS W (leftLift T.σ W ρ)
  | [], ρ, D => by simp [loopS, LiftedLetters.kindSuffixS]
  | a :: W, ρ, D => by
      change T.liftKinds ρ (K.loopS W (K.loop1S a D)) = _
      have hl : T.σ a * leftLift T.σ (a :: W) ρ = leftLift T.σ W ρ := T.σ_mul_leftLift_cons a W ρ
      rw [liftKinds_loopS W, K.liftKinds_loop1S, ← leftLift_append, List.singleton_append,
        LiftedLetters.kindSuffixS, hl, List.length_cons, show 6 * (W.length + 1) = 6 * W.length + 6 by ring,
        List.replicate_add]
      simp only [List.append_assoc]

variable {readers : Fin n → ℕ} (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)

variable {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, readers a ≤ d)

/-- **The codes of the nested selected loops off the reader coordinates do not depend on the reader slots.** -/
theorem codeTuple_loopS_pos_congr (W : List (Fin n)) (l : H)
    (pos pos' : (i : Fin (T.word W l).length) → Fin (R.readerCount ((T.word W l).get i))) (D : Expr S [] [])
    (ℓ : Expr.Labels R.Perms readers D) (j : Fin (Expr.arity (K.loopS W D)))
    (hj : ∀ i : Fin (T.word W l).length, j.val ≠ posR W D i) :
    Expr.codeTuple code hr (K.loopS W D) (K.loopLS hreaders W l pos ℓ) j =
      Expr.codeTuple code hr (K.loopS W D) (K.loopLS hreaders W l pos' ℓ) j := by
  have hjl := j.isLt
  have ha := K.arity_loopS W D
  have hw := T.length_word W l
  have hlen : (List.replicate (6 * W.length) (code 1) ++ Expr.encode code hr D ℓ).length =
      6 * W.length + Expr.arity D := by
    simp only [List.length_append, List.length_replicate, Expr.length_encode code hr D ℓ]
  simp only [Expr.codeTuple, List.get_eq_getElem, K.encode_loopS code hr W l _ D ℓ]
  by_cases h1 : j.val < 6 * W.length + Expr.arity D
  · exact getElem_append_congr_of_lt _ _ _ _ (by rw [hlen]; exact h1) _ _
  · push Not at h1
    have hm : (j.val - (6 * W.length + Expr.arity D)) % 3 ≠ 1 := by
      intro hm
      have hi : (j.val - (6 * W.length + Expr.arity D)) / 3 < (T.word W l).length := by omega
      exact hj ⟨_, hi⟩ (by simp only [posR]; omega)
    refine getElem_append_congr_of_le _ _ _ _ (by rw [hlen]; exact h1) _ _ ?_
    rw [getElem_loopSuffixS_const code hr W l pos _ _ (by rw [hlen]; exact hm),
      getElem_loopSuffixS_const code hr W l pos' _ _ (by rw [hlen]; exact hm)]

/-- **The codes of the nested selected loops outside the coordinates of the inner expression do not depend on its
labels.** -/
theorem codeTuple_loopS_inner_congr (W : List (Fin n)) (l : H)
    (pos : (i : Fin (T.word W l).length) → Fin (R.readerCount ((T.word W l).get i))) (D : Expr S [] [])
    (ℓ ℓ' : Expr.Labels R.Perms readers D) (j : Fin (Expr.arity (K.loopS W D)))
    (hj : j.val < 6 * W.length ∨ 6 * W.length + Expr.arity D ≤ j.val) :
    Expr.codeTuple code hr (K.loopS W D) (K.loopLS hreaders W l pos ℓ) j =
      Expr.codeTuple code hr (K.loopS W D) (K.loopLS hreaders W l pos ℓ') j := by
  have hjl := j.isLt
  have ha := K.arity_loopS W D
  have hlen : ∀ ℓ₁ : Expr.Labels R.Perms readers D,
      (List.replicate (6 * W.length) (code 1) ++ Expr.encode code hr D ℓ₁).length = 6 * W.length + Expr.arity D :=
    fun ℓ₁ => by simp only [List.length_append, List.length_replicate, Expr.length_encode code hr D ℓ₁]
  simp only [Expr.codeTuple, List.get_eq_getElem, K.encode_loopS code hr W l pos D]
  rcases hj with hj | hj
  · exact getElem_append₃_congr_of_lt _ _ _ _ _ _ (by simpa using hj) _ _
  · exact getElem_append_congr_of_length _ _ _ ((hlen ℓ).trans (hlen ℓ').symm) _ (by rw [hlen]; exact hj) _ _

end LoopCaps

/-! ## A selected word of line letters is a chain of steps -/

namespace LiftedLetters

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {M : MoritaLines R laws}

/-- **A selected word of line letters is a chain of steps of line letters** from its right pair to its left pair. -/
theorem reach_of_leftOf : ∀ (W : List (Fin n)) (l : H)
    (pos : (j : Fin (T.word W l).length) → Fin (R.readerCount ((T.word W l).get j))),
    (∀ x ∈ T.word W l, M.isLine x) → ∀ c d : Fin M.blocks, M.leftOf (selectedAt (T.word W l) pos) c = some d →
      Relation.ReflTransGen (T.lineStep M) (wordPerm T.σ W * l, c) (l, d)
  | [], l, pos, _, c, d, h => by
      rw [T.selectedAt_nil] at h
      simp only [MoritaLines.leftOf, Option.some.injEq] at h
      subst h
      simpa using Relation.ReflTransGen.refl
  | a :: W, l, pos, hline, c, d, h => by
      rw [T.selectedAt_cons] at h
      have hl : M.isLine (T.lo l a) := hline _ List.mem_cons_self
      have ht : ∀ x ∈ T.word W (T.σ a * l), M.isLine x := fun x hx => hline x (List.mem_cons_of_mem _ hx)
      simp only [MoritaLines.leftOf] at h
      cases hd : M.leftOf (selectedAt (T.word W (T.σ a * l)) (T.posTail pos)) c with
      | none => rw [hd] at h; exact absurd h (by simp)
      | some d' =>
          rw [hd, Option.bind_some] at h
          have h1 := reach_of_leftOf W (T.σ a * l) (T.posTail pos) ht c d' hd
          have hm : wordPerm T.σ (a :: W) * l = wordPerm T.σ W * (T.σ a * l) := by rw [wordPerm_cons, mul_assoc]
          rw [hm]
          refine h1.tail ⟨a, T.posHead pos, hl, rfl, ?_⟩
          simp only [MoritaLines.leftOf, Option.bind_some]
          exact h

end LiftedLetters

/-! ## The test enclosed in the loops of a word, read at a block reached from the reading block -/

namespace LoopCaps

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} (K : LoopCaps R laws T S mat A) {readers : Fin n → ℕ}
  (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) {act : H → R.Perms → R.Perms}
  (M : MoritaLines R laws)

/-- **The test enclosed in the selected loops of a word, transported from the reading block**
(Lemma 14.36 and Section 14): `D` in the loops of `W`, in the loops of a word `U` of line letters
carrying the reading block to the block `c`
at the lift `leftLift U 1`. -/
abbrev loopTestE (U W : List (Fin n)) (D : Expr S [] []) : Expr S [] [] := K.loopS U (K.loopS W D)

/-- The labels of the transported test: the reader slots `posU` of `U`, `pos` of `W` and the labels of `D`. -/
abbrev loopTestL (U W : List (Fin n))
    (posU : (i : Fin (T.word U (leftLift T.σ U 1)).length) → Fin (R.readerCount ((T.word U (leftLift T.σ U 1)).get i)))
    (pos : (i : Fin (T.word W (leftLift T.σ W (leftLift T.σ U 1))).length) →
      Fin (R.readerCount ((T.word W (leftLift T.σ W (leftLift T.σ U 1))).get i)))
    {D : Expr S [] []} (ℓ : Expr.Labels R.Perms readers D) : Expr.Labels R.Perms readers (K.loopTestE U W D) :=
  K.loopLS hreaders U (leftLift T.σ U 1) posU (K.loopLS hreaders W (leftLift T.σ W (leftLift T.σ U 1)) pos ℓ)

/-- **The record of the transported test is nonzero exactly when the word carries the block to a block where the test is
nonzero** (Lemma 14.36: the loop of w around T_H reads at c a positive multiple of T_H at w(c)): the loops of `U` read
the loops of `W` at `c` with a positive weight, and those read `D` at the image of `c` with a positive weight. -/
theorem loopTest_ne_zero_iff (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (U W : List (Fin n))
    (posU : (i : Fin (T.word U (leftLift T.σ U 1)).length) → Fin (R.readerCount ((T.word U (leftLift T.σ U 1)).get i)))
    (hU : ∀ x ∈ T.word U (leftLift T.σ U 1), M.isLine x) {c : Fin M.blocks}
    (hUc : M.leftOf (selectedAt (T.word U (leftLift T.σ U 1)) posU) M.readingBlock = some c)
    (hW : ∀ x ∈ T.word W (leftLift T.σ W (leftLift T.σ U 1)), M.isLine x) (D : Expr S [] [])
    (ℓ : Expr.Labels R.Perms readers D) (htop : Expr.top D ℓ = 1)
    (pos : (i : Fin (T.word W (leftLift T.σ W (leftLift T.σ U 1))).length) →
      Fin (R.readerCount ((T.word W (leftLift T.σ W (leftLift T.σ U 1))).get i))) :
    twRecord R laws T mat A readers (T.liftedReader readers hreaders) (K.loopTestE U W D)
        (K.loopTestL hreaders U W posU pos ℓ) ≠ 0 ↔
      ∃ d, M.leftOf (selectedAt (T.word W (leftLift T.σ W (leftLift T.σ U 1))) pos) c = some d ∧
        twReadAt R laws T mat A readers (T.liftedReader readers hreaders) M d (leftLift T.σ W (leftLift T.σ U 1)) D ℓ ≠
          0 := by
  have htW := K.top_loopLS (hreaders := hreaders) W _ pos ℓ htop
  have htU := K.top_loopLS (hreaders := hreaders) U _ posU _ htW
  rw [T.twRecord_eq_twReadAt M hA _ _ htU, K.twReadAt_loopS_line M hA hT U 1 posU hU _ _ htW M.readingBlock, hUc]
  rw [Finset.sum_eq_single c (fun b _ hb => by
    rw [ite_eq_right (fun h => hb (Option.some.inj h).symm), zero_mul]) (fun h => absurd (Finset.mem_univ c) h)]
  rw [ite_eq_left rfl, K.twReadAt_loopS_line M hA hT W (leftLift T.σ U 1) pos hW D ℓ htop c]
  have hwU := LoopCaps.selWeight_pos_line M U _ posU hU hUc
  have hwU' : T.selWeight M U (leftLift T.σ U 1) posU c M.readingBlock ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hwU
    exact lt_irrefl _ hwU
  rw [mul_ne_zero_iff, and_iff_right hwU']
  cases hd : M.leftOf (selectedAt (T.word W (leftLift T.σ W (leftLift T.σ U 1))) pos) c with
  | none =>
      simp only [reduceCtorEq, ↓reduceIte, zero_mul, Finset.sum_const_zero, ne_eq, not_true_eq_false, false_and,
        exists_false]
  | some d₀ =>
      rw [Finset.sum_eq_single d₀ (fun b _ hb => by
        rw [ite_eq_right (fun h => hb (Option.some.inj h).symm), zero_mul]) (fun h => absurd (Finset.mem_univ d₀) h)]
      rw [ite_eq_left rfl]
      have hwW := LoopCaps.selWeight_pos_line M W _ pos hW hd
      have hwW' : T.selWeight M W (leftLift T.σ W (leftLift T.σ U 1)) pos d₀ c ≠ 0 := fun h0 => by
        rw [h0, map_zero] at hwW
        exact lt_irrefl _ hwW
      rw [mul_ne_zero_iff, and_iff_right hwW']
      exact ⟨fun h => ⟨d₀, rfl, h⟩, fun ⟨d, hd', h⟩ => (Option.some.inj hd') ▸ h⟩

/-! ## The positions of a word carrying the block to the support of a test, and into a visible class -/

section Preserved

open SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen

variable {d : ℕ} (code : R.Perms ↪ Fin d)

/-- **The positions of a word carrying the block to the support of a test are preserved** (Lemma 14.36 and Section 14):
when the block record of the transported test is zero or a scaled member of a closed family, the codes of the
reader slots of `W` at which the word carries `c` to a block where `D` is nonzero form a relation preserved by every
operation preserving the supports of the members and fixing every value. -/
theorem loopTest_preserved (hr : ∀ a, readers a ≤ d) {q : ℕ} (hq : R.slotWidth ≤ q) (hA : TwistLaws R A act)
    (hT : TwistsLetters A T laws)
    {fam : ClosedRecordFamily (L.toMatrixValuePresentation q)} {op : Fin q → Fin q → Fin q → Fin q}
    (hfam : ∀ m (F : (Fin m → Fin q) → L.K), F ∈ fam.functions m → PreservesRelation op (fun a => F a ≠ 0))
    (hidem : ∀ v, op v v v = v) (U W : List (Fin n))
    (posU : (i : Fin (T.word U (leftLift T.σ U 1)).length) → Fin (R.readerCount ((T.word U (leftLift T.σ U 1)).get i)))
    (hU : ∀ x ∈ T.word U (leftLift T.σ U 1), M.isLine x) {c : Fin M.blocks}
    (hUc : M.leftOf (selectedAt (T.word U (leftLift T.σ U 1)) posU) M.readingBlock = some c)
    (hW : ∀ x ∈ T.word W (leftLift T.σ W (leftLift T.σ U 1)), M.isLine x) (D : Expr S [] [])
    (ℓ : Expr.Labels R.Perms readers D) (htop : Expr.top D ℓ = 1)
    (hmem : blockRecord (fun j => (RecordCodeLegs.ofSlots R hq laws).legWidth
          ((T.liftKinds 1 (K.loopTestE U W D)).get (Fin.cast (T.length_liftKinds 1 (K.loopTestE U W D)).symm j)))
        (fun j => (RecordCodeLegs.ofSlots R hq laws).atomBlock code
          ((T.liftKinds 1 (K.loopTestE U W D)).get (Fin.cast (T.length_liftKinds 1 (K.loopTestE U W D)).symm j)))
        (Expr.tupleRecord code fun ℓ' => twRecord R laws T mat A readers (T.liftedReader readers hreaders)
          (K.loopTestE U W D) (Expr.twInvAt T.σ act 1 (K.loopTestE U W D) (fun _ => false) ℓ')) = 0 ∨
      blockRecord (fun j => (RecordCodeLegs.ofSlots R hq laws).legWidth
          ((T.liftKinds 1 (K.loopTestE U W D)).get (Fin.cast (T.length_liftKinds 1 (K.loopTestE U W D)).symm j)))
        (fun j => (RecordCodeLegs.ofSlots R hq laws).atomBlock code
          ((T.liftKinds 1 (K.loopTestE U W D)).get (Fin.cast (T.length_liftKinds 1 (K.loopTestE U W D)).symm j)))
        (Expr.tupleRecord code fun ℓ' => twRecord R laws T mat A readers (T.liftedReader readers hreaders)
          (K.loopTestE U W D) (Expr.twInvAt T.σ act 1 (K.loopTestE U W D) (fun _ => false) ℓ')) ∈
        fam.scaled.functions (∑ j, (RecordCodeLegs.ofSlots R hq laws).legWidth
          ((T.liftKinds 1 (K.loopTestE U W D)).get (Fin.cast (T.length_liftKinds 1 (K.loopTestE U W D)).symm j))))
    [R.PrincipalReaders] :
    PreservesRelation op (fun t => ∃ pos, t = posCode hq (T.word W (leftLift T.σ W (leftLift T.σ U 1))) pos ∧
      ∃ d, M.leftOf (selectedAt (T.word W (leftLift T.σ W (leftLift T.σ U 1))) pos) c = some d ∧
        twReadAt R laws T mat A readers (T.liftedReader readers hreaders) M d (leftLift T.σ W (leftLift T.σ U 1)) D ℓ ≠
          0) := by
  have hwl := T.length_word W (leftLift T.σ W (leftLift T.σ U 1))
  have haX : Expr.arity (K.loopS W D) = Expr.arity D + 9 * W.length := K.arity_loopS W D
  have haE : Expr.arity (K.loopTestE U W D) = Expr.arity (K.loopS W D) + 9 * U.length := K.arity_loopS U _
  have hlt : ∀ i : Fin (T.word W (leftLift T.σ W (leftLift T.σ U 1))).length,
      posR W D i < Expr.arity (K.loopS W D) := fun i => by
    have := i.isLt
    unfold posR
    omega
  let jc : Fin (T.word W (leftLift T.σ W (leftLift T.σ U 1))).length → Fin (Expr.arity (K.loopTestE U W D)) :=
    fun i => ⟨posE U (posR W D i), by have := hlt i; unfold posE; omega⟩
  have hk : ∀ i, (T.liftCoding (RecordCodeLegs.ofSlots R hq laws) code readers hreaders hr 1
      (K.loopTestE U W D)).kind (jc i) = LabShape.reader ((T.word W (leftLift T.σ W (leftLift T.σ U 1))).get i) := by
    intro i
    have hi := i.isLt
    have hli := hlt i
    have hlenX := T.length_liftKinds (leftLift T.σ U 1) (K.loopS W D)
    have hlenD := T.length_liftKinds (leftLift T.σ W (leftLift T.σ U 1)) D
    have hsuf := T.length_kindSuffixS W (leftLift T.σ W (leftLift T.σ U 1))
    have hpE : posE U (posR W D i) = 6 * U.length + posR W D i := rfl
    have hpR : posR W D i = 6 * W.length + Expr.arity D + 3 * i.val + 1 := rfl
    have h1 : (T.liftKinds 1 (K.loopTestE U W D))[posE U (posR W D i)]? =
        (T.liftKinds (leftLift T.σ U 1) (K.loopS W D))[posR W D i]? := by
      rw [K.liftKinds_loopS U 1 (K.loopS W D), List.append_assoc,
        List.getElem?_append_right (by rw [List.length_replicate]; omega), List.length_replicate,
        List.getElem?_append_left (by rw [hlenX]; omega)]
      congr 1
      omega
    have h2 : (T.liftKinds (leftLift T.σ U 1) (K.loopS W D))[posR W D i]? =
        (T.kindSuffixS W (leftLift T.σ W (leftLift T.σ U 1)))[3 * i.val + 1]? := by
      rw [K.liftKinds_loopS W (leftLift T.σ U 1) D,
        List.getElem?_append_right (by rw [List.length_append, List.length_replicate, hlenD]; omega),
        List.length_append, List.length_replicate, hlenD]
      congr 1
      omega
    have h3 : (T.kindSuffixS W (leftLift T.σ W (leftLift T.σ U 1)))[3 * i.val + 1]? =
        some (LabShape.reader ((T.word W (leftLift T.σ W (leftLift T.σ U 1))).get i)) := by
      rw [List.getElem?_eq_getElem (by rw [hsuf]; omega)]
      exact congrArg some (T.getElem_kindSuffixS_reader W _ i _ _ rfl)
    have h := h1.trans (h2.trans h3)
    rw [List.getElem?_eq_getElem (by rw [T.length_liftKinds]; rw [hpE]; omega)] at h
    exact Option.some.inj h
  have hY : ∀ pos i, (Expr.codeTuple code hr (K.loopTestE U W D) (K.loopTestL hreaders U W posU pos ℓ) (jc i)).val =
      (pos i).val := by
    intro pos i
    have e1 := K.codeTuple_loopS_posE (hreaders := hreaders) code hr U (leftLift T.σ U 1) posU (K.loopS W D)
      (K.loopLS hreaders W (leftLift T.σ W (leftLift T.σ U 1)) pos ℓ) ⟨posR W D i, hlt i⟩
    have e2 := K.codeTuple_loopS_posR (hreaders := hreaders) code hr W (leftLift T.σ W (leftLift T.σ U 1)) pos D ℓ i
    exact (congrArg Fin.val e1).trans e2
  have hYc : ∀ pos pos' j, (∀ i, jc i ≠ j) →
      Expr.codeTuple code hr (K.loopTestE U W D) (K.loopTestL hreaders U W posU pos ℓ) j =
        Expr.codeTuple code hr (K.loopTestE U W D) (K.loopTestL hreaders U W posU pos' ℓ) j := by
    intro pos pos' j hj
    by_cases hjU : j.val < 6 * U.length ∨ 6 * U.length + Expr.arity (K.loopS W D) ≤ j.val
    · exact K.codeTuple_loopS_inner_congr hreaders code hr U (leftLift T.σ U 1) posU (K.loopS W D) _ _ j hjU
    · push Not at hjU
      obtain ⟨hj1, hj2⟩ := hjU
      have hjeq : j = ⟨posE U (⟨j.val - 6 * U.length, by omega⟩ : Fin (Expr.arity (K.loopS W D))).val,
          by simp only [posE]; omega⟩ := Fin.ext (by simp only [posE]; omega)
      rw [hjeq, K.codeTuple_loopS_posE (hreaders := hreaders) code hr U (leftLift T.σ U 1) posU (K.loopS W D),
        K.codeTuple_loopS_posE (hreaders := hreaders) code hr U (leftLift T.σ U 1) posU (K.loopS W D)]
      refine K.codeTuple_loopS_pos_congr hreaders code hr W _ pos pos' D ℓ _ fun i h => hj i (Fin.ext ?_)
      simp only [jc, posE] at h ⊢
      omega
  have hpres := preserves_posRel_of_test hq code hfam hidem hr (K.loopTestE U W D)
    (T.liftCoding (RecordCodeLegs.ofSlots R hq laws) code readers hreaders hr 1 (K.loopTestE U W D)) rfl _ hmem
    (T.word W (leftLift T.σ W (leftLift T.σ U 1))) jc hk (fun pos => K.loopTestL hreaders U W posU pos ℓ) hY hYc
  have hiff : ∀ pos, twRecord R laws T mat A readers (T.liftedReader readers hreaders) (K.loopTestE U W D)
      (Expr.twInvAt T.σ act 1 (K.loopTestE U W D) (fun _ => false) (K.loopTestL hreaders U W posU pos ℓ)) ≠ 0 ↔
      ∃ d, M.leftOf (selectedAt (T.word W (leftLift T.σ W (leftLift T.σ U 1))) pos) c = some d ∧
        twReadAt R laws T mat A readers (T.liftedReader readers hreaders) M d (leftLift T.σ W (leftLift T.σ U 1)) D ℓ ≠
          0 := fun pos => by
    rw [Expr.twInvAt_unmasked]
    exact K.loopTest_ne_zero_iff hreaders M hA hT U W posU hU hUc hW D ℓ htop pos
  have e : (fun t => ∃ pos, t = posCode hq (T.word W (leftLift T.σ W (leftLift T.σ U 1))) pos ∧
      ∃ d, M.leftOf (selectedAt (T.word W (leftLift T.σ W (leftLift T.σ U 1))) pos) c = some d ∧
        twReadAt R laws T mat A readers (T.liftedReader readers hreaders) M d (leftLift T.σ W (leftLift T.σ U 1)) D ℓ ≠
          0) = (fun t => ∃ pos, t = posCode hq (T.word W (leftLift T.σ W (leftLift T.σ U 1))) pos ∧
      twRecord R laws T mat A readers (T.liftedReader readers hreaders) (K.loopTestE U W D)
        (Expr.twInvAt T.σ act 1 (K.loopTestE U W D) (fun _ => false) (K.loopTestL hreaders U W posU pos ℓ)) ≠ 0) := by
    funext t
    simp only [hiff]
  rw [e]
  exact hpres

variable [Finite H]

/-- **The class of the image of a block under a selected word is the support of native tests** (Lemma 14.36 and Section
14, the condition of `wordTab_preserved`): for a word `W` of line letters read from a block `c` reached from the
reading block by a selected word `U` of line letters, when the transported tests are zero or scaled members of a closed
family, the codes of the reader slots of `W` at which the word carries `c` into a visible class form a relation
preserved by every operation preserving the supports of the members and fixing every value. When the class is at the
left lift of the word and line-connected to `c`, the relation is the intersection of the relations of its separating
tests; otherwise it is empty. -/
theorem wordClassTest_preserved (hr : ∀ a, readers a ≤ d) {q : ℕ} (hq : R.slotWidth ≤ q) (hA : TwistLaws R A act)
    (hT : TwistsLetters A T laws) {dual : Fin n → Fin n} (hL : T.TotalLines M dual)
    {fam : ClosedRecordFamily (L.toMatrixValuePresentation q)} {op : Fin q → Fin q → Fin q → Fin q}
    (hfam : ∀ m (F : (Fin m → Fin q) → L.K), F ∈ fam.functions m → PreservesRelation op (fun a => F a ≠ 0))
    (hidem : ∀ v, op v v v = v) (U W : List (Fin n))
    (posU : (i : Fin (T.word U (leftLift T.σ U 1)).length) → Fin (R.readerCount ((T.word U (leftLift T.σ U 1)).get i)))
    (hU : ∀ x ∈ T.word U (leftLift T.σ U 1), M.isLine x) {c : Fin M.blocks}
    (hUc : M.leftOf (selectedAt (T.word U (leftLift T.σ U 1)) posU) M.readingBlock = some c)
    (hW : ∀ x ∈ T.word W (leftLift T.σ W (leftLift T.σ U 1)), M.isLine x)
    (hmem : ∀ D : Expr S [] [], blockRecord (fun j => (RecordCodeLegs.ofSlots R hq laws).legWidth
          ((T.liftKinds 1 (K.loopTestE U W D)).get (Fin.cast (T.length_liftKinds 1 (K.loopTestE U W D)).symm j)))
        (fun j => (RecordCodeLegs.ofSlots R hq laws).atomBlock code
          ((T.liftKinds 1 (K.loopTestE U W D)).get (Fin.cast (T.length_liftKinds 1 (K.loopTestE U W D)).symm j)))
        (Expr.tupleRecord code fun ℓ' => twRecord R laws T mat A readers (T.liftedReader readers hreaders)
          (K.loopTestE U W D) (Expr.twInvAt T.σ act 1 (K.loopTestE U W D) (fun _ => false) ℓ')) = 0 ∨
      blockRecord (fun j => (RecordCodeLegs.ofSlots R hq laws).legWidth
          ((T.liftKinds 1 (K.loopTestE U W D)).get (Fin.cast (T.length_liftKinds 1 (K.loopTestE U W D)).symm j)))
        (fun j => (RecordCodeLegs.ofSlots R hq laws).atomBlock code
          ((T.liftKinds 1 (K.loopTestE U W D)).get (Fin.cast (T.length_liftKinds 1 (K.loopTestE U W D)).symm j)))
        (Expr.tupleRecord code fun ℓ' => twRecord R laws T mat A readers (T.liftedReader readers hreaders)
          (K.loopTestE U W D) (Expr.twInvAt T.σ act 1 (K.loopTestE U W D) (fun _ => false) ℓ')) ∈
        fam.scaled.functions (∑ j, (RecordCodeLegs.ofSlots R hq laws).legWidth
          ((T.liftKinds 1 (K.loopTestE U W D)).get (Fin.cast (T.length_liftKinds 1 (K.loopTestE U W D)).symm j))))
    (cl : Fin (K.visibleClasses readers hreaders M hA hT hL).classes) [R.PrincipalReaders] :
    PreservesRelation op (fun t => ∃ pos, t = posCode hq (T.word W (leftLift T.σ W (leftLift T.σ U 1))) pos ∧
      (M.leftOf (selectedAt (T.word W (leftLift T.σ W (leftLift T.σ U 1))) pos) c).bind
        ((K.visibleClasses readers hreaders M hA hT hL).classOf (leftLift T.σ W (leftLift T.σ U 1))) = some cl) := by
  classical
  have hreach : ∀ pos d, M.leftOf (selectedAt (T.word W (leftLift T.σ W (leftLift T.σ U 1))) pos) c = some d →
      Relation.ReflTransGen (T.lineStep M) (leftLift T.σ U 1, c) (leftLift T.σ W (leftLift T.σ U 1), d) :=
    fun pos d hd => by
      have h := LiftedLetters.reach_of_leftOf W _ pos hW c d hd
      rwa [wordPerm_mul_leftLift] at h
  by_cases hcase : Relation.EqvGen (T.lineStep M) ((K.visibleClasses readers hreaders M hA hT hL).rep cl)
      (leftLift T.σ U 1, c) ∧
    ((K.visibleClasses readers hreaders M hA hT hL).rep cl).1 = leftLift T.σ W (leftLift T.σ U 1)
  · obtain ⟨hκ, hρ⟩ := hcase
    have key : ∀ pos, (M.leftOf (selectedAt (T.word W (leftLift T.σ W (leftLift T.σ U 1))) pos) c).bind
        ((K.visibleClasses readers hreaders M hA hT hL).classOf (leftLift T.σ W (leftLift T.σ U 1))) = some cl ↔
        ∀ y, ∃ d, M.leftOf (selectedAt (T.word W (leftLift T.σ W (leftLift T.σ U 1))) pos) c = some d ∧
          twReadAt R laws T mat A readers (T.liftedReader readers hreaders) M d (leftLift T.σ W (leftLift T.σ U 1))
            (LiftedLetters.sepTest laws T mat A readers hreaders M (leftLift T.σ W (leftLift T.σ U 1))
              ((K.visibleClasses readers hreaders M hA hT hL).rep cl).2 y).1
            (LiftedLetters.sepTest laws T mat A readers hreaders M (leftLift T.σ W (leftLift T.σ U 1))
              ((K.visibleClasses readers hreaders M hA hT hL).rep cl).2 y).2.1 ≠ 0 := by
      intro pos
      cases hd : M.leftOf (selectedAt (T.word W (leftLift T.σ W (leftLift T.σ U 1))) pos) c with
      | none =>
          simp only [Option.bind_none, reduceCtorEq, false_and, exists_false, false_iff, not_forall]
          exact ⟨c, not_false⟩
      | some d =>
          rw [Option.bind_some]
          have hx : Relation.EqvGen (T.lineStep M) ((K.visibleClasses readers hreaders M hA hT hL).rep cl)
              (((K.visibleClasses readers hreaders M hA hT hL).rep cl).1, d) := by
            rw [hρ]
            exact Relation.EqvGen.trans _ _ _ hκ (eqvGen_of_reflTransGen (hreach pos d hd))
          have h1 := K.classOf_eq_iff_sepTest M hA hT hL cl d hx
          rw [hρ] at h1
          rw [h1]
          constructor
          · intro h y
            exact ⟨d, rfl, h y⟩
          · intro h y
            obtain ⟨d', hd', h'⟩ := h y
            cases Option.some.inj hd'
            exact h'
    have e : (fun t => ∃ pos, t = posCode hq (T.word W (leftLift T.σ W (leftLift T.σ U 1))) pos ∧
        (M.leftOf (selectedAt (T.word W (leftLift T.σ W (leftLift T.σ U 1))) pos) c).bind
          ((K.visibleClasses readers hreaders M hA hT hL).classOf (leftLift T.σ W (leftLift T.σ U 1))) = some cl) =
        (fun t => ∀ y, ∃ pos, t = posCode hq (T.word W (leftLift T.σ W (leftLift T.σ U 1))) pos ∧
          ∃ d, M.leftOf (selectedAt (T.word W (leftLift T.σ W (leftLift T.σ U 1))) pos) c = some d ∧
            twReadAt R laws T mat A readers (T.liftedReader readers hreaders) M d (leftLift T.σ W (leftLift T.σ U 1))
              (LiftedLetters.sepTest laws T mat A readers hreaders M (leftLift T.σ W (leftLift T.σ U 1))
                ((K.visibleClasses readers hreaders M hA hT hL).rep cl).2 y).1
              (LiftedLetters.sepTest laws T mat A readers hreaders M (leftLift T.σ W (leftLift T.σ U 1))
                ((K.visibleClasses readers hreaders M hA hT hL).rep cl).2 y).2.1 ≠ 0) := by
      funext t
      apply propext
      constructor
      · rintro ⟨pos, rfl, h⟩ y
        exact ⟨pos, rfl, (key pos).mp h y⟩
      · intro h
        obtain ⟨pos, rfl, -⟩ := h c
        refine ⟨pos, rfl, (key pos).mpr fun y => ?_⟩
        obtain ⟨pos', hpos', hy⟩ := h y
        rw [posCode_injective hq _ hpos'.symm] at hy
        exact hy
    rw [e]
    exact PreservesRelation.iInter fun y => K.loopTest_preserved hreaders M code hr hq hA hT hfam hidem U W posU hU
      hUc hW _ _ (LiftedLetters.sepTest laws T mat A readers hreaders M (leftLift T.σ W (leftLift T.σ U 1))
        ((K.visibleClasses readers hreaders M hA hT hL).rep cl).2 y).2.2 (hmem _)
  · rintro _ _ _ ⟨pos, -, hpos⟩
    exfalso
    obtain ⟨d, hd, hcl⟩ := Option.bind_eq_some_iff.mp hpos
    have hlift := (K.visibleClasses readers hreaders M hA hT hL).lift_eq _ d cl hcl
    have hrel := (K.visibleClasses_classOf_eq_iff M hA hT hL _ _ d _).mp
      (hcl.trans ((K.visibleClasses readers hreaders M hA hT hL).classOf_rep cl).symm)
    exact hcase ⟨Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hrel.1)
      (Relation.EqvGen.symm _ _ (eqvGen_of_reflTransGen (hreach pos d hd))), hlift⟩

end Preserved

end LoopCaps

end SymPlGH.Evaluation.Odd.Record
