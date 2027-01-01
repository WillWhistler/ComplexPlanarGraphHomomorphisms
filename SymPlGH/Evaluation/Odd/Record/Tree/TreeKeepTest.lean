module

public import SymPlGH.Evaluation.Odd.Record.Tree.TreeJoinBonds
public import SymPlGH.Problem.Record.RecordFirstExtendible

/-!
# The keep test of a tree step as the support of a fixed-table record tree

Lemmas 12.7 and 12.8 (tree rule: at the root one tests whether the scalar functional is nonzero on any
candidate), Theorem 15.20 and Lemma 15.23.

The partial tree after a step is represented by its complete parts (`codeRep_treePart`); their juxtaposition on node
numbers, with the chain of the positions as leaf matrices (`keepLeaf`) and a unary closure reading the bond value at
a left line `ρ` against a column `s` of `L_h` (`keepClose`), is a fixed-table record tree (`keepTree`) whose
completions are the letter codes of the positions with `s` and `ρ`. Its support is the existence of a column of `L_h`
not killed by the represented map (`keepTree_support`).

* `DTree.choicesOK_iff`, `DTree.tagsFit_of_leafTypes`.
* `oOfTag`, `tagOfO`, `choiceBound`, `leafAllowed`, `bondN`, `bondB`, `bondBounds_coded`.
* `keepLeaf`, `keepClose`, `keepTables`, `keepTree`, `keepTree_support`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

namespace DTree

variable {K : Type} {A : DAlphabet K} {Ch Lf : Type} (tagAt : ℕ → Lf) (allowed : Lf → List Ch)

mutual
/-- **Permitted choices at the leaves**, leaf by leaf, for a tree whose nodes have outputs. -/
theorem choicesOK_iff (hout : ∀ k, A.outputs k ≠ []) (y : ℕ → Ch) : ∀ (T : DTree A.node) (p : ℕ), WF A T →
    (ChoicesOK tagAt allowed y T p ↔ ∀ q < T.leaves, y (p + q) ∈ allowed (tagAt (p + q)))
  | leaf, p, _ => by
    change y p ∈ allowed (tagAt p) ↔ ∀ q < 1, y (p + q) ∈ allowed (tagAt (p + q))
    exact ⟨fun h q hq => by rw [show q = 0 by omega, Nat.add_zero]; exact h, fun h => h 0 Nat.one_pos⟩
  | node k [], _, hw => absurd (List.length_eq_zero_iff.mp hw.1) (hout k)
  | node k (c :: cs), p, hw => by
    change (ChoicesOK tagAt allowed y c p ∧ ChoicesOKL tagAt allowed y cs (p + c.leaves)) ↔
      ∀ q < c.leaves + leavesL cs, y (p + q) ∈ allowed (tagAt (p + q))
    rw [choicesOK_iff hout y c p hw.2.1, choicesOKL_iff hout y cs (p + c.leaves) hw.2.2]
    constructor
    · rintro ⟨h1, h2⟩ q hq
      by_cases hqc : q < c.leaves
      · exact h1 q hqc
      · have := h2 (q - c.leaves) (by omega)
        rwa [show p + c.leaves + (q - c.leaves) = p + q by omega] at this
    · intro h
      exact ⟨fun q hq => h q (by omega), fun q hq => by
        have := h (c.leaves + q) (by omega)
        rwa [show p + (c.leaves + q) = p + c.leaves + q by omega] at this⟩
/-- Permitted choices at the leaves of a list of trees, leaf by leaf. -/
theorem choicesOKL_iff (hout : ∀ k, A.outputs k ≠ []) (y : ℕ → Ch) : ∀ (cs : List (DTree A.node)) (p : ℕ),
    WFL A cs → (ChoicesOKL tagAt allowed y cs p ↔ ∀ q < leavesL cs, y (p + q) ∈ allowed (tagAt (p + q)))
  | [], _, _ => ⟨fun _ q hq => absurd hq (Nat.not_lt_zero q), fun _ => trivial⟩
  | c :: cs, p, hw => by
    change (ChoicesOK tagAt allowed y c p ∧ ChoicesOKL tagAt allowed y cs (p + c.leaves)) ↔
      ∀ q < c.leaves + leavesL cs, y (p + q) ∈ allowed (tagAt (p + q))
    rw [choicesOK_iff hout y c p hw.1, choicesOKL_iff hout y cs (p + c.leaves) hw.2]
    constructor
    · rintro ⟨h1, h2⟩ q hq
      by_cases hqc : q < c.leaves
      · exact h1 q hqc
      · have := h2 (q - c.leaves) (by omega)
        rwa [show p + c.leaves + (q - c.leaves) = p + q by omega] at this
    · intro h
      exact ⟨fun q hq => h q (by omega), fun q hq => by
        have := h (c.leaves + q) (by omega)
        rwa [show p + (c.leaves + q) = p + c.leaves + q by omega] at this⟩
end

variable (tagDim : Lf → ℕ)

mutual
/-- **The tags fit the leaves** when the dimension of the tag of every leaf is that of its edge type. -/
theorem tagsFit_of_leafTypes : ∀ (T : DTree A.node) (p : ℕ) (t : A.edge), WF A T →
    (∀ q e, (leafTypes A t T)[q]? = some e → tagDim (tagAt (p + q)) = A.dim e) →
    TagsFit tagDim tagAt T p t
  | leaf, p, t, _, h => by
    show tagDim (tagAt p) = A.dim t
    exact h 0 t rfl
  | node k cs, p, _, hw, h => tagsFitL_of_leafTypes (A.outputs k) cs p hw.1 hw.2 fun q e he => h q e he
/-- The tags fit the leaves of a list of trees. -/
theorem tagsFitL_of_leafTypes : ∀ (ts : List A.edge) (cs : List (DTree A.node)) (p : ℕ),
    ts.length = cs.length → WFL A cs →
    (∀ q e, (leafTypesL A ts cs)[q]? = some e → tagDim (tagAt (p + q)) = A.dim e) →
    TagsFitL tagDim tagAt ts cs p
  | [], cs, _, _, _, _ => by cases cs <;> trivial
  | _ :: _, [], _, _, _, _ => trivial
  | t :: ts, c :: cs, p, hl, hw, h => by
    have hc := length_leafTypes A t c hw.1
    refine ⟨tagsFit_of_leafTypes c p t hw.1 fun q e he => ?_,
      tagsFitL_of_leafTypes ts cs (p + c.leaves) (by simpa using hl) hw.2 fun q e he => ?_⟩
    · have hq : q < (leafTypes A t c).length := (List.getElem?_eq_some_iff.mp he).1
      exact h q e (by
        change (leafTypes A t c ++ leafTypesL A ts cs)[q]? = some e
        rw [List.getElem?_append_left hq, he])
    · have := h (c.leaves + q) e (by
        change (leafTypes A t c ++ leafTypesL A ts cs)[c.leaves + q]? = some e
        rw [List.getElem?_append_right (by rw [hc]; omega), hc, Nat.add_sub_cancel_left, he])
      rwa [show p + (c.leaves + q) = p + c.leaves + q by omega] at this
end

end DTree

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws)

/-! ## Leaf tags and local choices -/

/-- **The position type of a leaf tag** (the number `ocode`). -/
def oOfTag (t : Fin (R.letters + 1)) : Option (Fin R.letters) :=
  if h : t.val = 0 then none else some ⟨t.val - 1, by omega⟩

/-- **The leaf tag of a position type.** -/
def tagOfO (o : Option (Fin R.letters)) : Fin (R.letters + 1) := ⟨R.ocode o, R.ocode_lt o⟩

/-- Decoding the tag of an optional letter recovers it. -/
theorem oOfTag_tagOfO (o : Option (Fin R.letters)) : R.oOfTag (R.tagOfO o) = o := by
  cases o with
  | none => rfl
  | some a => simp [oOfTag, tagOfO, ocode]

/-- **The number of local choices**: the letter codes and the pairs of columns of `R`. -/
def choiceBound : ℕ := (∑ a, R.letterDim a) + R.rdim * R.rdim + 1

/-- Every letter dimension is below the choice bound. -/
theorem letterDim_lt_choiceBound (a : Fin R.letters) : R.letterDim a < R.choiceBound := by
  have := Finset.single_le_sum (f := R.letterDim) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
  unfold choiceBound
  omega

/-- The square of the register dimension is below the choice bound. -/
theorem rdim_sq_lt_choiceBound : R.rdim * R.rdim < R.choiceBound := by
  unfold choiceBound
  omega

/-- The choice `0`. -/
def choice0 : Fin R.choiceBound := ⟨0, by unfold choiceBound; omega⟩

/-- **The permitted choices at a leaf**: the letter codes of its letter, or the choice `0` at a multiplier
position. -/
def leafAllowed (t : Fin (R.letters + 1)) : List (Fin R.choiceBound) :=
  match R.oOfTag t with
  | none => [R.choice0]
  | some a => (List.finRange R.choiceBound).filter fun y => y.val < R.letterDim a

/-- A value is allowed at a letter leaf exactly when it is below the letter dimension. -/
theorem mem_leafAllowed_some (a : Fin R.letters) (y : Fin R.choiceBound) :
    y ∈ R.leafAllowed (R.tagOfO (some a)) ↔ y.val < R.letterDim a := by
  simp [leafAllowed, R.oOfTag_tagOfO]

/-- The dimension of the position of a leaf tag. -/
def tagDimO (t : Fin (R.letters + 1)) : ℕ := R.posDim (R.oOfTag t)

/-- **The leaf tags of a list of position types.** -/
def tagsOf (ts : List (Option (Fin R.letters))) (q : ℕ) : Fin (R.letters + 1) := R.tagOfO (ts.getD q none)

/-! ## The letter codes of the leaves -/

/-- **The letter codes read at the letter positions** from choices at the leaves. -/
def xsOf : List (Option (Fin R.letters)) → (ℕ → Fin R.choiceBound) → List ℕ
  | [], _ => []
  | none :: ts, y => xsOf ts fun q => y (q + 1)
  | some _ :: ts, y => (y 0).val :: xsOf ts fun q => y (q + 1)

/-- The values of the slots have one entry per letter. -/
theorem length_xsOf : ∀ (ts : List (Option (Fin R.letters))) (y : ℕ → Fin R.choiceBound),
    (R.xsOf ts y).length = R.nLetters ts
  | [], _ => rfl
  | none :: ts, y => by simp [xsOf, length_xsOf ts, nLetters]
  | some _ :: ts, y => by simp [xsOf, length_xsOf ts, nLetters]

/-- The letter code at `q + 1` of `o :: ts` is the letter code at `q` of the rest. -/
theorem letterCodeAt_cons_succ (o : Option (Fin R.letters)) (ts : List (Option (Fin R.letters)))
    (xs : List ℕ) (q : ℕ) :
    R.letterCodeAt (o :: ts) xs (q + 1) =
      R.letterCodeAt ts (if o.isSome then xs.tail else xs) q := by
  cases o with
  | none => simp [letterCodeAt, nLetters, List.take_succ_cons]
  | some a =>
    cases xs with
    | nil => simp [letterCodeAt, nLetters, List.take_succ_cons]
    | cons y xs => simp [letterCodeAt, nLetters, List.take_succ_cons]

/-- **The letter codes of the choices are read back at the letter positions.** -/
theorem letterCodeAt_xsOf : ∀ (ts : List (Option (Fin R.letters))) (y : ℕ → Fin R.choiceBound) (q : ℕ)
    (a : Fin R.letters), ts[q]? = some (some a) → R.letterCodeAt ts (R.xsOf ts y) q = (y q).val
  | [], _, _, _, h => by simp at h
  | o :: ts, y, 0, a, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp [letterCodeAt, xsOf, nLetters]
  | none :: ts, y, q + 1, a, h => by
    rw [R.letterCodeAt_cons_succ]
    exact letterCodeAt_xsOf ts (fun q => y (q + 1)) q a (by simpa using h)
  | some b :: ts, y, q + 1, a, h => by
    rw [R.letterCodeAt_cons_succ]
    exact letterCodeAt_xsOf ts (fun q => y (q + 1)) q a (by simpa using h)

/-- **Choices permitted at the leaves give letter codes below the dimensions of the letters.** -/
theorem xsOf_lt : ∀ (ts : List (Option (Fin R.letters))) (y : ℕ → Fin R.choiceBound),
    (∀ q < ts.length, y q ∈ R.leafAllowed (R.tagsOf ts q)) →
    ∀ i (h : i < (R.xsOf ts y).length), (R.xsOf ts y)[i] <
      R.letterDim ((ts.filterMap id)[i]'(by rw [R.length_xsOf] at h; exact h))
  | [], _, _, i, h => by simp [xsOf] at h
  | none :: ts, y, hy, i, h => by
    simp only [xsOf] at h ⊢
    exact xsOf_lt ts (fun q => y (q + 1)) (fun q hq => by
      have := hy (q + 1) (by simp; omega)
      simpa [tagsOf] using this) i h
  | some a :: ts, y, hy, 0, _ => by
    have := hy 0 (by simp)
    simp only [tagsOf, List.getD_cons_zero] at this
    simpa [xsOf, R.mem_leafAllowed_some] using this
  | some a :: ts, y, hy, i + 1, h => by
    simp only [xsOf, List.length_cons] at h
    simp only [xsOf, List.getElem_cons_succ, id]
    exact xsOf_lt ts (fun q => y (q + 1)) (fun q hq => by
      have := hy (q + 1) (by simp; omega)
      simpa [tagsOf] using this) i (by omega)

/-- **The choices at the leaves of letter codes**: the code at a letter position, `0` at a multiplier position. -/
def yOf (ts : List (Option (Fin R.letters))) (xs : List ℕ) (q : ℕ) : Fin R.choiceBound :=
  match ts.getD q none with
  | none => R.choice0
  | some _ => ⟨R.letterCodeAt ts xs q % R.choiceBound, Nat.mod_lt _ (by unfold choiceBound; omega)⟩

/-- The letter at the `q`-th slot is the entry of the letters at the count of earlier letters. -/
theorem nLetters_take_lt (ts : List (Option (Fin R.letters))) (q : ℕ) (a : Fin R.letters)
    (h : ts[q]? = some (some a)) :
    R.nLetters (ts.take q) < R.nLetters ts ∧ (ts.filterMap id)[R.nLetters (ts.take q)]? = some a := by
  induction ts generalizing q with
  | nil => simp at h
  | cons o ts ih =>
    cases q with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp [nLetters]
    | succ q =>
      have h' : ts[q]? = some (some a) := by simpa using h
      obtain ⟨h1, h2⟩ := ih q h'
      cases o with
      | none => simpa [nLetters, List.take_succ_cons] using ⟨h1, h2⟩
      | some b =>
        refine ⟨by simpa [nLetters, List.take_succ_cons] using h1, ?_⟩
        simpa [nLetters, List.take_succ_cons] using h2

/-- **The letter codes of the letter coordinates of a word** are below the dimensions of its letters. -/
theorem wordCodes_lt : ∀ (w : List (Fin R.letters)) (x : WordIdx R.letterDim w) (i : ℕ)
    (h : i < (R.wordCodes w x).length),
    (R.wordCodes w x)[i] < R.letterDim (w[i]'(by rw [R.length_wordCodes] at h; exact h))
  | [], _, i, h => by simp [wordCodes] at h
  | a :: w, (y, x), 0, _ => by simp [wordCodes]
  | a :: w, (y, x), i + 1, h => by
    simp only [wordCodes, List.getElem_cons_succ]
    exact wordCodes_lt w x i (by simpa [wordCodes] using h)

/-- **Letter codes below the dimensions of the letters are the codes of letter coordinates.** -/
theorem exists_wordCodes : ∀ (w : List (Fin R.letters)) (xs : List ℕ) (hl : xs.length = w.length),
    (∀ i (h : i < xs.length), xs[i] < R.letterDim (w[i]'(by rw [← hl]; exact h))) →
    ∃ x : WordIdx R.letterDim w, R.wordCodes w x = xs
  | [], [], _, _ => ⟨(), rfl⟩
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl
  | a :: w, c :: xs, hl, h => by
    obtain ⟨x, hx⟩ := exists_wordCodes w xs (by simpa using hl) fun i hi => by
      have := h (i + 1) (by simp; omega)
      simpa using this
    have h0 : c < R.letterDim a := h 0 (by simp)
    exact ⟨(⟨c, h0⟩, x), by simp [wordCodes, hx]⟩

/-- **The letter code at a letter position of the code of letter coordinates** is below the dimension of the
letter. -/
theorem letterCodeAt_wordCodes_lt (ts : List (Option (Fin R.letters))) (w : List (Fin R.letters))
    (hw : ts.filterMap id = w) (x : WordIdx R.letterDim w) (q : ℕ) (a : Fin R.letters)
    (h : ts[q]? = some (some a)) : R.letterCodeAt ts (R.wordCodes w x) q < R.letterDim a := by
  obtain ⟨h1, h2⟩ := R.nLetters_take_lt ts q a h
  have hlen : R.nLetters (ts.take q) < (R.wordCodes w x).length := by
    rw [R.length_wordCodes, ← hw]
    exact h1
  rw [hw] at h2
  obtain ⟨hi, hwa⟩ := List.getElem?_eq_some_iff.mp h2
  unfold letterCodeAt
  rw [List.getD_eq_getElem _ _ hlen]
  have := R.wordCodes_lt w x _ hlen
  rwa [hwa] at this

/-- **The choices of letter codes are permitted**, and read the codes at the letter positions. -/
theorem yOf_spec (ts : List (Option (Fin R.letters))) (xs : List ℕ)
    (hxs : ∀ q a, ts[q]? = some (some a) → R.letterCodeAt ts xs q < R.letterDim a) :
    (∀ q < ts.length, R.yOf ts xs q ∈ R.leafAllowed (R.tagsOf ts q)) ∧
      ∀ q a, ts[q]? = some (some a) → (R.yOf ts xs q).val = R.letterCodeAt ts xs q := by
  constructor
  · intro q hq
    unfold yOf tagsOf
    rcases ho : ts.getD q none with _ | a
    · simp [leafAllowed, tagOfO, oOfTag, ocode]
    · have hq' : ts[q]? = some (some a) := by
        rw [List.getD_eq_getElem?_getD] at ho
        rw [List.getElem?_eq_getElem hq] at ho ⊢
        simpa using ho
      have hlt := hxs q a hq'
      rw [R.mem_leafAllowed_some]
      simp only
      rw [Nat.mod_eq_of_lt (lt_trans hlt (R.letterDim_lt_choiceBound a))]
      exact hlt
  · intro q a hq
    have ho : ts.getD q none = some a := by
      rw [List.getD_eq_getElem?_getD, hq]
      rfl
    unfold yOf
    rw [ho]
    exact Nat.mod_eq_of_lt (lt_trans (hxs q a hq) (R.letterDim_lt_choiceBound a))

/-- **Every node type has outputs.** -/
theorem dOutputs_ne_nil (ν : DNode R) : R.dOutputs ν ≠ [] := by
  cases ν <;> simp [dOutputs, canonEdges, canon, slotTypes]

/-! ## The tables of the keep test -/

variable {d : ℕ} (pc : R.Perms → Fin d)

/-- The products of the dimensions of the first children of a node number. -/
def prefSum (n : Fin (8 * R.dpayBound d)) : ℕ :=
  ((List.range ((DTree.childDims (R.codedAlphabet laws pc) n).length + 1)).map
    fun i => ((DTree.childDims (R.codedAlphabet laws pc) n).take i).prod).sum

/-- **The bound of the indices of the messages**: the dimensions of the edges and the products of the dimensions
of the first children of the nodes. -/
def bondN : ℕ := (∑ n, R.prefSum laws pc n) + ∑ t : Option (Option (Fin R.letters)), R.dEdgeDim t

/-- **The bound of the numbers of outputs.** -/
def bondB : ℕ := ∑ n : Fin (8 * R.dpayBound d), ((R.codedAlphabet laws pc).outputs n).length

/-- Every edge dimension is at most the bond dimension. -/
theorem dEdgeDim_le_bondN (t : Option (Option (Fin R.letters))) : R.dEdgeDim t ≤ R.bondN laws pc := by
  have := Finset.single_le_sum (f := R.dEdgeDim) (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
  unfold bondN
  omega

/-- The bond dimension is positive. -/
theorem bondN_pos : 0 < R.bondN laws pc := lt_of_lt_of_le Nat.one_pos (R.dEdgeDim_le_bondN laws pc none)

/-- **The bounds of the record trees on node numbers.** -/
theorem bondBounds_coded : DTree.BondBounds (R.codedAlphabet laws pc) (R.bondN laws pc) (R.bondB laws pc) := by
  refine ⟨fun t => R.dEdgeDim_le_bondN laws pc t, fun n => ⟨fun i => ?_, ?_⟩⟩
  · have key : ∀ i ≤ (DTree.childDims (R.codedAlphabet laws pc) n).length,
        ((DTree.childDims (R.codedAlphabet laws pc) n).take i).prod ≤ R.bondN laws pc := by
      intro i hi
      have h1 : ((DTree.childDims (R.codedAlphabet laws pc) n).take i).prod ≤ R.prefSum laws pc n :=
        List.le_sum_of_mem (List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩)
      have h2 := Finset.single_le_sum (f := R.prefSum laws pc) (fun _ _ => Nat.zero_le _) (Finset.mem_univ n)
      unfold bondN
      omega
    rcases Nat.lt_or_ge i (DTree.childDims (R.codedAlphabet laws pc) n).length with h | h
    · exact key i h.le
    · rw [List.take_of_length_le h]
      have := key _ le_rfl
      rwa [List.take_length] at this
  · have := Finset.single_le_sum (f := fun n : Fin (8 * R.dpayBound d) => ((R.codedAlphabet laws pc).outputs n).length)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ n)
    unfold bondB
    omega

/-- The width of the messages of the keep test. -/
abbrev keepWidth : ℕ := Fintype.card (Fin (R.bondN laws pc) × R.Reg × R.Reg)

/-- **The leaf matrices of the keep test**: the chain of the positions. -/
def keepLeaf (t : Fin (R.letters + 1)) (y : Fin R.choiceBound) (c : ℕ) : Matrix R.Reg R.Reg L.K :=
  R.chainLeaf laws (R.oOfTag t) y.val c

/-- **The closure of the keep test**: at the index `i₀`, the bond value at the input index `0` and the left line
`ρ`, read against the column `s` of `L_h` on the right line; the choice is `s + rdim ρ`. -/
def keepClose (i₀ : Fin (R.keepWidth laws pc)) (_ : Fin 1) (ch : Fin R.choiceBound)
    (o x : Fin (R.keepWidth laws pc)) : L.K :=
  if h : o = i₀ ∧ ch.val < R.rdim * R.rdim ∧ ((DTree.bondEquiv (R.bondN laws pc) R.Reg).symm x).1.val = 0 ∧
      ((DTree.bondEquiv (R.bondN laws pc) R.Reg).symm x).2.1.val = ch.val / R.rdim then
    R.leftMul R.root ((DTree.bondEquiv (R.bondN laws pc) R.Reg).symm x).2.2
      ⟨ch.val % R.rdim, Nat.mod_lt _ (Nat.pos_of_ne_zero fun h0 => by simp [h0] at h)⟩
  else 0

/-- **The tables of the keep test.** -/
def keepTables (i₀ : Fin (R.keepWidth laws pc)) :
    FixedRecordTables L.K (Fin R.choiceBound) (Fin (R.letters + 1)) (Fin (8 * R.dpayBound d) ⊕ Fin 1)
      ((Fin (8 * R.dpayBound d) × Fin (R.bondB laws pc + 1)) ⊕ Fin 1) (R.keepWidth laws pc) :=
  DTree.bondTables (R.codedAlphabet laws pc) R.tagDimO (R.keepLeaf laws) (R.bondN laws pc) (R.bondB laws pc)
    (R.keepClose laws pc i₀) fun _ _ _ _ _ => 0

/-- The choices of the closure: the pairs of columns of `R`. -/
def closeChoices : List (Fin R.choiceBound) :=
  (List.finRange R.choiceBound).filter fun ch => ch.val < R.rdim * R.rdim

/-- **The record tree of the keep test** of a list of complete parts: their juxtaposition on node numbers, closed
at the root. -/
def keepTree (As : List (DTree (DNode R) × List (Option (Fin R.letters)))) :
    FixedRecordTree (Fin R.choiceBound) (Fin (R.letters + 1)) (Fin (8 * R.dpayBound d) ⊕ Fin 1)
      ((Fin (8 * R.dpayBound d) × Fin (R.bondB laws pc + 1)) ⊕ Fin 1) :=
  .unary (Sum.inr 0) R.closeChoices
    (DTree.fixedOf (A := R.codedAlphabet laws pc) (B := R.bondB laws pc) (U := Fin 1) (Bx := Fin 1)
      (R.tagsOf (R.joinT laws As).2) R.leafAllowed R.choice0 ((R.joinT laws As).1.mapNode (R.encN pc)) 0)

/-- **The closure reads the bond value at the input index `0` and the left line `ρ` against the column `s`.** -/
theorem keepClose_read (i₀ : Fin (R.keepWidth laws pc)) (ch : Fin R.choiceBound) (hch : ch.val < R.rdim * R.rdim)
    (F : ℕ → Matrix R.Reg R.Reg L.K) :
    (R.keepTables laws pc i₀).unaryMap (Sum.inr 0) ch (DTree.bondVec (R.bondN laws pc) F) i₀ =
      ∑ τ, R.leftMul R.root τ ⟨ch.val % R.rdim, Nat.mod_lt _ (Nat.pos_of_ne_zero fun h0 => by simp [h0] at hch)⟩ *
        F 0 ⟨ch.val / R.rdim,
          (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero fun h0 => by simp [h0] at hch)).mpr hch⟩ τ := by
  have hr : 0 < R.rdim := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hch
  set s0 : R.Reg := ⟨ch.val % R.rdim, Nat.mod_lt _ hr⟩
  set G : Fin (R.bondN laws pc) × R.Reg × R.Reg → L.K := fun p =>
    (if p.1.val = 0 ∧ p.2.1.val = ch.val / R.rdim then R.leftMul R.root p.2.2 s0 else 0) * F p.1.val p.2.1 p.2.2
  have hterm : ∀ j, (R.keepTables laws pc i₀).unary (Sum.inr 0) ch i₀ j * DTree.bondVec (R.bondN laws pc) F j =
      G ((DTree.bondEquiv (R.bondN laws pc) R.Reg).symm j) := by
    intro j
    change R.keepClose laws pc i₀ 0 ch i₀ j * _ = _
    unfold keepClose
    by_cases hc : ((DTree.bondEquiv (R.bondN laws pc) R.Reg).symm j).1.val = 0 ∧
        ((DTree.bondEquiv (R.bondN laws pc) R.Reg).symm j).2.1.val = ch.val / R.rdim
    · rw [dite_eq_left ⟨rfl, hch, hc⟩]
      simp only [DTree.bondVec, G, hc, and_self, ↓reduceIte]
      rfl
    · rw [dite_eq_right fun h => hc h.2.2]
      simp only [G, hc, ↓reduceIte, zero_mul]
  rw [FixedRecordTables.unaryMap_apply, Finset.sum_congr rfl fun j _ => hterm j, DTree.sum_bondIdx G]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single ⟨0, R.bondN_pos laws pc⟩]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single ⟨ch.val / R.rdim, (Nat.div_lt_iff_lt_mul hr).mpr hch⟩]
    · refine Finset.sum_congr rfl fun τ _ => ?_
      simp only [G, and_self, ↓reduceIte]
    · intro ρ _ hρ
      refine Finset.sum_eq_zero fun τ _ => ?_
      simp only [G]
      rw [ite_eq_right fun h => hρ (Fin.ext h.2), zero_mul]
    · simp
  · intro J _ hJ
    refine Finset.sum_eq_zero fun p _ => ?_
    simp only [G]
    rw [ite_eq_right fun h => hJ (Fin.ext h.1), zero_mul]
  · simp

/-- **The bond value of the juxtaposition of the complete parts at letter codes** is the chain through the parts. -/
theorem keep_semB (hpc : Function.Injective pc) (As : List (DTree (DNode R) × List (Option (Fin R.letters))))
    (hf : ∀ A ∈ As, R.TreeFacts laws A) (y : ℕ → Fin R.choiceBound) (xs : List ℕ)
    (hxs : xs.length = R.lettersL As)
    (hy : ∀ q a, (R.joinT laws As).2[q]? = some (some a) →
      (y q).val = R.letterCodeAt (R.joinT laws As).2 xs q) (ρ τ : R.Reg) :
    DTree.semB (R.codedAlphabet laws pc) (DTree.leafMats (R.keepLeaf laws) (R.tagsOf (R.joinT laws As).2) y)
        (R.dEdgeDim none) ((R.joinT laws As).1.mapNode (R.encN pc)) 0 0 ρ τ =
      R.partsChain laws As ρ.val τ.val xs := by
  obtain ⟨hwf, -, hdims, -, -⟩ := R.treeFacts_joinT laws As hf
  have hn : R.nLetters (R.joinT laws As).2 = R.lettersL As := by
    rw [nLetters, R.joinT_letters, R.length_wordL]
  have e := R.semB_eq_semA laws hpc (R.joinT laws As).1 (R.joinT laws As).2 1 0 xs
    (DTree.leafMats (R.keepLeaf laws) (R.tagsOf (R.joinT laws As).2) y) 0 ρ τ hwf hdims (by rw [hxs, hn])
    fun i _ c => ?_
  · change DTree.semB (R.codedAlphabet laws pc)
      (DTree.leafMats (R.keepLeaf laws) (R.tagsOf (R.joinT laws As).2) y) 1
      ((R.joinT laws As).1.mapNode (R.encN pc)) 0 0 ρ τ = _
    rw [e]
    exact R.semA_joinT laws As ρ.val τ.val xs hf ρ.isLt hxs
  · rw [Nat.zero_add]
    simp only [DTree.leafMats, keepLeaf, tagsOf, R.oOfTag_tagOfO]
    rcases ho : (R.joinT laws As).2.getD i none with _ | a
    · rfl
    · have hq : (R.joinT laws As).2[i]? = some (some a) := by
        rw [List.getD_eq_getElem?_getD] at ho
        rcases hi : (R.joinT laws As).2[i]? with _ | o
        · rw [hi] at ho
          simp at ho
        · rw [hi] at ho
          simp only [Option.getD_some] at ho
          rw [ho]
      rw [hy i a hq]

/-- **The support of the keep test**: some completion of the record tree of a list of complete parts reads a
nonzero value exactly when some column `s` of `L_h`, some left line `ρ` and some letter coordinates `x` of the word
of the parts give a nonzero reading of the chain through the parts. -/
theorem keepTree_support (hpc : Function.Injective pc) {w : List (Fin R.letters)}
    (As : List (DTree (DNode R) × List (Option (Fin R.letters)))) (hf : ∀ A ∈ As, R.TreeFacts laws A)
    (hw : R.wordL As = w) (i₀ : Fin (R.keepWidth laws pc)) :
    (∃ a : (R.keepTree laws pc As).Completion,
        (R.keepTree laws pc As).message (R.keepTables laws pc i₀) a i₀ ≠ 0) ↔
      ∃ (s ρ : R.Reg) (x : WordIdx R.letterDim w),
        ∑ τ, R.leftMul R.root τ s * R.partsChain laws As ρ.val τ.val (R.wordCodes w x) ≠ 0 := by
  classical
  obtain ⟨hwf, hlv, -, -, htys⟩ := R.treeFacts_joinT laws As hf
  have hts : (R.joinT laws As).2.filterMap id = w := by rw [R.joinT_letters, hw]
  have hT'wf : DTree.WF (R.codedAlphabet laws pc) ((R.joinT laws As).1.mapNode (R.encN pc)) :=
    R.wf_mapNode laws hpc _ hwf
  have hout : ∀ k, (R.codedAlphabet laws pc).outputs k ≠ [] := fun k => R.dOutputs_ne_nil _
  have hleaves : ((R.joinT laws As).1.mapNode (R.encN pc)).leaves = (R.joinT laws As).2.length := by
    rw [DTree.leaves_mapNode, hlv]
  have hn : R.nLetters (R.joinT laws As).2 = R.lettersL As := by
    rw [nLetters, R.joinT_letters, R.length_wordL]
  have hfit : DTree.TagsFit (A := R.codedAlphabet laws pc) R.tagDimO (R.tagsOf (R.joinT laws As).2)
      ((R.joinT laws As).1.mapNode (R.encN pc)) 0 none := by
    refine DTree.tagsFit_of_leafTypes _ _ _ 0 none hT'wf fun q e he => ?_
    rw [R.leafTypes_mapNode laws hpc, htys, List.getElem?_map] at he
    obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp he
    simp only [Nat.zero_add, tagDimO, tagsOf, List.getD_eq_getElem?_getD, ho, Option.getD_some, R.oOfTag_tagOfO]
    rfl
  have hiff := fun (ch : Fin R.choiceBound) => DTree.exists_message_iff (A := R.codedAlphabet laws pc)
    (tagDim := R.tagDimO) (leafMat := R.keepLeaf laws) (U := Fin 1) (Bx := Fin 1) (uX := R.keepClose laws pc i₀)
    (bX := fun _ _ _ _ _ => (0 : L.K)) (R.tagsOf (R.joinT laws As).2) R.leafAllowed R.choice0
    (R.bondBounds_coded laws pc) ((R.joinT laws As).1.mapNode (R.encN pc)) 0 none hT'wf hfit
    fun v => (R.keepTables laws pc i₀).unaryMap (Sum.inr 0) ch v i₀
  constructor
  · rintro ⟨⟨⟨ch, hch⟩, a'⟩, ha⟩
    have hch' : ch.val < R.rdim * R.rdim := by simpa [closeChoices] using hch
    obtain ⟨y, hy, hr⟩ := (hiff ch).mp ⟨a', ha⟩
    have hok := (DTree.choicesOK_iff _ _ hout y _ 0 hT'wf).mp hy
    simp only [Nat.zero_add, hleaves] at hok
    have hlen : (R.xsOf (R.joinT laws As).2 y).length = w.length := by
      rw [R.length_xsOf, hn, ← R.length_wordL, hw]
    obtain ⟨x, hx⟩ := R.exists_wordCodes w (R.xsOf (R.joinT laws As).2 y) hlen fun i h => by
      have := R.xsOf_lt (R.joinT laws As).2 y hok i h
      simp only [hts] at this
      exact this
    refine ⟨⟨ch.val % R.rdim, Nat.mod_lt _ (Nat.pos_of_ne_zero fun h0 => by simp [h0] at hch')⟩,
      ⟨ch.val / R.rdim, (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero fun h0 => by simp [h0] at hch')).mpr hch'⟩,
      x, ?_⟩
    rw [R.keepClose_read laws pc i₀ ch hch'] at hr
    simp only [R.keep_semB laws pc hpc As hf y _ (by rw [R.length_xsOf, hn])
      (fun q a hq => (R.letterCodeAt_xsOf _ y q a hq).symm)] at hr
    rw [hx]
    exact hr
  · rintro ⟨s, ρ, x, hsum⟩
    have hrs : s.val + R.rdim * ρ.val < R.rdim * R.rdim := by
      have := s.isLt
      have := ρ.isLt
      nlinarith
    let ch : Fin R.choiceBound := ⟨s.val + R.rdim * ρ.val, lt_trans hrs (R.rdim_sq_lt_choiceBound)⟩
    have hr0 : 0 < R.rdim := lt_of_le_of_lt (Nat.zero_le _) s.isLt
    have hcs : ch.val % R.rdim = s.val := by
      simp only [ch]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt s.isLt]
    have hcρ : ch.val / R.rdim = ρ.val := by
      simp only [ch]
      rw [Nat.add_mul_div_left _ _ hr0, Nat.div_eq_of_lt s.isLt, Nat.zero_add]
    have hxs := fun q a hq => R.letterCodeAt_wordCodes_lt (R.joinT laws As).2 w hts x q a hq
    obtain ⟨hyok, hyval⟩ := R.yOf_spec (R.joinT laws As).2 (R.wordCodes w x) hxs
    have hy : DTree.ChoicesOK (A := R.codedAlphabet laws pc) (R.tagsOf (R.joinT laws As).2) R.leafAllowed
        (R.yOf (R.joinT laws As).2 (R.wordCodes w x)) ((R.joinT laws As).1.mapNode (R.encN pc)) 0 := by
      rw [DTree.choicesOK_iff _ _ hout _ _ 0 hT'wf]
      intro q hq
      rw [Nat.zero_add]
      exact hyok q (by rwa [hleaves] at hq)
    obtain ⟨a', ha'⟩ := (hiff ch).mpr ⟨_, hy, by
      rw [R.keepClose_read laws pc i₀ ch hrs]
      simp only [R.keep_semB laws pc hpc As hf _ (R.wordCodes w x)
        (by rw [R.length_wordCodes, ← hw, R.length_wordL]) hyval]
      have e1 : (⟨ch.val % R.rdim, Nat.mod_lt _ hr0⟩ : R.Reg) = s := Fin.ext hcs
      simp only [e1, hcρ]
      exact hsum⟩
    exact ⟨(⟨ch, by simp [closeChoices, ch, hrs]⟩, a'), ha'⟩

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
