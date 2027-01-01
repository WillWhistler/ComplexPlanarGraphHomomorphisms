module

public import SymPlGH.Evaluation.Odd.Record.Tree.TreeSameTest

/-!
# The support of the kernel test of a tree step

Lemmas 12.7, 12.8 and 15.23 (at the root, test whether the scalar functional is
nonzero on any candidate).

Some completion of the record tree of the kernel test reads a nonzero value exactly when some columns `s`, `s'` of
`L_h` and some letter coordinates left and right of the window give a nonzero pairing, over the window lines and
letters, of the closed ladder bond value of the first parts with the conjugate of that of the second
(`sameTree_support`). The letter codes of the leaves of a ladder tree are read back as the codes of all letters of the
word, the window letter carrying the code `0` (`xsOf_prop`, `leafMats_same`, `semB_same`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws)

/-- **The letter codes read from the choices satisfy what the choices satisfy at the letter positions.** -/
theorem xsOf_prop (P : ℕ → Fin R.letters → ℕ → Prop) : ∀ (ts : List (Option (Fin R.letters)))
    (y : ℕ → Fin R.choiceBound),
    (∀ q a, ts[q]? = some (some a) → P (R.nLetters (ts.take q)) a (y q).val) →
    ∀ i (h : i < (R.xsOf ts y).length),
      P i ((ts.filterMap id)[i]'(by rw [R.length_xsOf] at h; exact h)) (R.xsOf ts y)[i]
  | [], _, _, i, h => by simp [xsOf] at h
  | none :: ts, y, hy, i, h => by
    simp only [xsOf] at h ⊢
    exact xsOf_prop P ts (fun q => y (q + 1)) (fun q a hq => by
      have := hy (q + 1) a (by simpa using hq)
      simpa [nLetters, List.take_succ_cons] using this) i h
  | some a :: ts, y, hy, 0, _ => by
    have := hy 0 a (by simp)
    simpa [xsOf, nLetters] using this
  | some a :: ts, y, hy, i + 1, h => by
    simp only [xsOf, List.length_cons] at h
    simp only [xsOf, List.getElem_cons_succ]
    have := xsOf_prop (fun i b v => P (i + 1) b v) ts (fun q => y (q + 1)) (fun q b hq => by
      have := hy (q + 1) b (by simpa using hq)
      simpa [nLetters, List.take_succ_cons] using this) i (by omega)
    simpa [R.filterMap_cons_some_id] using this

/-- **The leaf matrices of a ladder tree of the kernel test** are the ladder leaf matrices with the letter codes read
from the choices, conjugated when flagged. -/
theorem leafMats_same (f : Bool) (ts : List (Option (Fin R.letters))) (k : ℕ) (win : Bool)
    (y : ℕ → Fin R.choiceBound) (q c : ℕ) :
    DTree.leafMats (R.sameLeaf laws) (R.sameTags f ts k win) y q c =
      (R.ladFull laws ts k win (R.xsOf ts y) q c).map (R.cj f) := by
  simp only [DTree.leafMats, sameLeaf, sameTags, ladFull, R.oOfTag_tagOfO]
  rcases ho : ts.getD q none with _ | a
  · rfl
  · have hq : ts[q]? = some (some a) := by
      rw [List.getD_eq_getElem?_getD] at ho
      rcases hi : ts[q]? with _ | o
      · rw [hi] at ho
        simp at ho
      · rw [hi] at ho
        simp only [Option.getD_some] at ho
        rw [ho]
    have e := R.letterCodeAt_xsOf ts y q a hq
    unfold letterCodeAt at e
    rw [e]

variable {d : ℕ} {pc : R.Perms → Fin d}

/-- **The bond value of a ladder tree of the kernel test** is the ladder bond value with the letter codes read from
the choices, conjugated when flagged. -/
theorem semB_same (hpc : Function.Injective pc) (f : Bool) (T : DTree (DNode R))
    (ts : List (Option (Fin R.letters))) (hT : DTree.WF (R.distAlphabet laws) T)
    (k : ℕ) (win : Bool) (y : ℕ → Fin R.choiceBound) :
    DTree.semB (R.codedAlphabet2 laws pc) (DTree.leafMats (R.sameLeaf laws) (R.sameTags f ts k win) y)
        (R.dEdgeDim none) (T.mapNode (R.encN2 pc f)) 0 0 =
      (DTree.semB (R.distAlphabet laws) (R.ladFull laws ts k win (R.xsOf ts y)) 1 T 0 0).map (R.cj f) := by
  rw [DTree.semB_congr (R.codedAlphabet2 laws pc) _ (fun q c => (R.ladFull laws ts k win (R.xsOf ts y) q c).map
      (R.cj f)) _ _ (R.wf_mapNode2 laws hpc f T hT) 0 (fun q _ _ => funext fun c => R.leafMats_same laws f ts k win
      y q c) 0]
  exact R.semB_conj laws hpc f _ 1 T 0 0

/-- The role is one exactly at `n = k` inside the window. -/
theorem roleOf_eq_one_iff (k : ℕ) (win : Bool) (n : ℕ) : roleOf k win n = 1 ↔ n = k ∧ win = true := by
  unfold roleOf
  by_cases h1 : n < k
  · simp only [h1, ↓reduceIte, zero_ne_one, false_iff, not_and]
    intro h
    omega
  · by_cases h2 : n = k ∧ win = true
    · simp [h2]
    · simp [h1, h2]

set_option backward.proofsInPublic true in
/-- **The letter codes of permitted choices of a ladder tree**: the code `0` at the window letter, below the
dimension of the letter elsewhere. -/
theorem xsOf_same (f : Bool) (ts : List (Option (Fin R.letters))) (k : ℕ) (win : Bool)
    (y : ℕ → Fin R.choiceBound) (hy : ∀ q < ts.length, y q ∈ R.sameAllowed (R.sameTags f ts k win q))
    (i : ℕ) (h : i < (R.xsOf ts y).length) :
    ((i = k ∧ win = true) → (R.xsOf ts y)[i] = 0) ∧
      (¬ (i = k ∧ win = true) →
        (R.xsOf ts y)[i] < R.letterDim ((ts.filterMap id)[i]'(by rw [R.length_xsOf] at h; exact h))) := by
  refine R.xsOf_prop (fun i a v => ((i = k ∧ win = true) → v = 0) ∧ (¬ (i = k ∧ win = true) → v < R.letterDim a))
    ts y (fun q a hq => ?_) i h
  have hql : q < ts.length := (List.getElem?_eq_some_iff.mp hq).1
  have hm := hy q hql
  have ho : ts.getD q none = some a := by rw [List.getD_eq_getElem?_getD, hq]; rfl
  simp only [sameAllowed, sameTags, R.oOfTag_tagOfO, ho] at hm
  constructor
  · intro hw
    have hr : roleOf k win (R.nLetters (ts.take q)) = 1 := (roleOf_eq_one_iff k win _).mpr hw
    simp only [hr, ↓reduceIte, List.mem_singleton] at hm
    rw [hm]
    rfl
  · intro hw
    have hr : roleOf k win (R.nLetters (ts.take q)) ≠ 1 := fun h => hw ((roleOf_eq_one_iff k win _).mp h)
    simp only [hr, ↓reduceIte] at hm
    simpa using hm

/-- **The choices of letter codes with the code `0` at the window letter are permitted** in a ladder tree, and read
the codes at the letter positions. -/
theorem yOf_same (f : Bool) (ts : List (Option (Fin R.letters))) (k : ℕ) (win : Bool) (xs : List ℕ)
    (hxs : ∀ q a, ts[q]? = some (some a) →
      ((R.nLetters (ts.take q) = k ∧ win = true) → R.letterCodeAt ts xs q = 0) ∧
      (¬ (R.nLetters (ts.take q) = k ∧ win = true) → R.letterCodeAt ts xs q < R.letterDim a)) :
    (∀ q < ts.length, R.yOf ts xs q ∈ R.sameAllowed (R.sameTags f ts k win q)) ∧
      ∀ q a, ts[q]? = some (some a) → (R.yOf ts xs q).val = R.letterCodeAt ts xs q := by
  have hlt : ∀ q a, ts[q]? = some (some a) → R.letterCodeAt ts xs q < R.choiceBound := by
    intro q a hq
    by_cases hw : R.nLetters (ts.take q) = k ∧ win = true
    · rw [(hxs q a hq).1 hw]
      unfold choiceBound
      omega
    · exact lt_trans ((hxs q a hq).2 hw) (R.letterDim_lt_choiceBound a)
  have hget : ∀ q a, ts.getD q none = some a → ts[q]? = some (some a) := by
    intro q a ho
    rw [List.getD_eq_getElem?_getD] at ho
    rcases hi : ts[q]? with _ | o
    · rw [hi] at ho
      simp at ho
    · rw [hi] at ho
      simp only [Option.getD_some] at ho
      rw [ho]
  constructor
  · intro q hq
    unfold yOf
    simp only [sameAllowed, sameTags, R.oOfTag_tagOfO]
    rcases ho : ts.getD q none with _ | a
    · simp
    · have hq' := hget q a ho
      simp only
      by_cases hw : R.nLetters (ts.take q) = k ∧ win = true
      · simp only [(roleOf_eq_one_iff k win _).mpr hw, ↓reduceIte, List.mem_singleton]
        exact Fin.ext (by simp [(hxs q a hq').1 hw, choice0])
      · have hr : roleOf k win (R.nLetters (ts.take q)) ≠ 1 := fun h => hw ((roleOf_eq_one_iff k win _).mp h)
        simp only [hr, ↓reduceIte, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
        rw [Nat.mod_eq_of_lt (hlt q a hq')]
        exact (hxs q a hq').2 hw
  · intro q a hq
    have ho : ts.getD q none = some a := by rw [List.getD_eq_getElem?_getD, hq]; rfl
    unfold yOf
    rw [ho]
    exact Nat.mod_eq_of_lt (hlt q a hq)

/-- **The letter codes of permitted choices of a ladder tree are those of letter coordinates** left and right of the
window, the code `0` at the window letter. -/
theorem exists_split_xsOf (f : Bool) (ts : List (Option (Fin R.letters))) (l x r : List (Fin R.letters))
    (hts : ts.filterMap id = (l ++ x) ++ r) (win : Bool) (hx : x.length = if win then 1 else 0)
    (y : ℕ → Fin R.choiceBound) (hy : ∀ q < ts.length, y q ∈ R.sameAllowed (R.sameTags f ts l.length win q)) :
    ∃ (xl : WordIdx R.letterDim l) (xr : WordIdx R.letterDim r),
      R.xsOf ts y = R.wordCodes l xl ++ ((if win then [0] else []) ++ R.wordCodes r xr) := by
  set ys := R.xsOf ts y with hys
  have hlen : ys.length = l.length + x.length + r.length := by
    rw [hys, R.length_xsOf, nLetters, hts]
    simp only [List.length_append]
  have hP := R.xsOf_same f ts l.length win y hy
  have hlet : ∀ i (h : i < ys.length), (ts.filterMap id)[i]'(by rw [hys, R.length_xsOf] at h; exact h) =
      ((l ++ x) ++ r)[i]'(by simp only [List.length_append]; omega) := by
    intro i h
    simp only [hts]
  obtain ⟨xl, hxl⟩ := R.exists_wordCodes l (ys.take l.length) (by rw [List.length_take]; omega) fun i h => by
    have hil : i < l.length := by simp only [List.length_take] at h; omega
    have hi : i < ys.length := by omega
    have h3 := (hP i hi).2 (fun h' => by omega)
    rw [hlet i hi] at h3
    have e : ((l ++ x) ++ r)[i]'(by simp only [List.length_append]; omega) = l[i] := by
      rw [List.getElem_append_left (by simp only [List.length_append]; omega), List.getElem_append_left hil]
    rw [e] at h3
    rw [List.getElem_take]
    exact h3
  obtain ⟨xr, hxr⟩ := R.exists_wordCodes r (ys.drop (l.length + x.length)) (by rw [List.length_drop]; omega)
    fun i h => by
      have hir : i < r.length := by simp only [List.length_drop] at h; omega
      have hi : l.length + x.length + i < ys.length := by omega
      have h3 := (hP _ hi).2 (fun h' => by
        obtain ⟨h1, h2⟩ := h'
        subst h2
        simp only [↓reduceIte] at hx
        omega)
      rw [hlet _ hi] at h3
      have e : ((l ++ x) ++ r)[l.length + x.length + i]'(by simp only [List.length_append]; omega) = r[i] := by
        rw [List.getElem_append_right (by simp only [List.length_append]; omega)]
        simp only [List.length_append, Nat.add_sub_cancel_left]
      rw [e] at h3
      rw [List.getElem_drop]
      exact h3
  refine ⟨xl, xr, ?_⟩
  rw [hxl, hxr]
  cases win
  · simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append]
    have hx0 : x.length = 0 := by simpa using hx
    rw [hx0, Nat.add_zero, List.take_append_drop]
  · simp only [↓reduceIte, List.singleton_append]
    have hx1 : x.length = 1 := by simpa using hx
    have hk : l.length < ys.length := by omega
    have h0 : ys[l.length] = 0 := (hP l.length hk).1 ⟨rfl, rfl⟩
    rw [hx1, ← h0, ← List.drop_eq_getElem_cons hk, List.take_append_drop]

/-- **The codes of letter coordinates left and right of the window**, with the code `0` at the window letter, read at
a letter position: `0` at the window letter, below the dimension of the letter elsewhere. -/
theorem ysFull_spec (ts : List (Option (Fin R.letters))) (l x r : List (Fin R.letters))
    (hts : ts.filterMap id = (l ++ x) ++ r) (win : Bool) (hx : x.length = if win then 1 else 0)
    (xl : WordIdx R.letterDim l) (xr : WordIdx R.letterDim r) (q : ℕ) (a : Fin R.letters)
    (hq : ts[q]? = some (some a)) :
    ((R.nLetters (ts.take q) = l.length ∧ win = true) →
        R.letterCodeAt ts (R.wordCodes l xl ++ ((if win then [0] else []) ++ R.wordCodes r xr)) q = 0) ∧
      (¬ (R.nLetters (ts.take q) = l.length ∧ win = true) →
        R.letterCodeAt ts (R.wordCodes l xl ++ ((if win then [0] else []) ++ R.wordCodes r xr)) q <
          R.letterDim a) := by
  obtain ⟨h1, h2⟩ := R.nLetters_take_lt ts q a hq
  unfold letterCodeAt
  set n := R.nLetters (ts.take q)
  rw [hts] at h2
  have hnl : n < l.length + x.length + r.length := by
    rw [nLetters, hts] at h1
    simp only [List.length_append] at h1
    omega
  have hcl := R.length_wordCodes l xl
  have hcr := R.length_wordCodes r xr
  constructor
  · rintro ⟨hn, hw⟩
    subst hw
    rw [List.getD_append_right _ _ _ _ (by omega), hcl, hn, Nat.sub_self]
    rfl
  · intro hnw
    by_cases hn : n < l.length
    · rw [List.getD_append _ _ _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
      have ha : l[n] = a := by
        rw [List.append_assoc, List.getElem?_append_left hn] at h2
        exact Option.some.inj ((List.getElem?_eq_getElem hn).symm.trans h2)
      have := R.wordCodes_lt l xl n (by omega)
      simp only [ha] at this
      exact this
    · have hge : l.length + x.length ≤ n := by
        cases win
        · simp only [Bool.false_eq_true, ↓reduceIte] at hx
          omega
        · simp only [↓reduceIte] at hx
          have : n ≠ l.length := fun h => hnw ⟨h, rfl⟩
          omega
      have hm : n - l.length - x.length < r.length := by omega
      have ha : r[n - l.length - x.length] = a := by
        rw [List.getElem?_append_right (by simp only [List.length_append]; omega)] at h2
        simp only [List.length_append] at h2
        rw [show n - (l.length + x.length) = n - l.length - x.length by omega] at h2
        exact Option.some.inj ((List.getElem?_eq_getElem hm).symm.trans h2)
      rw [List.getD_append_right _ _ _ _ (by omega), hcl, List.getD_append_right _ _ _ _ (by
          cases win
          · simp
          · simp only [↓reduceIte] at hx; simp; omega)]
      have hxl : (if win = true then [0] else []).length = x.length := by
        cases win
        · simp only [Bool.false_eq_true, ↓reduceIte] at hx ⊢; simp [hx]
        · simp only [↓reduceIte] at hx ⊢; simp [hx]
      rw [hxl, List.getD_eq_getElem _ _ (by omega)]
      have := R.wordCodes_lt r xr (n - l.length - x.length) (by omega)
      simp only [ha] at this
      exact this

/-- The closed ladder bond value of a list of parts, at a column `s` and letter codes off the window, at a window
line and letter. -/
def closedLad (As : List (DTree (DNode R) × List (Option (Fin R.letters)))) (k : ℕ) (win : Bool) (s : R.Reg)
    (ys : List ℕ) (ρ : R.Reg) (w : Option (Fin R.choiceBound)) : L.K :=
  ∑ r' : R.Reg, ∑ τ : R.Reg, R.leftMul R.root τ s *
    DTree.semB (R.distAlphabet laws) (R.ladMats laws (R.joinT laws As).2 k win ys) 1 (R.joinT laws As).1 0 0
      (r', r', none) (τ, ρ, w)

/-- **The closure of a ladder tree reads the closed ladder bond value** at the letter codes read from the choices,
conjugated when flagged. -/
theorem close_same (hpc : Function.Injective pc) (i₀ : Fin (R.sameWidth laws pc)) (f : Bool) (u : Fin 2)
    (hu : decide (u.val = 1) = f) (T : DTree (DNode R)) (ts : List (Option (Fin R.letters)))
    (hT : DTree.WF (R.distAlphabet laws) T) (k : ℕ) (win : Bool) (y : ℕ → Fin R.choiceBound)
    (ch : Fin R.choiceBound) (hch : ch.val < R.rdim) (ρ : R.Reg) (w : Option (Fin R.choiceBound)) :
    (R.sameTables laws pc i₀).unaryMap (Sum.inr u) ch (DTree.bondVec (R.bondN laws pc)
        (DTree.semB (R.codedAlphabet2 laws pc) (DTree.leafMats (R.sameLeaf laws) (R.sameTags f ts k win) y)
          (R.dEdgeDim none) (T.mapNode (R.encN2 pc f)) 0)) (R.outIdx laws pc ρ w) =
      R.cj f (∑ r' : R.Reg, ∑ τ : R.Reg, R.leftMul R.root τ ⟨ch.val, hch⟩ *
        DTree.semB (R.distAlphabet laws) (R.ladFull laws ts k win (R.xsOf ts y)) 1 T 0 0 (r', r', none) (τ, ρ, w)) := by
  rw [R.sameClose_read laws pc i₀ u ch hch, R.semB_same laws hpc f T ts hT k win y, hu]
  simp only [Matrix.map_apply, map_sum, map_mul]

/-- The register dimension is below the choice bound. -/
theorem rdim_lt_choiceBound : R.rdim < R.choiceBound := by
  have := Nat.le_mul_self R.rdim
  unfold choiceBound
  omega

/-- **One closed ladder tree of the kernel test**: for any reading `G` of the values at the window lines and letters,
some column and completion give a nonzero reading exactly when some column and letter coordinates left and right of
the window give a nonzero reading of the closed ladder bond value, conjugated when flagged. -/
theorem exists_side (hpc : Function.Injective pc) (i₀ : Fin (R.sameWidth laws pc)) (f : Bool) (u : Fin 2)
    (hu : decide (u.val = 1) = f) (As : List (DTree (DNode R) × List (Option (Fin R.letters))))
    (hf : ∀ A ∈ As, R.TreeFacts laws A) (l x r : List (Fin R.letters)) (hw : R.wordL As = (l ++ x) ++ r)
    (win : Bool) (hx : x.length = if win then 1 else 0)
    (G : (R.Reg → Option (Fin R.choiceBound) → L.K) → L.K) :
    (∃ ch ∈ R.colChoices, ∃ a : (DTree.fixedOf (A := R.codedAlphabet2 laws pc) (B := R.bondB laws pc) (U := Fin 2)
          (Bx := Fin 1) (R.sameTags f (R.joinT laws As).2 l.length win) R.sameAllowed R.choice0
          ((R.joinT laws As).1.mapNode (R.encN2 pc f)) 0).Completion,
        G (fun ρ w => (R.sameTables laws pc i₀).unaryMap (Sum.inr u) ch
          ((DTree.fixedOf (A := R.codedAlphabet2 laws pc) (B := R.bondB laws pc) (U := Fin 2) (Bx := Fin 1)
            (R.sameTags f (R.joinT laws As).2 l.length win) R.sameAllowed R.choice0
            ((R.joinT laws As).1.mapNode (R.encN2 pc f)) 0).message (R.sameTables laws pc i₀) a)
          (R.outIdx laws pc ρ w)) ≠ 0) ↔
      ∃ (s : R.Reg) (xl : WordIdx R.letterDim l) (xr : WordIdx R.letterDim r),
        G (fun ρ w => R.cj f (R.closedLad laws As l.length win s (R.wordCodes l xl ++ R.wordCodes r xr) ρ w)) ≠ 0 := by
  classical
  obtain ⟨hwf, hlv, -, -, htys⟩ := R.treeFacts_joinT laws As hf
  have hts : (R.joinT laws As).2.filterMap id = (l ++ x) ++ r := by rw [R.joinT_letters, hw]
  have hT'wf : DTree.WF (R.codedAlphabet2 laws pc) ((R.joinT laws As).1.mapNode (R.encN2 pc f)) :=
    R.wf_mapNode2 laws hpc f _ hwf
  have hout : ∀ k, (R.codedAlphabet2 laws pc).outputs k ≠ [] := fun k => R.dOutputs_ne_nil _
  have hleaves : ((R.joinT laws As).1.mapNode (R.encN2 pc f)).leaves = (R.joinT laws As).2.length := by
    rw [DTree.leaves_mapNode, hlv]
  have hfit : DTree.TagsFit (A := R.codedAlphabet2 laws pc) R.sameTagDim
      (R.sameTags f (R.joinT laws As).2 l.length win) ((R.joinT laws As).1.mapNode (R.encN2 pc f)) 0 none := by
    refine DTree.tagsFit_of_leafTypes _ _ _ 0 none hT'wf fun q e he => ?_
    rw [R.leafTypes_mapNode2 laws hpc, htys, List.getElem?_map] at he
    obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp he
    simp only [Nat.zero_add, sameTagDim, sameTags, List.getD_eq_getElem?_getD, ho, Option.getD_some,
      R.oOfTag_tagOfO]
    rfl
  have hiff := fun (ch : Fin R.choiceBound) => DTree.exists_message_iff (A := R.codedAlphabet2 laws pc)
    (tagDim := R.sameTagDim) (leafMat := R.sameLeaf laws) (U := Fin 2) (Bx := Fin 1)
    (uX := R.sameClose laws pc) (bX := R.sameJoin laws pc i₀) (R.sameTags f (R.joinT laws As).2 l.length win)
    R.sameAllowed R.choice0 (R.bondBounds_coded2 laws pc) ((R.joinT laws As).1.mapNode (R.encN2 pc f)) 0 none
    hT'wf hfit fun v => G fun ρ w => (R.sameTables laws pc i₀).unaryMap (Sum.inr u) ch v (R.outIdx laws pc ρ w)
  have hlad : ∀ (y : ℕ → Fin R.choiceBound) (xl : WordIdx R.letterDim l) (xr : WordIdx R.letterDim r),
      R.xsOf (R.joinT laws As).2 y = R.wordCodes l xl ++ ((if win then [0] else []) ++ R.wordCodes r xr) →
      R.ladFull laws (R.joinT laws As).2 l.length win (R.xsOf (R.joinT laws As).2 y) =
        R.ladMats laws (R.joinT laws As).2 l.length win (R.wordCodes l xl ++ R.wordCodes r xr) := by
    intro y xl xr hsplit
    funext q c
    rw [hsplit]
    exact R.ladFull_eq_ladMats laws _ _ win _ _ (R.length_wordCodes l xl) q c
  constructor
  · rintro ⟨ch, hch, a, ha⟩
    have hch' : ch.val < R.rdim := by simpa [colChoices] using hch
    obtain ⟨y, hy, hr⟩ := (hiff ch).mp ⟨a, ha⟩
    simp only [R.close_same laws hpc i₀ f u hu _ _ hwf l.length win y ch hch'] at hr
    have hok := (DTree.choicesOK_iff _ _ hout y _ 0 hT'wf).mp hy
    obtain ⟨xl, xr, hsplit⟩ := R.exists_split_xsOf f _ l x r hts win hx y fun q hq => by
      have := hok q (by rw [hleaves]; exact hq)
      rwa [Nat.zero_add] at this
    refine ⟨⟨ch.val, hch'⟩, xl, xr, ?_⟩
    rw [hlad y xl xr hsplit] at hr
    exact hr
  · rintro ⟨s, xl, xr, hG⟩
    obtain ⟨hyok, hyval⟩ := R.yOf_same f (R.joinT laws As).2 l.length win
      (R.wordCodes l xl ++ ((if win then [0] else []) ++ R.wordCodes r xr))
      fun q a hq => R.ysFull_spec _ l x r hts win hx xl xr q a hq
    have hy : DTree.ChoicesOK (A := R.codedAlphabet2 laws pc) (R.sameTags f (R.joinT laws As).2 l.length win)
        R.sameAllowed (R.yOf (R.joinT laws As).2 (R.wordCodes l xl ++ ((if win then [0] else []) ++
          R.wordCodes r xr))) ((R.joinT laws As).1.mapNode (R.encN2 pc f)) 0 := by
      rw [DTree.choicesOK_iff _ _ hout _ _ 0 hT'wf]
      intro q hq
      rw [Nat.zero_add]
      exact hyok q (by rwa [hleaves] at hq)
    have hxs : R.ladFull laws (R.joinT laws As).2 l.length win (R.xsOf (R.joinT laws As).2
        (R.yOf (R.joinT laws As).2 (R.wordCodes l xl ++ ((if win then [0] else []) ++ R.wordCodes r xr)))) =
        R.ladFull laws (R.joinT laws As).2 l.length win
          (R.wordCodes l xl ++ ((if win then [0] else []) ++ R.wordCodes r xr)) := by
      funext q c
      unfold ladFull
      rcases ho : (R.joinT laws As).2.getD q none with _ | a
      · rfl
      · have hq' : (R.joinT laws As).2[q]? = some (some a) := by
          rw [List.getD_eq_getElem?_getD] at ho
          rcases hi : (R.joinT laws As).2[q]? with _ | o
          · rw [hi] at ho
            simp at ho
          · rw [hi] at ho
            simp only [Option.getD_some] at ho
            rw [ho]
        have e1 := R.letterCodeAt_xsOf _ (R.yOf (R.joinT laws As).2
          (R.wordCodes l xl ++ ((if win then [0] else []) ++ R.wordCodes r xr))) q a hq'
        have e2 := hyval q a hq'
        unfold letterCodeAt at e1 e2
        rw [e1, e2]
    let ch : Fin R.choiceBound := ⟨s.val, lt_trans s.isLt R.rdim_lt_choiceBound⟩
    obtain ⟨a', ha'⟩ := (hiff ch).mpr ⟨_, hy, by
      simp only [R.close_same laws hpc i₀ f u hu _ _ hwf l.length win _ ch s.isLt]
      rw [hxs]
      have e3 : R.ladFull laws (R.joinT laws As).2 l.length win
          (R.wordCodes l xl ++ ((if win then [0] else []) ++ R.wordCodes r xr)) =
          R.ladMats laws (R.joinT laws As).2 l.length win (R.wordCodes l xl ++ R.wordCodes r xr) := by
        funext q c
        exact R.ladFull_eq_ladMats laws _ _ win _ _ (R.length_wordCodes l xl) q c
      rw [e3]
      exact hG⟩
    exact ⟨ch, by simp [colChoices, ch], a', ha'⟩

/-- Conjugating with flag `false` is the identity. -/
theorem cj_false (z : L.K) : R.cj false z = z := by simp [cj]

/-- Conjugating with flag `true` is the record conjugation. -/
theorem cj_true (z : L.K) : R.cj true z = R.conj z := by simp [cj]

/-- **The support of the kernel test** (Lemmas 12.7, 12.8 and 15.23): some completion of the record tree of the kernel
test of two lists of parts reads a nonzero value exactly when some columns `s`, `s'` of `L_h` and some letter
coordinates left and right of the window give a nonzero pairing, over the window lines and letters, of the closed
ladder bond value of the first parts with the conjugate of that of the second. -/
theorem sameTree_support (hpc : Function.Injective pc) (i₀ : Fin (R.sameWidth laws pc))
    (As As' : List (DTree (DNode R) × List (Option (Fin R.letters)))) (hf : ∀ A ∈ As, R.TreeFacts laws A)
    (hf' : ∀ A ∈ As', R.TreeFacts laws A) (l x r : List (Fin R.letters)) (hw : R.wordL As = (l ++ x) ++ r)
    (hw' : R.wordL As' = (l ++ x) ++ r) (win : Bool) (hx : x.length = if win then 1 else 0) :
    (∃ a : (R.sameTree laws pc As As' l.length win).Completion,
        (R.sameTree laws pc As As' l.length win).message (R.sameTables laws pc i₀) a i₀ ≠ 0) ↔
      ∃ (s s' : R.Reg) (xl xl' : WordIdx R.letterDim l) (xr xr' : WordIdx R.letterDim r),
        ∑ ρ : R.Reg, ∑ w : Option (Fin R.choiceBound),
          R.closedLad laws As l.length win s (R.wordCodes l xl ++ R.wordCodes r xr) ρ w *
            R.conj (R.closedLad laws As' l.length win s' (R.wordCodes l xl' ++ R.wordCodes r xr') ρ w) ≠ 0 := by
  classical
  constructor
  · rintro ⟨⟨⟨c, hc⟩, ⟨⟨sA, hsA⟩, aA⟩, ⟨⟨sB, hsB⟩, aB⟩⟩, h⟩
    change (R.sameTables laws pc i₀).binaryMap (Sum.inr 0) c
      ((R.sameTables laws pc i₀).unaryMap (Sum.inr 0) sA (FixedRecordTree.message (R.sameTables laws pc i₀) _ aA))
      ((R.sameTables laws pc i₀).unaryMap (Sum.inr 1) sB (FixedRecordTree.message (R.sameTables laws pc i₀) _ aB))
      i₀ ≠ 0 at h
    rw [R.sameJoin_read] at h
    obtain ⟨s', xl', xr', hB⟩ := (R.exists_side laws hpc i₀ true 1 rfl As' hf' l x r hw' win hx
      fun V => ∑ ρ : R.Reg, ∑ w : Option (Fin R.choiceBound), (R.sameTables laws pc i₀).unaryMap (Sum.inr 0) sA
        (FixedRecordTree.message (R.sameTables laws pc i₀) _ aA) (R.outIdx laws pc ρ w) * V ρ w).mp
      ⟨sB, hsB, aB, h⟩
    simp only [R.cj_true] at hB
    obtain ⟨s, xl, xr, hA⟩ := (R.exists_side laws hpc i₀ false 0 rfl As hf l x r hw win hx
      fun V => ∑ ρ : R.Reg, ∑ w : Option (Fin R.choiceBound), V ρ w *
        R.conj (R.closedLad laws As' l.length win s' (R.wordCodes l xl' ++ R.wordCodes r xr') ρ w)).mp
      ⟨sA, hsA, aA, hB⟩
    simp only [R.cj_false] at hA
    exact ⟨s, s', xl, xl', xr, xr', hA⟩
  · rintro ⟨s, s', xl, xl', xr, xr', h⟩
    obtain ⟨sA, hsA, aA, hA⟩ := (R.exists_side laws hpc i₀ false 0 rfl As hf l x r hw win hx
      fun V => ∑ ρ : R.Reg, ∑ w : Option (Fin R.choiceBound), V ρ w *
        R.conj (R.closedLad laws As' l.length win s' (R.wordCodes l xl' ++ R.wordCodes r xr') ρ w)).mpr
      ⟨s, xl, xr, by simpa only [R.cj_false] using h⟩
    obtain ⟨sB, hsB, aB, hB⟩ := (R.exists_side laws hpc i₀ true 1 rfl As' hf' l x r hw' win hx
      fun V => ∑ ρ : R.Reg, ∑ w : Option (Fin R.choiceBound), (R.sameTables laws pc i₀).unaryMap (Sum.inr 0) sA
        (FixedRecordTree.message (R.sameTables laws pc i₀) _ aA) (R.outIdx laws pc ρ w) * V ρ w).mpr
      ⟨s', xl', xr', by simpa only [R.cj_true] using hA⟩
    refine ⟨⟨⟨R.choice0, List.mem_singleton_self _⟩, ⟨⟨sA, hsA⟩, aA⟩, ⟨⟨sB, hsB⟩, aB⟩⟩, ?_⟩
    change (R.sameTables laws pc i₀).binaryMap (Sum.inr 0) R.choice0
      ((R.sameTables laws pc i₀).unaryMap (Sum.inr 0) sA (FixedRecordTree.message (R.sameTables laws pc i₀) _ aA))
      ((R.sameTables laws pc i₀).unaryMap (Sum.inr 1) sB (FixedRecordTree.message (R.sameTables laws pc i₀) _ aB))
      i₀ ≠ 0
    rw [R.sameJoin_read]
    exact hB

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
