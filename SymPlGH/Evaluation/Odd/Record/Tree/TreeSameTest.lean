module

public import SymPlGH.Evaluation.Odd.Record.Tree.TreeConjBonds

/-!
# The kernel test of a tree step as the support of a fixed-table record tree

Lemma 15.23 (the kernel `Tr(M_z M_w)` of two states, a sum of squared pairings),
Lemmas 12.7 and 12.8 (tree rule).

The passed states of the partial trees at two labellings are ladder bond values (`passedState_ladder`). Their pairing
on the window is the reading at the root of a fixed-table record tree (`sameTree`): the ladder tree of the parts of
the first labelling and the conjugated ladder tree of the parts of the second (`codedAlphabet2`), each closed by a
unary node reading the bond value from the left line `r` (the chain and the passage together) to the right line `τ`
against a column of `L_h` and writing it at the index of the window line and letter (`sameClose`), joined at the root
by the pairing of these indices (`sameJoin`). The letter codes of the leaves are the codes of the letters of the
passage and right of the window, the window letter carrying none (`ladFull`).

* `LfS`, `sameLeaf`, `sameTagDim`, `sameAllowed`, `sameTags`, `ladFull`, `ladFull_eq_ladMats`.
* `outIdx`, `sameClose`, `sameJoin`, `sameTables`, `sameTree`.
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

/-! ## Leaf tags and leaf matrices of the kernel test -/

/-- The leaf tags of the kernel test: the conjugation flag, the position type and the role in the ladder. -/
abbrev LfS : Type := Bool × Fin (R.letters + 1) × Fin 3

/-- **The leaf matrix of the kernel test**: the ladder leaf matrix, conjugated when flagged. -/
def sameLeaf (t : R.LfS) (y : Fin R.choiceBound) (c : ℕ) : Matrix R.LadBond R.LadBond L.K :=
  (R.ladLeaf laws (R.oOfTag t.2.1) t.2.2.val y.val c).map (R.cj t.1)

/-- The dimension of the position of a leaf tag of the kernel test. -/
def sameTagDim (t : R.LfS) : ℕ := R.posDim (R.oOfTag t.2.1)

/-- **The permitted choices at a leaf of the kernel test**: the letter codes of its letter at a letter of the passage
or right of the window, the choice `0` at the window letter and at a multiplier position. -/
def sameAllowed (t : R.LfS) : List (Fin R.choiceBound) :=
  match R.oOfTag t.2.1 with
  | none => [R.choice0]
  | some a => if t.2.2.val = 1 then [R.choice0] else (List.finRange R.choiceBound).filter fun y => y.val < R.letterDim a

/-- The role is below three. -/
theorem roleOf_lt (k : ℕ) (win : Bool) (n : ℕ) : roleOf k win n < 3 := by
  unfold roleOf
  split_ifs <;> omega

/-- **The leaf tags of the kernel test** of a list of position types: `k` letters in the passage, the window letter
after them when `win`. -/
def sameTags (f : Bool) (ts : List (Option (Fin R.letters))) (k : ℕ) (win : Bool) (q : ℕ) : R.LfS :=
  (f, R.tagOfO (ts.getD q none), ⟨roleOf k win (R.nLetters (ts.take q)), roleOf_lt k win _⟩)

/-- **The ladder leaf matrices with the letter codes of all letters**, the code at the window letter unread. -/
def ladFull (ts : List (Option (Fin R.letters))) (k : ℕ) (win : Bool) (ys : List ℕ) :
    ℕ → ℕ → Matrix R.LadBond R.LadBond L.K := fun q c =>
  R.ladLeaf laws (ts.getD q none) (roleOf k win (R.nLetters (ts.take q))) (ys.getD (R.nLetters (ts.take q)) 0) c

/-- The ladder leaf matrix of the window letter reads no letter code. -/
theorem ladLeaf_window (a : Fin R.letters) (y y' c : ℕ) :
    R.ladLeaf laws (some a) 1 y c = R.ladLeaf laws (some a) 1 y' c := by
  ext p p'
  simp [ladLeaf]

/-- **The ladder leaf matrices with the codes of all letters are those with the codes off the window**, when the
code list of all letters has a code at the window between those of the passage and those right of it. -/
theorem ladFull_eq_ladMats (ts : List (Option (Fin R.letters))) (k : ℕ) (win : Bool) (ysl ysr : List ℕ)
    (hl : ysl.length = k) (q c : ℕ) :
    R.ladFull laws ts k win (ysl ++ ((if win then [0] else []) ++ ysr)) q c =
      R.ladMats laws ts k win (ysl ++ ysr) q c := by
  unfold ladFull ladMats
  set n := R.nLetters (ts.take q)
  rcases ho : ts.getD q none with _ | a
  · rfl
  · by_cases h1 : n < k
    · have e1 : (ysl ++ ((if win then [0] else []) ++ ysr)).getD n 0 = ysl.getD n 0 :=
        List.getD_append _ _ _ _ (by omega)
      have e2 : (ysl ++ ysr).getD n 0 = ysl.getD n 0 := List.getD_append _ _ _ _ (by omega)
      simp only [ycodeIdx, h1, ↓reduceIte, e1, e2]
    · by_cases h2 : n = k ∧ win = true
      · have hr : roleOf k win n = 1 := by simp [roleOf, h2]
        rw [hr]
        exact R.ladLeaf_window laws a _ _ c
      · congr 1
        unfold ycodeIdx
        simp only [h1, h2, ↓reduceIte]
        cases win
        · simp only [List.nil_append, Bool.false_eq_true, ↓reduceIte, Nat.sub_zero]
        · have hnk : k < n := by
            simp only [and_true] at h2
            omega
          show (ysl ++ ([0] ++ ysr)).getD n 0 = (ysl ++ ysr).getD (n - 1) 0
          have eL : (ysl ++ ([0] ++ ysr)).getD n 0 = ysr.getD (n - k - 1) 0 := by
            rw [List.getD_append_right _ _ _ _ (by omega), hl, List.singleton_append,
              show n - k = (n - k - 1) + 1 by omega, List.getD_cons_succ]
            simp
          have eR : (ysl ++ ysr).getD (n - 1) 0 = ysr.getD (n - 1 - k) 0 := by
            rw [List.getD_append_right _ _ _ _ (by omega), hl]
          rw [eL, eR]
          congr 1
          omega

/-! ## The closures and the joining node -/

variable {d : ℕ} (pc : R.Perms → Fin d)

/-- The width of the messages of the kernel test. -/
abbrev sameWidth : ℕ := Fintype.card (Fin (R.bondN laws pc) × R.LadBond × R.LadBond)

/-- **The index of a window line and letter** among the messages of the kernel test. -/
def outIdx (ρ : R.Reg) (w : Option (Fin R.choiceBound)) : Fin (R.sameWidth laws pc) :=
  DTree.bondEquiv (R.bondN laws pc) R.LadBond (⟨0, R.bondN_pos laws pc⟩, (ρ, ρ, w), (ρ, ρ, w))

/-- The indices of window lines and letters. -/
def IsOut (p : Fin (R.bondN laws pc) × R.LadBond × R.LadBond) : Prop :=
  p.1.val = 0 ∧ p.2.1 = p.2.2 ∧ p.2.1.1 = p.2.1.2.1

instance (p : Fin (R.bondN laws pc) × R.LadBond × R.LadBond) : Decidable (R.IsOut laws pc p) := by
  unfold IsOut
  infer_instance

/-- **The closure of a ladder tree of the kernel test**: at the index of the window line `ρ` and letter `w`, the bond
value at the input index `0` from the left line `r` (with the passage line `r` and no window letter) to `(τ, ρ, w)`,
summed against the column `s` of `L_h` at `τ`, conjugated for the second tree. -/
def sameClose (u : Fin 2) (ch : Fin R.choiceBound) (o x : Fin (R.sameWidth laws pc)) : L.K :=
  if h : ch.val < R.rdim ∧ R.IsOut laws pc ((DTree.bondEquiv (R.bondN laws pc) R.LadBond).symm o) ∧
      ((DTree.bondEquiv (R.bondN laws pc) R.LadBond).symm x).1.val = 0 ∧
      ((DTree.bondEquiv (R.bondN laws pc) R.LadBond).symm x).2.1.1 =
        ((DTree.bondEquiv (R.bondN laws pc) R.LadBond).symm x).2.1.2.1 ∧
      ((DTree.bondEquiv (R.bondN laws pc) R.LadBond).symm x).2.1.2.2 = none ∧
      ((DTree.bondEquiv (R.bondN laws pc) R.LadBond).symm x).2.2.2.1 =
        ((DTree.bondEquiv (R.bondN laws pc) R.LadBond).symm o).2.1.1 ∧
      ((DTree.bondEquiv (R.bondN laws pc) R.LadBond).symm x).2.2.2.2 =
        ((DTree.bondEquiv (R.bondN laws pc) R.LadBond).symm o).2.1.2.2 then
    R.cj (decide (u.val = 1)) (R.leftMul R.root ((DTree.bondEquiv (R.bondN laws pc) R.LadBond).symm x).2.2.1
      ⟨ch.val, h.1⟩)
  else 0

/-- **The joining node of the kernel test**: at the index `i₀`, the pairing of the two closed trees on the indices
of window lines and letters. -/
def sameJoin (i₀ : Fin (R.sameWidth laws pc)) (_ : Fin 1) (_ : Fin R.choiceBound)
    (o l r : Fin (R.sameWidth laws pc)) : L.K :=
  if o = i₀ ∧ l = r ∧ R.IsOut laws pc ((DTree.bondEquiv (R.bondN laws pc) R.LadBond).symm l) then 1 else 0

/-- **The bounds of the record trees on doubled node numbers.** -/
theorem bondBounds_coded2 :
    DTree.BondBounds (R.codedAlphabet2 laws pc) (R.bondN laws pc) (R.bondB laws pc) := by
  obtain ⟨h1, h2⟩ := R.bondBounds_coded laws pc
  exact ⟨h1, fun n => h2 n.2⟩

/-- **The tables of the kernel test.** -/
def sameTables (i₀ : Fin (R.sameWidth laws pc)) :
    FixedRecordTables L.K (Fin R.choiceBound) R.LfS ((Bool × Fin (8 * R.dpayBound d)) ⊕ Fin 2)
      (((Bool × Fin (8 * R.dpayBound d)) × Fin (R.bondB laws pc + 1)) ⊕ Fin 1) (R.sameWidth laws pc) :=
  DTree.bondTables (R.codedAlphabet2 laws pc) R.sameTagDim (R.sameLeaf laws) (R.bondN laws pc) (R.bondB laws pc)
    (R.sameClose laws pc) (R.sameJoin laws pc i₀)

/-- The choices of the closures: the columns of `R`. -/
def colChoices : List (Fin R.choiceBound) := (List.finRange R.choiceBound).filter fun ch => ch.val < R.rdim

/-- **The record tree of the kernel test** of two lists of complete parts, with `k` letters in the passage and the
window letter after them when `win`. -/
def sameTree (As As' : List (DTree (DNode R) × List (Option (Fin R.letters)))) (k : ℕ) (win : Bool) :
    FixedRecordTree (Fin R.choiceBound) R.LfS ((Bool × Fin (8 * R.dpayBound d)) ⊕ Fin 2)
      (((Bool × Fin (8 * R.dpayBound d)) × Fin (R.bondB laws pc + 1)) ⊕ Fin 1) :=
  .binary (Sum.inr 0) [R.choice0]
    (.unary (Sum.inr 0) R.colChoices
      (DTree.fixedOf (A := R.codedAlphabet2 laws pc) (B := R.bondB laws pc) (U := Fin 2) (Bx := Fin 1)
        (R.sameTags false (R.joinT laws As).2 k win) R.sameAllowed R.choice0
        ((R.joinT laws As).1.mapNode (R.encN2 pc false)) 0))
    (.unary (Sum.inr 1) R.colChoices
      (DTree.fixedOf (A := R.codedAlphabet2 laws pc) (B := R.bondB laws pc) (U := Fin 2) (Bx := Fin 1)
        (R.sameTags true (R.joinT laws As').2 k win) R.sameAllowed R.choice0
        ((R.joinT laws As').1.mapNode (R.encN2 pc true)) 0))

/-- Under the inverse bond equivalence, the output index of `ρ` and `w` is the first bond index
    with `(ρ, ρ, w)` on both sides. -/
theorem symm_outIdx (ρ : R.Reg) (w : Option (Fin R.choiceBound)) :
    (DTree.bondEquiv (R.bondN laws pc) R.LadBond).symm (R.outIdx laws pc ρ w) =
      (⟨0, R.bondN_pos laws pc⟩, (ρ, ρ, w), (ρ, ρ, w)) :=
  Equiv.symm_apply_apply _ _

/-- **Sums over the indices of window lines and letters** are sums over the lines and letters. -/
theorem sum_isOut {M : Type} [AddCommMonoid M] (f : Fin (R.bondN laws pc) × R.LadBond × R.LadBond → M) :
    ∑ p, (if R.IsOut laws pc p then f p else 0) =
      ∑ ρ : R.Reg, ∑ w : Option (Fin R.choiceBound), f (⟨0, R.bondN_pos laws pc⟩, (ρ, ρ, w), (ρ, ρ, w)) := by
  classical
  rw [Fintype.sum_prod_type, Finset.sum_eq_single ⟨0, R.bondN_pos laws pc⟩ (fun J _ hJ => by
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [ite_eq_right_iff]
    intro h
    exact absurd (Fin.ext h.1) hJ) (by simp)]
  rw [Fintype.sum_prod_type]
  have h1 : ∀ b1 : R.LadBond, ∑ b2 : R.LadBond,
      (if R.IsOut laws pc (⟨0, R.bondN_pos laws pc⟩, b1, b2) then f (⟨0, R.bondN_pos laws pc⟩, b1, b2) else 0) =
      if b1.1 = b1.2.1 then f (⟨0, R.bondN_pos laws pc⟩, b1, b1) else 0 := by
    intro b1
    rw [Finset.sum_eq_single b1 (fun b2 _ hb => by
      rw [ite_eq_right_iff]
      intro h
      exact absurd h.2.1.symm hb) (by simp)]
    simp [IsOut]
  rw [Finset.sum_congr rfl fun b1 _ => h1 b1, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_eq_single ρ (fun γ _ hγ => Finset.sum_eq_zero fun w _ => by
    simp [Ne.symm hγ]) (by simp)]
  simp

/-- **The closure reads the bond value** from the left line `r` to the right line `τ` against the column `s`, at
the index of the window line `ρ` and letter `w`. -/
theorem sameClose_read (i₀ : Fin (R.sameWidth laws pc)) (u : Fin 2) (ch : Fin R.choiceBound)
    (hch : ch.val < R.rdim) (F : ℕ → Matrix R.LadBond R.LadBond L.K) (ρ : R.Reg) (w : Option (Fin R.choiceBound)) :
    (R.sameTables laws pc i₀).unaryMap (Sum.inr u) ch (DTree.bondVec (R.bondN laws pc) F) (R.outIdx laws pc ρ w) =
      ∑ r' : R.Reg, ∑ τ : R.Reg, R.cj (decide (u.val = 1)) (R.leftMul R.root τ ⟨ch.val, hch⟩) *
        F 0 (r', r', none) (τ, ρ, w) := by
  classical
  rw [FixedRecordTables.unaryMap_apply]
  set H : Fin (R.bondN laws pc) × R.LadBond × R.LadBond → L.K := fun p =>
    (if p.1.val = 0 ∧ p.2.1.1 = p.2.1.2.1 ∧ p.2.1.2.2 = none ∧ p.2.2.2.1 = ρ ∧ p.2.2.2.2 = w then
      R.cj (decide (u.val = 1)) (R.leftMul R.root p.2.2.1 ⟨ch.val, hch⟩) else 0) * F p.1.val p.2.1 p.2.2
  have hterm : ∀ x, (R.sameTables laws pc i₀).unary (Sum.inr u) ch (R.outIdx laws pc ρ w) x *
      DTree.bondVec (R.bondN laws pc) F x = H ((DTree.bondEquiv (R.bondN laws pc) R.LadBond).symm x) := by
    intro x
    change R.sameClose laws pc u ch (R.outIdx laws pc ρ w) x * _ = _
    unfold sameClose
    simp only [R.symm_outIdx, IsOut, and_self, true_and, hch]
    by_cases hc : ((DTree.bondEquiv (R.bondN laws pc) R.LadBond).symm x).1.val = 0 ∧
        ((DTree.bondEquiv (R.bondN laws pc) R.LadBond).symm x).2.1.1 =
          ((DTree.bondEquiv (R.bondN laws pc) R.LadBond).symm x).2.1.2.1 ∧
        ((DTree.bondEquiv (R.bondN laws pc) R.LadBond).symm x).2.1.2.2 = none ∧
        ((DTree.bondEquiv (R.bondN laws pc) R.LadBond).symm x).2.2.2.1 = ρ ∧
        ((DTree.bondEquiv (R.bondN laws pc) R.LadBond).symm x).2.2.2.2 = w
    · rw [dite_eq_left hc]
      simp only [H, hc, and_self, ↓reduceIte, DTree.bondVec]
    · rw [dite_eq_right hc]
      simp only [H, hc, ↓reduceIte, zero_mul]
  rw [Finset.sum_congr rfl fun x _ => hterm x, DTree.sum_bondIdx H]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single ⟨0, R.bondN_pos laws pc⟩ (fun J _ hJ =>
    Finset.sum_eq_zero fun q _ => by
      simp only [H]
      rw [ite_eq_right fun h => absurd (Fin.ext h.1) hJ, zero_mul]) (by simp)]
  rw [Fintype.sum_prod_type]
  rw [sum_ladBond]
  refine Finset.sum_congr rfl fun r' _ => ?_
  rw [Finset.sum_eq_single r' (fun γ _ hγ => Finset.sum_eq_zero fun w1 _ => Finset.sum_eq_zero fun b2 _ => by
    simp only [H]
    rw [ite_eq_right fun h => absurd h.2.1.symm hγ, zero_mul]) (by simp)]
  rw [Finset.sum_eq_single none (fun w1 _ hw1 => Finset.sum_eq_zero fun b2 _ => by
    simp only [H]
    rw [ite_eq_right fun h => absurd h.2.2.1 hw1, zero_mul]) (by simp)]
  rw [sum_ladBond]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Finset.sum_eq_single ρ (fun γ _ hγ => Finset.sum_eq_zero fun w2 _ => by
    simp only [H]
    rw [ite_eq_right fun h => absurd h.2.2.2.1 hγ, zero_mul]) (by simp)]
  rw [Finset.sum_eq_single w (fun w2 _ hw2 => by
    simp only [H]
    rw [ite_eq_right fun h => absurd h.2.2.2.2 hw2, zero_mul]) (by simp)]
  simp only [H, and_self, ↓reduceIte]

/-- **The joining node pairs the two closed trees** on the indices of window lines and letters. -/
theorem sameJoin_read (i₀ : Fin (R.sameWidth laws pc)) (ch : Fin R.choiceBound)
    (VL VR : Fin (R.sameWidth laws pc) → L.K) :
    (R.sameTables laws pc i₀).binaryMap (Sum.inr 0) ch VL VR i₀ =
      ∑ ρ : R.Reg, ∑ w : Option (Fin R.choiceBound), VL (R.outIdx laws pc ρ w) * VR (R.outIdx laws pc ρ w) := by
  classical
  rw [FixedRecordTables.binaryMap_apply, Fintype.sum_prod_type]
  have h1 : ∀ l, ∑ rr, (R.sameTables laws pc i₀).binary (Sum.inr 0) ch i₀ l rr * (VL l * VR rr) =
      if R.IsOut laws pc ((DTree.bondEquiv (R.bondN laws pc) R.LadBond).symm l) then VL l * VR l else 0 := by
    intro l
    rw [Finset.sum_eq_single l (fun rr _ hrr => by
      change R.sameJoin laws pc i₀ 0 ch i₀ l rr * _ = 0
      simp [sameJoin, Ne.symm hrr]) (by simp)]
    change R.sameJoin laws pc i₀ 0 ch i₀ l l * _ = _
    unfold sameJoin
    split_ifs with h h' h' <;> simp_all
  rw [Finset.sum_congr rfl fun l _ => h1 l]
  set G : Fin (R.bondN laws pc) × R.LadBond × R.LadBond → L.K := fun p => if R.IsOut laws pc p then
    VL ((DTree.bondEquiv (R.bondN laws pc) R.LadBond) p) * VR ((DTree.bondEquiv (R.bondN laws pc) R.LadBond) p)
    else 0
  have e : ∀ l, (if R.IsOut laws pc ((DTree.bondEquiv (R.bondN laws pc) R.LadBond).symm l) then VL l * VR l else 0) =
      G ((DTree.bondEquiv (R.bondN laws pc) R.LadBond).symm l) := fun l => by
    simp only [G, Equiv.apply_symm_apply]
  rw [Finset.sum_congr rfl fun l _ => e l, DTree.sum_bondIdx G]
  simp only [G]
  rw [R.sum_isOut laws pc (fun p =>
    VL ((DTree.bondEquiv (R.bondN laws pc) R.LadBond) p) * VR ((DTree.bondEquiv (R.bondN laws pc) R.LadBond) p))]
  rfl

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
