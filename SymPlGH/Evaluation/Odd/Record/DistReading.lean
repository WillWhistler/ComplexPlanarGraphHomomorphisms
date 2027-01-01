module

public import SymPlGH.Evaluation.Odd.Record.DistAlphabet

/-!
# Reading distributed trees on slot words

See Section 15.

A distributed tree over the alphabet of a record, with its leaves typed by the positions of a slot
word `s`, has the distributed vector `d ↦ sem T 0 (encS s d)`. Replacing a leaf by a node whose
outputs are the positions of a slot word `c'` contracts the node's coefficient into that position
(`sem_subst_star`). Twisting the positions of a slot word by `α_h` multiplies by `twistKer`
(`sem_twistFrom`).

* `sem_star_encS`, `sem_subst_star`.
* `twistFrom`, `sem_twistFrom`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws)

/-- The value of a node whose children are all leaves, at the codes of a distributed index of its
outputs, is its coefficient. -/
theorem sem_star_encS (ν : DNode R) {V : List (Fin R.letters)} (c : SlotWord V)
    (hν : R.dOutputs ν = (R.slotTypes c).map some) (e : ℕ) (d : R.SIdx c) :
    DTree.sem (R.distAlphabet laws) (DTree.star (R.distAlphabet laws) ν) e (R.encS c d) =
      R.dCoeff laws ν e (R.encS c d) := by
  have hc : (R.encS c d).length = ((R.distAlphabet laws).outputs ν).length ∧
      ∀ (i : ℕ) (hi : i < (R.encS c d).length) (hi' : i < ((R.distAlphabet laws).outputs ν).length),
        (R.encS c d)[i] < (R.distAlphabet laws).dim ((R.distAlphabet laws).outputs ν)[i] := by
    refine ⟨by simp [hν, R.length_encS], fun i hi hi' => ?_⟩
    have h1 := R.encS_lt c d i hi (by simpa [R.length_encS] using hi)
    simpa [hν, dEdgeDim] using h1
  rw [DTree.sem_star]
  exact ite_eq_left_of_eq_true _ _ (eq_true hc)

/-- **Contracting a node into a position**: replacing the leaf at position `n` by a node whose
outputs are the positions of `c'`. -/
theorem sem_subst_star (ν : DNode R) {V : List (Fin R.letters)} (c' : SlotWord V)
    (hν : R.dOutputs ν = (R.slotTypes c').map some) (T : DTree (DNode R))
    (hT : DTree.WF (R.distAlphabet laws) T) (ls₁ ls₂ : List ℕ) (hn : ls₁.length < T.leaves)
    (o : Option (Fin R.letters))
    (hd : (DTree.leafDims (R.distAlphabet laws) 1 T).getD ls₁.length 0 = R.posDim o)
    (d' : R.SIdx c') :
    DTree.sem (R.distAlphabet laws) (DTree.subst ls₁.length (DTree.star (R.distAlphabet laws) ν) T) 0
        (ls₁ ++ R.encS c' d' ++ ls₂) =
      ∑ q ∈ Finset.range (R.posDim o),
        R.dCoeff laws ν q (R.encS c' d') * DTree.sem (R.distAlphabet laws) T 0 (ls₁ ++ q :: ls₂) := by
  rw [DTree.sem_subst (R.distAlphabet laws) _ T 1 ls₁.length 0 ls₁ (R.encS c' d') ls₂ hT hn rfl ?_
    one_pos, hd]
  · exact Finset.sum_congr rfl fun q _ => by rw [R.sem_star_encS laws ν c' hν]
  · rw [DTree.leaves_star, R.length_encS]
    simp [hν]

/-- A node whose children are all leaves is well formed. -/
theorem wf_star (ν : DNode R) : DTree.WF (R.distAlphabet laws) (DTree.star (R.distAlphabet laws) ν) := by
  refine ⟨by simp, ?_⟩
  generalize ((R.distAlphabet laws).outputs ν).length = m
  induction m with
  | zero => trivial
  | succ m ih => exact ⟨trivial, ih⟩

/-- **Replacing a leaf by a node with one output of the same type** keeps the shape: well formed,
the same number of leaves and the same leaf dimensions. -/
theorem subst_unary_shape (ν : DNode R) (o : Option (Fin R.letters))
    (hν : R.dOutputs ν = [some o]) (T : DTree (DNode R)) (hT : DTree.WF (R.distAlphabet laws) T)
    (n : ℕ) (hn : n < T.leaves)
    (hd : (DTree.leafDims (R.distAlphabet laws) 1 T).getD n 0 = R.posDim o) :
    DTree.WF (R.distAlphabet laws) (DTree.subst n (DTree.star (R.distAlphabet laws) ν) T) ∧
      (DTree.subst n (DTree.star (R.distAlphabet laws) ν) T).leaves = T.leaves ∧
      DTree.leafDims (R.distAlphabet laws) 1 (DTree.subst n (DTree.star (R.distAlphabet laws) ν) T) =
        DTree.leafDims (R.distAlphabet laws) 1 T := by
  refine ⟨DTree.wf_subst _ n (R.wf_star laws ν) T hT, ?_, ?_⟩
  · rw [DTree.leaves_subst n (DTree.star (R.distAlphabet laws) ν) T hn, DTree.leaves_star]
    simp [hν]
    omega
  · rw [DTree.leafDims_subst (R.distAlphabet laws) n (DTree.star (R.distAlphabet laws) ν) 1 T hT hn, hd]
    have hs : DTree.leafDims (R.distAlphabet laws) (R.posDim o) (DTree.star (R.distAlphabet laws) ν) =
        [R.posDim o] := by
      simp [DTree.star, DTree.leafDims, hν, DTree.leafDimsL, dEdgeDim]
    rw [hs]
    have hlen := DTree.length_leafDims (R.distAlphabet laws) 1 T hT
    have hget : (DTree.leafDims (R.distAlphabet laws) 1 T)[n]'(by omega) = R.posDim o := by
      rw [← hd, List.getD_eq_getElem]
    conv_rhs => rw [← List.take_append_drop n (DTree.leafDims (R.distAlphabet laws) 1 T),
      List.drop_eq_getElem_cons (by omega), hget]
    simp

/-- The letter code modulo the regular dimension is the regular index. -/
theorem letterCode_mod {a : Fin R.letters} (p : R.Reg × Fin (R.letterDim a)) :
    R.letterCode p % R.rdim = p.1.val := by
  have h := congrArg (fun q => q.1.val) (R.letterDecode_code p)
  simpa [letterDecode] using h

/-- The letter code divided by the regular dimension is the letter index. -/
theorem letterCode_div {a : Fin R.letters} (p : R.Reg × Fin (R.letterDim a)) :
    R.letterCode p / R.rdim = p.2.val := by
  have h := congrArg (fun q => q.2.val) (R.letterDecode_code p)
  simpa [letterDecode] using h

/-- Reading a regular vector at the value of an index reads it at the index. -/
theorem regAt_val (f : R.Reg → L.K) (ρ : R.Reg) : R.regAt f ρ.val = f ρ := by
  simp [regAt, ρ.isLt]

/-- The coefficient of a twisted letter node. -/
theorem dCoeff_twist_letter (a : Fin R.letters) (h : R.Perms) (p p' : R.Reg × Fin (R.letterDim a)) :
    R.dCoeff laws (.twist (some a) h) (R.letterCode p) [R.letterCode p'] =
      R.slotAction h p'.1 p.1 * (if p'.2 = p.2 then 1 else 0) := by
  simp only [dCoeff, R.letterCode_div, R.letterCode_mod, R.regAt_val, Fin.val_inj]
  ring

/-- The coefficient of a twisted multiplication node is the slot action of the twist. -/
theorem dCoeff_twist_mult (h : R.Perms) (ρ ρ' : R.Reg) :
    R.dCoeff laws (.twist none h) ρ.val [ρ'.val] = R.slotAction h ρ' ρ := by
  simp only [dCoeff, R.regAt_val]

/-- **Twist the positions `n, n + 1, …` of the given types by `α_h`.** -/
def twistFrom (h : R.Perms) : ℕ → List (Option (Fin R.letters)) → DTree (DNode R) → DTree (DNode R)
  | _, [], T => T
  | n, o :: os, T => twistFrom h (n + 1) os
      (DTree.subst n (DTree.star (R.distAlphabet laws) (.twist o h)) T)

/-- **The twist of the positions of a slot word** multiplies by the twist kernel. -/
theorem sem_twistFrom (h : R.Perms) : ∀ {v : List (Fin R.letters)} (P : SlotWord v)
    (T : DTree (DNode R)) (ls₁ ls₂ : List ℕ), DTree.WF (R.distAlphabet laws) T →
    ls₁.length + (R.slotTypes P).length ≤ T.leaves →
    (∀ j (hj : j < (R.slotTypes P).length),
      (DTree.leafDims (R.distAlphabet laws) 1 T).getD (ls₁.length + j) 0 =
        R.posDim (R.slotTypes P)[j]) →
    ∀ d' : R.SIdx P,
      DTree.sem (R.distAlphabet laws) (R.twistFrom laws h ls₁.length (R.slotTypes P) T) 0
          (ls₁ ++ R.encS P d' ++ ls₂) =
        ∑ d, R.twistKer h P d' d * DTree.sem (R.distAlphabet laws) T 0 (ls₁ ++ R.encS P d ++ ls₂)
  | _, .nil, T, ls₁, ls₂, _, _, _, d' => by
    erw [R.sum_SIdx_nil]
    simp [twistFrom, twistKer, encS, slotTypes]
  | _, .mult P, T, ls₁, ls₂, hT, hlen, hd, d' => by
    have hn : ls₁.length < T.leaves := by simp [slotTypes] at hlen; omega
    have hd0 : (DTree.leafDims (R.distAlphabet laws) 1 T).getD ls₁.length 0 = R.posDim none := by
      simpa [slotTypes] using hd 0 (by simp [slotTypes])
    obtain ⟨hT1, hl1, hd1⟩ := R.subst_unary_shape laws (.twist none h) none rfl T hT ls₁.length hn hd0
    simp only [slotTypes, twistFrom]
    have e1 : ls₁ ++ R.encS (.mult P) d' ++ ls₂ = (ls₁ ++ [d'.1.val]) ++ R.encS P d'.2 ++ ls₂ := by
      simp [encS]
    rw [e1, show ls₁.length + 1 = (ls₁ ++ [d'.1.val]).length by simp]
    have hlenP : (ls₁ ++ [d'.1.val]).length + (R.slotTypes P).length ≤
        (DTree.subst ls₁.length (DTree.star (R.distAlphabet laws) (.twist none h)) T).leaves := by
      rw [hl1]; simp [slotTypes] at hlen ⊢; omega
    have hdP : ∀ j (hj : j < (R.slotTypes P).length),
        (DTree.leafDims (R.distAlphabet laws) 1
          (DTree.subst ls₁.length (DTree.star (R.distAlphabet laws) (.twist none h)) T)).getD
            ((ls₁ ++ [d'.1.val]).length + j) 0 = R.posDim (R.slotTypes P)[j] := by
      intro j hj
      rw [hd1]
      have h1 := hd (j + 1) (by simp [slotTypes]; omega)
      simp only [slotTypes, List.getElem_cons_succ] at h1
      simp only [List.length_append, List.length_singleton]
      rw [show ls₁.length + 1 + j = ls₁.length + (j + 1) by omega]
      exact h1
    rw [sem_twistFrom h P _ (ls₁ ++ [d'.1.val]) ls₂ hT1 hlenP hdP]
    have key : ∀ d₂ : R.SIdx P,
        DTree.sem (R.distAlphabet laws)
          (DTree.subst ls₁.length (DTree.star (R.distAlphabet laws) (.twist none h)) T) 0
          (ls₁ ++ d'.1.val :: (R.encS P d₂ ++ ls₂)) =
        ∑ ρ : R.Reg, R.slotAction h d'.1 ρ *
          DTree.sem (R.distAlphabet laws) T 0 (ls₁ ++ ρ.val :: (R.encS P d₂ ++ ls₂)) := by
      intro d₂
      have h1 := R.sem_subst_star laws (.twist none h) (SlotWord.mult SlotWord.nil) rfl T hT ls₁
        (R.encS P d₂ ++ ls₂) hn none hd0 (d'.1, ())
      rw [R.sum_range_mult] at h1
      simpa [encS, R.dCoeff_twist_mult laws] using h1
    simp only [List.append_assoc, List.cons_append, List.nil_append, key, Finset.mul_sum]
    erw [R.sum_SIdx_mult]
    simp only [twistKer, encS, List.cons_append]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun d₂ _ => ?_
    ring
  | _, .letter a P, T, ls₁, ls₂, hT, hlen, hd, d' => by
    have hn : ls₁.length < T.leaves := by simp [slotTypes] at hlen; omega
    have hd0 : (DTree.leafDims (R.distAlphabet laws) 1 T).getD ls₁.length 0 = R.posDim (some a) := by
      simpa [slotTypes] using hd 0 (by simp [slotTypes])
    obtain ⟨hT1, hl1, hd1⟩ := R.subst_unary_shape laws (.twist (some a) h) (some a) rfl T hT
      ls₁.length hn hd0
    simp only [slotTypes, twistFrom]
    have e1 : ls₁ ++ R.encS (.letter a P) d' ++ ls₂ =
        (ls₁ ++ [R.letterCode d'.1]) ++ R.encS P d'.2 ++ ls₂ := by
      simp [encS]
    rw [e1, show ls₁.length + 1 = (ls₁ ++ [R.letterCode d'.1]).length by simp]
    have hlenP : (ls₁ ++ [R.letterCode d'.1]).length + (R.slotTypes P).length ≤
        (DTree.subst ls₁.length (DTree.star (R.distAlphabet laws) (.twist (some a) h)) T).leaves := by
      rw [hl1]; simp [slotTypes] at hlen ⊢; omega
    have hdP : ∀ j (hj : j < (R.slotTypes P).length),
        (DTree.leafDims (R.distAlphabet laws) 1
          (DTree.subst ls₁.length (DTree.star (R.distAlphabet laws) (.twist (some a) h)) T)).getD
            ((ls₁ ++ [R.letterCode d'.1]).length + j) 0 = R.posDim (R.slotTypes P)[j] := by
      intro j hj
      rw [hd1]
      have h1 := hd (j + 1) (by simp [slotTypes]; omega)
      simp only [slotTypes, List.getElem_cons_succ] at h1
      simp only [List.length_append, List.length_singleton]
      rw [show ls₁.length + 1 + j = ls₁.length + (j + 1) by omega]
      exact h1
    rw [sem_twistFrom h P _ (ls₁ ++ [R.letterCode d'.1]) ls₂ hT1 hlenP hdP]
    have key : ∀ d₂ : R.SIdx P,
        DTree.sem (R.distAlphabet laws)
          (DTree.subst ls₁.length (DTree.star (R.distAlphabet laws) (.twist (some a) h)) T) 0
          (ls₁ ++ R.letterCode d'.1 :: (R.encS P d₂ ++ ls₂)) =
        ∑ p : R.Reg × Fin (R.letterDim a), (R.slotAction h d'.1.1 p.1 * if d'.1.2 = p.2 then 1 else 0) *
          DTree.sem (R.distAlphabet laws) T 0 (ls₁ ++ R.letterCode p :: (R.encS P d₂ ++ ls₂)) := by
      intro d₂
      have h1 := R.sem_subst_star laws (.twist (some a) h) (SlotWord.letter a SlotWord.nil) rfl T hT ls₁
        (R.encS P d₂ ++ ls₂) hn (some a) hd0 (d'.1, ())
      rw [R.sum_range_letter] at h1
      simpa [encS, R.dCoeff_twist_letter laws] using h1
    simp only [List.append_assoc, List.cons_append, List.nil_append, key, Finset.mul_sum]
    erw [R.sum_SIdx_letter]
    simp only [twistKer, encS, List.cons_append]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun d₂ _ => ?_
    ring

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
