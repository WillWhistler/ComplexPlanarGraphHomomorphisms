module

public import SymPlGH.Evaluation.Odd.Record.Tree.TreeStatesFlat

/-!
# Distributed trees with dictionary nodes

See Section 15 (Theorem 15.20, Step 7).

The nodes of a printed tree are realisable maps of bounded size, given by their tensors. A dictionary (`NodeDict`)
is a family of state matrices, each on a word; its entries become node types of the distributed trees
(`XNode`): a state on the canonical slot word of its word (the root node of a tree), and a state inserted at a
multiplier position (an inserted node), with the coefficients of their columns. The nodes of the record keep their
coefficients. A tree over this alphabet represents a map from the empty word as the trees of the record do
(`XTreeRep`), and the steps of a printed tree act on representing trees as the steps of a tree state do: a state
(`xrep_state`), a node inserted in a gap (`xrep_insertAt`), a reader on one letter (`xrep_growAt`) and a
juxtaposition (`xrep_pair`).

* `NodeDict`, `XNode`, `xAlphabet`;
* `xtwistFrom`, `xgrowTree`, `xgrowAt`, `xinsertAt`: the twist of positions, a node at one position;
* `XTreeRep`, `XFlatRep` and the rules on representing trees.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation}

namespace RecordDatum

/-- **A dictionary of node tensors**: entries, each a state matrix on a word. -/
structure NodeDict (R : RecordDatum L) where
  idx : Type
  word : idx → List (Fin R.letters)
  mat : (j : idx) → Matrix (R.Reg × WordIdx R.letterDim (word j)) (R.Reg × WordIdx R.letterDim []) L.K

end RecordDatum

/-- **The node types of the distributed trees with a dictionary**: the node types of the record, and for every entry
of the dictionary a state and a state inserted at a multiplier position. -/
inductive XNode (R : RecordDatum L) (D : R.NodeDict) where
  | base (ν : DNode R)
  | state (j : D.idx)
  | insert (j : D.idx)

namespace RecordDatum

variable (R : RecordDatum L) (laws : R.Laws) (D : R.NodeDict)

/-- The input edge types of the node types with a dictionary. -/
def xInput : XNode R D → Option (Option (Fin R.letters))
  | .base ν => R.dInput ν
  | .state _ => none
  | .insert _ => some none

/-- The output edge types of the node types with a dictionary. -/
def xOutputs : XNode R D → List (Option (Option (Fin R.letters)))
  | .base ν => R.dOutputs ν
  | .state j => R.canonEdges (D.word j)
  | .insert j => R.canonEdges (D.word j)

/-- **The coefficients of the node types with a dictionary**: an entry as a state is the column of its matrix at the
unit, as an inserted state its column at the coordinate of the multiplier position, both written on `canon V`. -/
def xCoeff : XNode R D → ℕ → List ℕ → L.K
  | .base ν, e, js => R.dCoeff laws ν e js
  | .state j, _, js => R.canonCoeff (D.word j) (R.stateColumn [] (D.mat j)) js
  | .insert j, e, js => R.canonCoeff (D.word j) (R.multColumn [] (D.mat j) e) js

/-- **The alphabet of the distributed trees with a dictionary.** -/
abbrev xAlphabet : DAlphabet L.K where
  edge := Option (Option (Fin R.letters))
  node := XNode R D
  dim := R.dEdgeDim
  input := R.xInput D
  outputs := R.xOutputs D
  coeff := R.xCoeff laws D

/-- The value of a node whose children are all leaves, at the codes of a distributed index of its
outputs, is its coefficient. -/
theorem xsem_star_encS (ν : XNode R D) {V : List (Fin R.letters)} (c : SlotWord V)
    (hν : R.xOutputs D ν = (R.slotTypes c).map some) (e : ℕ) (d : R.SIdx c) :
    DTree.sem (R.xAlphabet laws D) (DTree.star (R.xAlphabet laws D) ν) e (R.encS c d) =
      R.xCoeff laws D ν e (R.encS c d) := by
  have hc : (R.encS c d).length = ((R.xAlphabet laws D).outputs ν).length ∧
      ∀ (i : ℕ) (hi : i < (R.encS c d).length) (hi' : i < ((R.xAlphabet laws D).outputs ν).length),
        (R.encS c d)[i] < (R.xAlphabet laws D).dim ((R.xAlphabet laws D).outputs ν)[i] := by
    refine ⟨by simp [hν, R.length_encS], fun i hi hi' => ?_⟩
    have h1 := R.encS_lt c d i hi (by simpa [R.length_encS] using hi)
    simpa [hν, dEdgeDim] using h1
  rw [DTree.sem_star]
  exact ite_eq_left_of_eq_true _ _ (eq_true hc)

/-- **Contracting a node into a position**: replacing the leaf at position `n` by a node whose
outputs are the positions of `c'`. -/
theorem xsem_subst_star (ν : XNode R D) {V : List (Fin R.letters)} (c' : SlotWord V)
    (hν : R.xOutputs D ν = (R.slotTypes c').map some) (T : DTree (XNode R D))
    (hT : DTree.WF (R.xAlphabet laws D) T) (ls₁ ls₂ : List ℕ) (hn : ls₁.length < T.leaves)
    (o : Option (Fin R.letters))
    (hd : (DTree.leafDims (R.xAlphabet laws D) 1 T).getD ls₁.length 0 = R.posDim o)
    (d' : R.SIdx c') :
    DTree.sem (R.xAlphabet laws D) (DTree.subst ls₁.length (DTree.star (R.xAlphabet laws D) ν) T) 0
        (ls₁ ++ R.encS c' d' ++ ls₂) =
      ∑ q ∈ Finset.range (R.posDim o),
        R.xCoeff laws D ν q (R.encS c' d') * DTree.sem (R.xAlphabet laws D) T 0 (ls₁ ++ q :: ls₂) := by
  rw [DTree.sem_subst (R.xAlphabet laws D) _ T 1 ls₁.length 0 ls₁ (R.encS c' d') ls₂ hT hn rfl ?_
    one_pos, hd]
  · exact Finset.sum_congr rfl fun q _ => by rw [R.xsem_star_encS laws D ν c' hν]
  · rw [DTree.leaves_star, R.length_encS]
    simp [hν]

/-- A node whose children are all leaves is well formed. -/
theorem xwf_star (ν : XNode R D) : DTree.WF (R.xAlphabet laws D) (DTree.star (R.xAlphabet laws D) ν) := by
  refine ⟨by simp, ?_⟩
  generalize ((R.xAlphabet laws D).outputs ν).length = m
  induction m with
  | zero => trivial
  | succ m ih => exact ⟨trivial, ih⟩

/-- **Replacing a leaf by a node with one output of the same type** keeps the shape: well formed,
the same number of leaves and the same leaf dimensions. -/
theorem xsubst_unary_shape (ν : XNode R D) (o : Option (Fin R.letters))
    (hν : R.xOutputs D ν = [some o]) (T : DTree (XNode R D)) (hT : DTree.WF (R.xAlphabet laws D) T)
    (n : ℕ) (hn : n < T.leaves)
    (hd : (DTree.leafDims (R.xAlphabet laws D) 1 T).getD n 0 = R.posDim o) :
    DTree.WF (R.xAlphabet laws D) (DTree.subst n (DTree.star (R.xAlphabet laws D) ν) T) ∧
      (DTree.subst n (DTree.star (R.xAlphabet laws D) ν) T).leaves = T.leaves ∧
      DTree.leafDims (R.xAlphabet laws D) 1 (DTree.subst n (DTree.star (R.xAlphabet laws D) ν) T) =
        DTree.leafDims (R.xAlphabet laws D) 1 T := by
  refine ⟨DTree.wf_subst _ n (R.xwf_star laws D ν) T hT, ?_, ?_⟩
  · rw [DTree.leaves_subst n (DTree.star (R.xAlphabet laws D) ν) T hn, DTree.leaves_star]
    simp [hν]
    omega
  · rw [DTree.leafDims_subst (R.xAlphabet laws D) n (DTree.star (R.xAlphabet laws D) ν) 1 T hT hn, hd]
    have hs : DTree.leafDims (R.xAlphabet laws D) (R.posDim o) (DTree.star (R.xAlphabet laws D) ν) =
        [R.posDim o] := by
      simp [DTree.star, DTree.leafDims, hν, DTree.leafDimsL, dEdgeDim]
    rw [hs]
    have hlen := DTree.length_leafDims (R.xAlphabet laws D) 1 T hT
    have hget : (DTree.leafDims (R.xAlphabet laws D) 1 T)[n]'(by omega) = R.posDim o := by
      rw [← hd, List.getD_eq_getElem]
    conv_rhs => rw [← List.take_append_drop n (DTree.leafDims (R.xAlphabet laws D) 1 T),
      List.drop_eq_getElem_cons (by omega), hget]
    simp

/-- **Twist the positions `n, n + 1, …` of the given types by `α_h`.** -/
def xtwistFrom (h : R.Perms) : ℕ → List (Option (Fin R.letters)) → DTree (XNode R D) → DTree (XNode R D)
  | _, [], T => T
  | n, o :: os, T => xtwistFrom h (n + 1) os
      (DTree.subst n (DTree.star (R.xAlphabet laws D) (.base (.twist o h))) T)

/-- **The twist of the positions of a slot word** multiplies by the twist kernel. -/
theorem xsem_twistFrom (h : R.Perms) : ∀ {v : List (Fin R.letters)} (P : SlotWord v)
    (T : DTree (XNode R D)) (ls₁ ls₂ : List ℕ), DTree.WF (R.xAlphabet laws D) T →
    ls₁.length + (R.slotTypes P).length ≤ T.leaves →
    (∀ j (hj : j < (R.slotTypes P).length),
      (DTree.leafDims (R.xAlphabet laws D) 1 T).getD (ls₁.length + j) 0 =
        R.posDim (R.slotTypes P)[j]) →
    ∀ d' : R.SIdx P,
      DTree.sem (R.xAlphabet laws D) (R.xtwistFrom laws D h ls₁.length (R.slotTypes P) T) 0
          (ls₁ ++ R.encS P d' ++ ls₂) =
        ∑ d, R.twistKer h P d' d * DTree.sem (R.xAlphabet laws D) T 0 (ls₁ ++ R.encS P d ++ ls₂)
  | _, .nil, T, ls₁, ls₂, _, _, _, d' => by
    erw [R.sum_SIdx_nil]
    simp [xtwistFrom, twistKer, encS, slotTypes]
  | _, .mult P, T, ls₁, ls₂, hT, hlen, hd, d' => by
    have hn : ls₁.length < T.leaves := by simp [slotTypes] at hlen; omega
    have hd0 : (DTree.leafDims (R.xAlphabet laws D) 1 T).getD ls₁.length 0 = R.posDim none := by
      simpa [slotTypes] using hd 0 (by simp [slotTypes])
    obtain ⟨hT1, hl1, hd1⟩ := R.xsubst_unary_shape laws D (.base (.twist none h)) none rfl T hT ls₁.length hn hd0
    simp only [slotTypes, xtwistFrom]
    have e1 : ls₁ ++ R.encS (.mult P) d' ++ ls₂ = (ls₁ ++ [d'.1.val]) ++ R.encS P d'.2 ++ ls₂ := by
      simp [encS]
    rw [e1, show ls₁.length + 1 = (ls₁ ++ [d'.1.val]).length by simp]
    have hlenP : (ls₁ ++ [d'.1.val]).length + (R.slotTypes P).length ≤
        (DTree.subst ls₁.length (DTree.star (R.xAlphabet laws D) (.base (.twist none h))) T).leaves := by
      rw [hl1]; simp [slotTypes] at hlen ⊢; omega
    have hdP : ∀ j (hj : j < (R.slotTypes P).length),
        (DTree.leafDims (R.xAlphabet laws D) 1
          (DTree.subst ls₁.length (DTree.star (R.xAlphabet laws D) (.base (.twist none h))) T)).getD
            ((ls₁ ++ [d'.1.val]).length + j) 0 = R.posDim (R.slotTypes P)[j] := by
      intro j hj
      rw [hd1]
      have h1 := hd (j + 1) (by simp [slotTypes]; omega)
      simp only [slotTypes, List.getElem_cons_succ] at h1
      simp only [List.length_append, List.length_singleton]
      rw [show ls₁.length + 1 + j = ls₁.length + (j + 1) by omega]
      exact h1
    rw [xsem_twistFrom h P _ (ls₁ ++ [d'.1.val]) ls₂ hT1 hlenP hdP]
    have key : ∀ d₂ : R.SIdx P,
        DTree.sem (R.xAlphabet laws D)
          (DTree.subst ls₁.length (DTree.star (R.xAlphabet laws D) (.base (.twist none h))) T) 0
          (ls₁ ++ d'.1.val :: (R.encS P d₂ ++ ls₂)) =
        ∑ ρ : R.Reg, R.slotAction h d'.1 ρ *
          DTree.sem (R.xAlphabet laws D) T 0 (ls₁ ++ ρ.val :: (R.encS P d₂ ++ ls₂)) := by
      intro d₂
      have h1 := R.xsem_subst_star laws D (.base (.twist none h)) (SlotWord.mult SlotWord.nil) rfl T hT ls₁
        (R.encS P d₂ ++ ls₂) hn none hd0 (d'.1, ())
      rw [R.sum_range_mult] at h1
      simpa [encS, xCoeff, R.dCoeff_twist_mult laws] using h1
    simp only [List.append_assoc, List.cons_append, List.nil_append, key, Finset.mul_sum]
    erw [R.sum_SIdx_mult]
    simp only [twistKer, encS, List.cons_append]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun d₂ _ => ?_
    ring
  | _, .letter a P, T, ls₁, ls₂, hT, hlen, hd, d' => by
    have hn : ls₁.length < T.leaves := by simp [slotTypes] at hlen; omega
    have hd0 : (DTree.leafDims (R.xAlphabet laws D) 1 T).getD ls₁.length 0 = R.posDim (some a) := by
      simpa [slotTypes] using hd 0 (by simp [slotTypes])
    obtain ⟨hT1, hl1, hd1⟩ := R.xsubst_unary_shape laws D (.base (.twist (some a) h)) (some a) rfl T hT
      ls₁.length hn hd0
    simp only [slotTypes, xtwistFrom]
    have e1 : ls₁ ++ R.encS (.letter a P) d' ++ ls₂ =
        (ls₁ ++ [R.letterCode d'.1]) ++ R.encS P d'.2 ++ ls₂ := by
      simp [encS]
    rw [e1, show ls₁.length + 1 = (ls₁ ++ [R.letterCode d'.1]).length by simp]
    have hlenP : (ls₁ ++ [R.letterCode d'.1]).length + (R.slotTypes P).length ≤
        (DTree.subst ls₁.length (DTree.star (R.xAlphabet laws D) (.base (.twist (some a) h))) T).leaves := by
      rw [hl1]; simp [slotTypes] at hlen ⊢; omega
    have hdP : ∀ j (hj : j < (R.slotTypes P).length),
        (DTree.leafDims (R.xAlphabet laws D) 1
          (DTree.subst ls₁.length (DTree.star (R.xAlphabet laws D) (.base (.twist (some a) h))) T)).getD
            ((ls₁ ++ [R.letterCode d'.1]).length + j) 0 = R.posDim (R.slotTypes P)[j] := by
      intro j hj
      rw [hd1]
      have h1 := hd (j + 1) (by simp [slotTypes]; omega)
      simp only [slotTypes, List.getElem_cons_succ] at h1
      simp only [List.length_append, List.length_singleton]
      rw [show ls₁.length + 1 + j = ls₁.length + (j + 1) by omega]
      exact h1
    rw [xsem_twistFrom h P _ (ls₁ ++ [R.letterCode d'.1]) ls₂ hT1 hlenP hdP]
    have key : ∀ d₂ : R.SIdx P,
        DTree.sem (R.xAlphabet laws D)
          (DTree.subst ls₁.length (DTree.star (R.xAlphabet laws D) (.base (.twist (some a) h))) T) 0
          (ls₁ ++ R.letterCode d'.1 :: (R.encS P d₂ ++ ls₂)) =
        ∑ p : R.Reg × Fin (R.letterDim a), (R.slotAction h d'.1.1 p.1 * if d'.1.2 = p.2 then 1 else 0) *
          DTree.sem (R.xAlphabet laws D) T 0 (ls₁ ++ R.letterCode p :: (R.encS P d₂ ++ ls₂)) := by
      intro d₂
      have h1 := R.xsem_subst_star laws D (.base (.twist (some a) h)) (SlotWord.letter a SlotWord.nil) rfl T hT ls₁
        (R.encS P d₂ ++ ls₂) hn (some a) hd0 (d'.1, ())
      rw [R.sum_range_letter] at h1
      simpa [encS, xCoeff, R.dCoeff_twist_letter laws] using h1
    simp only [List.append_assoc, List.cons_append, List.nil_append, key, Finset.mul_sum]
    erw [R.sum_SIdx_letter]
    simp only [twistKer, encS, List.cons_append]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun d₂ _ => ?_
    ring


/-- The leaf dimensions of a star are the edge dimensions of its outputs. -/
theorem xleafDims_star (ν : XNode R D) (d : ℕ) :
    DTree.leafDims (R.xAlphabet laws D) d (DTree.star (R.xAlphabet laws D) ν) =
      (R.xOutputs D ν).map R.dEdgeDim := by
  simp only [DTree.star, DTree.leafDims]
  exact leafDimsL_replicate (R.xAlphabet laws D) _

/-- **Twisting positions keeps the shape** of a tree. -/
theorem xtwistFrom_shape (h : R.Perms) : ∀ (os : List (Option (Fin R.letters))) (n : ℕ)
    (T : DTree (XNode R D)), DTree.WF (R.xAlphabet laws D) T → n + os.length ≤ T.leaves →
    (∀ j (hj : j < os.length), (DTree.leafDims (R.xAlphabet laws D) 1 T).getD (n + j) 0 =
      R.posDim os[j]) →
    DTree.WF (R.xAlphabet laws D) (R.xtwistFrom laws D h n os T) ∧
      (R.xtwistFrom laws D h n os T).leaves = T.leaves ∧
      DTree.leafDims (R.xAlphabet laws D) 1 (R.xtwistFrom laws D h n os T) =
        DTree.leafDims (R.xAlphabet laws D) 1 T
  | [], _, T, hT, _, _ => ⟨hT, rfl, rfl⟩
  | o :: os, n, T, hT, hn, hd => by
    obtain ⟨h1, h2, h3⟩ := R.xsubst_unary_shape laws D (.base (.twist o h)) o rfl T hT n
      (by simp at hn; omega) (by have e := hd 0 (by simp); rw [Nat.add_zero] at e; exact e)
    obtain ⟨g1, g2, g3⟩ := xtwistFrom_shape h os (n + 1) _ h1 (by rw [h2]; simp at hn; omega)
      (fun j hj => by
        rw [h3, show n + 1 + j = n + (j + 1) by omega]
        exact hd (j + 1) (by simpa using hj))
    exact ⟨g1, g2.trans h2, g3.trans h3⟩

/-- A star is typed by the input of its node. -/
theorem xtyped_star (ν : XNode R D) :
    DTree.Typed (R.xAlphabet laws D) (R.xInput D ν) (DTree.star (R.xAlphabet laws D) ν) :=
  ⟨rfl, typedL_replicate (R.xAlphabet laws D) _⟩

/-- The leaf types of a star are the outputs of its node. -/
theorem xleafTypes_star (ν : XNode R D) (t : Option (Option (Fin R.letters))) :
    DTree.leafTypes (R.xAlphabet laws D) t (DTree.star (R.xAlphabet laws D) ν) = R.xOutputs D ν := by
  simp only [DTree.star, DTree.leafTypes]
  exact leafTypesL_replicate (R.xAlphabet laws D) _

/-- **Replacing a leaf by a node of its type** keeps the tree typed, and the leaf types become
the output types of the node. -/
theorem xsubst_typed (ν : XNode R D) (T : DTree (XNode R D)) (hT : DTree.WF (R.xAlphabet laws D) T)
    (hty : DTree.Typed (R.xAlphabet laws D) none T) (n : ℕ) (hn : n < T.leaves)
    (hin : (DTree.leafTypes (R.xAlphabet laws D) none T).getD n none = R.xInput D ν) :
    DTree.Typed (R.xAlphabet laws D) none (DTree.subst n (DTree.star (R.xAlphabet laws D) ν) T) ∧
      DTree.leafTypes (R.xAlphabet laws D) none (DTree.subst n (DTree.star (R.xAlphabet laws D) ν) T) =
        (DTree.leafTypes (R.xAlphabet laws D) none T).take n ++ R.xOutputs D ν ++
          (DTree.leafTypes (R.xAlphabet laws D) none T).drop (n + 1) := by
  refine ⟨DTree.typed_subst (R.xAlphabet laws D) n none none T hT hn hty
    (by rw [hin]; exact R.xtyped_star laws D ν), ?_⟩
  rw [DTree.leafTypes_subst (R.xAlphabet laws D) n _ none none T hT hn, R.xleafTypes_star laws D]

/-- **Twisting positions keeps the tree typed and its leaf types.** -/
theorem xtwistFrom_typed (h : R.Perms) : ∀ (os : List (Option (Fin R.letters))) (n : ℕ)
    (T : DTree (XNode R D)), DTree.WF (R.xAlphabet laws D) T → n + os.length ≤ T.leaves →
    DTree.Typed (R.xAlphabet laws D) none T →
    (∀ j (hj : j < os.length), (DTree.leafTypes (R.xAlphabet laws D) none T).getD (n + j) none =
      some os[j]) →
    DTree.Typed (R.xAlphabet laws D) none (R.xtwistFrom laws D h n os T) ∧
      DTree.leafTypes (R.xAlphabet laws D) none (R.xtwistFrom laws D h n os T) =
        DTree.leafTypes (R.xAlphabet laws D) none T
  | [], _, T, _, _, hty, _ => ⟨hty, rfl⟩
  | o :: os, n, T, hT, hn, hty, hd => by
    have hd0 : (DTree.leafTypes (R.xAlphabet laws D) none T).getD n none = some o := by
      have e := hd 0 (by simp)
      rw [Nat.add_zero] at e
      exact e
    have hn' : n < T.leaves := by simp at hn; omega
    obtain ⟨t1, t2⟩ := R.xsubst_typed laws D (.base (.twist o h)) T hT hty n hn' hd0
    have hlen := DTree.length_leafTypes (R.xAlphabet laws D) none T hT
    have t2' : DTree.leafTypes (R.xAlphabet laws D) none
        (DTree.subst n (DTree.star (R.xAlphabet laws D) (.base (.twist o h))) T) =
        DTree.leafTypes (R.xAlphabet laws D) none T := by
      rw [t2]
      change _ ++ [some o] ++ _ = _
      conv_rhs => rw [← List.take_append_drop n (DTree.leafTypes (R.xAlphabet laws D) none T),
        List.drop_eq_getElem_cons (by omega)]
      rw [List.getD_eq_getElem _ _ (by omega)] at hd0
      rw [hd0]
      simp
    obtain ⟨w1, -, -⟩ := R.xsubst_unary_shape laws D (.base (.twist o h)) o rfl T hT n hn'
      (by show (DTree.leafDims (R.xAlphabet laws D) ((R.xAlphabet laws D).dim none) T).getD n 0 = _
          rw [DTree.leafDims_eq_map (R.xAlphabet laws D) none,
            List.getD_eq_getElem _ _ (by simp; omega)]
          rw [List.getD_eq_getElem _ _ (by omega)] at hd0
          simp [hd0, dEdgeDim])
    have hl1 : (DTree.subst n (DTree.star (R.xAlphabet laws D) (.base (.twist o h))) T).leaves = T.leaves := by
      rw [DTree.leaves_subst _ _ T hn', DTree.leaves_star]
      change T.leaves - 1 + (R.xOutputs D (.base (.twist o h))).length = T.leaves
      simp only [xOutputs, dOutputs, List.length_singleton]
      omega
    obtain ⟨g1, g2⟩ := xtwistFrom_typed h os (n + 1) _ w1
      (by rw [hl1]; simp only [List.length_cons] at hn; omega) t1
      (fun j hj => by
        rw [t2', show n + 1 + j = n + (j + 1) by omega]
        exact hd (j + 1) (by simpa using hj))
    exact ⟨g1, g2.trans t2'⟩


section Grow

variable {l u V r : List (Fin R.letters)} (s₁ : SlotWord l) (m : SlotWord []) (c : SlotWord u)
  (s₂ : SlotWord r) (h : R.Perms)
  (X : Matrix (R.Reg × WordIdx R.letterDim V) (R.Reg × WordIdx R.letterDim u) L.K)

/-- **The tree of a coupon at one position**: the leaf at the position is replaced by the coupon
node, and every leaf before it is twisted by `α_h`. -/
def xgrowTree (ν : XNode R D) (T : DTree (XNode R D)) : DTree (XNode R D) :=
  R.xtwistFrom laws D h 0 (R.slotTypes (s₁.append m))
    (DTree.subst (R.slotTypes (s₁.append m)).length (DTree.star (R.xAlphabet laws D) ν) T)

/-- **The coupon on trees**: the value of `xgrowTree` is the kernel applied to the value of the
tree. -/
theorem xsem_growTree (ν : XNode R D) {o : Option (Fin R.letters)} (hc : R.slotTypes c = [o])
    (hν : R.xOutputs D ν = (R.slotTypes (canon V)).map some)
    (hcoef : ∀ (dc : R.SIdx c) (dV : R.SIdx (canon V)),
      R.xCoeff laws D ν ((R.encS c dc).headD 0) (R.encS (canon V) dV) =
        R.canonVec (X *ᵥ R.chainUnit laws c dc) dV)
    (hsum : ∀ f : ℕ → L.K, ∑ q ∈ Finset.range (R.posDim o), f q = ∑ dc : R.SIdx c, f ((R.encS c dc).headD 0))
    (hsingle : ∀ dc : R.SIdx c, R.encS c dc = [(R.encS c dc).headD 0])
    (T : DTree (XNode R D)) (hT : DTree.WF (R.xAlphabet laws D) T)
    (hlv : T.leaves = (R.slotTypes ((s₁.append (m.append c)).append s₂)).length)
    (hdims : DTree.leafDims (R.xAlphabet laws D) 1 T =
      (R.slotTypes ((s₁.append (m.append c)).append s₂)).map R.posDim)
    (x' : R.SIdx s₁ × R.SIdx m × R.SIdx (canon V) × R.SIdx s₂) :
    DTree.sem (R.xAlphabet laws D) (R.xgrowTree laws D s₁ m h ν T) 0
        (R.encS ((s₁.append (m.append (canon V))).append s₂) (R.growJoin s₁ m s₂ (canon V) x')) =
      ∑ d, R.growKer laws s₁ m c s₂ h X (R.growJoin s₁ m s₂ (canon V) x') d *
        DTree.sem (R.xAlphabet laws D) T 0 (R.encS ((s₁.append (m.append c)).append s₂) d) := by
  set A := R.xAlphabet laws D
  have hts : R.slotTypes ((s₁.append (m.append c)).append s₂) =
      R.slotTypes (s₁.append m) ++ o :: R.slotTypes s₂ := by
    simp [R.slotTypes_append, hc]
  have hlenT : T.leaves = (R.slotTypes (s₁.append m)).length + 1 + (R.slotTypes s₂).length := by
    rw [hlv, hts]; simp; omega
  have hp0 : (R.slotTypes (s₁.append m)).length < T.leaves := by omega
  have hdimsT : DTree.leafDims A 1 T = (R.slotTypes (s₁.append m)).map R.posDim ++ R.posDim o ::
      (R.slotTypes s₂).map R.posDim := by
    rw [hdims, hts]; simp
  have hd0 : (DTree.leafDims A 1 T).getD (R.slotTypes (s₁.append m)).length 0 = R.posDim o := by
    rw [hdimsT, List.getD_append_right _ _ _ _ (by simp)]
    simp
  -- the tree with the coupon node
  set T₁ := DTree.subst (R.slotTypes (s₁.append m)).length (DTree.star A ν) T with hT₁def
  have hT₁ : DTree.WF A T₁ := DTree.wf_subst A _ (R.xwf_star laws D ν) T hT
  have hlen₁ : ([] : List ℕ).length + (R.slotTypes (s₁.append m)).length ≤ T₁.leaves := by
    rw [hT₁def, DTree.leaves_subst _ _ T hp0, DTree.leaves_star]
    simp
    omega
  have hd₁ : ∀ j (hj : j < (R.slotTypes (s₁.append m)).length),
      (DTree.leafDims A 1 T₁).getD (([] : List ℕ).length + j) 0 = R.posDim (R.slotTypes (s₁.append m))[j] := by
    intro j hj
    rw [hT₁def, DTree.leafDims_subst A _ _ 1 T hT hp0, hdimsT]
    simp only [List.length_nil, Nat.zero_add]
    rw [List.append_assoc, List.getD_append _ _ _ _ (by simp; omega)]
    rw [List.getD_eq_getElem _ _ (by simp; omega)]
    simp
  -- the left side through the twist
  rw [R.encS_growJoin]
  have e0 : R.encS s₁ x'.1 ++ (R.encS m x'.2.1 ++ (R.encS (canon V) x'.2.2.1 ++ R.encS s₂ x'.2.2.2)) =
      [] ++ R.encS (s₁.append m) ((R.sAppend s₁ m).symm (x'.1, x'.2.1)) ++
        (R.encS (canon V) x'.2.2.1 ++ R.encS s₂ x'.2.2.2) := by
    rw [R.encS_append, Equiv.apply_symm_apply]
    simp
  rw [e0]
  change DTree.sem A (R.xtwistFrom laws D h ([] : List ℕ).length (R.slotTypes (s₁.append m)) T₁) 0 _ = _
  rw [R.xsem_twistFrom laws D h (s₁.append m) T₁ [] _ hT₁ hlen₁ hd₁, R.sum_sAppend s₁ m]
  simp only [R.twistKer_append, Equiv.apply_symm_apply, R.encS_append, List.nil_append]
  -- the coupon node
  have hcoupon : ∀ (d₁ : R.SIdx s₁) (dm : R.SIdx m),
      DTree.sem (R.xAlphabet laws D) T₁ 0 (R.encS s₁ d₁ ++ R.encS m dm ++
        (R.encS (canon V) x'.2.2.1 ++ R.encS s₂ x'.2.2.2)) =
      ∑ dc : R.SIdx c, R.canonVec (X *ᵥ R.chainUnit laws c dc) x'.2.2.1 *
        DTree.sem (R.xAlphabet laws D) T 0
          (R.encS s₁ d₁ ++ (R.encS m dm ++ (R.encS c dc ++ R.encS s₂ x'.2.2.2))) := by
    intro d₁ dm
    have hl : (R.encS s₁ d₁ ++ R.encS m dm).length = (R.slotTypes (s₁.append m)).length := by
      simp [R.length_encS, R.slotTypes_append]
    have key := R.xsem_subst_star laws D ν (canon V) hν T hT (R.encS s₁ d₁ ++ R.encS m dm)
      (R.encS s₂ x'.2.2.2) (by rw [hl]; exact hp0) o (by rw [hl]; exact hd0) x'.2.2.1
    rw [hl] at key
    rw [← List.append_assoc, key, hsum]
    refine Finset.sum_congr rfl fun dc _ => ?_
    rw [hcoef]
    congr 2
    conv_rhs => rw [hsingle dc]
    simp
  simp only [hcoupon]
  -- the right side
  rw [R.sum_growJoin s₁ m s₂ c]
  simp only [growKer, R.growParts_join]
  simp only [growJoin, Equiv.apply_symm_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_congr rfl fun dm _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun dc _ => ?_
  rw [List.append_assoc, List.append_assoc]
  ring

/-- **A coupon at one position, on trees and chains** (Theorem 15.20 for one bounded vertex): the
chain of `xgrowTree` read on `s₁ · (m · canon V) · s₂` is `growOp` applied to the chain of the tree
read on `s₁ · (m · c) · s₂`. -/
theorem xchainCol_growTree (ν : XNode R D) {o : Option (Fin R.letters)} (hc : R.slotTypes c = [o])
    (hν : R.xOutputs D ν = (R.slotTypes (canon V)).map some)
    (hX : R.Twisted laws h X)
    (hXr : RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) u)
      (wordPassage (R.refPassage laws) V) X)
    (hcoef : ∀ (dc : R.SIdx c) (dV : R.SIdx (canon V)),
      R.xCoeff laws D ν ((R.encS c dc).headD 0) (R.encS (canon V) dV) =
        R.canonVec (X *ᵥ R.chainUnit laws c dc) dV)
    (hsum : ∀ f : ℕ → L.K, ∑ q ∈ Finset.range (R.posDim o), f q = ∑ dc : R.SIdx c, f ((R.encS c dc).headD 0))
    (hsingle : ∀ dc : R.SIdx c, R.encS c dc = [(R.encS c dc).headD 0])
    (T : DTree (XNode R D)) (hT : DTree.WF (R.xAlphabet laws D) T)
    (hlv : T.leaves = (R.slotTypes ((s₁.append (m.append c)).append s₂)).length)
    (hdims : DTree.leafDims (R.xAlphabet laws D) 1 T =
      (R.slotTypes ((s₁.append (m.append c)).append s₂)).map R.posDim) (τ : R.Reg) :
    ∑ d', DTree.sem (R.xAlphabet laws D) (R.xgrowTree laws D s₁ m h ν T) 0
        (R.encS ((s₁.append (m.append (canon V))).append s₂) d') •
        R.chainCol laws ((s₁.append (m.append (canon V))).append s₂) d' τ =
      R.growOp laws l r X *ᵥ ∑ d, DTree.sem (R.xAlphabet laws D) T 0
        (R.encS ((s₁.append (m.append c)).append s₂) d) •
        R.chainCol laws ((s₁.append (m.append c)).append s₂) d τ := by
  have hL : ∀ d', DTree.sem (R.xAlphabet laws D) (R.xgrowTree laws D s₁ m h ν T) 0
      (R.encS ((s₁.append (m.append (canon V))).append s₂) d') =
      ∑ d, R.growKer laws s₁ m c s₂ h X d' d *
        DTree.sem (R.xAlphabet laws D) T 0 (R.encS ((s₁.append (m.append c)).append s₂) d) := by
    intro d'
    rw [← R.growJoin_parts s₁ m s₂ (canon V) d']
    exact R.xsem_growTree laws D s₁ m c s₂ h X ν hc hν hcoef hsum hsingle T hT hlv hdims _
  have hR : ∀ d, R.growOp laws l r X *ᵥ R.chainCol laws ((s₁.append (m.append c)).append s₂) d τ =
      ∑ d', R.growKer laws s₁ m c s₂ h X d' d •
        R.chainCol laws ((s₁.append (m.append (canon V))).append s₂) d' τ := by
    intro d
    rw [← R.growJoin_parts s₁ m s₂ c d]
    exact (R.sum_growKer_chainCol laws s₁ m c s₂ h X hX hXr _ τ).symm
  rw [Matrix.mulVec_sum]
  simp only [Matrix.mulVec_smul, hR, hL, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]

end Grow

section Shape

variable {l u V r : List (Fin R.letters)} (s₁ : SlotWord l) (m : SlotWord []) (c : SlotWord u)
  (s₂ : SlotWord r) (h : R.Perms)


/-- **The shape of `xgrowTree`**: well formed, with one leaf per position of the new slot word, of
its dimension. -/
theorem xgrowTree_shape (ν : XNode R D) {o : Option (Fin R.letters)} (hc : R.slotTypes c = [o])
    (hν : R.xOutputs D ν = (R.slotTypes (canon V)).map some)
    (T : DTree (XNode R D)) (hT : DTree.WF (R.xAlphabet laws D) T)
    (hlv : T.leaves = (R.slotTypes ((s₁.append (m.append c)).append s₂)).length)
    (hdims : DTree.leafDims (R.xAlphabet laws D) 1 T =
      (R.slotTypes ((s₁.append (m.append c)).append s₂)).map R.posDim) :
    DTree.WF (R.xAlphabet laws D) (R.xgrowTree laws D s₁ m h ν T) ∧
      (R.xgrowTree laws D s₁ m h ν T).leaves =
        (R.slotTypes ((s₁.append (m.append (canon V))).append s₂)).length ∧
      DTree.leafDims (R.xAlphabet laws D) 1 (R.xgrowTree laws D s₁ m h ν T) =
        (R.slotTypes ((s₁.append (m.append (canon V))).append s₂)).map R.posDim := by
  set A := R.xAlphabet laws D
  set P := R.slotTypes (s₁.append m) with hP
  have hts : R.slotTypes ((s₁.append (m.append c)).append s₂) = P ++ o :: R.slotTypes s₂ := by
    simp [hP, R.slotTypes_append, hc]
  have hts' : R.slotTypes ((s₁.append (m.append (canon V))).append s₂) =
      P ++ R.slotTypes (canon V) ++ R.slotTypes s₂ := by
    simp [hP, R.slotTypes_append]
  have hp0 : P.length < T.leaves := by rw [hlv, hts]; simp
  set T₁ := DTree.subst P.length (DTree.star A ν) T with hT₁
  have w₁ : DTree.WF A T₁ := DTree.wf_subst A _ (R.xwf_star laws D ν) T hT
  have l₁ : T₁.leaves = (P ++ R.slotTypes (canon V) ++ R.slotTypes s₂).length := by
    rw [hT₁, DTree.leaves_subst _ _ T hp0, DTree.leaves_star, hlv, hts]
    change _ - 1 + (R.xOutputs D ν).length = _
    rw [hν]
    simp
    omega
  have d₁ : DTree.leafDims A 1 T₁ = (P ++ R.slotTypes (canon V) ++ R.slotTypes s₂).map R.posDim := by
    rw [hT₁, DTree.leafDims_subst A _ _ 1 T hT hp0, hdims, hts, R.xleafDims_star laws D, hν]
    simp [List.drop_append, dEdgeDim, Function.comp_def]
  have hget : ∀ j (hj : j < P.length), (DTree.leafDims A 1 T₁).getD (0 + j) 0 = R.posDim P[j] := by
    intro j hj
    rw [d₁, List.append_assoc, List.map_append, Nat.zero_add,
      List.getD_append _ _ _ _ (by simpa using hj)]
    simp [List.getElem?_eq_getElem hj]
  obtain ⟨g1, g2, g3⟩ := R.xtwistFrom_shape laws D h P 0 T₁ w₁ (by rw [l₁]; simp) hget
  refine ⟨g1, ?_, ?_⟩
  · change (R.xtwistFrom laws D h 0 P T₁).leaves = _
    rw [g2, l₁, hts']
  · change DTree.leafDims A 1 (R.xtwistFrom laws D h 0 P T₁) = _
    rw [g3, d₁, hts']

/-- **`xgrowTree` keeps the tree typed**, with the leaf types of the new slot word. -/
theorem xgrowTree_typed (ν : XNode R D) {o : Option (Fin R.letters)} (hc : R.slotTypes c = [o])
    (hν : R.xOutputs D ν = (R.slotTypes (canon V)).map some) (hin : R.xInput D ν = some o)
    (T : DTree (XNode R D)) (hT : DTree.WF (R.xAlphabet laws D) T)
    (hlv : T.leaves = (R.slotTypes ((s₁.append (m.append c)).append s₂)).length)
    (hty : DTree.Typed (R.xAlphabet laws D) none T)
    (htys : DTree.leafTypes (R.xAlphabet laws D) none T =
      (R.slotTypes ((s₁.append (m.append c)).append s₂)).map some) :
    DTree.Typed (R.xAlphabet laws D) none (R.xgrowTree laws D s₁ m h ν T) ∧
      DTree.leafTypes (R.xAlphabet laws D) none (R.xgrowTree laws D s₁ m h ν T) =
        (R.slotTypes ((s₁.append (m.append (canon V))).append s₂)).map some := by
  set A := R.xAlphabet laws D
  set P := R.slotTypes (s₁.append m) with hP
  have hts : R.slotTypes ((s₁.append (m.append c)).append s₂) = P ++ o :: R.slotTypes s₂ := by
    simp [hP, R.slotTypes_append, hc]
  have hts' : R.slotTypes ((s₁.append (m.append (canon V))).append s₂) =
      P ++ R.slotTypes (canon V) ++ R.slotTypes s₂ := by
    simp [hP, R.slotTypes_append]
  have hp0 : P.length < T.leaves := by rw [hlv, hts]; simp
  have hget : (DTree.leafTypes A none T).getD P.length none = R.xInput D ν := by
    rw [htys, hts, hin]
    simp
  obtain ⟨t1, t2⟩ := R.xsubst_typed laws D ν T hT hty P.length hp0 hget
  set T₁ := DTree.subst P.length (DTree.star A ν) T with hT₁
  have w₁ : DTree.WF A T₁ := DTree.wf_subst A _ (R.xwf_star laws D ν) T hT
  have t2' : DTree.leafTypes A none T₁ = (P ++ R.slotTypes (canon V) ++ R.slotTypes s₂).map some := by
    rw [t2, htys, hts, hν]
    simp [List.drop_append]
  have l₁ : P.length ≤ T₁.leaves := by
    rw [← DTree.length_leafTypes A none T₁ w₁, t2']
    simp
  obtain ⟨g1, g2⟩ := R.xtwistFrom_typed laws D h P 0 T₁ w₁ (by simpa using l₁) t1
    (fun j hj => by
      rw [t2', Nat.zero_add, List.map_append, List.map_append, List.append_assoc,
        List.getD_append _ _ _ _ (by simpa using hj)]
      simp [List.getElem?_eq_getElem hj])
  refine ⟨g1, ?_⟩
  change DTree.leafTypes A none (R.xtwistFrom laws D h 0 P T₁) = _
  rw [g2, t2', hts']

end Shape

/-- **The tree after a coupon or a reader at the `n`-th letter**: the leaf at that letter is
replaced by the node, the leaves before it are twisted by `α_h`, and the position types are
updated. -/
def xgrowAt (acc : DTree (XNode R D) × List (Option (Fin R.letters))) (n : ℕ) (h : R.Perms)
    (ν : XNode R D) (V : List (Fin R.letters)) : DTree (XNode R D) × List (Option (Fin R.letters)) :=
  (R.xtwistFrom laws D h 0 (acc.2.take (letterPos n acc.2))
      (DTree.subst (letterPos n acc.2) (DTree.star (R.xAlphabet laws D) ν) acc.1),
    acc.2.take (letterPos n acc.2) ++ R.slotTypes (canon V) ++ acc.2.drop (letterPos n acc.2 + 1))

/-- Growing a canonical word splits the slot word at the growth point. -/
theorem xgrowAt_split {l r u V : List (Fin R.letters)} (s₁ : SlotWord l) (c : SlotWord u)
    (s₂ : SlotWord r) {a : Fin R.letters} (hc : R.slotTypes c = [some a]) (h : R.Perms) (ν : XNode R D)
    (T : DTree (XNode R D)) :
    R.xgrowAt laws D (T, R.slotTypes ((s₁.append (SlotWord.nil.append c)).append s₂)) l.length h ν V =
      (R.xgrowTree laws D s₁ .nil h ν T,
        R.slotTypes ((s₁.append (SlotWord.nil.append (canon V))).append s₂)) := by
  have hts : R.slotTypes ((s₁.append (SlotWord.nil.append c)).append s₂) =
      R.slotTypes s₁ ++ some a :: R.slotTypes s₂ := by
    simp [R.slotTypes_append, hc, slotTypes]
  have hp : letterPos l.length (R.slotTypes ((s₁.append (SlotWord.nil.append c)).append s₂)) =
      (R.slotTypes s₁).length := by
    rw [hts, ← Nat.add_zero l.length, R.letterPos_slotTypes]
    simp [letterPos]
  have hnil : R.slotTypes (s₁.append (SlotWord.nil (n := R.letters))) = R.slotTypes s₁ := by
    simp [R.slotTypes_append, slotTypes]
  simp only [xgrowAt, hp, xgrowTree, hnil]
  rw [hts]
  simp [R.slotTypes_append, slotTypes]

/-- **A tree with its position types represents a map from the empty word**: column by column,
`M(e_τ) = Σ_d T(d) K_s(e_d)(τ)` over a slot word `s` with the given position types, or `M = 0`. -/
def XTreeRep {w : List (Fin R.letters)} (M : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K) :
    Option (DTree (XNode R D) × List (Option (Fin R.letters))) → Prop
  | none => M = 0
  | some (T, ts) => ∃ s : SlotWord w, ts = R.slotTypes s ∧ DTree.WF (R.xAlphabet laws D) T ∧
      T.leaves = ts.length ∧ DTree.leafDims (R.xAlphabet laws D) 1 T = ts.map R.posDim ∧
      DTree.Typed (R.xAlphabet laws D) none T ∧
      DTree.leafTypes (R.xAlphabet laws D) none T = ts.map some ∧
      ∀ τ, (fun p => M p (τ, ())) =
        ∑ d, DTree.sem (R.xAlphabet laws D) T 0 (R.encS s d) • R.chainCol laws s d τ

/-- **The coupon or reader step on representing trees.** -/
theorem xrep_growAt {l r u V : List (Fin R.letters)} {a : Fin R.letters} (hu : [a] = u)
    (X : Matrix (R.Reg × WordIdx R.letterDim V) (R.Reg × WordIdx R.letterDim u) L.K) (h : R.Perms)
    (hX : R.Twisted laws h X)
    (hXr : RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) u)
      (wordPassage (R.refPassage laws) V) X)
    (ν : XNode R D) (hν : R.xOutputs D ν = (R.slotTypes (canon V)).map some)
    (hin : R.xInput D ν = some (some a))
    (hcoef : ∀ e js, R.xCoeff laws D ν e js = R.canonCoeff V (R.growColumn u X e) js)
    (M : Matrix (R.Reg × WordIdx R.letterDim ((l ++ u) ++ r)) (R.Reg × Unit) L.K)
    (acc : DTree (XNode R D) × List (Option (Fin R.letters))) (hrep : R.XTreeRep laws D M (some acc)) :
    R.XTreeRep laws D (R.growOp laws l r X * M) (some (R.xgrowAt laws D acc l.length h ν V)) := by
  subst hu
  obtain ⟨T, ts⟩ := acc
  obtain ⟨s, rfl, hT, hlv, hdims, hty, htys, hcol⟩ := hrep
  obtain ⟨s₁, s₂, rfl⟩ := SlotWord.exists_split a r l s
  rw [R.xgrowAt_split laws D s₁ (.letter a .nil) s₂ rfl h ν T]
  obtain ⟨g1, g2, g3⟩ := R.xgrowTree_shape laws D s₁ .nil (.letter a .nil) s₂ h ν rfl hν T hT hlv hdims
  obtain ⟨y1, y2⟩ := R.xgrowTree_typed laws D s₁ .nil (.letter a .nil) s₂ h ν rfl hν hin T hT hlv hty htys
  refine ⟨(s₁.append (SlotWord.nil.append (canon V))).append s₂, rfl, g1, g2, g3, y1, y2,
    fun τ => ?_⟩
  have hcoef' : ∀ (dc : R.SIdx (SlotWord.letter a (SlotWord.nil (n := R.letters))))
      (dV : R.SIdx (canon V)),
      R.xCoeff laws D ν ((R.encS (.letter a .nil) dc).headD 0) (R.encS (canon V) dV) =
        R.canonVec (X *ᵥ R.chainUnit laws (.letter a .nil) dc) dV := by
    intro dc dV
    rw [hcoef]
    simp only [canonCoeff, R.decodeS_encS]
    rw [R.growColumn_letter laws]
  have hsum : ∀ f : ℕ → L.K, ∑ q ∈ Finset.range (R.posDim (some a)), f q =
      ∑ dc : R.SIdx (SlotWord.letter a (SlotWord.nil (n := R.letters))),
        f ((R.encS (.letter a .nil) dc).headD 0) := by
    intro f
    rw [R.sum_range_letter]
    erw [R.sum_SIdx_letter]
    refine Finset.sum_congr rfl fun p _ => ?_
    erw [R.sum_SIdx_nil]
    rfl
  rw [R.col_mul, hcol τ]
  exact (R.xchainCol_growTree laws D s₁ .nil (.letter a .nil) s₂ h X ν rfl hν hX hXr hcoef' hsum
    (fun _ => rfl) T hT hlv hdims τ).symm

/-- **A state represents itself** on the slot word of its output. -/
theorem xrep_state {V : List (Fin R.letters)}
    (X : Matrix (R.Reg × WordIdx R.letterDim V) (R.Reg × WordIdx R.letterDim []) L.K)
    (hXr : RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) [])
      (wordPassage (R.refPassage laws) V) X)
    (ν : XNode R D) (hν : R.xOutputs D ν = (R.slotTypes (canon V)).map some) (hin : R.xInput D ν = none)
    (hcoef : ∀ e js, R.xCoeff laws D ν e js = R.canonCoeff V (R.stateColumn [] X) js) :
    R.XTreeRep laws D X (some (DTree.star (R.xAlphabet laws D) ν, R.slotTypes (canon V))) := by
  refine ⟨canon V, rfl, R.xwf_star laws D ν, ?_, ?_, hin ▸ R.xtyped_star laws D ν,
    by rw [R.xleafTypes_star laws D, hν], fun τ => ?_⟩
  · rw [DTree.leaves_star]
    change (R.xOutputs D ν).length = _
    rw [hν, List.length_map]
  · rw [R.xleafDims_star laws D, hν]
    simp [Function.comp_def, dEdgeDim]
  have hsem : ∀ d, DTree.sem (R.xAlphabet laws D) (DTree.star (R.xAlphabet laws D) ν) 0
      (R.encS (canon V) d) = R.canonVec (R.stateColumn [] X) d := by
    intro d
    rw [R.xsem_star_encS laws D ν (canon V) hν, hcoef]
    simp only [canonCoeff, R.decodeS_encS]
  simp only [hsem, R.chainCol_rightAct laws (canon V) _ τ, ← Matrix.mulVec_smul, ← Matrix.mulVec_sum,
    R.sum_canonVec laws]
  -- the right action of `e_τ` on the value at the unit is the column `τ`
  have hθ : R.stateColumn [] X = X *ᵥ fun q => R.unit q.1 := by
    funext q
    simp only [stateColumn, wordOfCodes, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Fintype.sum_unique]
  rw [hθ, Matrix.mulVec_mulVec, ← hXr, ← Matrix.mulVec_mulVec]
  have hu : passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) []) (Pi.single τ 1) *ᵥ
      (fun q : R.Reg × WordIdx R.letterDim [] => R.unit q.1) = Pi.single (τ, ()) 1 := by
    funext ⟨i, u⟩
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_unique]
    simp only [wordPassage]
    simp only [R.passRightAct_trivial laws]
    simp only [rightMulR, regAlgebra, Matrix.of_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    convert laws.unit_mul i τ using 1
    · exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    · simp
  rw [hu]
  funext p
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-- The semantics of a pair of trees is the product of the semantics. -/
theorem xsem_pair (T T' : DTree (XNode R D)) (ls ls' : List ℕ) (h : ls.length = T.leaves)
    (h' : ls'.length = T'.leaves) :
    DTree.sem (R.xAlphabet laws D) (.node (.base .pair) [T, T']) 0 (ls ++ ls') =
      DTree.sem (R.xAlphabet laws D) T 0 ls * DTree.sem (R.xAlphabet laws D) T' 0 ls' := by
  simp only [DTree.sem]
  change ∑ j ∈ Finset.range 1, _ = _
  simp only [Finset.sum_range_one, List.take_left' h, List.drop_left' h, List.nil_append]
  change _ * ∑ j ∈ Finset.range 1, _ = _
  simp only [Finset.sum_range_one, List.take_of_length_le (le_of_eq h'),
    List.drop_of_length_le (le_of_eq h'), DTree.semL, ite_true]
  change _ * (_ * R.xCoeff laws D (.base .pair) 0 ([0] ++ [0])) = _
  simp only [xCoeff, dCoeff]
  simp

/-- **Juxtaposition on representing trees**: the pair node. -/
theorem xrep_pair {w w' : List (Fin R.letters)}
    (Ms : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim []) L.K)
    (Ms' : Matrix (R.Reg × WordIdx R.letterDim w') (R.Reg × WordIdx R.letterDim []) L.K)
    (A A' : DTree (XNode R D) × List (Option (Fin R.letters)))
    (hA : R.XTreeRep laws D Ms (some A)) (hA' : R.XTreeRep laws D Ms' (some A')) :
    R.XTreeRep laws D ((R.extendRight Ms (WordIdx R.letterDim w') *
        R.loopMap (wordPassage (R.refPassage laws) []) Ms').submatrix
      (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim w w'))
      (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim [] [])))
      (some (.node (.base .pair) [A.1, A'.1], A.2 ++ A'.2)) := by
  obtain ⟨T, ts⟩ := A
  obtain ⟨T', ts'⟩ := A'
  obtain ⟨s, rfl, hT, hlv, hdims, hty, htys, hcol⟩ := hA
  obtain ⟨s', rfl, hT', hlv', hdims', hty', htys', hcol'⟩ := hA'
  refine ⟨s.append s', (R.slotTypes_append s s').symm, ⟨rfl, hT, hT', trivial⟩, ?_, ?_,
    ⟨rfl, hty, hty', trivial⟩, ?_, fun τ => ?_⟩
  · change T.leaves + (T'.leaves + 0) = _
    simp [hlv, hlv']
  · change DTree.leafDims (R.xAlphabet laws D) 1 T ++
      (DTree.leafDims (R.xAlphabet laws D) 1 T' ++ []) = _
    simp [hdims, hdims']
  · change DTree.leafTypes (R.xAlphabet laws D) none T ++
      (DTree.leafTypes (R.xAlphabet laws D) none T' ++ []) = _
    simp [htys, htys']
  funext ⟨r, x⟩
  rw [R.tensor_col laws]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [R.sum_sAppend (M := L.K) s s']
  have hc : ∀ σ, Ms (r, (appendEquiv R.letterDim w w' x).1) (σ, ()) =
      ∑ d, DTree.sem (R.xAlphabet laws D) T 0 (R.encS s d) *
        R.chainCol laws s d σ (r, (appendEquiv R.letterDim w w' x).1) := by
    intro σ
    have := congrFun (hcol σ) (r, (appendEquiv R.letterDim w w' x).1)
    simpa [Finset.sum_apply] using this
  have hc' : ∀ σ, Ms' (σ, (appendEquiv R.letterDim w w' x).2) (τ, ()) =
      ∑ d, DTree.sem (R.xAlphabet laws D) T' 0 (R.encS s' d) *
        R.chainCol laws s' d τ (σ, (appendEquiv R.letterDim w w' x).2) := by
    intro σ
    have := congrFun (hcol' τ) (σ, (appendEquiv R.letterDim w w' x).2)
    simpa [Finset.sum_apply] using this
  simp only [hc, hc', R.encS_append, Equiv.apply_symm_apply]
  have hp : ∀ d₁ d₂, DTree.sem (R.xAlphabet laws D) (.node (.base .pair) [T, T']) 0
      (R.encS s d₁ ++ R.encS s' d₂) =
      DTree.sem (R.xAlphabet laws D) T 0 (R.encS s d₁) *
        DTree.sem (R.xAlphabet laws D) T' 0 (R.encS s' d₂) := fun d₁ d₂ =>
    R.xsem_pair laws D T T' _ _ (by rw [R.length_encS, hlv]) (by rw [R.length_encS, hlv'])
  simp only [hp, R.chainCol_append laws, Equiv.apply_symm_apply, R.catMat_mulVec_apply]
  simp only [← R.chainCol_rightAct laws, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d₂ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_congr rfl fun σ _ => ?_
  ring

/-- **The tree after a coupon without input inserted in the gap after `n` letters**: the leaf at
the position of that gap is replaced by the node, the leaves before it are twisted by `α_h`, and
the position types are updated. -/
def xinsertAt (acc : DTree (XNode R D) × List (Option (Fin R.letters))) (n : ℕ) (h : R.Perms)
    (ν : XNode R D) (V : List (Fin R.letters)) : DTree (XNode R D) × List (Option (Fin R.letters)) :=
  (R.xtwistFrom laws D h 0 (acc.2.take (afterLetter n acc.2))
      (DTree.subst (afterLetter n acc.2) (DTree.star (R.xAlphabet laws D) ν) acc.1),
    acc.2.take (afterLetter n acc.2) ++ R.slotTypes (canon V) ++ acc.2.drop (afterLetter n acc.2 + 1))


/-- Inserting a canonical word splits the slot word at the insertion point. -/
theorem xinsertAt_split {l r V : List (Fin R.letters)} (s₁ : SlotWord l) (s₂ : SlotWord r)
    (hpos : ∀ rest, afterLetter l.length (R.slotTypes s₁ ++ rest) = (R.slotTypes s₁).length)
    (h : R.Perms) (ν : XNode R D) (T : DTree (XNode R D)) :
    R.xinsertAt laws D (T, R.slotTypes ((s₁.append (SlotWord.nil.append (SlotWord.mult SlotWord.nil))).append s₂))
        l.length h ν V =
      (R.xgrowTree laws D s₁ .nil h ν T,
        R.slotTypes ((s₁.append (SlotWord.nil.append (canon V))).append s₂)) := by
  have hts : R.slotTypes ((s₁.append (SlotWord.nil.append (SlotWord.mult SlotWord.nil))).append s₂) =
      R.slotTypes s₁ ++ none :: R.slotTypes s₂ := by
    simp [R.slotTypes_append, slotTypes]
  have hp := hpos (none :: R.slotTypes s₂)
  have hnil : R.slotTypes (s₁.append (SlotWord.nil (n := R.letters))) = R.slotTypes s₁ := by
    simp [R.slotTypes_append, slotTypes]
  simp only [xinsertAt, xgrowTree, hnil]
  rw [hts, hp]
  simp [R.slotTypes_append, slotTypes]

/-- **A tree state without grows is represented, with `MultAfter`.** -/
def XFlatRep {w : List (Fin R.letters)} (M : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K)
    (o : Option (DTree (XNode R D) × List (Option (Fin R.letters)))) : Prop :=
  R.XTreeRep laws D M o ∧ ∀ A, o = some A → MultAfter A.2

/-- **A coupon without input inserted in a gap, on representing trees.** -/
theorem xrep_insertAt {l r V : List (Fin R.letters)}
    (X : Matrix (R.Reg × WordIdx R.letterDim V) (R.Reg × WordIdx R.letterDim []) L.K) (h : R.Perms)
    (hX : R.Twisted laws h X)
    (hXr : RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) [])
      (wordPassage (R.refPassage laws) V) X)
    (ν : XNode R D) (hν : R.xOutputs D ν = (R.slotTypes (canon V)).map some)
    (hin : R.xInput D ν = some none)
    (hcoef : ∀ e js, R.xCoeff laws D ν e js = R.canonCoeff V (R.multColumn [] X e) js)
    (M : Matrix (R.Reg × WordIdx R.letterDim ((l ++ []) ++ r)) (R.Reg × Unit) L.K)
    (acc : DTree (XNode R D) × List (Option (Fin R.letters))) (hrep : R.XFlatRep laws D M (some acc)) :
    R.XFlatRep laws D (R.growOp laws l r X * M) (some (R.xinsertAt laws D acc l.length h ν V)) := by
  obtain ⟨T, ts⟩ := acc
  obtain ⟨⟨s, rfl, hT, hlv, hdims, hty, htys, hcol⟩, hma⟩ := hrep
  have hm := hma _ rfl
  obtain ⟨s₁, s₂, rfl, hpos⟩ := R.exists_split_gap r l s hm
  rw [R.xinsertAt_split laws D s₁ s₂ hpos h ν T]
  obtain ⟨g1, g2, g3⟩ := R.xgrowTree_shape laws D s₁ .nil (.mult .nil) s₂ h ν rfl hν T hT hlv hdims
  obtain ⟨y1, y2⟩ := R.xgrowTree_typed laws D s₁ .nil (.mult .nil) s₂ h ν rfl hν hin T hT hlv hty htys
  refine ⟨⟨(s₁.append (SlotWord.nil.append (canon V))).append s₂, rfl, g1, g2, g3, y1, y2,
    fun τ => ?_⟩, fun A hA => ?_⟩
  · have hcoef' : ∀ (dc : R.SIdx (SlotWord.mult (SlotWord.nil (n := R.letters))))
        (dV : R.SIdx (canon V)),
        R.xCoeff laws D ν ((R.encS (.mult .nil) dc).headD 0) (R.encS (canon V) dV) =
          R.canonVec (X *ᵥ R.chainUnit laws (.mult .nil) dc) dV := by
      intro dc dV
      rw [hcoef]
      simp only [canonCoeff, R.decodeS_encS]
      rw [R.multColumn_mult laws]
    have hsum : ∀ f : ℕ → L.K, ∑ q ∈ Finset.range (R.posDim none), f q =
        ∑ dc : R.SIdx (SlotWord.mult (SlotWord.nil (n := R.letters))),
          f ((R.encS (.mult .nil) dc).headD 0) := by
      intro f
      rw [R.sum_range_mult]
      erw [R.sum_SIdx_mult]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      erw [R.sum_SIdx_nil]
      rfl
    rw [R.col_mul, hcol τ]
    exact (R.xchainCol_growTree laws D s₁ .nil (.mult .nil) s₂ h X ν rfl hν hX hXr hcoef' hsum
      (fun _ => rfl) T hT hlv hdims τ).symm
  · cases hA
    have ho : R.slotTypes ((s₁.append (SlotWord.nil.append (SlotWord.mult SlotWord.nil))).append s₂) =
        R.slotTypes s₁ ++ none :: R.slotTypes s₂ := by
      simp [R.slotTypes_append, slotTypes]
    have hn : R.slotTypes ((s₁.append (SlotWord.nil.append (canon V))).append s₂) =
        R.slotTypes s₁ ++ R.slotTypes (canon V) ++ R.slotTypes s₂ := by
      simp [R.slotTypes_append, slotTypes]
    rw [ho] at hm
    show MultAfter (R.slotTypes ((s₁.append (SlotWord.nil.append (canon V))).append s₂))
    rw [hn]
    exact multAfter_replace _ _ _ none hm (R.multAfter_canon V)

/-- A flat representation by no tree means the matrix is zero. -/
theorem xflatRep_none {w : List (Fin R.letters)}
    (M : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K) :
    R.XFlatRep laws D M none ↔ M = 0 :=
  ⟨fun h => h.1, fun h => ⟨h, fun _ hA => by cases hA⟩⟩

/-- Growing keeps multiplications after. -/
theorem xmultAfter_growAt {l r V : List (Fin R.letters)} {a : Fin R.letters}
    (s : SlotWord ((l ++ [a]) ++ r)) (hs : MultAfter (R.slotTypes s)) (h : R.Perms) (ν : XNode R D)
    (T : DTree (XNode R D)) : MultAfter (R.xgrowAt laws D (T, R.slotTypes s) l.length h ν V).2 := by
  obtain ⟨s₁, s₂, rfl⟩ := SlotWord.exists_split a r l s
  rw [R.xgrowAt_split laws D s₁ (.letter a .nil) s₂ rfl h ν T]
  have ho : R.slotTypes ((s₁.append (SlotWord.nil.append (SlotWord.letter a SlotWord.nil))).append s₂) =
      R.slotTypes s₁ ++ some a :: R.slotTypes s₂ := by
    simp [R.slotTypes_append, slotTypes]
  have hn : R.slotTypes ((s₁.append (SlotWord.nil.append (canon V))).append s₂) =
      R.slotTypes s₁ ++ R.slotTypes (canon V) ++ R.slotTypes s₂ := by
    simp [R.slotTypes_append, slotTypes]
  rw [ho] at hs
  show MultAfter (R.slotTypes ((s₁.append (SlotWord.nil.append (canon V))).append s₂))
  rw [hn]
  exact multAfter_replace _ _ _ (some a) hs (R.multAfter_canon V)


end RecordDatum

end SymPlGH.Evaluation.Odd.Record
