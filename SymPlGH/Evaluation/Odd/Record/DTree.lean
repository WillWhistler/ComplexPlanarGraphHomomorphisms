module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.List.Basic
public import Mathlib.Data.List.GetD
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.List.Pairwise
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.TypeStar

/-!
# Trees of bounded tensors with open leaves

See Section 15.

A tree of node types from an alphabet, each node with an input edge type, an ordered list of
output edge types and a coefficient tensor; the leaves are open output edges. Its value at an
input index and a list of leaf indices sums over the indices of the inner edges
(`DTree.sem`). Replacing a leaf by a tree contracts that tree into the leaf
(`DTree.sem_subst`).

* `DAlphabet`, `DTree`, `DTree.leaves`, `DTree.sem`.
* `DTree.subst`, `DTree.sem_subst`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open scoped BigOperators

/-- **An alphabet of bounded tensors**: edge types with dimensions, node types with an input edge
type, output edge types and coefficients `coeff k e [j₁, …]`. -/
structure DAlphabet (K : Type) where
  edge : Type
  node : Type
  dim : edge → ℕ
  input : node → edge
  outputs : node → List edge
  coeff : node → ℕ → List ℕ → K

/-- **A tree over an alphabet**: an open leaf, or a node with its children in the order of its
outputs. -/
inductive DTree (ν : Type) where
  | leaf : DTree ν
  | node : ν → List (DTree ν) → DTree ν

namespace DTree

variable {ν : Type}

mutual
/-- The number of leaves. -/
def leaves : DTree ν → ℕ
  | leaf => 1
  | node _ cs => leavesL cs
/-- The number of leaves of a list of trees. -/
def leavesL : List (DTree ν) → ℕ
  | [] => 0
  | c :: cs => leaves c + leavesL cs
end

variable {K : Type} (A : DAlphabet K)

mutual
/-- The dimensions of the leaf edges, in order, for a root edge of dimension `d`. -/
def leafDims (d : ℕ) : DTree A.node → List ℕ
  | leaf => [d]
  | node k cs => leafDimsL (A.outputs k) cs
/-- The dimensions of the leaf edges of a list of children with their edge types. -/
def leafDimsL : List A.edge → List (DTree A.node) → List ℕ
  | t :: ts, c :: cs => leafDims (A.dim t) c ++ leafDimsL ts cs
  | [], _ => []
  | _ :: _, [] => []
end

mutual
/-- **Replace the leaf at position `p` by the tree `S`.** -/
def subst (p : ℕ) (S : DTree ν) : DTree ν → DTree ν
  | leaf => if p = 0 then S else leaf
  | node k cs => node k (substL p S cs)
/-- Replace the leaf at position `p` of a list of trees. -/
def substL (p : ℕ) (S : DTree ν) : List (DTree ν) → List (DTree ν)
  | [] => []
  | c :: cs => if p < leaves c then subst p S c :: cs else c :: substL (p - leaves c) S cs
end

mutual
/-- **Well-formed trees**: every node has one child for each output. -/
def WF : DTree A.node → Prop
  | leaf => True
  | node k cs => (A.outputs k).length = cs.length ∧ WFL cs
/-- Well-formed lists of trees. -/
def WFL : List (DTree A.node) → Prop
  | [] => True
  | c :: cs => WF c ∧ WFL cs
end

mutual
/-- The number of leaf dimensions of a well-formed tree is its number of leaves. -/
theorem length_leafDims (d : ℕ) : ∀ (T : DTree A.node), WF A T → (leafDims A d T).length = T.leaves
  | leaf, _ => by simp [leafDims, leaves]
  | node k cs, h => by
    rw [leafDims, leaves]
    exact length_leafDimsL (A.outputs k) cs h.1 h.2
/-- A well-formed forest has one leaf dimension per leaf. -/
theorem length_leafDimsL : ∀ (ts : List A.edge) (cs : List (DTree A.node)), ts.length = cs.length →
    WFL A cs → (leafDimsL A ts cs).length = leavesL cs
  | [], [], _, _ => by simp [leafDimsL, leavesL]
  | t :: ts, c :: cs, h, hw => by
    rw [leafDimsL, leavesL, List.length_append, length_leafDims (A.dim t) c hw.1,
      length_leafDimsL ts cs (by simpa using h) hw.2]
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
end

mutual
/-- Substituting `S` at a leaf `p` of `T` gives a tree with `T.leaves - 1 + S.leaves` leaves. -/
theorem leaves_subst (p : ℕ) (S : DTree ν) : ∀ (T : DTree ν), p < T.leaves →
    (subst p S T).leaves = T.leaves - 1 + S.leaves
  | leaf, h => by
    have : p = 0 := by simpa [leaves] using h
    subst this
    simp [subst, leaves]
  | node k cs, h => by
    rw [subst, leaves, leaves]
    exact leavesL_substL p S cs (by simpa [leaves] using h)
/-- Substituting `S` at a leaf `p` of a forest `cs` gives a forest with `leavesL cs - 1 + S.leaves`
    leaves. -/
theorem leavesL_substL (p : ℕ) (S : DTree ν) : ∀ (cs : List (DTree ν)), p < leavesL cs →
    leavesL (substL p S cs) = leavesL cs - 1 + S.leaves
  | [], h => by simp [leavesL] at h
  | c :: cs, h => by
    rw [substL]
    split_ifs with hp
    · rw [leavesL, leavesL, leaves_subst p S c hp]
      omega
    · rw [leavesL, leavesL, leavesL_substL (p - leaves c) S cs (by simp [leavesL] at h; omega)]
      simp [leavesL] at h
      omega
end

/-- Substitution keeps the number of trees of a forest. -/
theorem length_substL (p : ℕ) (S : DTree ν) : ∀ (cs : List (DTree ν)), (substL p S cs).length = cs.length
  | [] => rfl
  | c :: cs => by
    simp only [substL]
    split_ifs <;> simp [length_substL]

mutual
/-- Substitution keeps well-formed trees well-formed. -/
theorem wf_subst (p : ℕ) {S : DTree A.node} (hS : WF A S) : ∀ (T : DTree A.node), WF A T →
    WF A (subst p S T)
  | leaf, _ => by
    simp only [subst]
    split_ifs
    · exact hS
    · trivial
  | node k cs, h => by
    simp only [subst, WF]
    exact ⟨by rw [length_substL]; exact h.1, wfL_substL p hS cs h.2⟩
/-- Substitution keeps well-formed forests well-formed. -/
theorem wfL_substL (p : ℕ) {S : DTree A.node} (hS : WF A S) : ∀ (cs : List (DTree A.node)), WFL A cs →
    WFL A (substL p S cs)
  | [], _ => trivial
  | c :: cs, h => by
    simp only [substL]
    split_ifs
    · exact ⟨wf_subst p hS c h.1, h.2⟩
    · exact ⟨h.1, wfL_substL (p - leaves c) hS cs h.2⟩
end

mutual
/-- The leaf dimensions after substitution. -/
theorem leafDims_subst (p : ℕ) (S : DTree A.node) : ∀ (d : ℕ) (T : DTree A.node), WF A T → p < T.leaves →
    leafDims A d (subst p S T) =
      (leafDims A d T).take p ++ leafDims A ((leafDims A d T).getD p 0) S ++ (leafDims A d T).drop (p + 1)
  | d, leaf, _, hp => by
    have : p = 0 := by simpa [leaves] using hp
    subst this
    simp [subst, leafDims]
  | d, node k cs, hw, hp => by
    simp only [subst, leafDims]
    exact leafDimsL_substL p S (A.outputs k) cs hw.1 hw.2 (by simpa [leaves] using hp)
/-- The leaf dimensions of a forest after substitution. -/
theorem leafDimsL_substL (p : ℕ) (S : DTree A.node) : ∀ (ts : List A.edge) (cs : List (DTree A.node)),
    ts.length = cs.length → WFL A cs → p < leavesL cs →
    leafDimsL A ts (substL p S cs) =
      (leafDimsL A ts cs).take p ++ leafDims A ((leafDimsL A ts cs).getD p 0) S ++
        (leafDimsL A ts cs).drop (p + 1)
  | [], [], _, _, hp => by simp [leavesL] at hp
  | t :: ts, c :: cs, hl, hw, hp => by
    have hlen := length_leafDims A (A.dim t) c hw.1
    simp only [substL]
    split_ifs with hpc
    · simp only [leafDimsL]
      rw [leafDims_subst p S (A.dim t) c hw.1 hpc, List.take_append_of_le_length (by omega),
        List.getD_append _ _ _ _ (by omega), List.drop_append_of_le_length (by omega)]
      simp
    · simp only [leafDimsL]
      rw [leafDimsL_substL (p - leaves c) S ts cs (by simpa using hl) hw.2
        (by simp [leavesL] at hp; omega)]
      have e1 : (leafDims A (A.dim t) c ++ leafDimsL A ts cs).take p =
          leafDims A (A.dim t) c ++ (leafDimsL A ts cs).take (p - leaves c) := by
        rw [List.take_append, List.take_of_length_le (by omega), hlen]
      have e2 : (leafDims A (A.dim t) c ++ leafDimsL A ts cs).getD p 0 =
          (leafDimsL A ts cs).getD (p - leaves c) 0 := by
        rw [List.getD_append_right _ _ _ _ (by omega), hlen]
      have e3 : (leafDims A (A.dim t) c ++ leafDimsL A ts cs).drop (p + 1) =
          (leafDimsL A ts cs).drop (p - leaves c + 1) := by
        rw [List.drop_append, List.drop_of_length_le (by omega), List.nil_append, hlen]
        congr 1
        omega
      rw [e1, e2, e3]
      simp only [List.append_assoc]
  | [], _ :: _, hl, _, _ => by simp at hl
  | _ :: _, [], hl, _, _ => by simp at hl
end


mutual
/-- The edge types of the leaves, in order, for a root edge of type `t`. -/
def leafTypes (t : A.edge) : DTree A.node → List A.edge
  | leaf => [t]
  | node k cs => leafTypesL (A.outputs k) cs
/-- The edge types of the leaves of a list of children with their edge types. -/
def leafTypesL : List A.edge → List (DTree A.node) → List A.edge
  | t :: ts, c :: cs => leafTypes t c ++ leafTypesL ts cs
  | [], _ => []
  | _ :: _, [] => []
end

mutual
/-- **Typed trees**: every node hangs on an edge of its input type. -/
def Typed (t : A.edge) : DTree A.node → Prop
  | leaf => True
  | node k cs => A.input k = t ∧ TypedL (A.outputs k) cs
/-- Typed lists of children. -/
def TypedL : List A.edge → List (DTree A.node) → Prop
  | t :: ts, c :: cs => Typed t c ∧ TypedL ts cs
  | [], _ => True
  | _ :: _, [] => True
end

mutual
/-- The leaf dimensions are the dimensions of the leaf types. -/
theorem leafDims_eq_map (t : A.edge) : ∀ T : DTree A.node,
    leafDims A (A.dim t) T = (leafTypes A t T).map A.dim
  | leaf => rfl
  | node k cs => by
    simp only [leafDims, leafTypes]
    exact leafDimsL_eq_map (A.outputs k) cs
/-- The leaf dimensions of a forest are the dimensions of the leaf types. -/
theorem leafDimsL_eq_map : ∀ (ts : List A.edge) (cs : List (DTree A.node)),
    leafDimsL A ts cs = (leafTypesL A ts cs).map A.dim
  | t :: ts, c :: cs => by
    simp only [leafDimsL, leafTypesL, List.map_append, leafDims_eq_map t c, leafDimsL_eq_map ts cs]
  | [], _ => by simp [leafDimsL, leafTypesL]
  | _ :: _, [] => by simp [leafDimsL, leafTypesL]
end

/-- The number of leaf types is the number of leaves. -/
theorem length_leafTypes (t : A.edge) (T : DTree A.node) (hT : WF A T) :
    (leafTypes A t T).length = T.leaves := by
  rw [← List.length_map (f := A.dim), ← leafDims_eq_map, length_leafDims A _ T hT]

mutual
/-- The leaf types after substitution. -/
theorem leafTypes_subst (p : ℕ) (S : DTree A.node) (t₀ : A.edge) :
    ∀ (t : A.edge) (T : DTree A.node), WF A T → p < T.leaves →
    leafTypes A t (subst p S T) =
      (leafTypes A t T).take p ++ leafTypes A ((leafTypes A t T).getD p t₀) S ++
        (leafTypes A t T).drop (p + 1)
  | t, leaf, _, hp => by
    have : p = 0 := by simpa [leaves] using hp
    subst this
    simp [subst, leafTypes]
  | t, node k cs, hw, hp => by
    simp only [subst, leafTypes]
    exact leafTypesL_substL p S t₀ (A.outputs k) cs hw.1 hw.2 (by simpa [leaves] using hp)
/-- The leaf types of a forest after substitution. -/
theorem leafTypesL_substL (p : ℕ) (S : DTree A.node) (t₀ : A.edge) :
    ∀ (ts : List A.edge) (cs : List (DTree A.node)),
    ts.length = cs.length → WFL A cs → p < leavesL cs →
    leafTypesL A ts (substL p S cs) =
      (leafTypesL A ts cs).take p ++ leafTypes A ((leafTypesL A ts cs).getD p t₀) S ++
        (leafTypesL A ts cs).drop (p + 1)
  | [], [], _, _, hp => by simp [leavesL] at hp
  | t :: ts, c :: cs, hl, hw, hp => by
    have hlen := length_leafTypes A t c hw.1
    simp only [substL]
    split_ifs with hpc
    · simp only [leafTypesL]
      rw [leafTypes_subst p S t₀ t c hw.1 hpc, List.take_append_of_le_length (by omega),
        List.getD_append _ _ _ _ (by omega), List.drop_append_of_le_length (by omega)]
      simp
    · simp only [leafTypesL]
      rw [leafTypesL_substL (p - leaves c) S t₀ ts cs (by simpa using hl) hw.2
        (by simp [leavesL] at hp; omega)]
      have e1 : (leafTypes A t c ++ leafTypesL A ts cs).take p =
          leafTypes A t c ++ (leafTypesL A ts cs).take (p - leaves c) := by
        rw [List.take_append, List.take_of_length_le (by omega), hlen]
      have e2 : (leafTypes A t c ++ leafTypesL A ts cs).getD p t₀ =
          (leafTypesL A ts cs).getD (p - leaves c) t₀ := by
        rw [List.getD_append_right _ _ _ _ (by omega), hlen]
      have e3 : (leafTypes A t c ++ leafTypesL A ts cs).drop (p + 1) =
          (leafTypesL A ts cs).drop (p - leaves c + 1) := by
        rw [List.drop_append, List.drop_of_length_le (by omega), List.nil_append, hlen]
        congr 1
        omega
      rw [e1, e2, e3]
      simp only [List.append_assoc]
  | [], _ :: _, hl, _, _ => by simp at hl
  | _ :: _, [], hl, _, _ => by simp at hl
end

mutual
/-- Substitution of a typed tree keeps the tree typed. -/
theorem typed_subst (p : ℕ) {S : DTree A.node} (t₀ : A.edge) :
    ∀ (t : A.edge) (T : DTree A.node), WF A T → p < T.leaves → Typed A t T →
    Typed A ((leafTypes A t T).getD p t₀) S → Typed A t (subst p S T)
  | t, leaf, _, hp, _, hS => by
    have : p = 0 := by simpa [leaves] using hp
    subst this
    simpa [subst, leafTypes] using hS
  | t, node k cs, hw, hp, hT, hS => by
    simp only [subst, Typed]
    exact ⟨hT.1, typedL_substL p t₀ (A.outputs k) cs hw.1 hw.2 (by simpa [leaves] using hp) hT.2 hS⟩
/-- Substitution of a typed tree keeps the forest typed. -/
theorem typedL_substL (p : ℕ) {S : DTree A.node} (t₀ : A.edge) :
    ∀ (ts : List A.edge) (cs : List (DTree A.node)),
    ts.length = cs.length → WFL A cs → p < leavesL cs → TypedL A ts cs →
    Typed A ((leafTypesL A ts cs).getD p t₀) S → TypedL A ts (substL p S cs)
  | [], [], _, _, hp, _, _ => by simp [leavesL] at hp
  | t :: ts, c :: cs, hl, hw, hp, hT, hS => by
    have hlen := length_leafTypes A t c hw.1
    simp only [substL]
    split_ifs with hpc
    · refine ⟨typed_subst p t₀ t c hw.1 hpc hT.1 ?_, hT.2⟩
      simp only [leafTypesL] at hS
      rwa [List.getD_append _ _ _ _ (by omega)] at hS
    · refine ⟨hT.1, typedL_substL (p - leaves c) t₀ ts cs (by simpa using hl) hw.2
        (by simp [leavesL] at hp; omega) hT.2 ?_⟩
      simp only [leafTypesL] at hS
      rwa [List.getD_append_right _ _ _ _ (by omega), hlen] at hS
  | [], _ :: _, hl, _, _, _, _ => by simp at hl
  | _ :: _, [], hl, _, _, _, _ => by simp at hl
end

variable [CommRing K]

mutual
/-- **The value of a tree** at an input index and a list of leaf indices. -/
def sem : DTree A.node → ℕ → List ℕ → K
  | leaf, e, ls => if ls = [e] then 1 else 0
  | node k cs, e, ls => semL k e [] (A.outputs k) cs ls
/-- The value of a node from the partial list `pre` of the indices of its first children. -/
def semL (k : A.node) (e : ℕ) : List ℕ → List A.edge → List (DTree A.node) → List ℕ → K
  | pre, [], [], ls => if ls = [] then A.coeff k e pre else 0
  | pre, t :: ts, c :: cs, ls => ∑ j ∈ Finset.range (A.dim t),
      sem c j (ls.take (leaves c)) * semL k e (pre ++ [j]) ts cs (ls.drop (leaves c))
  | _, [], _ :: _, _ => 0
  | _, _ :: _, [], _ => 0
end

mutual
/-- The value vanishes off lists of the right length. -/
theorem sem_eq_zero_of_length (T : DTree A.node) (e : ℕ) (ls : List ℕ)
    (h : ls.length ≠ T.leaves) : sem A T e ls = 0 := by
  cases T with
  | leaf =>
    rw [sem]
    split_ifs with h'
    · subst h'
      exact absurd (by simp [leaves]) h
    · rfl
  | node k cs =>
    rw [sem]
    exact semL_eq_zero_of_length k e [] (A.outputs k) cs ls (by simpa [leaves] using h)
/-- The meaning of a forest vanishes on index lists of the wrong length. -/
theorem semL_eq_zero_of_length (k : A.node) (e : ℕ) (pre : List ℕ) (ts : List A.edge)
    (cs : List (DTree A.node)) (ls : List ℕ) (h : ls.length ≠ leavesL cs) :
    semL A k e pre ts cs ls = 0 := by
  cases cs with
  | nil =>
    cases ts with
    | nil =>
      rw [semL]
      split_ifs with h'
      · subst h'
        exact absurd (by simp [leavesL]) h
      · rfl
    | cons t ts => rw [semL]
  | cons c cs =>
    cases ts with
    | nil => rw [semL]
    | cons t ts =>
      rw [semL]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hc : (ls.take (leaves c)).length = leaves c
      · rw [semL_eq_zero_of_length k e (pre ++ [j]) ts cs (ls.drop (leaves c)) ?_, mul_zero]
        simp only [List.length_drop]
        simp only [List.length_take] at hc
        simp only [leavesL] at h
        omega
      · rw [sem_eq_zero_of_length c j _ hc, zero_mul]
end

mutual
/-- **Contracting a tree into a leaf**: the value after replacing the leaf at position `p` by `S`
is the contraction of `S` with the leaf index. -/
theorem sem_subst (S : DTree A.node) : ∀ (T : DTree A.node) (d p e : ℕ) (ls₁ lsS ls₂ : List ℕ),
    WF A T → p < T.leaves → ls₁.length = p → lsS.length = S.leaves → e < d →
    sem A (subst p S T) e (ls₁ ++ lsS ++ ls₂) =
      ∑ q ∈ Finset.range ((leafDims A d T).getD p 0), sem A S q lsS * sem A T e (ls₁ ++ q :: ls₂)
  | leaf, d, p, e, ls₁, lsS, ls₂, _, hp, h₁, hS, he => by
    have hp0 : p = 0 := by simpa [leaves] using hp
    subst hp0
    have hl : ls₁ = [] := List.length_eq_zero_iff.mp h₁
    subst hl
    simp only [subst, ↓reduceIte, List.nil_append, leafDims, List.getD_cons_zero, sem,
      List.cons.injEq, mul_ite, mul_one, mul_zero]
    by_cases h2 : ls₂ = []
    · subst h2
      simp only [List.append_nil, and_true, Finset.sum_ite_eq', Finset.mem_range, he, ite_true]
    · rw [sem_eq_zero_of_length A S e _ (by
        rw [List.length_append, hS]; intro h; exact h2 (List.length_eq_zero_iff.mp (by omega)))]
      simp [h2]
  | node k cs, d, p, e, ls₁, lsS, ls₂, hw, hp, h₁, hS, _ => by
    simp only [subst, sem, leafDims]
    exact semL_subst S k e [] (A.outputs k) cs p ls₁ lsS ls₂ hw.1 hw.2 (by simpa [leaves] using hp)
      h₁ hS
/-- The meaning of a forest after substitution. -/
theorem semL_subst (S : DTree A.node) (k : A.node) (e : ℕ) : ∀ (pre : List ℕ) (ts : List A.edge)
    (cs : List (DTree A.node)) (p : ℕ) (ls₁ lsS ls₂ : List ℕ),
    ts.length = cs.length → WFL A cs → p < leavesL cs → ls₁.length = p → lsS.length = S.leaves →
    semL A k e pre ts (substL p S cs) (ls₁ ++ lsS ++ ls₂) =
      ∑ q ∈ Finset.range ((leafDimsL A ts cs).getD p 0),
        sem A S q lsS * semL A k e pre ts cs (ls₁ ++ q :: ls₂)
  | _, [], [], p, _, _, _, _, _, hp, _, _ => by simp [leavesL] at hp
  | pre, t :: ts, c :: cs, p, ls₁, lsS, ls₂, hlen, hw, hp, h₁, hS => by
    rw [substL]
    split_ifs with hpc
    · have hlc := leaves_subst p S c hpc
      have ht : (ls₁ ++ lsS ++ ls₂).take (subst p S c).leaves =
          ls₁ ++ lsS ++ ls₂.take (c.leaves - p - 1) := by
        rw [hlc, List.append_assoc, List.take_append, List.take_of_length_le (by omega),
          List.take_append, List.take_of_length_le (by omega), List.append_assoc]
        congr 3
        omega
      have hd : (ls₁ ++ lsS ++ ls₂).drop (subst p S c).leaves = ls₂.drop (c.leaves - p - 1) := by
        rw [hlc, List.append_assoc, List.drop_append, List.drop_of_length_le (by omega),
          List.nil_append, List.drop_append, List.drop_of_length_le (by omega), List.nil_append]
        congr 1
        omega
      have ht' : ∀ q, (ls₁ ++ q :: ls₂).take c.leaves = ls₁ ++ q :: ls₂.take (c.leaves - p - 1) := by
        intro q
        rw [List.take_append, List.take_of_length_le (by omega), h₁,
          show c.leaves - p = (c.leaves - p - 1) + 1 by omega, List.take_succ_cons, Nat.add_sub_cancel]
      have hd' : ∀ q, (ls₁ ++ q :: ls₂).drop c.leaves = ls₂.drop (c.leaves - p - 1) := by
        intro q
        rw [List.drop_append, List.drop_of_length_le (by omega), h₁, List.nil_append,
          show c.leaves - p = (c.leaves - p - 1) + 1 by omega, List.drop_succ_cons, Nat.add_sub_cancel]
      have hdims : (leafDimsL A (t :: ts) (c :: cs)).getD p 0 = (leafDims A (A.dim t) c).getD p 0 := by
        rw [leafDimsL, List.getD_append _ _ _ _ (by rw [length_leafDims A _ c hw.1]; exact hpc)]
      simp only [semL, ht, hd, ht', hd', hdims]
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [sem_subst S c (A.dim t) p j ls₁ lsS _ hw.1 hpc h₁ hS (Finset.mem_range.mp hj), Finset.sum_mul]
      exact Finset.sum_congr rfl fun q _ => by ring
    · have hge : c.leaves ≤ p := by omega
      have ht : (ls₁ ++ lsS ++ ls₂).take c.leaves = ls₁.take c.leaves := by
        rw [List.append_assoc, List.take_append_of_le_length (by omega)]
      have hd : (ls₁ ++ lsS ++ ls₂).drop c.leaves = ls₁.drop c.leaves ++ lsS ++ ls₂ := by
        rw [List.append_assoc, List.drop_append_of_le_length (by omega), List.append_assoc]
      have ht' : ∀ q, (ls₁ ++ q :: ls₂).take c.leaves = ls₁.take c.leaves := by
        intro q
        rw [List.take_append_of_le_length (by omega)]
      have hd' : ∀ q, (ls₁ ++ q :: ls₂).drop c.leaves = ls₁.drop c.leaves ++ q :: ls₂ := by
        intro q
        rw [List.drop_append_of_le_length (by omega)]
      have hdims : (leafDimsL A (t :: ts) (c :: cs)).getD p 0 =
          (leafDimsL A ts cs).getD (p - c.leaves) 0 := by
        rw [leafDimsL, List.getD_append_right _ _ _ _ (by rw [length_leafDims A _ c hw.1]; exact hge),
          length_leafDims A _ c hw.1]
      simp only [semL, ht, hd, ht', hd', hdims]
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [semL_subst S k e (pre ++ [j]) ts cs (p - c.leaves) (ls₁.drop c.leaves) lsS ls₂
        (by simpa using hlen) hw.2 (by simp [leavesL] at hp; omega) (by simp [h₁]) hS, Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ => by ring
  | _, [], _ :: _, _, _, _, _, hlen, _, _, _, _ => by simp at hlen
  | _, _ :: _, [], _, _, _, _, hlen, _, _, _, _ => by simp at hlen
end

/-- A node whose children are all leaves. -/
def star (k : A.node) : DTree A.node := node k (List.replicate (A.outputs k).length leaf)

/-- A forest of `m` leaves has `m` leaves. -/
theorem leavesL_replicate : ∀ m : ℕ, leavesL (List.replicate m (leaf : DTree ν)) = m
  | 0 => rfl
  | m + 1 => by simp [List.replicate_succ, leavesL, leaves, leavesL_replicate m]; omega

omit [CommRing K] in
/-- The star of a node has one leaf for each output. -/
theorem leaves_star (k : A.node) : (star A k).leaves = (A.outputs k).length := by
  simp [star, leaves, leavesL_replicate]

/-- The meaning at `ls` of a forest of leaves is the coefficient at `pre ++ ls` when `ls` has the
    length of `ts` and its entries are below the dimensions of `ts`, and `0` otherwise. -/
theorem semL_leaves (k : A.node) (e : ℕ) : ∀ (pre : List ℕ) (ts : List A.edge) (ls : List ℕ),
    semL A k e pre ts (List.replicate ts.length leaf) ls =
      if ls.length = ts.length ∧ ∀ (i : ℕ) (hi : i < ls.length) (hi' : i < ts.length),
          ls[i] < A.dim ts[i] then A.coeff k e (pre ++ ls) else 0
  | pre, [], ls => by
    cases ls with
    | nil => simp [semL]
    | cons l ls => simp [semL]
  | pre, t :: ts, [] => by
    simp only [List.length_cons, List.replicate_succ, semL, leaves, List.take_nil, List.drop_nil]
    simp [sem]
  | pre, t :: ts, l :: ls => by
    simp only [List.length_cons, List.replicate_succ, semL, leaves, List.take_succ_cons, List.take_zero,
      List.drop_succ_cons, List.drop_zero, sem, List.cons.injEq, and_true, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq, semL_leaves k e (pre ++ [l]) ts ls]
    by_cases hl : l < A.dim t
    · simp only [Finset.mem_range, hl, ite_true, List.append_assoc, List.singleton_append]
      congr 1
      apply propext
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨by omega, fun i hi hi' => ?_⟩
        cases i with
        | zero => simpa using hl
        | succ i => simpa using h2 i (by simpa using hi) (by simpa using hi')
      · rintro ⟨h1, h2⟩
        exact ⟨by simpa using h1, fun i hi hi' => h2 (i + 1) (by simpa using hi) (by simpa using hi')⟩
    · simp only [Finset.mem_range, hl, ite_false]
      split_ifs with hc
      · exact absurd (by simpa using hc.2 0 (by simp) (by simp)) hl
      · rfl

/-- The meaning of the star of a node. -/
theorem sem_star (k : A.node) (e : ℕ) (ls : List ℕ) :
    sem A (star A k) e ls =
      if ls.length = (A.outputs k).length ∧ ∀ (i : ℕ) (hi : i < ls.length) (hi' : i < (A.outputs k).length),
          ls[i] < A.dim (A.outputs k)[i] then A.coeff k e ls else 0 := by
  rw [star, sem, semL_leaves]
  simp

end DTree

end SymPlGH.Evaluation.Odd.Record
