module

public import SymPlGH.Problem.NativeRight.NativeRightTailSuffixWeld
public import Mathlib.Data.List.OfFn

/-!
# The physical chain of paid right-tail splits

Assemble a consecutive split interval from its final split back
to its first. Every internal seam uses its own paid comparison,
and the exterior retains the arms in the original order.
-/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.TwoSorted.ResidueBoundaryGadget

variable {l r a b c : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {u : Fin (a+b) → Bool} {v : Fin (c+b) → Bool}
  (G : ResidueBoundaryGadget R u) (H : ResidueBoundaryGadget R v)

/-- Joining two gadgets along a marked seam gives the sum of their edge counts. -/
theorem joinMarkedSeam_edgeCount (matched : ∀ j : Fin b, u (Fin.natAdd a j) = v (Fin.natAdd c j))
    (law : G.MarkedSeamLaw H) :
    (G.joinMarkedSeam H matched law).input.graph.val.edges.length =
      G.input.graph.val.edges.length + H.input.graph.val.edges.length := by
  change (G.markedSeamOccurrence H matched).code.edges.length = _
  have size : (G.markedSeamOccurrence H matched).code.edges.length = Fintype.card (G.MarkedSeamEdge H) :=
    List.length_ofFn
  rw [size,Fintype.card_sum]
  simp only [Fintype.card_fin]

end SymPlGH.TwoSorted.ResidueBoundaryGadget

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

variable {l r a d b c : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {u : Fin a → Bool} {h : Fin d → Bool} {v : Fin b → Bool} {w : Fin c → Bool}
  {p : Fin a → R.PortCurrent} {t : Fin d → R.PortCurrent}
  {q : Fin b → R.PortCurrent} {s : Fin c → R.PortCurrent}

end SymPlGH.TwoSorted.MarkedRectangularOperator

namespace SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers

open SymPlGH.CopyPartition SymPlGH.Envelope SymPlGH.TwoSorted.FieldReaderCycle
open SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.TwoSorted.RightCarryLabel
open scoped Classical BigOperators

variable {q period phasePeriod : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : FramedProductData P R}
  [Nonempty (Fin q)]
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {N : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (rightCarryColour q q) D.presentation.field.complexEmbedding}
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData N)
  (C : D.RightEntranceCarriers DR.control period phasePeriod)

local notation "Label" => RightCarryLabel period phasePeriod
local notation "Colour" => Fin q ⊕ Fin q
local notation "enc[" a "]" => NativeSourceOneRoster.encoding (C.sourceOneRoster DL DR) a

/-- A placed right-tail piece at its original entering cut. -/
structure RightTailRectangle (parent : Label) where
  arity : ℕ
  word : Fin arity → Bool
  currents : Fin arity → D.residuePalette.PortCurrent
  placed : MarkedRectangularOperator D.residuePalette (enc[parent]).word word (enc[parent]).currents currents

def oneRightSplit (s : Adjacent period phasePeriod) :
    RightTailRectangle DL DR C (joined s) :=
  ⟨_,_,_,C.paidSplitRectangle DL DR s⟩

def prependRightSplit (s : Adjacent period phasePeriod)
    (rest : RightTailRectangle DL DR C s.val.2) : RightTailRectangle DL DR C (joined s) :=
  ⟨_,_,_,C.paidSplitAttachSuffix DL DR s rest.placed⟩

variable (divides : phasePeriod ∣ period) (twoPower : ∃ a : ℕ, phasePeriod = 2^a)
  (last : NativeSourceUnit period phasePeriod) (m : ℕ)

local notation "node[" i "]" => tailSplitNode divides twoPower last m i

/-- The chosen subinterval contains one split followed by `k`
more splits. The last original suffix remains exposed. -/
def rightTailChainLabels : ℕ → ℕ → List Label
  | 0, i => [node[i].val.1, node[i].val.2]
  | k+1, i => node[i].val.1 :: rightTailChainLabels k (i+1)

/-- Weld the consecutive marked split coupons on their original
suffixes, with one physical occupied comparison per internal cut. -/
def assembledRightTail : (k i : ℕ) → i + k + 2 ≤ m → RightTailRectangle DL DR C (joined node[i])
  | 0, i, _ => C.oneRightSplit DL DR node[i]
  | k+1, i, fit =>
    let rest := assembledRightTail k (i+1) (by omega)
    let same : node[i].val.2 = joined node[i+1] :=
      tailSplitNode_sameSuffix divides twoPower last (by omega)
    C.prependRightSplit DL DR node[i] (same.symm ▸ rest)

def originalPortWord (tag : Label) : List (Bool × D.residuePalette.PortCurrent) :=
  List.ofFn fun i => ((enc[tag]).word i,(enc[tag]).currents i)

private theorem appendPortWord {X Y : Type} {a b : ℕ}
    (u : Fin a → X) (v : Fin b → X) (p : Fin a → Y) (s : Fin b → Y) :
    (List.ofFn fun i => (Fin.append u v i,Fin.append p s i)) =
      (List.ofFn fun i => (u i,p i)) ++ List.ofFn (fun i => (v i,s i)) := by
  rw [← List.ofFn_fin_append]
  apply congrArg List.ofFn
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp only [Fin.append_left,Fin.append_right]

private theorem ports_of_parent_eq {a b : Label} (same : a = b) (tail : RightTailRectangle DL DR C a) :
    let moved : RightTailRectangle DL DR C b := same ▸ tail
    (List.ofFn fun i => (moved.word i,moved.currents i)) =
      List.ofFn (fun i => (tail.word i,tail.currents i)) := by
  cases same
  rfl

/-- The physical output contour consists of all the first arms
in original order, followed by the actual final retained suffix. -/
theorem assembledRightTail_portWord (k i : ℕ) (fit : i + k + 2 ≤ m) :
    let chain := C.assembledRightTail DL DR divides twoPower last m k i fit
    (List.ofFn fun j => (chain.word j,chain.currents j)) =
      (rightTailChainLabels divides twoPower last m k i).flatMap (originalPortWord DL DR C) := by
  induction k generalizing i with
  | zero =>
    simp only [assembledRightTail,rightTailChainLabels,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    exact appendPortWord (enc[node[i].val.1]).word (enc[node[i].val.2]).word
      (enc[node[i].val.1]).currents (enc[node[i].val.2]).currents
  | succ k ih =>
    let rest := C.assembledRightTail DL DR divides twoPower last m k (i+1) (by omega)
    let same : node[i].val.2 = joined node[i+1] := tailSplitNode_sameSuffix divides twoPower last (by omega)
    let moved : RightTailRectangle DL DR C node[i].val.2 := same.symm ▸ rest
    simp only [assembledRightTail,rightTailChainLabels,List.flatMap_cons]
    change (List.ofFn fun j => (Fin.append (enc[node[i].val.1]).word moved.word j,
      Fin.append (enc[node[i].val.1]).currents moved.currents j)) = _
    rw [appendPortWord,ports_of_parent_eq DL DR C same.symm rest]
    exact congrArg (originalPortWord DL DR C node[i].val.1 ++ ·) (ih (i+1) (by omega))

include divides twoPower last m in
/-- The right tail chain label list for `k` has length `k + 2`. -/
theorem rightTailChainLabels_length (k i : ℕ) :
    (rightTailChainLabels divides twoPower last m k i).length = k+2 := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => rw [rightTailChainLabels,List.length_cons,ih]

include divides twoPower last m in
/-- The chain labels read the first parts of consecutive split nodes. -/
theorem rightTailChainLabels_at (k i : ℕ) (j : ℕ) (inside : j ≤ k) :
    (rightTailChainLabels divides twoPower last m k i)[j]? = some node[i+j].val.1 := by
  induction k generalizing i j with
  | zero =>
    have zero : j = 0 := by omega
    subst j
    simp only [rightTailChainLabels,List.getElem?_cons_zero,Nat.add_zero]
  | succ k ih =>
    cases j with
    | zero => simp only [rightTailChainLabels,List.getElem?_cons_zero,Nat.add_zero]
    | succ j =>
      rw [rightTailChainLabels,List.getElem?_cons_succ,ih (i+1) j (by omega)]
      rw [show i+1+j = i+(j+1) by omega]

include divides twoPower last m in
/-- The last chain label is the second part of the last node. -/
theorem rightTailChainLabels_last (k i : ℕ) :
    (rightTailChainLabels divides twoPower last m k i)[k+1]? = some node[i+k].val.2 := by
  induction k generalizing i with
  | zero => simp only [rightTailChainLabels,List.getElem?_cons_succ,List.getElem?_cons_zero,Nat.add_zero]
  | succ k ih =>
    rw [rightTailChainLabels,List.getElem?_cons_succ,ih]
    rw [show i+1+k = i+(k+1) by omega]

include divides twoPower last m in
/-- The complete right tail has its original final unit arm,
with one physically retained arm for every original ordinal. -/
theorem rightTailChainLabels_full_at (enough : 2 ≤ m) (j : Fin m) :
    (rightTailChainLabels divides twoPower last m (m-2) 0)[j.val]? =
      some (if j.val+1 < m then node[j.val].val.1 else endsAt divides twoPower last 1) := by
  by_cases internal : j.val+1 < m
  · rw [ite_eq_left internal,rightTailChainLabels_at _ _ _ _ _ _ _ (by omega),Nat.zero_add]
  · have final : j.val = (m-2)+1 := by have := j.isLt; omega
    rw [ite_eq_right internal,final,rightTailChainLabels_last,Nat.zero_add]
    exact congrArg some (tailSplitNode_last divides twoPower last enough)

include divides twoPower last m in
theorem initial_parent (enough : 2 ≤ m) :
    joined node[0] = endsAt divides twoPower last m := by
  rw [tailSplitNode_parent divides twoPower last (by omega),Nat.sub_zero]

/-- The complete split chain reads its entering port at the
original field decoder's right carry label. -/
def assembledFullRightTail (enough : 2 ≤ m) :
    RightTailRectangle DL DR C (endsAt divides twoPower last m) :=
  initial_parent divides twoPower last m enough ▸
    C.assembledRightTail DL DR divides twoPower last m (m-2) 0 (by omega)

/-- The port words and currents of the assembled full right tail are the concatenated original port
    words of its chain labels. -/
theorem assembledFullRightTail_portWord (enough : 2 ≤ m) :
    let tail := C.assembledFullRightTail DL DR divides twoPower last m enough
    (List.ofFn fun i => (tail.word i,tail.currents i)) =
      (rightTailChainLabels divides twoPower last m (m-2) 0).flatMap (originalPortWord DL DR C) := by
  intro tail
  dsimp only [tail,assembledFullRightTail]
  rw [ports_of_parent_eq]
  exact C.assembledRightTail_portWord DL DR divides twoPower last m (m-2) 0 (by omega)

end SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers
