module

public import SymPlGH.Paper.Section15LegsFull
public import SymPlGH.Problem.Ordered.OrderedRootedAttachment

/-!
# The diagrams of Section 15

A *leg* has a side and a degree modulo the period `T`. The generating tensors are the edge, on
a left and a right leg of degree `1`; for each weight `f` at a degree `t` the vector of `f` on a
leg of its side and of degree `-t`; and copying, on any number of legs of one side whose degrees
add up to zero. A *diagram* (`LegDiagram`) is a plane diagram of generating tensors in which
every wire joins two legs of one side and of opposite degrees; its free legs are met in their
order on the outer face. Its value (`LegDiagram.value`) contracts every wire by summing over the
common basis vector of its two legs.

* `LegNode`: the generating tensors of a diagram, by kind;
* `LeftLegNode`, `RightLegNode`: the tensors with a left leg, and those with a right leg;
* `LegWire`: a wire, with the degree of the leg at its first end and its two ends;
* `LegShape`: the tensors, the wires and the free legs of a diagram;
* `LegShape.legs`, `LegShape.Legal`: the legs at a tensor, and the condition on them;
* `LegShape.graph`: the plane graph of the wires and the free legs;
* `LegDiagram`, `LegDiagram.value`, `LegDiagram.raysAt`: the diagrams on a list of legs, their
  values, and the lines of the nonzero values;
* `ClosedLegDiagram`, `ClosedLegDiagram.value`, `ClosedLegDiagram.bits`: the closed diagrams, with
  their values and their encoding.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted

open SymPlGH PlanarHom
open SymPlGH.Bridge SymPlGH.Complexity.Structured SymPlGH.Reduction.Exact
open scoped BigOperators

/-- The generating tensors of a diagram, by kind: copying on the left and on the right side, the
edge, and the weights of the two sides. -/
inductive LegNode (a b e c d : ℕ) where
  | leftCopy (i : Fin a)
  | rightCopy (i : Fin b)
  | edge (i : Fin e)
  | leftWeight (i : Fin c)
  | rightWeight (i : Fin d)
  deriving DecidableEq, Fintype

/-- The tensors with a left leg: copying on the left side, the edge, and the weights of the left
side. -/
inductive LeftLegNode (a e c : ℕ) where
  | copy (i : Fin a)
  | edge (i : Fin e)
  | weight (i : Fin c)
  deriving DecidableEq, Fintype

/-- The tensors with a right leg: copying on the right side, the edge, and the weights of the
right side. -/
inductive RightLegNode (b e d : ℕ) where
  | copy (i : Fin b)
  | edge (i : Fin e)
  | weight (i : Fin d)
  deriving DecidableEq, Fintype

/-- A tensor with a left leg, among all tensors. -/
def LeftLegNode.toNode {a b e c d : ℕ} : LeftLegNode a e c → LegNode a b e c d
  | .copy i => .leftCopy i
  | .edge i => .edge i
  | .weight i => .leftWeight i

/-- A tensor with a right leg, among all tensors. -/
def RightLegNode.toNode {a b e c d : ℕ} : RightLegNode b e d → LegNode a b e c d
  | .copy i => .rightCopy i
  | .edge i => .edge i
  | .weight i => .rightWeight i

/-- A wire between two legs of one side: `degree` is the degree of the leg at the first end, and
the leg at the second end has the opposite degree. -/
structure LegWire (T : ℕ) (N : Type) where
  degree : Fin T
  src : N
  dst : N

variable {l r : ℕ}

/-- The tensors, the wires and the free legs of a diagram on `n` legs with the sides `word`:
numbers of copying tensors of the two sides and of edges, the weights of the two sides with their
degrees, the wires between left legs and the wires between right legs, and for each free leg the
tensor whose leg it is. -/
structure LegShape (P : Presentation l r) (T : ℕ) {n : ℕ} (word : Fin n → Bool) where
  leftCopies : ℕ
  rightCopies : ℕ
  edges : ℕ
  leftWeightCount : ℕ
  rightWeightCount : ℕ
  leftWireCount : ℕ
  rightWireCount : ℕ
  leftWeights : Fin leftWeightCount → Fin P.leftFields.length × Fin T
  rightWeights : Fin rightWeightCount → Fin P.rightFields.length × Fin T
  leftWires : Fin leftWireCount → LegWire T (LeftLegNode leftCopies edges leftWeightCount)
  rightWires : Fin rightWireCount → LegWire T (RightLegNode rightCopies edges rightWeightCount)
  leftFree : {i : Fin n // word i = false} → LeftLegNode leftCopies edges leftWeightCount
  rightFree : {i : Fin n // word i = true} → RightLegNode rightCopies edges rightWeightCount

namespace LegShape

variable {P : Presentation l r} {T n : ℕ} {word : Fin n → Bool}

/-- The tensors of a diagram. -/
abbrev Node (S : LegShape P T word) :=
  LegNode S.leftCopies S.rightCopies S.edges S.leftWeightCount S.rightWeightCount

/-- The tensors of a diagram with a left leg. -/
abbrev LeftNode (S : LegShape P T word) := LeftLegNode S.leftCopies S.edges S.leftWeightCount

/-- The tensors of a diagram with a right leg. -/
abbrev RightNode (S : LegShape P T word) := RightLegNode S.rightCopies S.edges S.rightWeightCount

/-- The tensor of a free leg. -/
def freeNode (S : LegShape P T word) (i : Fin n) : S.Node :=
  if h : word i = false then (S.leftFree ⟨i, h⟩).toNode
  else (S.rightFree ⟨i, (Bool.not_eq_false _).mp h⟩).toNode

/-- The legs at a tensor, each with its side and its degree: the first ends of wires, the second
ends of wires with the opposite degrees, and the free legs with the given degrees. -/
def legs (S : LegShape P T word) (tags : Fin n → Fin T) (v : S.Node) : Multiset (Bool × ZMod T) :=
  (Finset.univ.filter fun e => (S.leftWires e).src.toNode = v).val.map
      (fun e => (false, (((S.leftWires e).degree : ℕ) : ZMod T))) +
    (Finset.univ.filter fun e => (S.leftWires e).dst.toNode = v).val.map
      (fun e => (false, -(((S.leftWires e).degree : ℕ) : ZMod T))) +
    (Finset.univ.filter fun e => (S.rightWires e).src.toNode = v).val.map
      (fun e => (true, (((S.rightWires e).degree : ℕ) : ZMod T))) +
    (Finset.univ.filter fun e => (S.rightWires e).dst.toNode = v).val.map
      (fun e => (true, -(((S.rightWires e).degree : ℕ) : ZMod T))) +
    (Finset.univ.filter fun i => (S.leftFree i).toNode = v).val.map (fun i => (false, ((tags i.1 : ℕ) : ZMod T))) +
    (Finset.univ.filter fun i => (S.rightFree i).toNode = v).val.map (fun i => (true, ((tags i.1 : ℕ) : ZMod T)))

/-- The condition on the legs at a tensor. Copying: the degrees of its legs, which are of its
side, add up to zero. The edge: a left and a right leg, both of degree `1`. A weight at the degree
`t`: one leg of its side, of degree `-t`. -/
def Legal (S : LegShape P T word) (tags : Fin n → Fin T) : S.Node → Prop
  | .leftCopy i => ((S.legs tags (.leftCopy i)).map Prod.snd).sum = 0
  | .rightCopy i => ((S.legs tags (.rightCopy i)).map Prod.snd).sum = 0
  | .edge i => S.legs tags (.edge i) = {(false, 1), (true, 1)}
  | .leftWeight i => S.legs tags (.leftWeight i) = {(false, -(((S.leftWeights i).2 : ℕ) : ZMod T))}
  | .rightWeight i => S.legs tags (.rightWeight i) = {(true, -(((S.rightWeights i).2 : ℕ) : ZMod T))}

/-- The graph of a diagram: its vertices are the ends of the free legs and the tensors, its edges
the wires and the free legs. -/
def graph (S : LegShape P T word) :
    MultiGraph (Fin n ⊕ S.Node) ((Fin S.leftWireCount ⊕ Fin S.rightWireCount) ⊕ Fin n) where
  src := Sum.elim (Sum.elim (fun e => .inr (S.leftWires e).src.toNode) (fun e => .inr (S.rightWires e).src.toNode))
    (fun i => .inr (S.freeNode i))
  dst := Sum.elim (Sum.elim (fun e => .inr (S.leftWires e).dst.toNode) (fun e => .inr (S.rightWires e).dst.toNode))
    (fun i => .inl i)

/-- The ends of the free legs, in their order. -/
def ports (S : LegShape P T word) : Fin n ↪ Fin n ⊕ S.Node := ⟨Sum.inl, Sum.inl_injective⟩

/-- A choice of a basis vector on every tensor: a colour of its side for copying and for a weight,
a pair of colours for an edge. -/
abbrev State (S : LegShape P T word) :=
  (Fin S.leftCopies → Fin l) × (Fin S.rightCopies → Fin r) × (Fin S.edges → Fin l × Fin r) ×
    (Fin S.leftWeightCount → Fin l) × (Fin S.rightWeightCount → Fin r)

/-- The basis vector that a state puts on a left leg of a tensor. -/
def readLeft (S : LegShape P T word) (σ : S.State) : S.LeftNode → Fin l
  | .copy i => σ.1 i
  | .edge i => (σ.2.2.1 i).1
  | .weight i => σ.2.2.2.1 i

/-- The basis vector that a state puts on a right leg of a tensor. -/
def readRight (S : LegShape P T word) (σ : S.State) : S.RightNode → Fin r
  | .copy i => σ.2.1 i
  | .edge i => (σ.2.2.1 i).2
  | .weight i => σ.2.2.2.2 i

/-- The product of the entries of the tensors at a state: the entry of the block for each edge
and the value of the weight for each weight; copying has the entry one. -/
def amplitude (S : LegShape P T word) (σ : S.State) : P.field.K :=
  (∏ i, P.block (σ.2.2.1 i).1 (σ.2.2.1 i).2) *
    (∏ i, P.leftFields.get (S.leftWeights i).1 (σ.2.2.2.1 i)) *
    (∏ i, P.rightFields.get (S.rightWeights i).1 (σ.2.2.2.2 i))

/-- The value of a diagram at the basis vectors `colour` on its free legs: the sum over the states
of the tensors of the product of their entries, every wire being contracted by the bracket that
its two legs carry the same basis vector. -/
def value (S : LegShape P T word) (colour : Fin n → Fin l ⊕ Fin r) : P.field.K :=
  ∑ σ : S.State, S.amplitude σ *
    (∏ e, if S.readLeft σ (S.leftWires e).src = S.readLeft σ (S.leftWires e).dst then 1 else 0) *
    (∏ e, if S.readRight σ (S.rightWires e).src = S.readRight σ (S.rightWires e).dst then 1 else 0) *
    (∏ i : {i : Fin n // word i = false}, if colour i.1 = .inl (S.readLeft σ (S.leftFree i)) then 1 else 0) *
    ∏ i : {i : Fin n // word i = true}, if colour i.1 = .inr (S.readRight σ (S.rightFree i)) then 1 else 0

end LegShape

variable {P : Presentation l r}

/-- **A diagram** on the legs with the sides `word` and the degrees `tags` modulo the period `T`:
a plane diagram of the edge, of weights and of copying tensors in which every wire joins two legs
of one side and of opposite degrees, with its free legs in their order on the outer face. A weight
at the degree `t` is a weight of the palette whose grade is the class of `t`. -/
structure LegDiagram (R : ResiduePalette P) (T : ℕ) {n : ℕ} (word : Fin n → Bool) (tags : Fin n → Fin T)
    extends LegShape P T word where
  leftLift : ∀ i, (leftWeights i).2.val ≡ R.left_grade (leftWeights i).1 [MOD R.leftOrder]
  rightLift : ∀ i, (rightWeights i).2.val ≡ R.right_grade (rightWeights i).1 [MOD R.rightOrder]
  legal : ∀ v, toLegShape.Legal tags v
  plane : Nonempty (OrderedPortDrawing toLegShape.graph toLegShape.ports)

namespace LegDiagram

variable {R : ResiduePalette P} {T n : ℕ} {word : Fin n → Bool} {tags : Fin n → Fin T}

/-- The value of a diagram, a vector on its free legs. -/
def value (G : LegDiagram R T word tags) (colour : Fin n → Fin l ⊕ Fin r) : P.field.K :=
  G.toLegShape.value colour

variable (R T word tags) in
/-- The lines of the nonzero values of the diagrams on the given legs. -/
def raysAt : Set (CyclicBoundaryGadget.RaySpace P n) :=
  {ray | ∃ G : LegDiagram R T word tags, G.value ≠ 0 ∧ projectiveRay P.field.K G.value = ray}

end LegDiagram

/-- A closed diagram: a diagram without free legs. -/
abbrev ClosedLegDiagram (R : ResiduePalette P) (T : ℕ) :=
  LegDiagram R T (n := 0) Fin.elim0 Fin.elim0

/-- The record of a wire: the degree of its first end, and the kinds and numbers of its two ends
(kind `0` copying, `1` an edge, `2` a weight). -/
abbrev LegWireRecord (T : ℕ) := Fin T × ((Fin 3 × ℕ) × (Fin 3 × ℕ))

/-- The record of a closed diagram: the numbers of copying tensors and of edges, the weights, the
wires between left legs and the wires between right legs. -/
abbrev LegDiagramRecord (P : Presentation l r) (T : ℕ) :=
  (ℕ × (ℕ × ℕ)) × ((List (Fin P.leftFields.length × Fin T) × List (Fin P.rightFields.length × Fin T)) ×
    (List (LegWireRecord T) × List (LegWireRecord T)))

/-- The bit encoding of the records of wires. -/
abbrev legWireRecordBits (T : ℕ) : BitEncoding (LegWireRecord T) :=
  prodBitEncoding (finBitEncoding T)
    (prodBitEncoding (prodBitEncoding (finBitEncoding 3) natBitEncoding)
      (prodBitEncoding (finBitEncoding 3) natBitEncoding))

/-- The bit encoding of the records of closed diagrams. -/
abbrev legDiagramRecordBits (P : Presentation l r) (T : ℕ) : BitEncoding (LegDiagramRecord P T) :=
  prodBitEncoding (prodBitEncoding natBitEncoding (prodBitEncoding natBitEncoding natBitEncoding))
    (prodBitEncoding
      (prodBitEncoding (listBitEncoding (prodBitEncoding (finBitEncoding P.leftFields.length) (finBitEncoding T)))
        (listBitEncoding (prodBitEncoding (finBitEncoding P.rightFields.length) (finBitEncoding T))))
      (prodBitEncoding (listBitEncoding (legWireRecordBits T)) (listBitEncoding (legWireRecordBits T))))

/-- The kind and the number of a tensor with a left leg. -/
def LeftLegNode.record {a e c : ℕ} : LeftLegNode a e c → Fin 3 × ℕ
  | .copy i => (0, i.val)
  | .edge i => (1, i.val)
  | .weight i => (2, i.val)

/-- The kind and the number of a tensor with a right leg. -/
def RightLegNode.record {b e d : ℕ} : RightLegNode b e d → Fin 3 × ℕ
  | .copy i => (0, i.val)
  | .edge i => (1, i.val)
  | .weight i => (2, i.val)

theorem LeftLegNode.record_injective {a e c : ℕ} :
    Function.Injective (LeftLegNode.record : LeftLegNode a e c → Fin 3 × ℕ) := by
  intro u v h
  cases u <;> cases v <;> simp [LeftLegNode.record, Fin.ext_iff] at h ⊢ <;> omega

theorem RightLegNode.record_injective {b e d : ℕ} :
    Function.Injective (RightLegNode.record : RightLegNode b e d → Fin 3 × ℕ) := by
  intro u v h
  cases u <;> cases v <;> simp [RightLegNode.record, Fin.ext_iff] at h ⊢ <;> omega

/-- The record of a wire between left legs. -/
def LegWire.leftRecord {T a e c : ℕ} (w : LegWire T (LeftLegNode a e c)) : LegWireRecord T :=
  (w.degree, (w.src.record, w.dst.record))

/-- The record of a wire between right legs. -/
def LegWire.rightRecord {T b e d : ℕ} (w : LegWire T (RightLegNode b e d)) : LegWireRecord T :=
  (w.degree, (w.src.record, w.dst.record))

theorem LegWire.leftRecord_injective {T a e c : ℕ} :
    Function.Injective (LegWire.leftRecord : LegWire T (LeftLegNode a e c) → LegWireRecord T) := by
  rintro ⟨g, u, v⟩ ⟨g', u', v'⟩ h
  simp only [LegWire.leftRecord, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  cases h1
  cases LeftLegNode.record_injective h2
  cases LeftLegNode.record_injective h3
  rfl

theorem LegWire.rightRecord_injective {T b e d : ℕ} :
    Function.Injective (LegWire.rightRecord : LegWire T (RightLegNode b e d) → LegWireRecord T) := by
  rintro ⟨g, u, v⟩ ⟨g', u', v'⟩ h
  simp only [LegWire.rightRecord, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  cases h1
  cases RightLegNode.record_injective h2
  cases RightLegNode.record_injective h3
  rfl

namespace ClosedLegDiagram

variable {R : ResiduePalette P} {T : ℕ}

/-- The value of a closed diagram, a number. -/
def value (G : ClosedLegDiagram R T) : P.field.K := LegDiagram.value G Fin.elim0

/-- The record of a closed diagram. -/
def record (G : ClosedLegDiagram R T) : LegDiagramRecord P T :=
  ((G.leftCopies, (G.rightCopies, G.edges)), ((List.ofFn G.leftWeights, List.ofFn G.rightWeights),
    (List.ofFn fun e => (G.leftWires e).leftRecord, List.ofFn fun e => (G.rightWires e).rightRecord)))

theorem record_injective : Function.Injective (record (R := R) (T := T)) := by
  rintro ⟨⟨a, b, e, c, d, w, w2, lw, rw, lwires, rwires, lfree, rfree⟩, _, _, _, _⟩
    ⟨⟨a', b', e', c', d', w', w2', lw', rw', lwires', rwires', lfree', rfree'⟩, _, _, _, _⟩ same
  simp only [record, Prod.mk.injEq] at same
  obtain ⟨⟨ha, hb, he⟩, ⟨hc, hd⟩, hw, hw2⟩ := same
  subst ha hb he
  obtain ⟨rfl, hlw⟩ := Sigma.mk.inj_iff.mp (List.ofFn_inj'.mp hc)
  obtain ⟨rfl, hrw⟩ := Sigma.mk.inj_iff.mp (List.ofFn_inj'.mp hd)
  obtain rfl := eq_of_heq hlw
  obtain rfl := eq_of_heq hrw
  obtain ⟨rfl, hlwires⟩ := Sigma.mk.inj_iff.mp (List.ofFn_inj'.mp hw)
  obtain ⟨rfl, hrwires⟩ := Sigma.mk.inj_iff.mp (List.ofFn_inj'.mp hw2)
  have lEq : lwires = lwires' :=
    funext fun k => LegWire.leftRecord_injective (congrFun (eq_of_heq hlwires) k)
  have rEq : rwires = rwires' :=
    funext fun k => LegWire.rightRecord_injective (congrFun (eq_of_heq hrwires) k)
  subst lEq rEq
  have lfreeEq : lfree = lfree' := funext fun i => i.1.elim0
  have rfreeEq : rfree = rfree' := funext fun i => i.1.elim0
  subst lfreeEq rfreeEq
  rfl

/-- The encoding of the closed diagrams: the encoding of their records. -/
def bits (R : ResiduePalette P) (T : ℕ) : BitEncoding (ClosedLegDiagram R T) where
  encode G := (legDiagramRecordBits P T).encode G.record
  decode word :=
    open Classical in
    if h : ∃ G : ClosedLegDiagram R T, (legDiagramRecordBits P T).encode G.record = word
    then some (Classical.choose h) else none
  decode_encode G := by
    have h : ∃ parsed : ClosedLegDiagram R T,
        (legDiagramRecordBits P T).encode parsed.record = (legDiagramRecordBits P T).encode G.record := ⟨G, rfl⟩
    rw [dite_eq_left h]
    exact congrArg some (record_injective
      ((legDiagramRecordBits P T).encode_injective (Classical.choose_spec h)))

end ClosedLegDiagram

end SymPlGH.TwoSorted
