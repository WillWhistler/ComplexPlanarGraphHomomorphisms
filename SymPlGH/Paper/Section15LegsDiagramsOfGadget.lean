module

public import SymPlGH.Paper.Section15LegsDiagramsDrawing

/-!
# A gadget is a diagram

The first half of the proof of Lemma 15.6(a). Replace every edge of an ordered gadget by the edge
tensor, every vertex by a copying tensor closed by its weights, and give every terminal one free
leg, whose degree is the degree of the terminal less the degrees of its weights
(`CyclicBoundaryGadget.legShape`). This is a diagram on the legs of the gadget
(`CyclicBoundaryGadget.legDiagram`), and its value is the value of the gadget
(`CyclicBoundaryGadget.legDiagram_value`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted

open SymPlGH PlanarHom PlanarHom.MultiGraph PlanarCounting.Statement
open scoped BigOperators

theorem sum_list_get {α M : Type*} [AddCommMonoid M] (L : List α) (f : α → M) :
    ∑ i : Fin L.length, f (L.get i) = (L.map f).sum := by
  rw [← List.sum_ofFn]
  congr 1
  rw [show (fun i => f (L.get i)) = f ∘ L.get from rfl, ← List.map_ofFn, List.ofFn_get]

theorem prod_list_get {α M : Type*} [CommMonoid M] (L : List α) (f : α → M) :
    ∏ i : Fin L.length, f (L.get i) = (L.map f).prod := by
  rw [← List.prod_ofFn]
  congr 1
  rw [show (fun i => f (L.get i)) = f ∘ L.get from rfl, ← List.map_ofFn, List.ofFn_get]

/-- The degree `1`. -/
def oneTag {T : ℕ} (positive : 0 < T) : Fin T := ⟨1 % T, Nat.mod_lt _ positive⟩

/-- The degree `-1`. -/
def negOneTag {T : ℕ} (positive : 0 < T) : Fin T := ⟨(T - 1) % T, Nat.mod_lt _ positive⟩

theorem oneTag_cast {T : ℕ} (positive : 0 < T) : (((oneTag positive : Fin T) : ℕ) : ZMod T) = 1 := by
  change ((1 % T : ℕ) : ZMod T) = 1
  rw [ZMod.natCast_mod, Nat.cast_one]

theorem negOneTag_cast {T : ℕ} (positive : 0 < T) : (((negOneTag positive : Fin T) : ℕ) : ZMod T) = -1 := by
  change (((T - 1) % T : ℕ) : ZMod T) = -1
  rw [ZMod.natCast_mod, Nat.cast_sub positive, ZMod.natCast_self, Nat.cast_one, zero_sub]

/-- The left vertex of a terminal on the left. -/
def portLeft {a b : ℕ} (p : Fin a ⊕ Fin b) (h : shoreSide p = false) : Fin a :=
  match p, h with
  | .inl v, _ => v
  | .inr _, h => absurd h (by simp [shoreSide])

/-- The right vertex of a terminal on the right. -/
def portRight {a b : ℕ} (p : Fin a ⊕ Fin b) (h : shoreSide p = true) : Fin b :=
  match p, h with
  | .inr v, _ => v
  | .inl _, h => absurd h (by simp [shoreSide])

theorem portLeft_eq {a b : ℕ} {p : Fin a ⊕ Fin b} {v : Fin a} (hp : p = .inl v) (h : shoreSide p = false) :
    portLeft p h = v := by
  subst hp
  rfl

theorem portRight_eq {a b : ℕ} {p : Fin a ⊕ Fin b} {v : Fin b} (hp : p = .inr v) (h : shoreSide p = true) :
    portRight p h = v := by
  subst hp
  rfl

theorem inl_portLeft {a b : ℕ} (p : Fin a ⊕ Fin b) (h : shoreSide p = false) : Sum.inl (portLeft p h) = p := by
  rcases p with v | v
  · rfl
  · exact absurd h (by simp [shoreSide])

theorem inr_portRight {a b : ℕ} (p : Fin a ⊕ Fin b) (h : shoreSide p = true) : Sum.inr (portRight p h) = p := by
  rcases p with v | v
  · exact absurd h (by simp [shoreSide])
  · rfl

theorem vertexColour_portLeft {a b l r : ℕ} (la : Fin a → Fin l) (ra : Fin b → Fin r) (p : Fin a ⊕ Fin b)
    (h : shoreSide p = false) :
    ResidueBoundaryGadget.vertexColour la ra p = .inl (la (portLeft p h)) := by
  rcases p with v | v
  · rfl
  · exact absurd h (by simp [shoreSide])

theorem vertexColour_portRight {a b l r : ℕ} (la : Fin a → Fin l) (ra : Fin b → Fin r) (p : Fin a ⊕ Fin b)
    (h : shoreSide p = true) :
    ResidueBoundaryGadget.vertexColour la ra p = .inr (ra (portRight p h)) := by
  rcases p with v | v
  · exact absurd h (by simp [shoreSide])
  · rfl

/-- A product over the legs is the product over the left legs times the product over the right
legs. -/
theorem prod_word_split {M : Type*} [CommMonoid M] {n : ℕ} (word : Fin n → Bool) (g : Fin n → M) :
    (∏ i, g i) = (∏ i : {i : Fin n // word i = false}, g i.1) * ∏ i : {i : Fin n // word i = true}, g i.1 := by
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun i => word i = false) g]
  congr 1
  exact Fintype.prod_equiv (Equiv.subtypeEquivRight fun i => by simp) _ _ fun i => rfl

namespace LegShape

variable {l r : ℕ} {P : Presentation l r} {T n : ℕ} {word : Fin n → Bool}

/-- The sum of the degrees of the legs at a tensor. -/
theorem legs_sum (S : LegShape P T word) (tags : Fin n → Fin T) (v : S.Node) :
    ((S.legs tags v).map Prod.snd).sum =
      (∑ e, if (S.leftWires e).src.toNode = v then (((S.leftWires e).degree : ℕ) : ZMod T) else 0) +
      (∑ e, if (S.leftWires e).dst.toNode = v then -(((S.leftWires e).degree : ℕ) : ZMod T) else 0) +
      (∑ e, if (S.rightWires e).src.toNode = v then (((S.rightWires e).degree : ℕ) : ZMod T) else 0) +
      (∑ e, if (S.rightWires e).dst.toNode = v then -(((S.rightWires e).degree : ℕ) : ZMod T) else 0) +
      (∑ i, if (S.leftFree i).toNode = v then ((tags i.1 : ℕ) : ZMod T) else 0) +
      ∑ i, if (S.rightFree i).toNode = v then ((tags i.1 : ℕ) : ZMod T) else 0 := by
  simp only [legs, Multiset.map_add, Multiset.sum_add, Multiset.map_map, Function.comp_def]
  rw [← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_filter,
    ← Finset.sum_filter]
  rfl

end LegShape

namespace CyclicBoundaryGadget

variable {l r n T : ℕ} {P : Presentation l r} {R : ResiduePalette P} {word : Fin n → Bool}

variable (G : CyclicBoundaryGadget R T word)

/-- The chosen proof that the graph of a gadget is valid. -/
abbrev legValid : G.graph.val.Valid := Classical.choose G.graph.property

/-- The number of weights on the left vertices. -/
abbrev leftMarkCount : ℕ := ∑ v, (G.left v).length

/-- The number of weights on the right vertices. -/
abbrev rightMarkCount : ℕ := ∑ v, (G.right v).length

/-- The vertex of a weight on the left. -/
def leftMarkRow (j : Fin G.leftMarkCount) : Fin G.graph.val.leftVertices := (finSigmaFinEquiv.symm j).1

/-- The vertex of a weight on the right. -/
def rightMarkRow (j : Fin G.rightMarkCount) : Fin G.graph.val.rightVertices := (finSigmaFinEquiv.symm j).1

/-- The weight at a place of a left vertex. -/
def leftMarkAt (p : (v : Fin G.graph.val.leftVertices) × Fin (G.left v).length) :
    Fin P.leftFields.length × Fin T := (G.left p.1).get p.2

/-- The weight at a place of a right vertex. -/
def rightMarkAt (p : (v : Fin G.graph.val.rightVertices) × Fin (G.right v).length) :
    Fin P.rightFields.length × Fin T := (G.right p.1).get p.2

/-- A weight on the left, with its degree. -/
def leftMark (j : Fin G.leftMarkCount) : Fin P.leftFields.length × Fin T :=
  G.leftMarkAt (finSigmaFinEquiv.symm j)

/-- A weight on the right, with its degree. -/
def rightMark (j : Fin G.rightMarkCount) : Fin P.rightFields.length × Fin T :=
  G.rightMarkAt (finSigmaFinEquiv.symm j)

theorem sum_leftMark {M : Type*} [AddCommMonoid M] (g : Fin P.leftFields.length × Fin T → M)
    (v : Fin G.graph.val.leftVertices) :
    (∑ j, if G.leftMarkRow j = v then g (G.leftMark j) else 0) = ((G.left v).map g).sum := by
  rw [← Equiv.sum_comp finSigmaFinEquiv]
  simp only [leftMarkRow, leftMark, Equiv.symm_apply_apply]
  rw [Fintype.sum_sigma, Finset.sum_eq_single v]
  · simp only [ite_true]
    exact sum_list_get (G.left v) g
  · intro b _ hb
    simp [hb]
  · intro h
    exact absurd (Finset.mem_univ v) h

theorem sum_rightMark {M : Type*} [AddCommMonoid M] (g : Fin P.rightFields.length × Fin T → M)
    (v : Fin G.graph.val.rightVertices) :
    (∑ j, if G.rightMarkRow j = v then g (G.rightMark j) else 0) = ((G.right v).map g).sum := by
  rw [← Equiv.sum_comp finSigmaFinEquiv]
  simp only [rightMarkRow, rightMark, Equiv.symm_apply_apply]
  rw [Fintype.sum_sigma, Finset.sum_eq_single v]
  · simp only [ite_true]
    exact sum_list_get (G.right v) g
  · intro b _ hb
    simp [hb]
  · intro h
    exact absurd (Finset.mem_univ v) h

theorem prod_leftMark {M : Type*} [CommMonoid M]
    (g : Fin G.graph.val.leftVertices → Fin P.leftFields.length × Fin T → M) :
    (∏ j, g (G.leftMarkRow j) (G.leftMark j)) = ∏ v, ((G.left v).map (g v)).prod := by
  rw [← Equiv.prod_comp finSigmaFinEquiv]
  simp only [leftMarkRow, leftMark, Equiv.symm_apply_apply]
  rw [Fintype.prod_sigma]
  exact Finset.prod_congr rfl fun v _ => prod_list_get (G.left v) (g v)

theorem prod_rightMark {M : Type*} [CommMonoid M]
    (g : Fin G.graph.val.rightVertices → Fin P.rightFields.length × Fin T → M) :
    (∏ j, g (G.rightMarkRow j) (G.rightMark j)) = ∏ v, ((G.right v).map (g v)).prod := by
  rw [← Equiv.prod_comp finSigmaFinEquiv]
  simp only [rightMarkRow, rightMark, Equiv.symm_apply_apply]
  rw [Fintype.prod_sigma]
  exact Finset.prod_congr rfl fun v _ => prod_list_get (G.right v) (g v)

/-- The tensors of the diagram of a gadget with a left leg. -/
abbrev LeftNodeOf := LeftLegNode G.graph.val.leftVertices G.graph.val.edges.length G.leftMarkCount

/-- The tensors of the diagram of a gadget with a right leg. -/
abbrev RightNodeOf := RightLegNode G.graph.val.rightVertices G.graph.val.edges.length G.rightMarkCount

/-- The tensors of the diagram of a gadget. -/
abbrev LegNodeOf :=
  LegNode G.graph.val.leftVertices G.graph.val.rightVertices G.graph.val.edges.length G.leftMarkCount
    G.rightMarkCount

/-- The wires between left legs: from the left end of an edge to the edge, and from a left vertex
to each of its weights. -/
def leftLegWire (positive : 0 < T) : Fin G.graph.val.edges.length ⊕ Fin G.leftMarkCount → LegWire T G.LeftNodeOf
  | .inl k => ⟨negOneTag positive, .copy (G.graph.val.leftEnd G.legValid k), .edge k⟩
  | .inr j => ⟨(G.leftMark j).2, .copy (G.leftMarkRow j), .weight j⟩

/-- The wires between right legs: from an edge to its right end, and from a right vertex to each
of its weights. -/
def rightLegWire (positive : 0 < T) : Fin G.graph.val.edges.length ⊕ Fin G.rightMarkCount → LegWire T G.RightNodeOf
  | .inl k => ⟨oneTag positive, .edge k, .copy (G.graph.val.rightEnd G.legValid k)⟩
  | .inr j => ⟨(G.rightMark j).2, .copy (G.rightMarkRow j), .weight j⟩

/-- **The diagram of a gadget**: every edge is replaced by the edge tensor, every vertex by a
copying tensor closed by its weights, and every terminal has one free leg. -/
@[reducible] def legShape (positive : 0 < T) : LegShape P T word where
  leftCopies := G.graph.val.leftVertices
  rightCopies := G.graph.val.rightVertices
  edges := G.graph.val.edges.length
  leftWeightCount := G.leftMarkCount
  rightWeightCount := G.rightMarkCount
  leftWireCount := G.graph.val.edges.length + G.leftMarkCount
  rightWireCount := G.graph.val.edges.length + G.rightMarkCount
  leftWeights := G.leftMark
  rightWeights := G.rightMark
  leftWires e := G.leftLegWire positive (finSumFinEquiv.symm e)
  rightWires e := G.rightLegWire positive (finSumFinEquiv.symm e)
  leftFree i := .copy (portLeft (G.ports i.1) ((G.typed i.1).trans i.2))
  rightFree i := .copy (portRight (G.ports i.1) ((G.typed i.1).trans i.2))

variable (positive : 0 < T)

theorem sum_leftLegWires {M : Type*} [AddCommMonoid M] (f : LegWire T G.LeftNodeOf → M) :
    (∑ e, f ((G.legShape positive).leftWires e)) =
      (∑ k, f (G.leftLegWire positive (.inl k))) + ∑ j, f (G.leftLegWire positive (.inr j)) := by
  refine (Equiv.sum_comp finSumFinEquiv (fun e => f ((G.legShape positive).leftWires e))).symm.trans ?_
  simp only [Equiv.symm_apply_apply, Fintype.sum_sum_type]

theorem sum_rightLegWires {M : Type*} [AddCommMonoid M] (f : LegWire T G.RightNodeOf → M) :
    (∑ e, f ((G.legShape positive).rightWires e)) =
      (∑ k, f (G.rightLegWire positive (.inl k))) + ∑ j, f (G.rightLegWire positive (.inr j)) := by
  refine (Equiv.sum_comp finSumFinEquiv (fun e => f ((G.legShape positive).rightWires e))).symm.trans ?_
  simp only [Equiv.symm_apply_apply, Fintype.sum_sum_type]

theorem prod_leftLegWires {M : Type*} [CommMonoid M] (f : LegWire T G.LeftNodeOf → M) :
    (∏ e, f ((G.legShape positive).leftWires e)) =
      (∏ k, f (G.leftLegWire positive (.inl k))) * ∏ j, f (G.leftLegWire positive (.inr j)) := by
  refine (Equiv.prod_comp finSumFinEquiv (fun e => f ((G.legShape positive).leftWires e))).symm.trans ?_
  simp only [Equiv.symm_apply_apply, Fintype.prod_sum_type]

theorem prod_rightLegWires {M : Type*} [CommMonoid M] (f : LegWire T G.RightNodeOf → M) :
    (∏ e, f ((G.legShape positive).rightWires e)) =
      (∏ k, f (G.rightLegWire positive (.inl k))) * ∏ j, f (G.rightLegWire positive (.inr j)) := by
  refine (Equiv.prod_comp finSumFinEquiv (fun e => f ((G.legShape positive).rightWires e))).symm.trans ?_
  simp only [Equiv.symm_apply_apply, Fintype.prod_sum_type]

theorem leftDegree_cast (v : Fin G.graph.val.leftVertices) :
    (∑ k, if G.graph.val.leftEnd G.legValid k = v then (1 : ZMod T) else 0) = (G.graph.val.leftDegree v : ZMod T) := by
  rw [Finset.sum_boole]
  congr 2

theorem rightDegree_cast (v : Fin G.graph.val.rightVertices) :
    (∑ k, if G.graph.val.rightEnd G.legValid k = v then (1 : ZMod T) else 0) =
      (G.graph.val.rightDegree v : ZMod T) := by
  rw [Finset.sum_boole]
  congr 2

theorem legShape_legal_leftCopy (v : Fin G.graph.val.leftVertices) :
    (G.legShape positive).Legal (G.terminalTag positive) (.leftCopy v) := by
  change (((G.legShape positive).legs (G.terminalTag positive) (.leftCopy v)).map Prod.snd).sum = 0
  rw [LegShape.legs_sum,
    G.sum_leftLegWires positive (fun w => if w.src.toNode = .leftCopy v then ((w.degree : ℕ) : ZMod T) else 0),
    G.sum_leftLegWires positive (fun w => if w.dst.toNode = .leftCopy v then -((w.degree : ℕ) : ZMod T) else 0),
    G.sum_rightLegWires positive (fun w => if w.src.toNode = .leftCopy v then ((w.degree : ℕ) : ZMod T) else 0),
    G.sum_rightLegWires positive (fun w => if w.dst.toNode = .leftCopy v then -((w.degree : ℕ) : ZMod T) else 0)]
  simp only [leftLegWire, rightLegWire, LeftLegNode.toNode, RightLegNode.toNode, reduceCtorEq,
    LegNode.leftCopy.injEq, ite_false, Finset.sum_const_zero, add_zero, negOneTag_cast]
  have first : (∑ k, if G.graph.val.leftEnd G.legValid k = v then (-1 : ZMod T) else 0) =
      -(G.graph.val.leftDegree v : ZMod T) := by
    rw [← G.leftDegree_cast v, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> simp
  have second : (∑ j, if G.leftMarkRow j = v then (((G.leftMark j).2 : ℕ) : ZMod T) else 0) =
      ((((G.left v).map fun e => e.2.val).sum : ℕ) : ZMod T) := by
    rw [G.sum_leftMark (fun m => ((m.2 : ℕ) : ZMod T)) v, Nat.cast_list_sum, List.map_map]
    rfl
  rw [first, second]
  by_cases hv : Sum.inl v ∈ Set.range G.ports
  · obtain ⟨i0, hi0⟩ := hv
    have side : word i0 = false := by
      rw [← G.typed i0, hi0]
      rfl
    have third : (∑ i : {i : Fin n // word i = false},
        if portLeft (G.ports i.1) ((G.typed i.1).trans i.2) = v then
          ((G.terminalTag positive i.1 : ℕ) : ZMod T) else 0) =
        (G.graph.val.leftDegree v : ZMod T) - ((((G.left v).map fun e => e.2.val).sum : ℕ) : ZMod T) := by
      rw [Finset.sum_eq_single ⟨i0, side⟩]
      · rw [ite_eq_left (portLeft_eq hi0 _)]
        have tagv : (G.terminalTag positive i0).val =
            (G.graph.val.leftDegree v + T - ((G.left v).map fun e => e.2.val).sum % T) % T := by
          simp only [terminalTag, hi0]
          rfl
        rw [tagv]
        exact tag_cast _ _ positive T dvd_rfl
      · intro j _ hj
        refine ite_eq_right fun hfree => hj (Subtype.ext (G.ports.injective ?_))
        rw [hi0, ← hfree, inl_portLeft]
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [third]
    ring
  · have third : (∑ i : {i : Fin n // word i = false},
        if portLeft (G.ports i.1) ((G.typed i.1).trans i.2) = v then
          ((G.terminalTag positive i.1 : ℕ) : ZMod T) else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => ite_eq_right fun hfree => hv ⟨i.1, by rw [← hfree, inl_portLeft]⟩
    rw [third, (ZMod.natCast_eq_natCast_iff _ _ _).mpr (G.leftClosed v hv)]
    ring

theorem legShape_legal_rightCopy (v : Fin G.graph.val.rightVertices) :
    (G.legShape positive).Legal (G.terminalTag positive) (.rightCopy v) := by
  change (((G.legShape positive).legs (G.terminalTag positive) (.rightCopy v)).map Prod.snd).sum = 0
  rw [LegShape.legs_sum,
    G.sum_leftLegWires positive (fun w => if w.src.toNode = .rightCopy v then ((w.degree : ℕ) : ZMod T) else 0),
    G.sum_leftLegWires positive (fun w => if w.dst.toNode = .rightCopy v then -((w.degree : ℕ) : ZMod T) else 0),
    G.sum_rightLegWires positive (fun w => if w.src.toNode = .rightCopy v then ((w.degree : ℕ) : ZMod T) else 0),
    G.sum_rightLegWires positive (fun w => if w.dst.toNode = .rightCopy v then -((w.degree : ℕ) : ZMod T) else 0)]
  simp only [leftLegWire, rightLegWire, LeftLegNode.toNode, RightLegNode.toNode, reduceCtorEq,
    LegNode.rightCopy.injEq, ite_false, Finset.sum_const_zero, add_zero, zero_add, oneTag_cast]
  have first : (∑ k, if G.graph.val.rightEnd G.legValid k = v then (-1 : ZMod T) else 0) =
      -(G.graph.val.rightDegree v : ZMod T) := by
    rw [← G.rightDegree_cast v, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> simp
  have second : (∑ j, if G.rightMarkRow j = v then (((G.rightMark j).2 : ℕ) : ZMod T) else 0) =
      ((((G.right v).map fun e => e.2.val).sum : ℕ) : ZMod T) := by
    rw [G.sum_rightMark (fun m => ((m.2 : ℕ) : ZMod T)) v, Nat.cast_list_sum, List.map_map]
    rfl
  rw [first, second]
  by_cases hv : Sum.inr v ∈ Set.range G.ports
  · obtain ⟨i0, hi0⟩ := hv
    have side : word i0 = true := by
      rw [← G.typed i0, hi0]
      rfl
    have third : (∑ i : {i : Fin n // word i = true},
        if portRight (G.ports i.1) ((G.typed i.1).trans i.2) = v then
          ((G.terminalTag positive i.1 : ℕ) : ZMod T) else 0) =
        (G.graph.val.rightDegree v : ZMod T) - ((((G.right v).map fun e => e.2.val).sum : ℕ) : ZMod T) := by
      rw [Finset.sum_eq_single ⟨i0, side⟩]
      · rw [ite_eq_left (portRight_eq hi0 _)]
        have tagv : (G.terminalTag positive i0).val =
            (G.graph.val.rightDegree v + T - ((G.right v).map fun e => e.2.val).sum % T) % T := by
          simp only [terminalTag, hi0]
          rfl
        rw [tagv]
        exact tag_cast _ _ positive T dvd_rfl
      · intro j _ hj
        refine ite_eq_right fun hfree => hj (Subtype.ext (G.ports.injective ?_))
        rw [hi0, ← hfree, inr_portRight]
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [third]
    ring
  · have third : (∑ i : {i : Fin n // word i = true},
        if portRight (G.ports i.1) ((G.typed i.1).trans i.2) = v then
          ((G.terminalTag positive i.1 : ℕ) : ZMod T) else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => ite_eq_right fun hfree => hv ⟨i.1, by rw [← hfree, inr_portRight]⟩
    rw [third, (ZMod.natCast_eq_natCast_iff _ _ _).mpr (G.rightClosed v hv)]
    ring

theorem legShape_filter_leftWires (p : G.LeftNodeOf → Prop) [DecidablePred p] (which : Bool)
    (x : Fin G.graph.val.edges.length ⊕ Fin G.leftMarkCount)
    (only : ∀ y, p (if which then (G.leftLegWire positive y).dst else (G.leftLegWire positive y).src) ↔ y = x) :
    (Finset.univ.filter fun e => p (if which then ((G.legShape positive).leftWires e).dst
      else ((G.legShape positive).leftWires e).src)) = {finSumFinEquiv x} := by
  ext e
  obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Equiv.symm_apply_apply,
    EmbeddingLike.apply_eq_iff_eq]
  exact only y

theorem legShape_filter_rightWires (p : G.RightNodeOf → Prop) [DecidablePred p] (which : Bool)
    (x : Fin G.graph.val.edges.length ⊕ Fin G.rightMarkCount)
    (only : ∀ y, p (if which then (G.rightLegWire positive y).dst else (G.rightLegWire positive y).src) ↔ y = x) :
    (Finset.univ.filter fun e => p (if which then ((G.legShape positive).rightWires e).dst
      else ((G.legShape positive).rightWires e).src)) = {finSumFinEquiv x} := by
  ext e
  obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Equiv.symm_apply_apply,
    EmbeddingLike.apply_eq_iff_eq]
  exact only y

theorem legShape_legal_edge (k : Fin G.graph.val.edges.length) :
    (G.legShape positive).Legal (G.terminalTag positive) (.edge k) := by
  have f1 : (Finset.univ.filter fun e => ((G.legShape positive).leftWires e).src.toNode =
      (LegNode.edge k : G.LegNodeOf)) = ∅ := by
    refine Finset.filter_eq_empty_iff.mpr fun e _ => ?_
    rcases h : finSumFinEquiv.symm e with k' | j <;> simp [h, leftLegWire, LeftLegNode.toNode]
  have f2 : (Finset.univ.filter fun e => ((G.legShape positive).leftWires e).dst.toNode =
      (LegNode.edge k : G.LegNodeOf)) = {finSumFinEquiv (.inl k)} :=
    G.legShape_filter_leftWires positive (fun u => u.toNode = (LegNode.edge k : G.LegNodeOf)) true (.inl k)
      (by rintro (k' | j) <;> simp [leftLegWire, LeftLegNode.toNode])
  have f3 : (Finset.univ.filter fun e => ((G.legShape positive).rightWires e).src.toNode =
      (LegNode.edge k : G.LegNodeOf)) = {finSumFinEquiv (.inl k)} :=
    G.legShape_filter_rightWires positive (fun u => u.toNode = (LegNode.edge k : G.LegNodeOf)) false (.inl k)
      (by rintro (k' | j) <;> simp [rightLegWire, RightLegNode.toNode])
  have f4 : (Finset.univ.filter fun e => ((G.legShape positive).rightWires e).dst.toNode =
      (LegNode.edge k : G.LegNodeOf)) = ∅ := by
    refine Finset.filter_eq_empty_iff.mpr fun e _ => ?_
    rcases h : finSumFinEquiv.symm e with k' | j <;> simp [h, rightLegWire, RightLegNode.toNode]
  have f5 : (Finset.univ.filter fun i => ((G.legShape positive).leftFree i).toNode =
      (LegNode.edge k : G.LegNodeOf)) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun i _ => by simp [LeftLegNode.toNode]
  have f6 : (Finset.univ.filter fun i => ((G.legShape positive).rightFree i).toNode =
      (LegNode.edge k : G.LegNodeOf)) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun i _ => by simp [RightLegNode.toNode]
  change (G.legShape positive).legs (G.terminalTag positive) (.edge k) = _
  unfold LegShape.legs
  rw [f1, f2, f3, f4, f5, f6]
  simp only [Finset.singleton_val, Multiset.map_singleton, Finset.empty_val, Multiset.map_zero, add_zero,
    zero_add, Equiv.symm_apply_apply, leftLegWire, rightLegWire, oneTag_cast, negOneTag_cast, neg_neg]
  rfl

theorem legShape_legal_leftWeight (j : Fin G.leftMarkCount) :
    (G.legShape positive).Legal (G.terminalTag positive) (.leftWeight j) := by
  have f1 : (Finset.univ.filter fun e => ((G.legShape positive).leftWires e).src.toNode =
      (LegNode.leftWeight j : G.LegNodeOf)) = ∅ := by
    refine Finset.filter_eq_empty_iff.mpr fun e _ => ?_
    rcases h : finSumFinEquiv.symm e with k' | j' <;> simp [h, leftLegWire, LeftLegNode.toNode]
  have f2 : (Finset.univ.filter fun e => ((G.legShape positive).leftWires e).dst.toNode =
      (LegNode.leftWeight j : G.LegNodeOf)) = {finSumFinEquiv (.inr j)} :=
    G.legShape_filter_leftWires positive (fun u => u.toNode = (LegNode.leftWeight j : G.LegNodeOf)) true (.inr j)
      (by rintro (k' | j') <;> simp [leftLegWire, LeftLegNode.toNode])
  have f3 : (Finset.univ.filter fun e => ((G.legShape positive).rightWires e).src.toNode =
      (LegNode.leftWeight j : G.LegNodeOf)) = ∅ := by
    refine Finset.filter_eq_empty_iff.mpr fun e _ => ?_
    rcases h : finSumFinEquiv.symm e with k' | j' <;> simp [h, rightLegWire, RightLegNode.toNode]
  have f4 : (Finset.univ.filter fun e => ((G.legShape positive).rightWires e).dst.toNode =
      (LegNode.leftWeight j : G.LegNodeOf)) = ∅ := by
    refine Finset.filter_eq_empty_iff.mpr fun e _ => ?_
    rcases h : finSumFinEquiv.symm e with k' | j' <;> simp [h, rightLegWire, RightLegNode.toNode]
  have f5 : (Finset.univ.filter fun i => ((G.legShape positive).leftFree i).toNode =
      (LegNode.leftWeight j : G.LegNodeOf)) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun i _ => by simp [LeftLegNode.toNode]
  have f6 : (Finset.univ.filter fun i => ((G.legShape positive).rightFree i).toNode =
      (LegNode.leftWeight j : G.LegNodeOf)) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun i _ => by simp [RightLegNode.toNode]
  change (G.legShape positive).legs (G.terminalTag positive) (.leftWeight j) = _
  unfold LegShape.legs
  rw [f1, f2, f3, f4, f5, f6]
  simp only [Finset.singleton_val, Multiset.map_singleton, Finset.empty_val, Multiset.map_zero, add_zero,
    zero_add, Equiv.symm_apply_apply, leftLegWire]

theorem legShape_legal_rightWeight (j : Fin G.rightMarkCount) :
    (G.legShape positive).Legal (G.terminalTag positive) (.rightWeight j) := by
  have f1 : (Finset.univ.filter fun e => ((G.legShape positive).leftWires e).src.toNode =
      (LegNode.rightWeight j : G.LegNodeOf)) = ∅ := by
    refine Finset.filter_eq_empty_iff.mpr fun e _ => ?_
    rcases h : finSumFinEquiv.symm e with k' | j' <;> simp [h, leftLegWire, LeftLegNode.toNode]
  have f2 : (Finset.univ.filter fun e => ((G.legShape positive).leftWires e).dst.toNode =
      (LegNode.rightWeight j : G.LegNodeOf)) = ∅ := by
    refine Finset.filter_eq_empty_iff.mpr fun e _ => ?_
    rcases h : finSumFinEquiv.symm e with k' | j' <;> simp [h, leftLegWire, LeftLegNode.toNode]
  have f3 : (Finset.univ.filter fun e => ((G.legShape positive).rightWires e).src.toNode =
      (LegNode.rightWeight j : G.LegNodeOf)) = ∅ := by
    refine Finset.filter_eq_empty_iff.mpr fun e _ => ?_
    rcases h : finSumFinEquiv.symm e with k' | j' <;> simp [h, rightLegWire, RightLegNode.toNode]
  have f4 : (Finset.univ.filter fun e => ((G.legShape positive).rightWires e).dst.toNode =
      (LegNode.rightWeight j : G.LegNodeOf)) = {finSumFinEquiv (.inr j)} :=
    G.legShape_filter_rightWires positive (fun u => u.toNode = (LegNode.rightWeight j : G.LegNodeOf)) true (.inr j)
      (by rintro (k' | j') <;> simp [rightLegWire, RightLegNode.toNode])
  have f5 : (Finset.univ.filter fun i => ((G.legShape positive).leftFree i).toNode =
      (LegNode.rightWeight j : G.LegNodeOf)) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun i _ => by simp [LeftLegNode.toNode]
  have f6 : (Finset.univ.filter fun i => ((G.legShape positive).rightFree i).toNode =
      (LegNode.rightWeight j : G.LegNodeOf)) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun i _ => by simp [RightLegNode.toNode]
  change (G.legShape positive).legs (G.terminalTag positive) (.rightWeight j) = _
  unfold LegShape.legs
  rw [f1, f2, f3, f4, f5, f6]
  simp only [Finset.singleton_val, Multiset.map_singleton, Finset.empty_val, Multiset.map_zero, add_zero,
    zero_add, Equiv.symm_apply_apply, rightLegWire]

theorem legShape_legal (v : G.LegNodeOf) : (G.legShape positive).Legal (G.terminalTag positive) v := by
  rcases v with v | v | k | j | j
  · exact G.legShape_legal_leftCopy positive v
  · exact G.legShape_legal_rightCopy positive v
  · exact G.legShape_legal_edge positive k
  · exact G.legShape_legal_leftWeight positive j
  · exact G.legShape_legal_rightWeight positive j

/-! ### The drawing -/

/-- The weights of the two sides. -/
abbrev LegMarkIndex := Fin G.leftMarkCount ⊕ Fin G.rightMarkCount

/-- The vertex from which a weight hangs, in the subdivided graph. -/
def legMarkRoot : G.LegMarkIndex →
    (Fin G.graph.val.leftVertices ⊕ Fin G.graph.val.rightVertices) ⊕ Fin G.graph.val.edges.length :=
  Sum.elim (fun j => .inl (.inl (G.leftMarkRow j))) (fun j => .inl (.inr (G.rightMarkRow j)))

/-- The tensors of the diagram, as the vertices of the drawn graph. -/
def legNodeEquiv :
    ((Fin G.graph.val.leftVertices ⊕ Fin G.graph.val.rightVertices) ⊕ Fin G.graph.val.edges.length) ⊕
      ((_ : G.LegMarkIndex) × Unit) ≃ G.LegNodeOf where
  toFun
    | .inl (.inl (.inl v)) => .leftCopy v
    | .inl (.inl (.inr v)) => .rightCopy v
    | .inl (.inr k) => .edge k
    | .inr ⟨.inl j, _⟩ => .leftWeight j
    | .inr ⟨.inr j, _⟩ => .rightWeight j
  invFun
    | .leftCopy v => .inl (.inl (.inl v))
    | .rightCopy v => .inl (.inl (.inr v))
    | .edge k => .inl (.inr k)
    | .leftWeight j => .inr ⟨.inl j, ()⟩
    | .rightWeight j => .inr ⟨.inr j, ()⟩
  left_inv := by rintro (((v | v) | k) | ⟨j | j, _⟩) <;> rfl
  right_inv := by rintro (v | v | k | j | j) <;> rfl

/-- The wires of the diagram, as the edges of the drawn graph. -/
def legEdgeEquiv :
    (Fin G.graph.val.edges.length × Bool) ⊕ ((_ : G.LegMarkIndex) × Unit) ≃
      (Fin G.graph.val.edges.length ⊕ Fin G.leftMarkCount) ⊕ (Fin G.graph.val.edges.length ⊕ Fin G.rightMarkCount) where
  toFun
    | .inl (k, false) => .inl (.inl k)
    | .inl (k, true) => .inr (.inl k)
    | .inr ⟨.inl j, _⟩ => .inl (.inr j)
    | .inr ⟨.inr j, _⟩ => .inr (.inr j)
  invFun
    | .inl (.inl k) => .inl (k, false)
    | .inr (.inl k) => .inl (k, true)
    | .inl (.inr j) => .inr ⟨.inl j, ()⟩
    | .inr (.inr j) => .inr ⟨.inr j, ()⟩
  left_inv := by rintro (⟨k, _ | _⟩ | ⟨j | j, _⟩) <;> rfl
  right_inv := by rintro ((k | j) | (k | j)) <;> rfl

theorem legShape_freeNode (i : Fin n) :
    (G.legShape positive).freeNode i = G.legNodeEquiv (.inl (.inl (G.ports i))) := by
  unfold LegShape.freeNode
  have typed := G.typed i
  rcases hp : G.ports i with v | v
  · have side : word i = false := by rw [← typed, hp]; rfl
    rw [dite_eq_left side]
    change LegNode.leftCopy (portLeft (G.ports i) _) = LegNode.leftCopy v
    rw [portLeft_eq hp]
  · have side : word i = true := by rw [← typed, hp]; rfl
    rw [dite_eq_right (by simp [side])]
    change LegNode.rightCopy (portRight (G.ports i) _) = LegNode.rightCopy v
    rw [portRight_eq hp]

theorem legShape_plane :
    Nonempty (OrderedPortDrawing (G.legShape positive).graph (G.legShape positive).ports) := by
  obtain ⟨d, nonnegative, curves, axis, order⟩ := G.ordered
  let D0 : OrderedPortDrawing (toPlanarHomGraph (G.graph.val.toGraph G.legValid)) G.ports :=
    ⟨d, nonnegative, curves, axis, order⟩
  obtain ⟨D2⟩ := D0.subdivideAll.nonempty_attachFamily (Sites := G.LegMarkIndex) (W := fun _ => Unit)
    (F := fun _ => Unit) G.legMarkRoot (fun _ => pendantGraph) (fun _ => ⟨pendantDrawing⟩)
  let eq : IncidenceEquiv
      (((toPlanarHomGraph (G.graph.val.toGraph G.legValid)).subdivide.attachFamily G.legMarkRoot
        (fun _ => pendantGraph)).addStubs
        (OrderedPortDrawing.renamedPorts (G.ports.trans ⟨Sum.inl, Sum.inl_injective⟩) Sum.inl Sum.inl_injective))
      (G.legShape positive).graph :=
    { vertex := Equiv.sumCongr (Equiv.refl _) G.legNodeEquiv
      edge := Equiv.sumCongr (G.legEdgeEquiv.trans (Equiv.sumCongr finSumFinEquiv finSumFinEquiv)) (Equiv.refl _)
      src_eq := by
        rintro ((⟨k, _ | _⟩ | ⟨j | j, _⟩) | i)
        · simp only [LegShape.graph, legEdgeEquiv, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
            Equiv.trans_apply, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, Equiv.symm_apply_apply]
          rfl
        · simp only [LegShape.graph, legEdgeEquiv, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
            Equiv.trans_apply, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, Equiv.symm_apply_apply]
          rfl
        · simp only [LegShape.graph, legEdgeEquiv, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
            Equiv.trans_apply, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, Equiv.symm_apply_apply]
          rfl
        · simp only [LegShape.graph, legEdgeEquiv, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
            Equiv.trans_apply, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, Equiv.symm_apply_apply]
          rfl
        · exact congrArg Sum.inr (G.legShape_freeNode positive i)
      dst_eq := by
        rintro ((⟨k, _ | _⟩ | ⟨j | j, _⟩) | i)
        · simp only [LegShape.graph, legEdgeEquiv, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
            Equiv.trans_apply, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, Equiv.symm_apply_apply]
          rfl
        · simp only [LegShape.graph, legEdgeEquiv, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
            Equiv.trans_apply, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, Equiv.symm_apply_apply]
          rfl
        · simp only [LegShape.graph, legEdgeEquiv, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
            Equiv.trans_apply, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, Equiv.symm_apply_apply]
          rfl
        · simp only [LegShape.graph, legEdgeEquiv, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
            Equiv.trans_apply, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, Equiv.symm_apply_apply]
          rfl
        · rfl }
  exact ⟨D2.addStubs.transport eq⟩

/-! ### The value -/

theorem sum_pair_bracket (a : Fin l) (b : Fin r) :
    (∑ p : Fin l × Fin r, P.block p.1 p.2 * (if a = p.1 then 1 else 0) * (if p.2 = b then 1 else 0)) =
      P.block a b := by
  rw [Fintype.sum_prod_type]
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq']

theorem sum_three {K α β γ : Type*} [CommSemiring K] [Fintype α] [Fintype β] [Fintype γ] (c : K)
    (A : α → K) (B : β → K) (C : γ → K) :
    (∑ a, ∑ b, ∑ g, c * A a * B b * C g) = (∑ a, A a) * (∑ b, B b) * (∑ g, C g) * c := by
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  ring

theorem legShape_summand (σ : (G.legShape positive).State) (colour : Fin n → Fin l ⊕ Fin r) :
    (G.legShape positive).amplitude σ *
      (∏ e, if (G.legShape positive).readLeft σ ((G.legShape positive).leftWires e).src =
        (G.legShape positive).readLeft σ ((G.legShape positive).leftWires e).dst then (1 : P.field.K) else 0) *
      (∏ e, if (G.legShape positive).readRight σ ((G.legShape positive).rightWires e).src =
        (G.legShape positive).readRight σ ((G.legShape positive).rightWires e).dst then (1 : P.field.K) else 0) *
      (∏ i : {i : Fin n // word i = false},
        if colour i.1 = .inl ((G.legShape positive).readLeft σ ((G.legShape positive).leftFree i)) then 1 else 0) *
      (∏ i : {i : Fin n // word i = true},
        if colour i.1 = .inr ((G.legShape positive).readRight σ ((G.legShape positive).rightFree i)) then 1 else 0) =
    (∏ i, if colour i = ResidueBoundaryGadget.vertexColour σ.1 σ.2.1 (G.ports i) then 1 else 0) *
      (∏ k, (P.block (σ.2.2.1 k).1 (σ.2.2.1 k).2 *
        (if σ.1 (G.graph.val.leftEnd G.legValid k) = (σ.2.2.1 k).1 then 1 else 0) *
        (if (σ.2.2.1 k).2 = σ.2.1 (G.graph.val.rightEnd G.legValid k) then 1 else 0))) *
      (∏ j, (P.leftFields.get (G.leftMark j).1 (σ.2.2.2.1 j) *
        (if σ.1 (G.leftMarkRow j) = σ.2.2.2.1 j then 1 else 0))) *
      (∏ j, (P.rightFields.get (G.rightMark j).1 (σ.2.2.2.2 j) *
        (if σ.2.1 (G.rightMarkRow j) = σ.2.2.2.2 j then 1 else 0))) := by
  have lefts : (∏ e, if (G.legShape positive).readLeft σ ((G.legShape positive).leftWires e).src =
        (G.legShape positive).readLeft σ ((G.legShape positive).leftWires e).dst then (1 : P.field.K) else 0) =
      (∏ k, if σ.1 (G.graph.val.leftEnd G.legValid k) = (σ.2.2.1 k).1 then 1 else 0) *
        ∏ j, if σ.1 (G.leftMarkRow j) = σ.2.2.2.1 j then 1 else 0 :=
    (G.prod_leftLegWires positive (fun w => if (G.legShape positive).readLeft σ w.src =
      (G.legShape positive).readLeft σ w.dst then (1 : P.field.K) else 0)).trans rfl
  have rights : (∏ e, if (G.legShape positive).readRight σ ((G.legShape positive).rightWires e).src =
        (G.legShape positive).readRight σ ((G.legShape positive).rightWires e).dst then (1 : P.field.K) else 0) =
      (∏ k, if (σ.2.2.1 k).2 = σ.2.1 (G.graph.val.rightEnd G.legValid k) then 1 else 0) *
        ∏ j, if σ.2.1 (G.rightMarkRow j) = σ.2.2.2.2 j then 1 else 0 :=
    (G.prod_rightLegWires positive (fun w => if (G.legShape positive).readRight σ w.src =
      (G.legShape positive).readRight σ w.dst then (1 : P.field.K) else 0)).trans rfl
  have frees := prod_word_split word
    (fun i => if colour i = ResidueBoundaryGadget.vertexColour σ.1 σ.2.1 (G.ports i) then (1 : P.field.K) else 0)
  have freeL (i : {i : Fin n // word i = false}) :
      (Sum.inl ((G.legShape positive).readLeft σ ((G.legShape positive).leftFree i)) : Fin l ⊕ Fin r) =
        ResidueBoundaryGadget.vertexColour σ.1 σ.2.1 (G.ports i.1) :=
    (vertexColour_portLeft σ.1 σ.2.1 (G.ports i.1) ((G.typed i.1).trans i.2)).symm
  have freeR (i : {i : Fin n // word i = true}) :
      (Sum.inr ((G.legShape positive).readRight σ ((G.legShape positive).rightFree i)) : Fin l ⊕ Fin r) =
        ResidueBoundaryGadget.vertexColour σ.1 σ.2.1 (G.ports i.1) :=
    (vertexColour_portRight σ.1 σ.2.1 (G.ports i.1) ((G.typed i.1).trans i.2)).symm
  simp only [freeL, freeR]
  rw [lefts, rights, frees]
  simp only [LegShape.amplitude, Finset.prod_mul_distrib]
  ring

/-- **The value of the diagram of a gadget is the value of the gadget.** -/
theorem legShape_value (leftDivides : R.leftOrder ∣ T) (rightDivides : R.rightOrder ∣ T)
    (colour : Fin n → Fin l ⊕ Fin r) :
    (G.legShape positive).value colour = (G.toLocal leftDivides rightDivides).tensor colour := by
  rw [ResidueBoundaryGadget.tensor_eq_brackets]
  unfold LegShape.value
  simp only [G.legShape_summand positive]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun la _ => Finset.sum_congr rfl fun ra _ => ?_
  have edges : (∑ ed : Fin G.graph.val.edges.length → Fin l × Fin r, ∏ k, (P.block (ed k).1 (ed k).2 *
      (if la (G.graph.val.leftEnd G.legValid k) = (ed k).1 then 1 else 0) *
      (if (ed k).2 = ra (G.graph.val.rightEnd G.legValid k) then 1 else 0))) =
      ∏ k, P.block (la (G.graph.val.leftEnd G.legValid k)) (ra (G.graph.val.rightEnd G.legValid k)) :=
    (Fintype.prod_sum (fun k (p : Fin l × Fin r) => P.block p.1 p.2 *
      (if la (G.graph.val.leftEnd G.legValid k) = p.1 then 1 else 0) *
      (if p.2 = ra (G.graph.val.rightEnd G.legValid k) then 1 else 0))).symm.trans
      (Finset.prod_congr rfl fun k _ => sum_pair_bracket _ _)
  have lefts : (∑ lw : Fin G.leftMarkCount → Fin l, ∏ j, (P.leftFields.get (G.leftMark j).1 (lw j) *
      (if la (G.leftMarkRow j) = lw j then 1 else 0))) =
      ∏ v, gradedProductTable P.leftFields ((G.left v).map Prod.fst) (la v) := by
    refine ((Fintype.prod_sum (fun j (x : Fin l) => P.leftFields.get (G.leftMark j).1 x *
      (if la (G.leftMarkRow j) = x then 1 else 0))).symm.trans ?_)
    have each (j : Fin G.leftMarkCount) : (∑ x : Fin l, P.leftFields.get (G.leftMark j).1 x *
        (if la (G.leftMarkRow j) = x then 1 else 0)) = P.leftFields.get (G.leftMark j).1 (la (G.leftMarkRow j)) := by
      simp [Finset.sum_ite_eq]
    simp only [each]
    rw [G.prod_leftMark (fun v m => P.leftFields.get m.1 (la v))]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [gradedProductTable_apply, List.map_map]
    rfl
  have rights : (∑ rw : Fin G.rightMarkCount → Fin r, ∏ j, (P.rightFields.get (G.rightMark j).1 (rw j) *
      (if ra (G.rightMarkRow j) = rw j then 1 else 0))) =
      ∏ v, gradedProductTable P.rightFields ((G.right v).map Prod.fst) (ra v) := by
    refine ((Fintype.prod_sum (fun j (x : Fin r) => P.rightFields.get (G.rightMark j).1 x *
      (if ra (G.rightMarkRow j) = x then 1 else 0))).symm.trans ?_)
    have each (j : Fin G.rightMarkCount) : (∑ x : Fin r, P.rightFields.get (G.rightMark j).1 x *
        (if ra (G.rightMarkRow j) = x then 1 else 0)) = P.rightFields.get (G.rightMark j).1 (ra (G.rightMarkRow j)) := by
      simp [Finset.sum_ite_eq]
    simp only [each]
    rw [G.prod_rightMark (fun v m => P.rightFields.get m.1 (ra v))]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [gradedProductTable_apply, List.map_map]
    rfl
  change _ = (∏ k, P.block (la (G.graph.val.leftEnd G.legValid k)) (ra (G.graph.val.rightEnd G.legValid k))) *
    (∏ v, gradedProductTable P.leftFields ((G.left v).map Prod.fst) (la v)) *
    (∏ v, gradedProductTable P.rightFields ((G.right v).map Prod.fst) (ra v)) *
    ∏ i, if colour i = ResidueBoundaryGadget.vertexColour la ra (G.ports i) then 1 else 0
  rw [← edges, ← lefts, ← rights]
  exact sum_three (∏ i, if colour i = ResidueBoundaryGadget.vertexColour la ra (G.ports i) then (1 : P.field.K) else 0)
    (fun ed : Fin G.graph.val.edges.length → Fin l × Fin r => ∏ k, (P.block (ed k).1 (ed k).2 *
      (if la (G.graph.val.leftEnd G.legValid k) = (ed k).1 then 1 else 0) *
      (if (ed k).2 = ra (G.graph.val.rightEnd G.legValid k) then 1 else 0)))
    (fun lw : Fin G.leftMarkCount → Fin l => ∏ j, (P.leftFields.get (G.leftMark j).1 (lw j) *
      (if la (G.leftMarkRow j) = lw j then 1 else 0)))
    (fun rw : Fin G.rightMarkCount → Fin r => ∏ j, (P.rightFields.get (G.rightMark j).1 (rw j) *
      (if ra (G.rightMarkRow j) = rw j then 1 else 0)))

/-- **The diagram of a gadget.** Its legs have the sides of the terminals and the degrees of their
legs. -/
def legDiagram : LegDiagram R T word (G.terminalTag positive) where
  toLegShape := G.legShape positive
  leftLift _ := G.leftLift _ _ (List.get_mem _ _)
  rightLift _ := G.rightLift _ _ (List.get_mem _ _)
  legal := G.legShape_legal positive
  plane := G.legShape_plane positive

theorem legDiagram_value (leftDivides : R.leftOrder ∣ T) (rightDivides : R.rightOrder ∣ T) :
    (G.legDiagram positive).value = (G.toLocal leftDivides rightDivides).tensor :=
  funext fun colour => G.legShape_value positive leftDivides rightDivides colour

/-- The lines of the values of the ordered gadgets with given legs are lines of values of
diagrams on these legs. -/
theorem raysAt_subset_legDiagram (leftDivides : R.leftOrder ∣ T) (rightDivides : R.rightOrder ∣ T)
    (tags : Fin n → Fin T) :
    raysAt (R := R) (word := word) positive leftDivides rightDivides tags ⊆ LegDiagram.raysAt R T word tags := by
  rintro _ ⟨G, rfl, live, rfl⟩
  refine ⟨G.legDiagram positive, ?_, ?_⟩
  · rw [legDiagram_value G positive leftDivides rightDivides]
    exact live
  · rw [legDiagram_value G positive leftDivides rightDivides]

end CyclicBoundaryGadget

end SymPlGH.TwoSorted
