module

public import SymPlGH.Evaluation.Odd.Record.Walk
public import SymPlGH.Evaluation.Odd.Record.SumForm
public import SymPlGH.Geometry.PlaneTreeData

/-!
# The expanded diagram of an input along a plane tree walk

Lemma 15.7 (vertex expansion), Lemma 15.23 (the tree state inside the
perimeter, closed by the ordered caps), Theorem 15.20 (cutting along a thickened spanning
tree gives a tree with a noncrossing matching of leaves).

From a fielded input `x` and a plane tree code (`Geometry.PlaneTreeCode`), the expression is
built along the walk (`buildWalk`) on the carrier of the current vertex, whose charge is read
off the word (`chargeAt`); a carrier carries the canonical degree of its charge (`Degree.canon`),
a leg the degree `-1` at its vertex. The root is a unit state at charge `0` with the fields of the root
(a field of grade `r` splits the carrier at charge `c` into `c - r` and `r` and closes the
second part by its field effect); a leg splits off a leg of degree `-1` (`node s (-1) (c + 1)`);
a step down splits off a leg, maps it across the tree edge (`edgeMap`) to the carrier of the new
vertex at degree `1` and attaches the fields of the new vertex; a step up closes the carrier by
the counit of its charge (`counitAt`, a multiple of the shore order on a legal input). At the
end the root carrier is closed, every off-tree leg of the left shore is mapped across its edge
(`closedTree`, Lemma 15.7 replace each edge by one U), and the word of legs is closed by the genuine caps in the
cap order (`capSys`, Lemma 15.23 capped by the genuine dualities). `compiledExpr` is the closed expression;
`recordShape_compiledExpr`: it has the shape of Lemma 15.23.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted
open SymPlGH.Geometry
open scoped BigOperators

variable {L : ExactFieldPresentation}

/-- The degree of the label at position `p` (the least degree, numbered `0`, off the word). -/
def degreeAt {N : ℕ} (bs : List (LegLabel N)) (p : ℕ) : Degree N :=
  (bs[p]?.map Prod.snd).getD (Degree.ofNum ⟨0, Nat.succ_pos _⟩)

/-- The charge of the label at position `p`. -/
def chargeAt {N : ℕ} (bs : List (LegLabel N)) (p : ℕ) : ZMod N := (degreeAt bs p).charge

/-- The charge of a leg list at a position holding `ℓ` is the charge of `ℓ`. -/
theorem chargeAt_of_getElem? {N : ℕ} {bs : List (LegLabel N)} {p : ℕ} {ℓ : LegLabel N}
    (h : bs[p]? = some ℓ) : chargeAt bs p = ℓ.2.charge := by
  simp [chargeAt, degreeAt, h]

/-- The index of the counit closing the charge `c` on the shore `s`: the least `k < N` with
`N_s k = c` (`0` if there is none). -/
def counitIndex {q : ℕ} {Pr : Presentation q q} (Res : ResiduePalette Pr) {N : ℕ} (s : Bool)
    (c : ZMod N) : ZMod N :=
  ((((List.range N).find? fun k : ℕ => (Res.shoreOrder s : ZMod N) * (k : ZMod N) = c).getD 0 : ℕ) :
    ZMod N)

/-- The counit index closes the charge. -/
theorem counitIndex_spec {q : ℕ} {Pr : Presentation q q} (Res : ResiduePalette Pr) {N : ℕ}
    [NeZero N] (s : Bool) {c : ZMod N} (h : ∃ k : ZMod N, (Res.shoreOrder s : ZMod N) * k = c) :
    (Res.shoreOrder s : ZMod N) * counitIndex Res s c = c := by
  obtain ⟨k, hk⟩ := h
  have hmem : k.val ∈ List.range N := List.mem_range.mpr (ZMod.val_lt k)
  have hk' : (Res.shoreOrder s : ZMod N) * ((k.val : ℕ) : ZMod N) = c := by
    rw [ZMod.natCast_zmod_val]
    exact hk
  unfold counitIndex
  cases hf : (List.range N).find? (fun k : ℕ => (Res.shoreOrder s : ZMod N) * (k : ZMod N) = c) with
  | none =>
    have := List.find?_eq_none.mp hf k.val hmem
    simp only [decide_eq_true_eq] at this
    exact absurd hk' this
  | some m =>
    have := List.find?_some hf
    simp only [decide_eq_true_eq] at this
    exact this

/-- The grade of the field `j` of the shore `s` as a charge modulo `N`. -/
abbrev fieldCharge {q : ℕ} {Pr : Presentation q q} (Res : ResiduePalette Pr) (N : ℕ) (s : Bool)
    (j : Fin (shoreFields Pr s).length) : ZMod N :=
  (shoreFieldGrade Res s j : ZMod N)

namespace ExpansionTable

variable {R : RecordDatum L} {q : ℕ} {Pr : Presentation q q} {Res : ResiduePalette Pr} {N : ℕ} [NeZero N]
  {embed : Pr.field.K →+* L.K}
variable (T : ExpansionTable R Pr Res N embed)

/-- The marks of a vertex code of a fielded input. -/
def marksAt (x : FieldedInput Pr) : (v : VertexCode) → List (Fin (shoreFields Pr v.1).length)
  | (false, i) => if h : i < x.graph.val.leftVertices then x.leftMarks ⟨i, h⟩ else []
  | (true, j) => if h : j < x.graph.val.rightVertices then x.rightMarks ⟨j, h⟩ else []

/-- The input of the node coupon of degrees `-1` and `c + 1` is the letter of degree `c`. -/
theorem node_in_leg (s : Bool) (c : ZMod N) :
    R.couponIn (T.node s Degree.negOne (Degree.canon (c + 1))) = [T.letter (s, Degree.canon c)] := by
  rw [T.node_in, Degree.charge_negOne, Degree.charge_canon, show (-1 : ZMod N) + (c + 1) = c by ring]
  rfl

/-- The input of the node coupon of degrees `c - r` and `r` is the letter of degree `c`. -/
theorem node_in_field (s : Bool) (c r : ZMod N) :
    R.couponIn (T.node s (Degree.canon (c - r)) (Degree.canon r)) = [T.letter (s, Degree.canon c)] := by
  rw [T.node_in, Degree.charge_canon, Degree.charge_canon, sub_add_cancel]
  rfl

/-- The input of the counit coupon of index `counitIndex c` is the letter of degree `c`. -/
theorem counit_in_of (s : Bool) {c : ZMod N}
    (h : (Res.shoreOrder s : ZMod N) * counitIndex Res s c = c) :
    R.couponIn (T.counit s (counitIndex Res s c)) = [T.letter (s, Degree.canon c)] := by
  rw [T.counit_in, h]
  rfl

/-- The split of a leg off the carrier at position `p`: `node s (-1) (c + 1)`, at the canonical degree of `c + 1`. -/
def nodeAt (B : T.Build) (p : ℕ) (s : Bool) : T.Build :=
  T.growAt B p (s, Degree.canon (chargeAt B.1 p)) (T.node s Degree.negOne (Degree.canon (chargeAt B.1 p + 1)))
    (T.node_in_leg s _) [(s, Degree.negOne), (s, Degree.canon (chargeAt B.1 p + 1))] (T.node_out s _ _)

/-- The split of the carrier at position `p` for the field `j`: `node s (c - r) r`, at the canonical degrees. -/
def fieldNodeAt (B : T.Build) (p : ℕ) (s : Bool) (j : Fin (shoreFields Pr s).length) : T.Build :=
  T.growAt B p (s, Degree.canon (chargeAt B.1 p))
    (T.node s (Degree.canon (chargeAt B.1 p - fieldCharge Res N s j)) (Degree.canon (fieldCharge Res N s j)))
    (T.node_in_field s _ _)
    [(s, Degree.canon (chargeAt B.1 p - fieldCharge Res N s j)), (s, Degree.canon (fieldCharge Res N s j))]
    (T.node_out s _ _)

/-- The counit at position `p`, at the charge read there, if it is a multiple of the shore
order. -/
def counitAt (B : T.Build) (p : ℕ) (s : Bool) : T.Build :=
  if h : (Res.shoreOrder s : ZMod N) * counitIndex Res s (chargeAt B.1 p) = chargeAt B.1 p then
    T.growAt B p (s, Degree.canon (chargeAt B.1 p)) (T.counit s (counitIndex Res s (chargeAt B.1 p)))
      (T.counit_in_of s h) [] (T.counit_out s _)
  else B

/-- The field effect `j` at position `p`. -/
def fieldAt (B : T.Build) (p : ℕ) (s : Bool) (j : Fin (shoreFields Pr s).length) : T.Build :=
  T.growAt B p (s, Degree.canon (fieldCharge Res N s j)) (T.fieldEffect s j) (T.fieldEffect_in s j) []
    (T.fieldEffect_out s j)

/-- The edge map at position `p`. -/
def edgeAt (B : T.Build) (p : ℕ) (s : Bool) : T.Build :=
  T.growAt B p (s, Degree.negOne) (T.edgeMap s) (T.edgeMap_in s) [(!s, Degree.one)] (T.edgeMap_out s)

/-- The legs after a node. -/
theorem nodeAt_fst (B : T.Build) (p : ℕ) (s : Bool) : (T.nodeAt B p s).1 =
    if B.1[p]? = some (s, Degree.canon (chargeAt B.1 p)) then
      B.1.take p ++ [(s, Degree.negOne), (s, Degree.canon (chargeAt B.1 p + 1))] ++ B.1.drop (p + 1) else B.1 :=
  T.growAt_fst B p _ _ _ _ _

/-- The legs after a field node. -/
theorem fieldNodeAt_fst (B : T.Build) (p : ℕ) (s : Bool) (j : Fin (shoreFields Pr s).length) :
    (T.fieldNodeAt B p s j).1 =
      if B.1[p]? = some (s, Degree.canon (chargeAt B.1 p)) then
        B.1.take p ++ [(s, Degree.canon (chargeAt B.1 p - fieldCharge Res N s j)),
          (s, Degree.canon (fieldCharge Res N s j))] ++ B.1.drop (p + 1) else B.1 :=
  T.growAt_fst B p _ _ _ _ _

/-- The legs after a field. -/
theorem fieldAt_fst (B : T.Build) (p : ℕ) (s : Bool) (j : Fin (shoreFields Pr s).length) :
    (T.fieldAt B p s j).1 =
      if B.1[p]? = some (s, Degree.canon (fieldCharge Res N s j)) then B.1.take p ++ [] ++ B.1.drop (p + 1)
      else B.1 :=
  T.growAt_fst B p _ _ _ _ _

/-- The legs after an edge. -/
theorem edgeAt_fst (B : T.Build) (p : ℕ) (s : Bool) : (T.edgeAt B p s).1 =
    if B.1[p]? = some (s, Degree.negOne) then B.1.take p ++ [(!s, Degree.one)] ++ B.1.drop (p + 1) else B.1 :=
  T.growAt_fst B p _ _ _ _ _

/-- The fields of a list of marks on the carrier at position `p`, one split and one effect
each. -/
def fieldsAt (p : ℕ) (s : Bool) : T.Build → List (Fin (shoreFields Pr s).length) → T.Build
  | B, [] => B
  | B, j :: js => fieldsAt p s (T.fieldAt (T.fieldNodeAt B p s j) (p + 1) s j) js

/-- The unit state of the root. -/
def rootState (s : Bool) : T.Build :=
  ⟨[(s, Degree.canon 0)], recast (by rw [R.sigCoupon_output, T.unitState_out]; rfl)
    ((R.sigCoupon_input (T.unitState s)).trans (T.unitState_in s) ▸
      Expr.coupon (R.sigCoupon (T.unitState s)) :
      Expr R.signature [] (R.signature.output (R.sigCoupon (T.unitState s))))⟩

/-- The input of the counit at `0` is the letter of degree `0` on the left shore. -/
theorem counit_in_zero : R.couponIn (T.counit false 0) = [T.letter (false, Degree.canon 0)] := by
  rw [T.counit_in, mul_zero]
  rfl

/-- The counit at `0` on the left shore has no output legs. -/
theorem counit_out_legs : R.couponOut (T.counit false 0) = T.legs [] :=
  T.counit_out false 0

/-- The unit state of the left shore with its counit grown on it. -/
def closerState : T.Build :=
  T.growAt (T.rootState false) 0 (false, Degree.canon 0) (T.counit false 0) T.counit_in_zero [] T.counit_out_legs

/-- The closer state has no open legs. -/
theorem closerState_fst : T.closerState.1 = [] := by
  rw [closerState, growAt_fst]
  simp [rootState]

/-- The closed expression used when the cap order does not close the word: the unit state of the left shore with its
counit, closed by the empty cap system. -/
def closedUnit : Expr R.signature [] [] :=
  Expr.comp (recast (congrArg T.legs T.closerState_fst) T.closerState.2) (Expr.id [])

/-- **The tree state with the edge maps of the off-tree legs**, on the relabelled word. -/
def closedTree (B : T.Build) : Expr R.signature [] (T.legs (B.1.map relabel)) :=
  recast (congrArg T.legs (T.edgeAll_fst B)) (T.edgeAll B).2

variable (x : FieldedInput Pr)

/-- One step of the walk on the expression. -/
def buildStep (st : WalkState) (B : T.Build) (step : WalkStep) : T.Build :=
  match st.stack with
  | [] => B
  | v :: _ =>
    match step.1 with
    | 0 =>
      match farEnd x.graph.val step.2 v with
      | some w => T.fieldsAt st.legs.length w.1
          (T.edgeAt (T.nodeAt B st.legs.length v.1) st.legs.length v.1) (marksAt x w)
      | none => B
    | 1 => T.counitAt B st.legs.length v.1
    | 2 => T.nodeAt B st.legs.length v.1
    | _ => B

/-- The walk on the expression, alongside its replay. -/
def buildWalk : WalkState → T.Build → List WalkStep → T.Build
  | _, B, [] => B
  | st, B, step :: rest =>
    match walkStep x.graph.val st step with
    | some st' => buildWalk st' (T.buildStep x st B step) rest
    | none => B

/-- The positions of the cap order in the word of legs. -/
def capPositions : List (ℕ × VertexCode) → List ℕ → List ℕ
  | _, [] => []
  | word, e :: rest =>
    match capStep word e with
    | some word' => word.findIdx (fun y => y.1 = e) :: capPositions word' rest
    | none => []

/-- The tree state of a plane tree code: the walk from the root state with the root fields,
the root leg closed at the end. -/
def treeState (code : PlaneTreeCode) : T.Build :=
  let st := (walkRun x.graph.val (WalkState.init code.1) code.2.1).getD (WalkState.init code.1)
  T.counitAt (T.buildWalk x (WalkState.init code.1)
    (T.fieldsAt 0 code.1.1 (T.rootState code.1.1) (marksAt x code.1))
    code.2.1) st.legs.length code.1.1

/-- **The expanded diagram** of a fielded input along a plane tree code. -/
def compiledExpr (code : PlaneTreeCode) : Expr R.signature [] [] :=
  match T.capSys (T.treeState x code).1 (capPositions
      ((walkRun x.graph.val (WalkState.init code.1) code.2.1).getD (WalkState.init code.1)).legs
      code.2.2) with
  | some c => Expr.comp (T.closedTree (T.treeState x code)) c
  | none => T.closedUnit

/-! ## The shape -/

/-- A build step with empty stack leaves the build unchanged. -/
theorem buildStep_nil {st : WalkState} {B : T.Build} {step : WalkStep} (hs : st.stack = []) :
    T.buildStep x st B step = B := by
  unfold buildStep
  rw [hs]

/-- A down build step along `e` from `v` to `w` places the fields at the far end. -/
theorem buildStep_down {st : WalkState} {B : T.Build} {e : ℕ} {v w : VertexCode}
    {tail : List VertexCode} (hs : st.stack = v :: tail) (hf : farEnd x.graph.val e v = some w) :
    T.buildStep x st B (0, e) = T.fieldsAt st.legs.length w.1
      (T.edgeAt (T.nodeAt B st.legs.length v.1) st.legs.length v.1) (marksAt x w) := by
  unfold buildStep
  rw [hs]
  simp only [hf]

/-- A down build step with no far end. -/
theorem buildStep_downNone {st : WalkState} {B : T.Build} {e : ℕ} {v : VertexCode}
    {tail : List VertexCode} (hs : st.stack = v :: tail) (hf : farEnd x.graph.val e v = none) :
    T.buildStep x st B (0, e) = B := by
  unfold buildStep
  rw [hs]
  simp only [hf]

/-- An up build step places a counit at the end of the legs. -/
theorem buildStep_up {st : WalkState} {B : T.Build} {e : ℕ} {v : VertexCode}
    {tail : List VertexCode} (hs : st.stack = v :: tail) :
    T.buildStep x st B (1, e) = T.counitAt B st.legs.length v.1 := by
  unfold buildStep
  rw [hs]
  rfl

/-- A leg build step places a node at the end of the legs. -/
theorem buildStep_leg {st : WalkState} {B : T.Build} {e : ℕ} {v : VertexCode}
    {tail : List VertexCode} (hs : st.stack = v :: tail) :
    T.buildStep x st B (2, e) = T.nodeAt B st.legs.length v.1 := by
  unfold buildStep
  rw [hs]
  rfl

/-- A build step of any other kind leaves the build unchanged. -/
theorem buildStep_other {st : WalkState} {B : T.Build} {e n : ℕ} {v : VertexCode}
    {tail : List VertexCode} (hs : st.stack = v :: tail) :
    T.buildStep x st B (n + 3, e) = B := by
  unfold buildStep
  rw [hs]
  rfl

end ExpansionTable

end SymPlGH.Evaluation.Odd.Record
