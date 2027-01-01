module

public import SymPlGH.Evaluation.Odd.Record.Compile
public import SymPlGH.Evaluation.Odd.Record.Tokens

/-!
# The token word of the expanded diagram

See Section 15. The token
word (`Expr.tokens`) of the expanded diagram `compiledExpr` is a list function of the coupon
numbers of the expansion table (`TokenTable`), the graph, the marks and the plane tree code
(`compiledTokens`, `tokens_compiledExpr`): every layer appends the identity on the legs to its
left, the coupon, the identity on the legs to its right and the two products and the
composition. The word of legs is a list of labels `(s, d)` with the degree `d` read as its number
below `2 * degreeBound N + 1`; the letter and coupon numbers, the canonical degree of the charge of a degree and
the degrees after each layer are read from tables indexed by the number of the degree. A layer on the carrier
applies only if the degree read there is the canonical degree of its charge (`canonNum`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted
open SymPlGH.Geometry

section Casts

variable {n : ℕ} {S : CouponSignature n}

/-- Recasting keeps the tokens. -/
theorem tokens_recast {w w' : List (Fin n)} (e : w = w') (t : Expr S [] w) :
    (recast e t).tokens = t.tokens := by
  subst e
  rfl

/-- Recasting the input keeps the tokens. -/
theorem tokens_recastDom {w w' : List (Fin n)} (e : w = w') (c : Expr S w []) :
    (recastDom e c).tokens = c.tokens := by
  subst e
  rfl

/-- Transport along the input word keeps the tokens. -/
theorem tokens_castDom {u u' v : List (Fin n)} (e : u = u') (g : Expr S u v) :
    (e ▸ g : Expr S u' v).tokens = g.tokens := by
  subst e
  rfl

/-- Transport along the output word keeps the tokens. -/
theorem tokens_castCod {u v v' : List (Fin n)} (e : v = v') (g : Expr S u v) :
    (e ▸ g : Expr S u v').tokens = g.tokens := by
  subst e
  rfl

/-- A placed coupon has the single token of its coupon. -/
theorem tokens_couponAt (k : Fin S.coupons) {u : List (Fin n)} (e : S.input k = u) :
    (couponAt k e).tokens = [(0, [k.val])] := by
  unfold couponAt
  rw [tokens_castDom]
  rfl

/-- A placed cap has the single token of its coupon. -/
theorem tokens_capAt (k : Fin S.coupons) (e : S.output k = []) :
    (capAt k e).tokens = [(0, [k.val])] := by
  unfold capAt
  rw [tokens_castCod]
  rfl

end Casts

/-- The numbers of the coupons and letters of an expansion table, indexed by the shore, the
number of a degree and the mark. -/
structure TokenTable where
  legs : Bool → List ℕ
  unitState : Bool → ℕ
  unitLabel : ℕ
  canons : List ℕ
  legNodes : Bool → List ℕ
  fieldNodes : Bool → List (List ℕ)
  field : Bool → List ℕ
  counits : Bool → List ℕ
  closable : Bool → List Bool
  edgeMap : Bool → ℕ
  edgeCap : Bool → ℕ
  closer : ℕ
  legDegree : Bool → ℕ
  oneDegree : Bool → ℕ
  nextDegrees : Bool → List ℕ
  fieldDegrees : Bool → List ℕ
  fieldRests : Bool → List (List ℕ)

namespace TokenTable

variable (tt : TokenTable)

/-- The letter number of the label `(s, d)`. -/
def leg (b : Bool × ℕ) : ℕ := (tt.legs b.1)[b.2]?.getD 0

/-- The number of the canonical degree of the charge of the degree numbered `d`. -/
def canonNum (d : ℕ) : ℕ := tt.canons[d]?.getD 0

/-- The coupon splitting a leg off the carrier of degree `d`. -/
def legNode (s : Bool) (d : ℕ) : ℕ := (tt.legNodes s)[d]?.getD 0

/-- The coupon splitting the carrier of degree `d` for the mark `j`. -/
def fieldNode (s : Bool) (j d : ℕ) : ℕ := ((tt.fieldNodes s)[j]?.getD [])[d]?.getD 0

/-- The field effect of the mark `j`. -/
def fieldEff (s : Bool) (j : ℕ) : ℕ := (tt.field s)[j]?.getD 0

/-- The counit of the carrier of degree `d`. -/
def counit (s : Bool) (d : ℕ) : ℕ := (tt.counits s)[d]?.getD 0

/-- Whether the carrier of degree `d` is closed by a counit. -/
def isClosable (s : Bool) (d : ℕ) : Bool := (tt.closable s)[d]?.getD false

/-- The degree of the carrier after splitting off a leg. -/
def nextDegree (s : Bool) (d : ℕ) : ℕ := (tt.nextDegrees s)[d]?.getD 0

/-- The degree of the mark `j`. -/
def fieldDegree (s : Bool) (j : ℕ) : ℕ := (tt.fieldDegrees s)[j]?.getD 0

/-- The degree of the carrier left after the mark `j`. -/
def fieldRest (s : Bool) (j d : ℕ) : ℕ := ((tt.fieldRests s)[j]?.getD [])[d]?.getD 0

/-- The number of the degree read at a position (`0` off the word). -/
def degreeAt (bs : List (Bool × ℕ)) (p : ℕ) : ℕ := (bs[p]?.map Prod.snd).getD 0

/-- One layer on a word of labels and a token word. -/
def grow (B : List (Bool × ℕ) × List ExprToken) (p : ℕ) (ℓ : Bool × ℕ) (k : ℕ)
    (v : List (Bool × ℕ)) : List (Bool × ℕ) × List ExprToken :=
  if B.1[p]? = some ℓ then
    (B.1.take p ++ v ++ B.1.drop (p + 1),
      B.2 ++ [(1, (B.1.take p).map tt.leg), (0, [k]), (4, []),
        (1, (B.1.drop (p + 1)).map tt.leg), (4, []), (3, [])])
  else B

/-- The split of a leg off the carrier at position `p`, at the canonical degree of its charge. -/
def node (B : List (Bool × ℕ) × List ExprToken) (p : ℕ) (s : Bool) :
    List (Bool × ℕ) × List ExprToken :=
  tt.grow B p (s, tt.canonNum (degreeAt B.1 p)) (tt.legNode s (degreeAt B.1 p))
    [(s, tt.legDegree s), (s, tt.nextDegree s (degreeAt B.1 p))]

/-- The split of the carrier for the mark `j` and its field effect. -/
def fieldStep (B : List (Bool × ℕ) × List ExprToken) (p : ℕ) (s : Bool) (j : ℕ) :
    List (Bool × ℕ) × List ExprToken :=
  tt.grow (tt.grow B p (s, tt.canonNum (degreeAt B.1 p)) (tt.fieldNode s j (degreeAt B.1 p))
      [(s, tt.fieldRest s j (degreeAt B.1 p)), (s, tt.fieldDegree s j)])
    (p + 1) (s, tt.fieldDegree s j) (tt.fieldEff s j) []

/-- The edge map at position `p`. -/
def edge (B : List (Bool × ℕ) × List ExprToken) (p : ℕ) (s : Bool) :
    List (Bool × ℕ) × List ExprToken :=
  tt.grow B p (s, tt.legDegree s) (tt.edgeMap s) [(!s, tt.oneDegree (!s))]

/-- The counit at position `p`, if the charge there is closable. -/
def close (B : List (Bool × ℕ) × List ExprToken) (p : ℕ) (s : Bool) :
    List (Bool × ℕ) × List ExprToken :=
  if tt.isClosable s (degreeAt B.1 p) then
    tt.grow B p (s, tt.canonNum (degreeAt B.1 p)) (tt.counit s (degreeAt B.1 p)) []
  else B

/-- The fields of a list of marks. -/
def fields (p : ℕ) (s : Bool) : List (Bool × ℕ) × List ExprToken → List ℕ →
    List (Bool × ℕ) × List ExprToken
  | B, [] => B
  | B, j :: js => fields p s (tt.fieldStep B p s j) js

/-- One step of the walk. -/
def step (g : GraphCode) (marks : VertexCode → List ℕ) (st : WalkState)
    (B : List (Bool × ℕ) × List ExprToken) (w : WalkStep) : List (Bool × ℕ) × List ExprToken :=
  match st.stack with
  | [] => B
  | v :: _ =>
    match w.1 with
    | 0 =>
      match farEnd g w.2 v with
      | some u => tt.fields st.legs.length u.1
          (tt.edge (tt.node B st.legs.length v.1) st.legs.length v.1) (marks u)
      | none => B
    | 1 => tt.close B st.legs.length v.1
    | 2 => tt.node B st.legs.length v.1
    | _ => B

/-- The walk. -/
def walk (g : GraphCode) (marks : VertexCode → List ℕ) :
    WalkState → List (Bool × ℕ) × List ExprToken → List WalkStep → List (Bool × ℕ) × List ExprToken
  | _, B, [] => B
  | st, B, w :: rest =>
    match walkStep g st w with
    | some st' => walk g marks st' (tt.step g marks st B w) rest
    | none => B

/-- The labels of a leg on the shore `s`. -/
def legLabelN (s : Bool) : Bool × ℕ := (s, tt.legDegree s)

/-- The shore at a position (`false` off the word). -/
def shoreAt (bs : List (Bool × ℕ)) (i : ℕ) : Bool := (bs[i]?.map Prod.fst).getD false

/-- The label after the edge map of the left shore: `(false, -1)` becomes `(true, 1)`. -/
def relabelN (b : Bool × ℕ) : Bool × ℕ :=
  if b = (false, tt.legDegree false) then (true, tt.oneDegree true) else b

/-- The letter number of a label after the edge maps of the left shore. -/
def capLeg (b : Bool × ℕ) : ℕ := tt.leg (tt.relabelN b)

/-- The tokens of the cap system, when it closes the word: the labels are those before the edge maps, the letters
those after them. -/
def caps : List (Bool × ℕ) → List ℕ → Option (List ExprToken)
  | bs, [] => if bs = [] then some [(1, [])] else none
  | bs, i :: rest =>
    if bs[i]? = some (tt.legLabelN (shoreAt bs i)) ∧
        bs[i + 1]? = some (tt.legLabelN (!shoreAt bs i)) then
      (caps (bs.take i ++ bs.drop (i + 2)) rest).map fun toks =>
        [(1, (bs.take i).map tt.capLeg), (0, [tt.edgeCap (shoreAt bs i)]), (4, []),
          (1, (bs.drop (i + 2)).map tt.capLeg), (4, [])] ++ toks ++ [(3, [])]
    else caps bs rest

/-- **The edge maps of the off-tree legs**: the edge map of the left shore at every position. -/
def edgesAll (B : List (Bool × ℕ) × List ExprToken) : List (Bool × ℕ) × List ExprToken :=
  (List.range B.1.length).foldl (fun B p => tt.edge B p false) B

/-- The tree state of a plane tree code. -/
def tree (g : GraphCode) (marks : VertexCode → List ℕ) (code : PlaneTreeCode) :
    List (Bool × ℕ) × List ExprToken :=
  let st := (walkRun g (WalkState.init code.1) code.2.1).getD (WalkState.init code.1)
  tt.close (tt.walk g marks (WalkState.init code.1)
    (tt.fields 0 code.1.1 ([(code.1.1, tt.unitLabel)], [(0, [tt.unitState code.1.1])]) (marks code.1))
    code.2.1) st.legs.length code.1.1

/-- The tokens of the unit state of the left shore with its counit, closed by the empty cap system. -/
def closedUnitTokens : List ExprToken :=
  [(0, [tt.unitState false]), (1, []), (0, [tt.closer]), (4, []), (1, []), (4, []), (3, []),
    (1, []), (3, [])]

/-- **The token word of the expanded diagram.** -/
def compiledTokens (g : GraphCode) (marks : VertexCode → List ℕ) (code : PlaneTreeCode) :
    List ExprToken :=
  let st := (walkRun g (WalkState.init code.1) code.2.1).getD (WalkState.init code.1)
  match tt.caps (tt.tree g marks code).1 (ExpansionTable.capPositions st.legs code.2.2) with
  | some toks => (tt.edgesAll (tt.tree g marks code)).2 ++ toks ++ [(3, [])]
  | none => tt.closedUnitTokens

end TokenTable

variable {L : ExactFieldPresentation}

/-- The table of a function of the degrees, indexed by their numbers. -/
def degreeTable {α : Type} (N : ℕ) (f : Degree N → α) : List α :=
  List.ofFn fun i : Fin (2 * degreeBound N + 1) => f (Degree.ofNum i)

/-- The degree table at a degree reads the value of `f` at that degree. -/
theorem degreeTable_get {α : Type} {N : ℕ} (f : Degree N → α) (d : Degree N) (dflt : α) :
    (degreeTable N f)[d.val]?.getD dflt = f d := by
  simp only [degreeTable, List.getElem?_ofFn, d.val_lt, dite_true, Option.getD_some]
  exact congrArg f (Degree.ext rfl)

/-- The label of a leg letter with its degree read as its number. -/
def encLabel {N : ℕ} (ℓ : LegLabel N) : Bool × ℕ := (ℓ.1, ℓ.2.val)

/-- The encoding of leg labels is injective. -/
theorem encLabel_injective {N : ℕ} : Function.Injective (encLabel (N := N)) := by
  rintro ⟨s, c⟩ ⟨s', c'⟩ h
  simp only [encLabel, Prod.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  rw [Degree.ext (Fin.ext h : c.num = c'.num)]

namespace ExpansionTable

variable {R : RecordDatum L} {q : ℕ} {Pr : Presentation q q} {Res : ResiduePalette Pr} {N : ℕ} [NeZero N]
  {embed : Pr.field.K →+* L.K}
variable (T : ExpansionTable R Pr Res N embed)

/-- The coupon numbers of an expansion table. -/
def tokenTable : TokenTable where
  legs s := degreeTable N fun d => (T.legLetter s d).val
  unitState s := (T.unitState s).val
  unitLabel := (Degree.canon (0 : ZMod N)).val
  canons := degreeTable N fun d => (Degree.canon d.charge).val
  legNodes s := degreeTable N fun d => (T.node s Degree.negOne (Degree.canon (d.charge + 1))).val
  fieldNodes s := List.ofFn fun j : Fin (shoreFields Pr s).length => degreeTable N fun d =>
    (T.node s (Degree.canon (d.charge - fieldCharge Res N s j)) (Degree.canon (fieldCharge Res N s j))).val
  field s := List.ofFn fun j => (T.fieldEffect s j).val
  counits s := degreeTable N fun d => (T.counit s (counitIndex Res s d.charge)).val
  closable s := degreeTable N fun d =>
    decide ((Res.shoreOrder s : ZMod N) * counitIndex Res s d.charge = d.charge)
  edgeMap s := (T.edgeMap s).val
  edgeCap s := (R.capSig (T.capLetter s)).val
  closer := (T.counit false 0).val
  legDegree _ := (Degree.negOne : Degree N).val
  oneDegree _ := (Degree.one : Degree N).val
  nextDegrees _ := degreeTable N fun d => (Degree.canon (d.charge + 1)).val
  fieldDegrees s := List.ofFn fun j => (Degree.canon (fieldCharge Res N s j)).val
  fieldRests s := List.ofFn fun j : Fin (shoreFields Pr s).length =>
    degreeTable N fun d => (Degree.canon (d.charge - fieldCharge Res N s j)).val

omit [NeZero N] in
/-- The marks of a vertex code as numbers. -/
def marksNat (x : FieldedInput Pr) (v : VertexCode) : List ℕ := (marksAt x v).map Fin.val

/-- The leg table at an encoded label is the letter of the label. -/
theorem leg_enc (ℓ : LegLabel N) : T.tokenTable.leg (encLabel ℓ) = (T.letter ℓ).val :=
  degreeTable_get (fun d => (T.legLetter ℓ.1 d).val) ℓ.2 0

/-- The leg table on encoded labels gives the legs of the labels. -/
theorem map_leg_enc (bs : List (LegLabel N)) :
    (bs.map encLabel).map T.tokenTable.leg = (T.legs bs).map Fin.val := by
  simp [legs, List.map_map, Function.comp_def, leg_enc]

omit [NeZero N] in
/-- The encoded labels have the code of `ℓ` at `p` exactly when the labels have `ℓ` at `p`. -/
theorem getElem?_enc (bs : List (LegLabel N)) (p : ℕ) (ℓ : LegLabel N) :
    (bs.map encLabel)[p]? = some (encLabel ℓ) ↔ bs[p]? = some ℓ := by
  rw [List.getElem?_map]
  constructor
  · intro h
    obtain ⟨ℓ', h1, h2⟩ := Option.map_eq_some_iff.mp h
    rw [h1, encLabel_injective h2]
  · intro h
    rw [h]
    rfl

omit [NeZero N] in
/-- The degree at a position of the encoded labels is the degree of the labels there. -/
theorem degreeAt_enc (bs : List (LegLabel N)) (p : ℕ) :
    TokenTable.degreeAt (bs.map encLabel) p = (degreeAt bs p).val := by
  unfold TokenTable.degreeAt degreeAt
  rw [List.getElem?_map]
  cases bs[p]? <;> simp [encLabel, Degree.val, Degree.ofNum]

/-- The tokens of a growth. -/
theorem tokens_growAt (B : T.Build) (p : ℕ) (ℓ : LegLabel N) (k : Fin R.coupons)
    (hin : R.couponIn k = [T.letter ℓ]) (v : List (LegLabel N)) (hout : R.couponOut k = T.legs v) :
    ((T.growAt B p ℓ k hin v hout).1.map encLabel, (T.growAt B p ℓ k hin v hout).2.tokens) =
      T.tokenTable.grow (B.1.map encLabel, B.2.tokens) p (encLabel ℓ) k.val (v.map encLabel) := by
  unfold growAt TokenTable.grow
  by_cases h : B.1[p]? = some ℓ
  · rw [dite_of_pos h, ite_of_pos ((getElem?_enc B.1 p ℓ).mpr h)]
    refine Prod.ext (by simp [List.map_take, List.map_drop]) ?_
    show (recast _ _).tokens = _
    rw [tokens_recast]
    show (recast _ B.2).tokens ++ (_ ++ _ ++ [(4, [])] ++ _ ++ [(4, [])]) ++ [(3, [])] = _
    rw [tokens_recast]
    show B.2.tokens ++ ([(1, _)] ++ (couponAt _ _).tokens ++ [(4, [])] ++ [(1, _)] ++
      [(4, [])]) ++ [(3, [])] = _
    rw [tokens_couponAt]
    simp only [← List.map_take, ← List.map_drop, T.map_leg_enc]
    simp [RecordDatum.sigCoupon]
  · rw [dite_of_neg h, ite_of_neg (fun h' => h ((getElem?_enc B.1 p ℓ).mp h'))]

/-- A state with its token word. -/
abbrev pair (B : T.Build) : List (Bool × ℕ) × List ExprToken := (B.1.map encLabel, B.2.tokens)

/-- The canonical number of a degree is the canonical degree of its charge. -/
theorem canonNum_get (d : Degree N) : T.tokenTable.canonNum d.val = (Degree.canon d.charge).val :=
  degreeTable_get (fun d : Degree N => (Degree.canon d.charge).val) d 0

/-- A canonical degree is the canonical degree of its charge. -/
theorem canonNum_canon (u : ZMod N) : T.tokenTable.canonNum (Degree.canon u).val = (Degree.canon u).val := by
  rw [canonNum_get, Degree.charge_canon]

/-- The leg node of a degree is the node of degrees `-1` and `charge + 1`. -/
theorem legNode_get (s : Bool) (d : Degree N) :
    T.tokenTable.legNode s d.val = (T.node s Degree.negOne (Degree.canon (d.charge + 1))).val :=
  degreeTable_get (fun d : Degree N => (T.node s Degree.negOne (Degree.canon (d.charge + 1))).val) d 0

/-- The next degree of `d` is the canonical degree of `charge + 1`. -/
theorem nextDegree_get (s : Bool) (d : Degree N) :
    T.tokenTable.nextDegree s d.val = (Degree.canon (d.charge + 1)).val :=
  degreeTable_get (fun d : Degree N => (Degree.canon (d.charge + 1)).val) d 0

/-- The counit of a degree is the counit coupon at its counit index. -/
theorem counit_get (s : Bool) (d : Degree N) :
    T.tokenTable.counit s d.val = (T.counit s (counitIndex Res s d.charge)).val :=
  degreeTable_get (fun d : Degree N => (T.counit s (counitIndex Res s d.charge)).val) d 0

/-- The token pair of a node is the node of the token table at the token pair. -/
theorem pair_nodeAt (B : T.Build) (p : ℕ) (s : Bool) :
    T.pair (T.nodeAt B p s) = T.tokenTable.node (T.pair B) p s := by
  unfold nodeAt TokenTable.node
  refine (T.tokens_growAt B p _ _ _ _ _).trans ?_
  simp only [pair, degreeAt_enc, T.canonNum_get, T.legNode_get, T.nextDegree_get]
  rfl

/-- The field node of a degree is the node of degrees `charge - fieldCharge` and `fieldCharge`. -/
theorem fieldNode_get (s : Bool) (j : Fin (shoreFields Pr s).length) (d : Degree N) :
    T.tokenTable.fieldNode s j.val d.val =
      (T.node s (Degree.canon (d.charge - fieldCharge Res N s j)) (Degree.canon (fieldCharge Res N s j))).val := by
  simp only [TokenTable.fieldNode, tokenTable, List.getElem?_ofFn, j.isLt, dite_true,
    Option.getD_some]
  exact degreeTable_get (fun d : Degree N =>
    (T.node s (Degree.canon (d.charge - fieldCharge Res N s j)) (Degree.canon (fieldCharge Res N s j))).val) d 0

/-- The field rest of a degree is the canonical degree of `charge - fieldCharge`. -/
theorem fieldRest_get (s : Bool) (j : Fin (shoreFields Pr s).length) (d : Degree N) :
    T.tokenTable.fieldRest s j.val d.val = (Degree.canon (d.charge - fieldCharge Res N s j)).val := by
  simp only [TokenTable.fieldRest, tokenTable, List.getElem?_ofFn, j.isLt, dite_true,
    Option.getD_some]
  exact degreeTable_get (fun d : Degree N => (Degree.canon (d.charge - fieldCharge Res N s j)).val) d 0

/-- The degree of a field is the canonical degree of its charge. -/
theorem fieldDegree_get (s : Bool) (j : Fin (shoreFields Pr s).length) :
    T.tokenTable.fieldDegree s j.val = (Degree.canon (fieldCharge Res N s j)).val := by
  simp [TokenTable.fieldDegree, tokenTable, j.isLt]

/-- The effect of a field in the token table is the field effect coupon. -/
theorem fieldEff_get (s : Bool) (j : Fin (shoreFields Pr s).length) :
    T.tokenTable.fieldEff s j.val = (T.fieldEffect s j).val := by
  simp [TokenTable.fieldEff, tokenTable, j.isLt]

/-- The token pair of a field step is the field step of the token table at the token pair. -/
theorem pair_fieldStep (B : T.Build) (p : ℕ) (s : Bool) (j : Fin (shoreFields Pr s).length) :
    T.pair (T.fieldAt (T.fieldNodeAt B p s j) (p + 1) s j) =
      T.tokenTable.fieldStep (T.pair B) p s j.val := by
  unfold fieldAt fieldNodeAt TokenTable.fieldStep
  refine (T.tokens_growAt _ (p + 1) _ _ _ [] _).trans ?_
  rw [show ((T.growAt B p _ _ (T.node_in_field s _ _) _ (T.node_out s _ _)).1.map encLabel,
      (T.growAt B p _ _ (T.node_in_field s _ _) _ (T.node_out s _ _)).2.tokens) = _ from
    T.tokens_growAt B p _ _ _ _ _]
  simp only [pair, degreeAt_enc, chargeAt, encLabel, List.map_cons, List.map_nil, T.canonNum_get,
    T.fieldNode_get, T.fieldRest_get, T.fieldDegree_get, T.fieldEff_get]

/-- The token pair of an edge is the edge of the token table at the token pair. -/
theorem pair_edgeAt (B : T.Build) (p : ℕ) (s : Bool) :
    T.pair (T.edgeAt B p s) = T.tokenTable.edge (T.pair B) p s := by
  unfold edgeAt TokenTable.edge
  exact T.tokens_growAt B p _ _ _ _ _

/-- The token pair of a counit is the close step of the token table at the token pair. -/
theorem pair_counitAt (B : T.Build) (p : ℕ) (s : Bool) :
    T.pair (T.counitAt B p s) = T.tokenTable.close (T.pair B) p s := by
  unfold counitAt TokenTable.close
  have hcl : T.tokenTable.isClosable s (TokenTable.degreeAt (B.1.map encLabel) p) =
      decide ((Res.shoreOrder s : ZMod N) * counitIndex Res s (chargeAt B.1 p) = chargeAt B.1 p) := by
    rw [degreeAt_enc]
    exact degreeTable_get (fun d : Degree N =>
      decide ((Res.shoreOrder s : ZMod N) * counitIndex Res s d.charge = d.charge)) _ false
  simp only [pair] at hcl ⊢
  by_cases h : (Res.shoreOrder s : ZMod N) * counitIndex Res s (chargeAt B.1 p) = chargeAt B.1 p
  · rw [dite_of_pos h, hcl, decide_eq_true h, ite_of_pos rfl]
    refine (T.tokens_growAt B p _ _ _ [] _).trans ?_
    rw [degreeAt_enc, T.canonNum_get, T.counit_get]
    rfl
  · rw [dite_of_neg h, hcl, decide_eq_false h]
    rfl

/-- The token pair of the field steps is the fields step of the token table at the token pair. -/
theorem pair_fieldsAt (p : ℕ) (s : Bool) : ∀ (B : T.Build) (js : List (Fin (shoreFields Pr s).length)),
    T.pair (T.fieldsAt p s B js) = T.tokenTable.fields p s (T.pair B) (js.map Fin.val)
  | B, [] => rfl
  | B, j :: js => by
    show T.pair (T.fieldsAt p s (T.fieldAt (T.fieldNodeAt B p s j) (p + 1) s j) js) = _
    rw [pair_fieldsAt p s _ js, T.pair_fieldStep]
    rfl

/-- The token pair of the root state is the unit label with the unit state token. -/
theorem pair_rootState (s : Bool) :
    T.pair (T.rootState s) = ([(s, T.tokenTable.unitLabel)], [(0, [T.tokenTable.unitState s])]) := by
  unfold rootState pair
  refine Prod.ext rfl ?_
  show (recast _ _).tokens = _
  rw [tokens_recast, tokens_castDom]
  rfl

variable (x : FieldedInput Pr)

/-- The token pair of a build step is the step of the token table at the token pair. -/
theorem pair_buildStep (st : WalkState) (B : T.Build) (w : WalkStep) :
    T.pair (T.buildStep x st B w) =
      T.tokenTable.step x.graph.val (marksNat x) st (T.pair B) w := by
  obtain ⟨tag, e⟩ := w
  rcases hs : st.stack with _ | ⟨v, tail⟩
  · rw [T.buildStep_nil x hs]
    simp only [TokenTable.step, hs]
  rcases tag with _ | _ | _ | tag
  · cases hf : farEnd x.graph.val e v with
    | none =>
      rw [T.buildStep_downNone x hs hf]
      simp only [TokenTable.step, hs, hf]
    | some u =>
      rw [T.buildStep_down x hs hf, T.pair_fieldsAt, T.pair_edgeAt, T.pair_nodeAt]
      simp only [TokenTable.step, hs, hf]
      rfl
  · rw [T.buildStep_up x hs, T.pair_counitAt]
    simp only [TokenTable.step, hs]
  · rw [T.buildStep_leg x hs, T.pair_nodeAt]
    simp only [TokenTable.step, hs]
  · rw [T.buildStep_other x hs]
    simp only [TokenTable.step, hs]

/-- The token pair of a build walk is the walk of the token table at the token pair. -/
theorem pair_buildWalk : ∀ (st : WalkState) (B : T.Build) (walk : List WalkStep),
    T.pair (T.buildWalk x st B walk) =
      T.tokenTable.walk x.graph.val (marksNat x) st (T.pair B) walk
  | _, B, [] => rfl
  | st, B, w :: rest => by
    simp only [buildWalk, TokenTable.walk]
    cases walkStep x.graph.val st w with
    | none => rfl
    | some st' =>
      simp only
      rw [pair_buildWalk st' _ rest, T.pair_buildStep]

/-- The token pair of the tree state is the tree of the token table. -/
theorem pair_treeState (code : PlaneTreeCode) :
    T.pair (T.treeState x code) = T.tokenTable.tree x.graph.val (marksNat x) code := by
  unfold treeState TokenTable.tree
  rw [T.pair_counitAt, T.pair_buildWalk, T.pair_fieldsAt, T.pair_rootState]
  rfl

/-- The token pair of an edge step is the left edge of the token table at the token pair. -/
theorem pair_edgeStep (B : T.Build) (p : ℕ) :
    T.pair (T.edgeStep B p) = T.tokenTable.edge (T.pair B) p false :=
  T.pair_edgeAt B p false

/-- The token pair of folded edge steps is the fold of the left edges of the token table. -/
theorem pair_foldl_edgeStep : ∀ (l : List ℕ) (B : T.Build),
    T.pair (l.foldl T.edgeStep B) = l.foldl (fun B p => T.tokenTable.edge B p false) (T.pair B)
  | [], _ => rfl
  | p :: l, B => by
    simp only [List.foldl_cons]
    rw [pair_foldl_edgeStep l, T.pair_edgeStep]

/-- The token pair after all edges is the token table after all edges. -/
theorem pair_edgeAll (B : T.Build) : T.pair (T.edgeAll B) = T.tokenTable.edgesAll (T.pair B) := by
  unfold edgeAll edgesUpTo TokenTable.edgesAll
  rw [T.pair_foldl_edgeStep]
  simp [pair]

/-- The tokens of the closed tree are the tokens of the token table after all edges. -/
theorem tokens_closedTree (B : T.Build) :
    (T.closedTree B).tokens = (T.tokenTable.edgesAll (T.pair B)).2 := by
  unfold closedTree
  rw [tokens_recast, ← T.pair_edgeAll]

/-- The numeric relabelling of an encoded label is the code of the relabelled label. -/
theorem relabelN_enc (ℓ : LegLabel N) :
    T.tokenTable.relabelN (encLabel ℓ) = encLabel (relabel ℓ) := by
  unfold TokenTable.relabelN relabel
  have h : (encLabel ℓ = (false, T.tokenTable.legDegree false)) ↔ ℓ = legLabel N false := by
    constructor
    · intro h
      exact encLabel_injective (h.trans rfl)
    · rintro rfl
      rfl
  by_cases hl : ℓ = legLabel N false
  · subst hl
    simp only [show encLabel (legLabel N false) = (false, T.tokenTable.legDegree false) from rfl, ↓reduceIte]
    rfl
  · simp only [show ¬(encLabel ℓ = (false, T.tokenTable.legDegree false)) from fun h' => hl (h.mp h'), hl,
      ↓reduceIte]

/-- The cap leg of an encoded label is the letter of the relabelled label. -/
theorem capLeg_enc (ℓ : LegLabel N) : T.tokenTable.capLeg (encLabel ℓ) = (T.letter (relabel ℓ)).val := by
  rw [TokenTable.capLeg, T.relabelN_enc, leg_enc]

/-- The tokens of the cap system are the caps of the token table at the encoded labels. -/
theorem tokens_capSys : ∀ (pos : List ℕ) (bs : List (LegLabel N)),
    ((T.capSys bs pos).map Expr.tokens) = T.tokenTable.caps (bs.map encLabel) pos
  | [], bs => by
    unfold capSys TokenTable.caps
    by_cases h : bs = []
    · subst h
      simp only [dite_true, List.map_nil, ↓reduceIte, Option.map_some]
      rw [tokens_recastDom]
      rfl
    · rw [dite_of_neg h, ite_of_neg (by simpa using h)]
      rfl
  | i :: rest, bs => by
    unfold capSys TokenTable.caps
    have hsh : TokenTable.shoreAt (bs.map encLabel) i = shoreAt bs i := by
      unfold TokenTable.shoreAt shoreAt
      rw [List.getElem?_map]
      cases bs[i]? <;> rfl
    have hleg : ∀ s, T.tokenTable.legLabelN s = encLabel (legLabel N s) := fun s => rfl
    have hcond : ((bs.map encLabel)[i]? = some (T.tokenTable.legLabelN
        (TokenTable.shoreAt (bs.map encLabel) i)) ∧ (bs.map encLabel)[i + 1]? =
          some (T.tokenTable.legLabelN (!TokenTable.shoreAt (bs.map encLabel) i))) ↔ CapAt bs i := by
      rw [hsh, hleg, hleg, getElem?_enc, getElem?_enc]
      rfl
    by_cases h : CapAt bs i
    · rw [dite_of_pos h, ite_of_pos (hcond.mpr h), Option.map_map]
      have ih := tokens_capSys rest (bs.take i ++ bs.drop (i + 2))
      simp only [List.map_append, List.map_take, List.map_drop] at ih
      rw [← ih, Option.map_map]
      congr 1
      funext c
      simp only [Function.comp_apply]
      rw [tokens_recastDom]
      show (_ ++ _ ++ [(4, [])] ++ _ ++ [(4, [])]) ++ (recastDom _ _).tokens ++ [(3, [])] = _
      rw [tokens_recastDom]
      show ([(1, _)] ++ (capAt _ _).tokens ++ [(4, [])] ++ _ ++ [(4, [])]) ++ _ ++ _ = _
      rw [tokens_capAt]
      simp only [Expr.tokens, hsh, List.map_take, List.map_drop, List.map_map, Function.comp_def, T.capLeg_enc]
      simp [legs, List.map_take, List.map_drop, List.map_map, Function.comp_def, tokenTable]
    · rw [dite_of_neg h, ite_of_neg (fun h' => h (hcond.mp h'))]
      exact tokens_capSys rest bs

/-- The tokens of the closed unit are the closed-unit tokens of the token table. -/
theorem tokens_closedUnit : T.closedUnit.tokens = T.tokenTable.closedUnitTokens := by
  unfold closedUnit
  show (recast _ T.closerState.2).tokens ++ (Expr.id []).tokens ++ [(3, [])] = _
  rw [tokens_recast]
  have h := congrArg Prod.snd (T.tokens_growAt (T.rootState false) 0 (false, Degree.canon 0) (T.counit false 0)
    T.counit_in_zero [] T.counit_out_legs)
  simp only at h
  unfold closerState
  rw [h, show (List.map encLabel (T.rootState false).1, (T.rootState false).2.tokens) = _ from
    T.pair_rootState false]
  simp [TokenTable.grow, TokenTable.closedUnitTokens, tokenTable, encLabel, Expr.tokens]

/-- **The token word of the expanded diagram** is `compiledTokens`. -/
theorem tokens_compiledExpr (code : PlaneTreeCode) :
    (T.compiledExpr x code).tokens =
      T.tokenTable.compiledTokens x.graph.val (marksNat x) code := by
  unfold compiledExpr TokenTable.compiledTokens
  dsimp only
  rw [← T.pair_treeState x code]
  have hc := T.tokens_capSys (capPositions
      ((walkRun x.graph.val (WalkState.init code.1) code.2.1).getD (WalkState.init code.1)).legs
      code.2.2) (T.treeState x code).1
  generalize T.capSys (T.treeState x code).1 (capPositions
      ((walkRun x.graph.val (WalkState.init code.1) code.2.1).getD (WalkState.init code.1)).legs
      code.2.2) = o at hc ⊢
  cases o with
  | none =>
    simp only [Option.map_none] at hc
    simp only [← hc]
    exact T.tokens_closedUnit
  | some c =>
    simp only [Option.map_some] at hc
    simp only [← hc]
    show (T.closedTree (T.treeState x code)).tokens ++ c.tokens ++ [(3, [])] = _
    rw [T.tokens_closedTree]

end ExpansionTable

end SymPlGH.Evaluation.Odd.Record
