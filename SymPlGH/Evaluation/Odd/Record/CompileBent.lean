module

public import SymPlGH.Evaluation.Odd.Record.CompileProgram
public import SymPlGH.Evaluation.Odd.Record.BendingRecord

/-!
# The bent record of the expanded diagram

Lemma 15.23 (inside the perimeter a tree of nodes without internal
strands, outside it arcs closed by the ordered caps), Lemmas 15.18 and 15.7.

The tree state of the expanded diagram (`ExpansionTable.treeState`) is built along the walk by
layers that compose one coupon onto one letter. The same layers build it as data: `TreeSyn` with
`TreeSyn.grow` at every layer (`treeStateS`, `toBuild_treeStateS`), so the compiled expression is
the expression of a tree state as data followed by its cap system (`treeSyn_toExpr`). Bending
every grown coupon (`Bend.bentRecord` over `R.bendDatum hdual`) gives the bent compiled expression
(`bentCompiledExpr`): it has the flat shape of Lemma 15.23 (`flatRecordShape_bentCompiledExpr`)
and, with the snake identities, its record sums to `q^{-n_E/2} Z(G)` (`sum_bentCompiledExpr`).
Its token word is the bent token word of the tree state as data and of the tokens of the cap
system (`tokens_bentCompiledExpr`); the tree state as data is read off the printed token word
of the tree state, one grow per block (`tokens_treeSyn`).

`bentRecordCompilationOfPlaneTree` is the record compilation over the bent datum;
`recordCompilationProgram_of_printer` adds a program printing the bent token word and the flat
shape (`RecordCompilationProgram`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted
open SymPlGH.Geometry
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen
open Bend
open scoped BigOperators

variable {L : ExactFieldPresentation}

namespace ExpansionTable

variable {R : RecordDatum L} {q : ℕ} {Pr : Presentation q q} {Res : ResiduePalette Pr} {N : ℕ} [NeZero N]
  {embed : Pr.field.K →+* L.K}
variable (T : ExpansionTable R Pr Res N embed)

/-! ## The tree state as data -/

/-- A tree state as data on a word of legs. -/
abbrev SBuild := Σ bs : List (LegLabel N), TreeSyn R.signature (T.legs bs)

/-- A tree state as data recast along an equality of words. -/
def castSyn {w w' : List (Fin R.letters)} (e : w = w') (y : TreeSyn R.signature w) :
    TreeSyn R.signature w' := e ▸ y

/-- The expression of a cast tree syntax is the recast expression. -/
theorem toExpr_castSyn {w w' : List (Fin R.letters)} (e : w = w') (y : TreeSyn R.signature w) :
    (castSyn e y).toExpr = recast e y.toExpr := by
  subst e
  rfl

/-- The expression of a tree state as data. -/
abbrev toBuild (Y : T.SBuild) : T.Build := ⟨Y.1, Y.2.toExpr⟩

/-- **One layer** as data, as `growAt`. -/
def growSyn (Y : T.SBuild) (p : ℕ) (ℓ : LegLabel N) (k : Fin R.coupons)
    (hin : R.couponIn k = [T.letter ℓ]) (v : List (LegLabel N)) (hout : R.couponOut k = T.legs v) :
    T.SBuild :=
  if h : Y.1[p]? = some ℓ then
    ⟨Y.1.take p ++ v ++ Y.1.drop (p + 1),
      castSyn (by rw [R.sigCoupon_output, hout, legs_append, legs_append])
        (TreeSyn.grow (castSyn (T.legs_split h) Y.2) (R.sigCoupon k)
          ((R.sigCoupon_input k).trans hin))⟩
  else Y

/-- The build of a grown syntax is the grown build. -/
theorem toBuild_growSyn (Y : T.SBuild) (p : ℕ) (ℓ : LegLabel N) (k : Fin R.coupons)
    (hin : R.couponIn k = [T.letter ℓ]) (v : List (LegLabel N)) (hout : R.couponOut k = T.legs v) :
    T.toBuild (T.growSyn Y p ℓ k hin v hout) = T.growAt (T.toBuild Y) p ℓ k hin v hout := by
  unfold growSyn growAt
  by_cases h : Y.1[p]? = some ℓ
  · rw [dite_of_pos h, dite_of_pos h]
    refine Sigma.ext rfl (heq_of_eq ?_)
    simp only [toExpr_castSyn, TreeSyn.toExpr]
    rfl
  · rw [dite_of_neg h, dite_of_neg h]

/-- The split of a leg off the carrier, as data. -/
def nodeS (Y : T.SBuild) (p : ℕ) (s : Bool) : T.SBuild :=
  T.growSyn Y p (s, Degree.canon (chargeAt Y.1 p)) (T.node s Degree.negOne (Degree.canon (chargeAt Y.1 p + 1)))
    (T.node_in_leg s _) [(s, Degree.negOne), (s, Degree.canon (chargeAt Y.1 p + 1))] (T.node_out s _ _)

/-- The split of the carrier for the field `j`, as data. -/
def fieldNodeS (Y : T.SBuild) (p : ℕ) (s : Bool) (j : Fin (shoreFields Pr s).length) : T.SBuild :=
  T.growSyn Y p (s, Degree.canon (chargeAt Y.1 p))
    (T.node s (Degree.canon (chargeAt Y.1 p - fieldCharge Res N s j)) (Degree.canon (fieldCharge Res N s j)))
    (T.node_in_field s _ _)
    [(s, Degree.canon (chargeAt Y.1 p - fieldCharge Res N s j)), (s, Degree.canon (fieldCharge Res N s j))]
    (T.node_out s _ _)

/-- The field effect `j`, as data. -/
def fieldS (Y : T.SBuild) (p : ℕ) (s : Bool) (j : Fin (shoreFields Pr s).length) : T.SBuild :=
  T.growSyn Y p (s, Degree.canon (fieldCharge Res N s j)) (T.fieldEffect s j) (T.fieldEffect_in s j) []
    (T.fieldEffect_out s j)

/-- The edge map, as data. -/
def edgeS (Y : T.SBuild) (p : ℕ) (s : Bool) : T.SBuild :=
  T.growSyn Y p (s, Degree.negOne) (T.edgeMap s) (T.edgeMap_in s) [(!s, Degree.one)] (T.edgeMap_out s)

/-- The counit of the charge at `p`, as data. -/
def counitS (Y : T.SBuild) (p : ℕ) (s : Bool) : T.SBuild :=
  if h : (Res.shoreOrder s : ZMod N) * counitIndex Res s (chargeAt Y.1 p) = chargeAt Y.1 p then
    T.growSyn Y p (s, Degree.canon (chargeAt Y.1 p)) (T.counit s (counitIndex Res s (chargeAt Y.1 p)))
      (T.counit_in_of s h) [] (T.counit_out s _)
  else Y

/-- The fields of a list of marks, as data. -/
def fieldsS (p : ℕ) (s : Bool) : T.SBuild → List (Fin (shoreFields Pr s).length) → T.SBuild
  | Y, [] => Y
  | Y, j :: js => fieldsS p s (T.fieldS (T.fieldNodeS Y p s j) (p + 1) s j) js

/-- The unit state of the root, as data. -/
def rootSyn (s : Bool) : T.SBuild :=
  ⟨[(s, Degree.canon 0)], castSyn (by rw [R.sigCoupon_output, T.unitState_out]; rfl)
    (TreeSyn.state (R.sigCoupon (T.unitState s))
      ((R.sigCoupon_input (T.unitState s)).trans (T.unitState_in s)))⟩

/-- The build of a node syntax is the node build. -/
theorem toBuild_nodeS (Y : T.SBuild) (p : ℕ) (s : Bool) :
    T.toBuild (T.nodeS Y p s) = T.nodeAt (T.toBuild Y) p s :=
  T.toBuild_growSyn _ _ _ _ _ _ _

/-- The build of a field node syntax is the field node build. -/
theorem toBuild_fieldNodeS (Y : T.SBuild) (p : ℕ) (s : Bool) (j : Fin (shoreFields Pr s).length) :
    T.toBuild (T.fieldNodeS Y p s j) = T.fieldNodeAt (T.toBuild Y) p s j :=
  T.toBuild_growSyn _ _ _ _ _ _ _

/-- The build of a field syntax is the field build. -/
theorem toBuild_fieldS (Y : T.SBuild) (p : ℕ) (s : Bool) (j : Fin (shoreFields Pr s).length) :
    T.toBuild (T.fieldS Y p s j) = T.fieldAt (T.toBuild Y) p s j :=
  T.toBuild_growSyn _ _ _ _ _ _ _

/-- The build of an edge syntax is the edge build. -/
theorem toBuild_edgeS (Y : T.SBuild) (p : ℕ) (s : Bool) :
    T.toBuild (T.edgeS Y p s) = T.edgeAt (T.toBuild Y) p s :=
  T.toBuild_growSyn _ _ _ _ _ _ _

/-- The build of a counit syntax is the counit build. -/
theorem toBuild_counitS (Y : T.SBuild) (p : ℕ) (s : Bool) :
    T.toBuild (T.counitS Y p s) = T.counitAt (T.toBuild Y) p s := by
  unfold counitS counitAt
  by_cases h : (Res.shoreOrder s : ZMod N) * counitIndex Res s (chargeAt Y.1 p) = chargeAt Y.1 p
  · rw [dite_of_pos h, dite_of_pos h]
    exact T.toBuild_growSyn _ _ _ _ _ _ _
  · rw [dite_of_neg h, dite_of_neg h]

/-- The build of a list of field syntaxes is the build of the fields. -/
theorem toBuild_fieldsS (p : ℕ) (s : Bool) : ∀ (Y : T.SBuild) (js : List (Fin (shoreFields Pr s).length)),
    T.toBuild (T.fieldsS p s Y js) = T.fieldsAt p s (T.toBuild Y) js
  | Y, [] => rfl
  | Y, j :: js => by
    show T.toBuild (T.fieldsS p s (T.fieldS (T.fieldNodeS Y p s j) (p + 1) s j) js) =
      T.fieldsAt p s (T.fieldAt (T.fieldNodeAt (T.toBuild Y) p s j) (p + 1) s j) js
    rw [toBuild_fieldsS p s _ js, T.toBuild_fieldS, T.toBuild_fieldNodeS]

/-- The build of the root syntax is the root state. -/
theorem toBuild_rootSyn (s : Bool) : T.toBuild (T.rootSyn s) = T.rootState s := by
  refine Sigma.ext rfl (heq_of_eq ?_)
  simp only [rootSyn, toExpr_castSyn, TreeSyn.toExpr]
  rfl

variable (x : FieldedInput Pr)

/-- One step of the walk, as data. -/
def buildStepS (st : WalkState) (Y : T.SBuild) (step : WalkStep) : T.SBuild :=
  match st.stack with
  | [] => Y
  | v :: _ =>
    match step.1 with
    | 0 =>
      match farEnd x.graph.val step.2 v with
      | some w => T.fieldsS st.legs.length w.1
          (T.edgeS (T.nodeS Y st.legs.length v.1) st.legs.length v.1) (marksAt x w)
      | none => Y
    | 1 => T.counitS Y st.legs.length v.1
    | 2 => T.nodeS Y st.legs.length v.1
    | _ => Y

/-- The walk, as data. -/
def buildWalkS : WalkState → T.SBuild → List WalkStep → T.SBuild
  | _, Y, [] => Y
  | st, Y, step :: rest =>
    match walkStep x.graph.val st step with
    | some st' => buildWalkS st' (T.buildStepS x st Y step) rest
    | none => Y

/-- **The tree state of a plane tree code, as data.** -/
def treeStateS (code : PlaneTreeCode) : T.SBuild :=
  let st := (walkRun x.graph.val (WalkState.init code.1) code.2.1).getD (WalkState.init code.1)
  T.counitS (T.buildWalkS x (WalkState.init code.1)
    (T.fieldsS 0 code.1.1 (T.rootSyn code.1.1) (marksAt x code.1))
    code.2.1) st.legs.length code.1.1

/-- The build of a syntax step is the build step. -/
theorem toBuild_buildStepS (st : WalkState) (Y : T.SBuild) (w : WalkStep) :
    T.toBuild (T.buildStepS x st Y w) = T.buildStep x st (T.toBuild Y) w := by
  obtain ⟨tag, e⟩ := w
  rcases hs : st.stack with _ | ⟨v, tail⟩
  · rw [T.buildStep_nil x hs]
    simp only [buildStepS, hs]
  rcases tag with _ | _ | _ | tag
  · cases hf : farEnd x.graph.val e v with
    | none =>
      rw [T.buildStep_downNone x hs hf]
      simp only [buildStepS, hs, hf]
    | some u =>
      rw [T.buildStep_down x hs hf]
      simp only [buildStepS, hs, hf]
      rw [T.toBuild_fieldsS, T.toBuild_edgeS, T.toBuild_nodeS]
  · rw [T.buildStep_up x hs]
    simp only [buildStepS, hs]
    exact T.toBuild_counitS _ _ _
  · rw [T.buildStep_leg x hs]
    simp only [buildStepS, hs]
    exact T.toBuild_nodeS _ _ _
  · rw [T.buildStep_other x hs]
    simp only [buildStepS, hs]

/-- The build of a syntax walk is the build walk. -/
theorem toBuild_buildWalkS : ∀ (st : WalkState) (Y : T.SBuild) (walk : List WalkStep),
    T.toBuild (T.buildWalkS x st Y walk) = T.buildWalk x st (T.toBuild Y) walk
  | _, Y, [] => rfl
  | st, Y, w :: rest => by
    simp only [buildWalkS, buildWalk]
    cases walkStep x.graph.val st w with
    | none => rfl
    | some st' =>
      simp only
      rw [toBuild_buildWalkS st' _ rest, T.toBuild_buildStepS]

/-- **The tree state of the expanded diagram is the expression of the tree state as data.** -/
theorem toBuild_treeStateS (code : PlaneTreeCode) :
    T.toBuild (T.treeStateS x code) = T.treeState x code := by
  unfold treeStateS treeState
  rw [T.toBuild_counitS, T.toBuild_buildWalkS, T.toBuild_fieldsS, T.toBuild_rootSyn]

/-- The edge map of the left shore at position `p`, as data. -/
def edgeStepS (Y : T.SBuild) (p : ℕ) : T.SBuild :=
  T.growSyn Y p (legLabel N false) (T.edgeMap false) T.edgeMap_in_legs [(true, Degree.one)] T.edgeMap_out_legs

/-- The edge maps of the left shore at the positions below `p`, as data. -/
def edgesUpToS (Y : T.SBuild) (p : ℕ) : T.SBuild := (List.range p).foldl T.edgeStepS Y

/-- The build of the edge syntaxes up to `p` is the build up to `p` of the edges. -/
theorem toBuild_edgesUpToS (Y : T.SBuild) : ∀ p, T.toBuild (T.edgesUpToS Y p) = T.edgesUpTo (T.toBuild Y) p
  | 0 => rfl
  | p + 1 => by
    have e : T.edgesUpToS Y (p + 1) = T.edgeStepS (T.edgesUpToS Y p) p := by
      simp [edgesUpToS, List.range_succ, List.foldl_append]
    rw [e, edgesUpTo_succ, edgeStepS, T.toBuild_growSyn, toBuild_edgesUpToS Y p]
    rfl

/-- **The edge maps of the off-tree legs, as data.** -/
def edgeAllS (Y : T.SBuild) : T.SBuild := T.edgesUpToS Y Y.1.length

/-- The build of all edge syntaxes is the build of all edges. -/
theorem toBuild_edgeAllS (Y : T.SBuild) : T.toBuild (T.edgeAllS Y) = T.edgeAll (T.toBuild Y) :=
  T.toBuild_edgesUpToS Y _

/-- **The tree state of the expanded diagram with the edge maps of the off-tree legs, as data**, on the relabelled
word. -/
def closedSyn (code : PlaneTreeCode) :
    TreeSyn R.signature (T.legs ((T.treeState x code).1.map relabel)) :=
  castSyn (by
      rw [congrArg Sigma.fst (T.toBuild_edgeAllS (T.treeStateS x code)), T.edgeAll_fst,
        congrArg Sigma.fst (T.toBuild_treeStateS x code)])
    (T.edgeAllS (T.treeStateS x code)).2

/-- A syntax whose build is `B` has the same recast expression as `B`. -/
theorem recast_toBuild {Y : T.SBuild} {B : T.Build} (h : T.toBuild Y = B) {w : List (Fin R.letters)}
    (e : T.legs Y.1 = w) (e' : T.legs B.1 = w) : recast e Y.2.toExpr = recast e' B.2 := by
  subst h
  rfl

/-- The expression of the closed syntax is the closed tree. -/
theorem closedSyn_toExpr (code : PlaneTreeCode) :
    (T.closedSyn x code).toExpr = T.closedTree (T.treeState x code) := by
  unfold closedSyn closedTree
  rw [toExpr_castSyn]
  exact T.recast_toBuild ((T.toBuild_edgeAllS _).trans (congrArg T.edgeAll (T.toBuild_treeStateS x code))) _ _

/-- The unit state of the left shore with its counit grown on it, as data. -/
def closerSyn : T.SBuild :=
  T.growSyn (T.rootSyn false) 0 (false, Degree.canon 0) (T.counit false 0) T.counit_in_zero [] T.counit_out_legs

/-- The build of the closer syntax is the closer state. -/
theorem toBuild_closerSyn : T.toBuild T.closerSyn = T.closerState := by
  rw [closerSyn, T.toBuild_growSyn, T.toBuild_rootSyn]
  rfl

/-- The closer syntax has no open legs. -/
theorem closerSyn_fst : T.closerSyn.1 = [] :=
  (congrArg Sigma.fst T.toBuild_closerSyn).trans T.closerState_fst

/-- The empty cap system closing the unit state with its counit. -/
def closerCap : Expr R.signature (T.legs T.closerSyn.1) [] :=
  recastDom (by rw [T.closerSyn_fst]; rfl) (Expr.id [])

/-- If the build of `Y` is `B` and `B` has no open legs, then the recast expression of `B` composed
    with the identity of the empty word equals the expression of `Y` composed with the recast
    identity. -/
theorem comp_toBuild_id {Y : T.SBuild} {B : T.Build} (h : T.toBuild Y = B) (e : T.legs B.1 = [])
    (e' : [] = T.legs Y.1) :
    Expr.comp (recast e B.2) (Expr.id []) = Expr.comp Y.2.toExpr (recastDom e' (Expr.id [])) := by
  subst h
  have key : ∀ (w : List (Fin R.letters)) (t : Expr R.signature [] w) (e₁ : w = []) (e₂ : [] = w),
      Expr.comp (recast e₁ t) (Expr.id []) = Expr.comp t (recastDom e₂ (Expr.id [])) := by
    intro w t e₁ e₂
    subst e₁
    rfl
  exact key _ _ e e'

/-- The closed unit is the closer syntax followed by the closer cap. -/
theorem closedUnit_eq : T.closedUnit = Expr.comp T.closerSyn.2.toExpr T.closerCap :=
  T.comp_toBuild_id T.toBuild_closerSyn _ _

/-- The closer cap is a cap system. -/
theorem isCapSystem_closerCap : IsCapSystem T.closerCap :=
  isCapSystem_recastDom _ IsCapSystem.done

/-- The cap system of the compiled expression, when the cap order closes the word. -/
abbrev capSysOf (code : PlaneTreeCode) :
    Option (Expr R.signature (T.legs ((T.treeState x code).1.map relabel)) []) :=
  T.capSys (T.treeState x code).1 (capPositions
    ((walkRun x.graph.val (WalkState.init code.1) code.2.1).getD (WalkState.init code.1)).legs
    code.2.2)

/-- The compiled expression is the closed syntax followed by the cap system when there is one, and
    the closer followed by its cap otherwise. -/
theorem compiledExpr_eq (code : PlaneTreeCode) :
    T.compiledExpr x code = match T.capSysOf x code with
      | some c => Expr.comp (T.closedSyn x code).toExpr c
      | none => Expr.comp T.closerSyn.2.toExpr T.closerCap := by
  unfold compiledExpr capSysOf
  cases T.capSys (T.treeState x code).1 _ <;> simp only [T.closedSyn_toExpr, T.closedUnit_eq]

/-! ## The bent compiled expression -/

variable (hdual : ∀ a, R.dual (R.dual a) = a)

/-- **The bent compiled expression** over `R.bendDatum hdual`: every grown coupon of the tree
state as data is rotated into a state and its strand closed by a cap (Section 15). -/
def bentCompiledExpr (code : PlaneTreeCode) : Expr (R.bendDatum hdual).signature [] [] :=
  match T.capSysOf x code with
  | some c => bentRecord (R.bendSignature hdual) (T.closedSyn x code) c
  | none => bentRecord (R.bendSignature hdual) T.closerSyn.2 T.closerCap

/-- **The bent record sums to the value of the compiled expression** (snake identities). -/
theorem sum_bentCompiledExpr (laws : R.Laws) (hS : R.Snake) (code : PlaneTreeCode) :
    ∑ ℓ, (R.bendDatum hdual).recordOf (R.bendDatum_laws hdual laws)
        (T.bentCompiledExpr x hdual code) ℓ =
      Expr.value R.letterDim R.signatureMat (T.compiledExpr x code) () () := by
  rw [T.compiledExpr_eq x code]
  unfold bentCompiledExpr
  split
  · next c hc => exact R.bentRecord_sum hdual laws hS _ c
  · exact R.bentRecord_sum hdual laws hS _ _

end ExpansionTable

/-! ## The bent record compilation -/

variable {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P}
  {D : FramedProductData P Rp} {period : ℕ}

/-- **The bent record compilation** over `R.bendDatum hdual`, from the expansion table, the
snake identities and a plane tree program. -/
def bentRecordCompilationOfPlaneTree [NeZero period] (ι : D.presentation.field.K →ₐ[ℚ] L.K)
    (R : RecordDatum L) (laws : R.Laws) (hS : R.Snake) (hdual : ∀ a, R.dual (R.dual a) = a)
    (root : L.K)
    (T : ExpansionTable R (recordPresentation D ι) (recordPalette D period ι) period (RingHom.id L.K))
    (TL : T.Laws root)
    (C : PlaneTreeProgram (oddContextBits D period ι) (oddGraph (D := D) (period := period))) :
    RecordCompilation (period := period) ι (R.bendDatum hdual) root where
  expr x := T.bentCompiledExpr x.val.val.val.val hdual (C.program.run x)
  value_eq x := by
    rw [(recordCompilationOfPlaneTree ι R root T TL C).value_eq x, ← R.recordOf_sum laws,
      ← (R.bendDatum hdual).recordOf_sum (R.bendDatum_laws hdual laws)]
    change _ * ∑ ℓ, R.recordOf laws (T.compiledExpr x.val.val.val.val (C.program.run x)) ℓ = _
    rw [R.recordOf_sum laws, ← T.sum_bentCompiledExpr x.val.val.val.val hdual laws hS]

end SymPlGH.Evaluation.Odd.Record
