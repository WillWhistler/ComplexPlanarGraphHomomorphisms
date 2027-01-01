module

public import SymPlGH.Evaluation.Odd.Record.Expansion
public import SymPlGH.Evaluation.Odd.Record.ComplexDatum

/-!
# The coupons of the expanded diagram in complex coordinates

Lemma 15.7 (vertex expansion), Section 15 (leg expansion). The record datum
is built in complex coordinates (`ComplexRecordData`) and read in an exact field by
`ComplexRecordData.lift`. `ComplexExpansionTable C Pr Res N` names coupons of `C` carrying the expanded
diagram on the letters `l(s, d)` typed by degrees, with complex values of the fields, the block and the
inverse root
(`ComplexExpansionTable.Laws`). If the presentation is read in the same field compatibly with the
complex embedding, the lifted datum carries an `ExpansionTable` with its laws
(`ComplexExpansionTable.toTable`, `toTable_laws`): every lifted entry is the element of the field
whose complex image is the complex entry.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted

namespace ComplexRecordData

variable (C : ComplexRecordData)

/-- The matrix of a coupon read on given input and output words. -/
def couponMatrix (k : Fin C.coupons) {u v : List (Fin C.letters)} (hin : C.couponIn k = u)
    (hout : C.couponOut k = v) : Matrix (WordIdx C.letterDim v) (WordIdx C.letterDim u) ℂ := by
  subst hin hout
  exact C.coupon k

/-- The entries of the coupon matrices lie in the entry set. -/
theorem couponMatrix_mem (k : Fin C.coupons) {u v : List (Fin C.letters)} (hin : C.couponIn k = u)
    (hout : C.couponOut k = v) (p : WordIdx C.letterDim v) (r : WordIdx C.letterDim u) :
    C.couponMatrix k hin hout p r ∈ C.entries := by
  subst hin hout
  exact C.coupon_mem k p r

/-- The lifted coupon matrix. -/
theorem lift_couponMatrix (L : ExactFieldPresentation) (f : ℂ → L.K) (conj : L.K →+* L.K)
    (k : Fin C.coupons) {u v : List (Fin C.letters)} (hin : C.couponIn k = u) (hout : C.couponOut k = v) :
    (C.lift L f conj).couponMatrix k hin hout = (C.couponMatrix k hin hout).map f := by
  subst hin hout
  rfl

end ComplexRecordData

/-- **The coupons of the expanded diagram in complex coordinates**, on the letters `l(s, d)` typed by degrees of
the presentation `Pr` with the residue palette `Res`, read as in `ExpansionTable`. -/
structure ComplexExpansionTable (C : ComplexRecordData) {q : ℕ} (Pr : Presentation q q)
    (Res : ResiduePalette Pr) (N : ℕ) [NeZero N] where
  legLetter : Bool → Degree N → Fin C.letters
  legDim : ∀ s d, C.letterDim (legLetter s d) = q
  dualCharge : ∀ s d, C.dual (legLetter s d) = legLetter s (-d)
  unitState : Bool → Fin C.coupons
  unitState_in : ∀ s, C.couponIn (unitState s) = []
  unitState_out : ∀ s, C.couponOut (unitState s) = [legLetter s (Degree.canon 0)]
  counit : Bool → ZMod N → Fin C.coupons
  counit_in : ∀ s k, C.couponIn (counit s k) = [legLetter s (Degree.canon ((Res.shoreOrder s : ZMod N) * k))]
  counit_out : ∀ s k, C.couponOut (counit s k) = []
  node : Bool → Degree N → Degree N → Fin C.coupons
  node_in : ∀ s a b, C.couponIn (node s a b) = [legLetter s (Degree.canon (a.charge + b.charge))]
  node_out : ∀ s a b, C.couponOut (node s a b) = [legLetter s a, legLetter s b]
  nodeAdj : Bool → Degree N → Degree N → Fin C.coupons
  nodeAdj_in : ∀ s a b, C.couponIn (nodeAdj s a b) = [legLetter s a, legLetter s b]
  nodeAdj_out : ∀ s a b, C.couponOut (nodeAdj s a b) = [legLetter s (Degree.canon (a.charge + b.charge))]
  fieldEffect : ∀ s, Fin (shoreFields Pr s).length → Fin C.coupons
  fieldEffect_in : ∀ s i,
    C.couponIn (fieldEffect s i) = [legLetter s (Degree.canon (shoreFieldGrade Res s i : ZMod N))]
  fieldEffect_out : ∀ s i, C.couponOut (fieldEffect s i) = []
  edgeMap : Bool → Fin C.coupons
  edgeMap_in : ∀ s, C.couponIn (edgeMap s) = [legLetter s Degree.negOne]
  edgeMap_out : ∀ s, C.couponOut (edgeMap s) = [legLetter (!s) Degree.one]
  edgeCap : Bool → Fin C.coupons
  edgeCap_in : ∀ s, C.couponIn (edgeCap s) = [legLetter s Degree.negOne, legLetter (!s) Degree.negOne]
  edgeCap_out : ∀ s, C.couponOut (edgeCap s) = []
  legIn : Bool → Fin C.coupons
  legIn_in : ∀ s, C.couponIn (legIn s) = [legLetter s Degree.negOne]
  legIn_out : ∀ s, C.couponOut (legIn s) = [legLetter s Degree.one, legLetter s Degree.negOne]
  legOut : Bool → Fin C.coupons
  legOut_in : ∀ s, C.couponIn (legOut s) = [legLetter s Degree.one, legLetter s Degree.negOne]
  legOut_out : ∀ s, C.couponOut (legOut s) = [legLetter s Degree.negOne]

namespace ComplexExpansionTable

variable {C : ComplexRecordData} {q : ℕ} {Pr : Presentation q q} {Res : ResiduePalette Pr} {N : ℕ} [NeZero N]
  (T : ComplexExpansionTable C Pr Res N)

/-- The colour of a coordinate of the letter `l(s, d)`. -/
def colour (s : Bool) (d : Degree N) (x : Fin (C.letterDim (T.legLetter s d))) : Fin q :=
  Fin.cast (T.legDim s d) x

/-- The dual of a leg letter has dimension `q`. -/
theorem dualDim (s : Bool) (d : Degree N) : C.letterDim (C.dual (T.legLetter s d)) = q := by
  rw [T.dualCharge]
  exact T.legDim s (-d)

/-- **The laws of the expanded diagram in complex coordinates**, with the complex values of the
fields `fields s i`, of the block `block s x y` (the colour of the shore `s` first) and of the
inverse root `invRoot`. -/
structure Laws (fields : ∀ s, Fin (shoreFields Pr s).length → Fin q → ℂ)
    (block : Bool → Fin q → Fin q → ℂ) (invRoot : ℂ) : Prop where
  unitState : ∀ s x, C.couponMatrix (T.unitState s) (T.unitState_in s) (T.unitState_out s) (x, ()) () = 1
  counit : ∀ s k x, C.couponMatrix (T.counit s k) (T.counit_in s k) (T.counit_out s k) () (x, ()) = 1
  node : ∀ s a b y z x,
    C.couponMatrix (T.node s a b) (T.node_in s a b) (T.node_out s a b) (y, (z, ())) (x, ()) =
      if T.colour s a y = T.colour s (Degree.canon (a.charge + b.charge)) x ∧
          T.colour s b z = T.colour s (Degree.canon (a.charge + b.charge)) x then 1 else 0
  nodeAdj : ∀ s a b x y z,
    C.couponMatrix (T.nodeAdj s a b) (T.nodeAdj_in s a b) (T.nodeAdj_out s a b) (x, ()) (y, (z, ())) =
      if T.colour s a y = T.colour s (Degree.canon (a.charge + b.charge)) x ∧
          T.colour s b z = T.colour s (Degree.canon (a.charge + b.charge)) x then 1 else 0
  fieldEffect : ∀ s i x,
    C.couponMatrix (T.fieldEffect s i) (T.fieldEffect_in s i) (T.fieldEffect_out s i) () (x, ()) =
      fields s i (T.colour s _ x)
  edgeMap : ∀ s y x, C.couponMatrix (T.edgeMap s) (T.edgeMap_in s) (T.edgeMap_out s) (y, ()) (x, ()) =
    invRoot * block s (T.colour s Degree.negOne x) (T.colour (!s) Degree.one y)
  edgeCap : ∀ s x y, C.couponMatrix (T.edgeCap s) (T.edgeCap_in s) (T.edgeCap_out s) () (x, (y, ())) =
    invRoot * block s (T.colour s Degree.negOne x) (T.colour (!s) Degree.negOne y)
  leg_isometry : ∀ s, C.couponMatrix (T.legOut s) (T.legOut_in s) (T.legOut_out s) *
    C.couponMatrix (T.legIn s) (T.legIn_in s) (T.legIn_out s) = 1
  cap : ∀ s d (x : Fin (C.letterDim (C.dual (T.legLetter s d)))) (y : Fin (C.letterDim (T.legLetter s d))),
    C.cap (T.legLetter s d) () (x, (y, ())) = if Fin.cast (T.dualDim s d) x = T.colour s d y then 1 else 0

variable {L : ExactFieldPresentation} (f : ℂ → L.K) (conj : L.K →+* L.K)

/-- **The expansion table of the lifted datum.** -/
def toTable (embed : Pr.field.K →+* L.K) (invRootL : L.K) :
    ExpansionTable (C.lift L f conj) Pr Res N embed where
  legLetter := T.legLetter
  legDim := T.legDim
  dualCharge := T.dualCharge
  unitState := T.unitState
  unitState_in := T.unitState_in
  unitState_out := T.unitState_out
  counit := T.counit
  counit_in := T.counit_in
  counit_out := T.counit_out
  node := T.node
  node_in := T.node_in
  node_out := T.node_out
  nodeAdj := T.nodeAdj
  nodeAdj_in := T.nodeAdj_in
  nodeAdj_out := T.nodeAdj_out
  fieldEffect := T.fieldEffect
  fieldEffect_in := T.fieldEffect_in
  fieldEffect_out := T.fieldEffect_out
  edgeMap := T.edgeMap
  edgeMap_in := T.edgeMap_in
  edgeMap_out := T.edgeMap_out
  edgeCap := T.edgeCap
  edgeCap_in := T.edgeCap_in
  edgeCap_out := T.edgeCap_out
  legIn := T.legIn
  legIn_in := T.legIn_in
  legIn_out := T.legIn_out
  legOut := T.legOut
  legOut_in := T.legOut_in
  legOut_out := T.legOut_out
  invRoot := invRootL

/-- Lifting entrywise keeps an identity `A B = 1`. -/
theorem lift_mul_eq_one {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] (f : ℂ → L.K)
    {A : Matrix m n ℂ} {B : Matrix n m ℂ} {S : Finset ℂ} (hf : ∀ z ∈ S, L.complexEmbedding (f z) = z)
    (hA : ∀ i j, A i j ∈ S) (hB : ∀ i j, B i j ∈ S) (h : A * B = 1) : A.map f * B.map f = 1 := by
  ext i j
  apply L.complexEmbedding.injective
  rw [Matrix.mul_apply, map_sum]
  simp only [Matrix.map_apply, map_mul, hf _ (hA _ _), hf _ (hB _ _)]
  rw [← Matrix.mul_apply, h, Matrix.one_apply, Matrix.one_apply, apply_ite L.complexEmbedding, map_one, map_zero]

/-- **The laws of the lifted expansion table**: if `f` is a section of the complex embedding on
the entries and the presentation is read compatibly with the complex values, the lifted table
satisfies `ExpansionTable.Laws`. -/
theorem toTable_laws (embed : Pr.field.K →+* L.K) (invRootL root : L.K)
    {fields : ∀ s, Fin (shoreFields Pr s).length → Fin q → ℂ} {block : Bool → Fin q → Fin q → ℂ}
    {invRoot : ℂ} (laws : T.Laws fields block invRoot)
    (hf : ∀ z ∈ C.entries, L.complexEmbedding (f z) = z)
    (hfields : ∀ s i x, L.complexEmbedding (embed ((shoreFields Pr s).get i x)) = fields s i x)
    (hblock : ∀ s x y, L.complexEmbedding (embed (blockAt Pr s x y)) = block s x y)
    (hinv : L.complexEmbedding invRootL = invRoot) (hroot : invRootL * root = 1) :
    (T.toTable f conj embed invRootL).Laws root := by
  have read : ∀ (k : Fin C.coupons) {u v : List (Fin C.letters)} (hin : C.couponIn k = u)
      (hout : C.couponOut k = v) p r (t : L.K),
      L.complexEmbedding t = C.couponMatrix k hin hout p r →
      (C.lift L f conj).couponMatrix k hin hout p r = t := by
    intro k u v hin hout p r t ht
    rw [ComplexRecordData.lift_couponMatrix, Matrix.map_apply]
    apply L.complexEmbedding.injective
    rw [hf _ (C.couponMatrix_mem k hin hout p r), ht]
  have ind : ∀ (P : Prop) [Decidable P], L.complexEmbedding (if P then (1 : L.K) else 0) =
      if P then (1 : ℂ) else 0 := fun P _ => by
    rw [apply_ite L.complexEmbedding, map_one, map_zero]
  refine ⟨hroot, fun s x => ?_, fun s k x => ?_, fun s a b y z x => ?_, fun s a b x y z => ?_,
    fun s i x => ?_, fun s y x => ?_, fun s x y => ?_, fun s => ?_, fun s d x y => ?_⟩
  · exact read _ _ _ _ _ _ ((map_one _).trans (laws.unitState s x).symm)
  · exact read _ _ _ _ _ _ ((map_one _).trans (laws.counit s k x).symm)
  · exact read _ _ _ _ _ _ ((ind _).trans (laws.node s a b y z x).symm)
  · exact read _ _ _ _ _ _ ((ind _).trans (laws.nodeAdj s a b x y z).symm)
  · exact read _ _ _ _ _ _ ((hfields s i _).trans (laws.fieldEffect s i x).symm)
  · refine read _ _ _ _ _ _ (Eq.trans ?_ (laws.edgeMap s y x).symm)
    change L.complexEmbedding (invRootL * _) = _
    rw [map_mul, hinv, hblock]
    rfl
  · refine read _ _ _ _ _ _ (Eq.trans ?_ (laws.edgeCap s x y).symm)
    change L.complexEmbedding (invRootL * _) = _
    rw [map_mul, hinv, hblock]
    rfl
  · exact (congrArg₂ (· * ·) (C.lift_couponMatrix L f conj (T.legOut s) (T.legOut_in s) (T.legOut_out s))
      (C.lift_couponMatrix L f conj (T.legIn s) (T.legIn_in s) (T.legIn_out s))).trans
      (lift_mul_eq_one f hf (C.couponMatrix_mem _ _ _) (C.couponMatrix_mem _ _ _) (laws.leg_isometry s))
  · change f (C.cap (T.legLetter s d) () (x, (y, ()))) = _
    apply L.complexEmbedding.injective
    rw [hf _ (C.cap_mem _ _ _), laws.cap s d x y, ind]
    rfl

end ComplexExpansionTable

end SymPlGH.Evaluation.Odd.Record
