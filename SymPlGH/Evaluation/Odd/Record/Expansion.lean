module

public import SymPlGH.Evaluation.Odd.Record.Compiler
public import SymPlGH.Evaluation.Odd.Record.Degree
public import SymPlGH.Problem.TwoSorted.TwoSortedEffectiveProduct

/-!
# The coupons of the expanded diagram

Lemma 15.7 (vertex expansion: each edge is replaced by one `U`, the factor `q^{|E|/2}` being kept outside the
diagram. At a vertex `v` of degree `j` all its fields are multiplied, the cyclic list is split into
a plane binary tree on
the consecutive leaves, and at each node the two coordinate entries are multiplied by the signed coordinate product,
adding their charges modulo `h`), Section 15 (the leg expansion by isometries into words of pairs).

The letters are typed by degrees on the shores (`Degree N`, Section 15: the degree on its shore): the legs
have the signed unit degrees `∓1`, a carrier the canonical degree of its charge. A charge is a residue modulo the
period `N` of the charged carriers; the residue palette `Res` reads charges modulo its shore orders `N_s` (dividing
`N` in the record). In the residue palette the current of a port is its degree minus its mark grades,
and currents are conserved at every gadget, so each coupon below is a map between letters whose
charges add up. A legal input has `Σ r_i ≡ deg` only modulo `N_s`, so a vertex closes at a
charge in `N_s · ZMod N`: the counits are indexed by these charges.

`ExpansionTable R Pr Res N embed` names coupons of the datum `R` that carry the expanded diagram of
an input of the presentation `Pr` (coefficients read in `L` by `embed`), on the shore `s`
(`false` the left shore, `true` the right shore):

* `legLetter s d`: the letter `l(s, d)` of degree `d`, of dimension `q`, dual to `l(s, -d)`;
* `unitState s : [] → [l(s,0)]` and `counit s k : [l(s, N_s k)] → []` (all entries one), the charges `0` and
  `N_s k` at their canonical degrees;
* `node s a b : [l(s,a+b)] → [l(s,a), l(s,b)]` (the coordinate coproduct) and its adjoint form
  `nodeAdj s a b : [l(s,a), l(s,b)] → [l(s,a+b)]` (the coordinate product), for degrees `a`, `b`, the letter of the
  sum at the canonical degree of the sum of the charges; the charges add;
* `fieldEffect s i : [l(s,r_i)] → []`: the field `i` of the shore, of grade `r_i`, as an effect
  (a field of grade `r` is a state on `l(s,-r)`; its effect form is the bend by the cap);
* `edgeMap s : [l(s,-1)] → [l(!s,1)]`: a tree edge, entries `q^{-1/2} H` (`q^{-1/2}` the inverse
  of the fixed root), `H` read with the left colour first (`blockAt`);
* `edgeCap s : [l(s,-1), l(!s,-1)] → []`: an off-tree edge closed by a cap, entries `q^{-1/2} H`;
* `legIn s : [l(s,-1)] → [l(s,1), l(s,-1)]` and `legOut s`: the leg expansion of Section 15
  (`v ↦ σ ⊗ v` with a normalised state `σ` on the dual letter), an isometry and its adjoint,
  with `legOut ∘ legIn = I`.

The legs of the expanded diagram are the letters `l(s,-1)` on both shores.
The matrices are fixed by the laws, on the coupons of the one datum `R` (`couponMatrix`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted
open scoped BigOperators

variable {L : ExactFieldPresentation}

namespace RecordDatum

variable (R : RecordDatum L)

/-- The matrix of a coupon read on given input and output words. -/
def couponMatrix (k : Fin R.coupons) {u v : List (Fin R.letters)} (hin : R.couponIn k = u)
    (hout : R.couponOut k = v) : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim u) L.K := by
  subst hin hout
  exact R.coupon k

end RecordDatum

/-- The fields of the palette of a shore. -/
def shoreFields {q : ℕ} (Pr : Presentation q q) (s : Bool) : List (Fin q → Pr.field.K) :=
  if s then Pr.rightFields else Pr.leftFields

/-- The block entry for the colour `x` on the shore `s` and `y` on the other shore, the left
colour first. -/
def blockAt {q : ℕ} (Pr : Presentation q q) (s : Bool) (x y : Fin q) : Pr.field.K :=
  if s then Pr.block y x else Pr.block x y

/-- The grade of the field `i` of the shore `s`. -/
def shoreFieldGrade {q : ℕ} {Pr : Presentation q q} (Res : ResiduePalette Pr) :
    (s : Bool) → Fin (shoreFields Pr s).length → ℕ
  | false, i => Res.left_grade i
  | true, i => Res.right_grade i

/-- **The coupons of the expanded diagram** of an input of the presentation `Pr` with the residue
palette `Res` in the datum `R` (for Lemma 15.23), on letters typed by degrees (`Degree N`). -/
structure ExpansionTable (R : RecordDatum L) {q : ℕ} (Pr : Presentation q q)
    (Res : ResiduePalette Pr) (N : ℕ) [NeZero N] (embed : Pr.field.K →+* L.K) where
  legLetter : Bool → Degree N → Fin R.letters
  legDim : ∀ s d, R.letterDim (legLetter s d) = q
  dualCharge : ∀ s d, R.dual (legLetter s d) = legLetter s (-d)
  unitState : Bool → Fin R.coupons
  unitState_in : ∀ s, R.couponIn (unitState s) = []
  unitState_out : ∀ s, R.couponOut (unitState s) = [legLetter s (Degree.canon 0)]
  counit : Bool → ZMod N → Fin R.coupons
  counit_in : ∀ s k, R.couponIn (counit s k) = [legLetter s (Degree.canon ((Res.shoreOrder s : ZMod N) * k))]
  counit_out : ∀ s k, R.couponOut (counit s k) = []
  node : Bool → Degree N → Degree N → Fin R.coupons
  node_in : ∀ s a b, R.couponIn (node s a b) = [legLetter s (Degree.canon (a.charge + b.charge))]
  node_out : ∀ s a b, R.couponOut (node s a b) = [legLetter s a, legLetter s b]
  nodeAdj : Bool → Degree N → Degree N → Fin R.coupons
  nodeAdj_in : ∀ s a b, R.couponIn (nodeAdj s a b) = [legLetter s a, legLetter s b]
  nodeAdj_out : ∀ s a b, R.couponOut (nodeAdj s a b) = [legLetter s (Degree.canon (a.charge + b.charge))]
  fieldEffect : ∀ s, Fin (shoreFields Pr s).length → Fin R.coupons
  fieldEffect_in : ∀ s i,
    R.couponIn (fieldEffect s i) = [legLetter s (Degree.canon (shoreFieldGrade Res s i : ZMod N))]
  fieldEffect_out : ∀ s i, R.couponOut (fieldEffect s i) = []
  edgeMap : Bool → Fin R.coupons
  edgeMap_in : ∀ s, R.couponIn (edgeMap s) = [legLetter s Degree.negOne]
  edgeMap_out : ∀ s, R.couponOut (edgeMap s) = [legLetter (!s) Degree.one]
  edgeCap : Bool → Fin R.coupons
  edgeCap_in : ∀ s, R.couponIn (edgeCap s) = [legLetter s Degree.negOne, legLetter (!s) Degree.negOne]
  edgeCap_out : ∀ s, R.couponOut (edgeCap s) = []
  legIn : Bool → Fin R.coupons
  legIn_in : ∀ s, R.couponIn (legIn s) = [legLetter s Degree.negOne]
  legIn_out : ∀ s, R.couponOut (legIn s) = [legLetter s Degree.one, legLetter s Degree.negOne]
  legOut : Bool → Fin R.coupons
  legOut_in : ∀ s, R.couponIn (legOut s) = [legLetter s Degree.one, legLetter s Degree.negOne]
  legOut_out : ∀ s, R.couponOut (legOut s) = [legLetter s Degree.negOne]
  /-- The inverse of the fixed root `√q` (the factor of every edge). -/
  invRoot : L.K

namespace ExpansionTable

variable {R : RecordDatum L} {q : ℕ} {Pr : Presentation q q} {Res : ResiduePalette Pr} {N : ℕ} [NeZero N]
  {embed : Pr.field.K →+* L.K}
variable (T : ExpansionTable R Pr Res N embed)

/-- The colour of a coordinate of the letter `l(s, d)`. -/
def colour (s : Bool) (d : Degree N) (x : Fin (R.letterDim (T.legLetter s d))) :
    Fin q :=
  Fin.cast (T.legDim s d) x

/-- The dual of the leg letter `l(s, d)` has dimension `q`. -/
theorem dualDim (s : Bool) (d : Degree N) : R.letterDim (R.dual (T.legLetter s d)) = q := by
  rw [T.dualCharge]
  exact T.legDim s (-d)

/-- **The laws of the expanded diagram** (Lemma 15.7), with `root` the fixed `√q`:
the unit state and the counit are all ones, the node and its adjoint are the coordinate
coproduct and product, the field effects are the fields of the palette, the edge maps and edge
caps are `q^{-1/2} H`, the leg expansion is an isometry, the genuine caps of the legs are the colour
pairings. -/
structure Laws (root : L.K) : Prop where
  invRoot_mul : T.invRoot * root = 1
  unitState : ∀ s x,
    R.couponMatrix (T.unitState s) (T.unitState_in s) (T.unitState_out s) (x, ()) () = 1
  counit : ∀ s k x,
    R.couponMatrix (T.counit s k) (T.counit_in s k) (T.counit_out s k) () (x, ()) = 1
  node : ∀ s a b y z x,
    R.couponMatrix (T.node s a b) (T.node_in s a b) (T.node_out s a b) (y, (z, ())) (x, ()) =
      if T.colour s a y = T.colour s (Degree.canon (a.charge + b.charge)) x ∧
          T.colour s b z = T.colour s (Degree.canon (a.charge + b.charge)) x then 1
      else 0
  nodeAdj : ∀ s a b x y z,
    R.couponMatrix (T.nodeAdj s a b) (T.nodeAdj_in s a b) (T.nodeAdj_out s a b) (x, ())
        (y, (z, ())) =
      if T.colour s a y = T.colour s (Degree.canon (a.charge + b.charge)) x ∧
          T.colour s b z = T.colour s (Degree.canon (a.charge + b.charge)) x then 1
      else 0
  fieldEffect : ∀ s i x,
    R.couponMatrix (T.fieldEffect s i) (T.fieldEffect_in s i) (T.fieldEffect_out s i) () (x, ()) =
      embed ((shoreFields Pr s).get i (T.colour s _ x))
  edgeMap : ∀ s y x,
    R.couponMatrix (T.edgeMap s) (T.edgeMap_in s) (T.edgeMap_out s) (y, ()) (x, ()) =
      T.invRoot * embed (blockAt Pr s (T.colour s Degree.negOne x) (T.colour (!s) Degree.one y))
  edgeCap : ∀ s x y,
    R.couponMatrix (T.edgeCap s) (T.edgeCap_in s) (T.edgeCap_out s) () (x, (y, ())) =
      T.invRoot * embed (blockAt Pr s (T.colour s Degree.negOne x) (T.colour (!s) Degree.negOne y))
  leg_isometry : ∀ s, R.couponMatrix (T.legOut s) (T.legOut_in s) (T.legOut_out s) *
      R.couponMatrix (T.legIn s) (T.legIn_in s) (T.legIn_out s) = 1
  cap : ∀ s d (x : Fin (R.letterDim (R.dual (T.legLetter s d)))) (y : Fin (R.letterDim (T.legLetter s d))),
    R.cap (T.legLetter s d) () (x, (y, ())) = if Fin.cast (T.dualDim s d) x = T.colour s d y then 1 else 0

end ExpansionTable

end SymPlGH.Evaluation.Odd.Record
