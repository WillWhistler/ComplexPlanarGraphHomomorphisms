module

public import SymPlGH.Evaluation.Odd.Record.WordAlgebra

/-!
# The facts of the neutral category consumed by the phase program

See Section 15.

* `wordFun U`: the basis tuples of a word of pieces as functions of the positions.
* `permOp U σ`: the graded place permutation of the spin spaces of `U` by a permutation `σ` of the
  positions preserving the letters (zero otherwise); `classAverageOp U cls`: the average of `permOp`
  over the permutations preserving a class map `cls` and even on every class (`ClassEven`), the
  projection `ω(D)` of Lemma 15.24 onto the invariants of the alternating group of each class.
* `CornerFacts V` (Step 1): for every class map refining the letters of a word of live pieces, an actual
  neutral state whose fibre image is the coordinate vector of `classAverageOp`.
* `wordProd`, `cornerCut`: the product of states and the cut by a corner state on both sides.
* `ColouredGen`, `expWord`, `expState`, `routeMor`, `canonicalPlacement` (Lemma 15.24): class-labelled
  generator states, the exponent products `b_1^{n_1} ⋯ b_t^{n_t}`, the routing map of a placement by
  `moveLeft`, and the canonical stable placement with the transposition variants.
* `SpanningFacts V` (Step 3): a fixed finite list of class-labelled generators whose canonical placements,
  cut by `D` on both sides, span the corner states of a class projection.
* `PhaseSystemFacts V` (Lemmas 15.17 and 15.24): the pairing of two neutral states of one word is a scalar
  multiple of the unit cut.

The same notions at a member `C` of the phase calculation over an abstract action: `PhaseComp.CornerFacts`,
`PhaseComp.cornerCut`, `PhaseComp.ColouredGen`, `PhaseComp.expState`, `PhaseComp.routeMor`,
`PhaseComp.canonicalPlacement`, `PhaseComp.SpanningFacts` (on words of read pieces) and `PhaseComp.PhaseSystemFacts`.
At the verification data as one member the products, cuts and routing maps are those of the member (`wordProd_eq`,
`cornerCut_eq`, `routeMor_eq`) and `CornerFacts V` is the statement at the member (`cornerFacts_iff`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix Equiv
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteMatrix siteKron WordSiteIdx)
open RecordDatum
open scoped BigOperators

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerShared R laws)

/-- The spin spaces of the pieces as a graded index family. -/
abbrev spinFamily : Fin V.pieces → Type := fun a => Fin (V.spin a)

/-- The degrees of the spin basis vectors. -/
def spinDeg : ∀ a, V.spinFamily a → ZMod 2 := fun a s => V.parity a s.val

/-- The basis tuple of a word as a function of the positions. -/
def wordFunTo : ∀ (U : List (Fin V.pieces)), WordIdx V.spin U → PosIdx V.spinFamily U.get
  | [], _ => fun i => i.elim0
  | a :: U, s => fun i => Fin.cases (motive := fun i => V.spinFamily ((a :: U).get i)) s.1
      (fun j => wordFunTo U s.2 j) i

/-- The function of the positions as a basis tuple. -/
def wordFunOf : ∀ (U : List (Fin V.pieces)), PosIdx V.spinFamily U.get → WordIdx V.spin U
  | [], _ => ()
  | _ :: U, f => (f 0, wordFunOf U fun j => f j.succ)

/-- **Basis tuples of a word are functions of the positions.** -/
def wordFun (U : List (Fin V.pieces)) : WordIdx V.spin U ≃ PosIdx V.spinFamily U.get where
  toFun := V.wordFunTo U
  invFun := V.wordFunOf U
  left_inv := by
    induction U with
    | nil => intro s; rfl
    | cons a U ih =>
      intro s
      simp only [wordFunOf, wordFunTo]
      exact Prod.ext rfl (ih s.2)
  right_inv := by
    induction U with
    | nil => intro f; funext i; exact i.elim0
    | cons a U ih =>
      intro f
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · simp only [wordFunOf, wordFunTo, Fin.cases_succ]
        exact congrFun (ih fun j => f j.succ) j

/-- **The graded place permutation of the spin spaces of a word** by a permutation of the positions
preserving the letters (zero for a permutation that does not). -/
def permOp (U : List (Fin V.pieces)) (σ : Perm (Fin U.length)) :
    Matrix (WordIdx V.spin U) (WordIdx V.spin U) ℂ :=
  if h : ∀ i, U.get (σ⁻¹ i) = U.get i then
    (permMat V.spinFamily V.spinDeg U.get U.get σ fun i => (h i).symm).submatrix (V.wordFun U) (V.wordFun U)
  else 0

end VerShared

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

/-- A permutation of the positions preserving a class map and even on every class (an element of the
product of the alternating groups of the classes). -/
def ClassEven {n : ℕ} {C : Type} [DecidableEq C] (cls : Fin n → C) (σ : Perm (Fin n)) : Prop :=
  ∃ h : ∀ i, cls (σ i) = cls i,
    ∀ c, Perm.sign (σ.subtypePerm (p := fun i => cls i = c) fun i => by rw [h i]) = 1

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerShared R laws)
open VerificationData (ClassEven)

open Classical in
/-- The permutations of the positions preserving a class map and even on every class. -/
def classPerms (U : List (Fin V.pieces)) {C : Type} [DecidableEq C] (cls : Fin U.length → C) :
    Finset (Perm (Fin U.length)) :=
  Finset.univ.filter fun σ => ClassEven cls σ

/-- **The projection of Lemma 15.24 in the fibre**: the average of the graded place permutations
over the product of the alternating groups of the classes. -/
def classAverageOp (U : List (Fin V.pieces)) {C : Type} [DecidableEq C] (cls : Fin U.length → C) :
    Matrix (WordIdx V.spin U) (WordIdx V.spin U) ℂ :=
  ((V.classPerms U cls).card : ℂ)⁻¹ • ∑ σ ∈ V.classPerms U cls, V.permOp U σ

end VerShared

namespace VerificationData
open VerShared (classAverageOp opCoords)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

/-- **The corner projections of the words of live pieces are actual** (Lemma 15.24: `D_I` is a linear combination of
structural states, hence a neutral algebra element). -/
def CornerFacts : Prop :=
  ∀ (U : List (Fin V.pieces)) (C : Type) [Fintype C] [DecidableEq C] (cls : Fin U.length → C),
    (∀ i j, cls i = cls j → U.get i = U.get j) → V.LiveWord U →
      ∃ D : V.NMor [] U, D.ω = opCoords U (V.classAverageOp U cls)

/-- The product of two states of a word in its neutral algebra. -/
def wordProd {U : List (Fin V.pieces)} (p q : V.NMor [] U) : V.NMor [] U :=
  (NMor.wordMul V U).comp (p.tensor q)

/-- The cut `D f D` of a state by a state on both sides. -/
def cornerCut {U : List (Fin V.pieces)} (D f : V.NMor [] U) : V.NMor [] U :=
  V.wordProd (V.wordProd D f) D

/-! ## The canonical spanning family (Lemma 15.24) -/

/-- **A generator state with class labels**: a state of a word whose positions carry classes over the
letters of the word. -/
structure ColouredGen (C : Type) (letterOf : C → Fin V.pieces) where
  word : List (Fin V.pieces)
  colour : Fin word.length → C
  colour_letter : ∀ p, letterOf (colour p) = word.get p
  state : V.NMor [] word

variable {V}

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerShared R laws)
variable {V}

/-- A word repeated `k` times. -/
def repWord (w : List (Fin V.pieces)) : ℕ → List (Fin V.pieces)
  | 0 => []
  | k + 1 => w ++ repWord w k

end VerShared

namespace VerificationData
open VerShared (repWord)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)
variable {V}

/-- The classes of a word repeated `k` times. -/
def repColours {C : Type} (c : List C) : ℕ → List C
  | 0 => []
  | k + 1 => c ++ repColours c k

variable (V) in
/-- The `k`-th tensor power of a state. -/
def repState {w : List (Fin V.pieces)} (f : V.NMor [] w) : ∀ k : ℕ, V.NMor [] (repWord w k)
  | 0 => NMor.id V []
  | k + 1 => f.tensor (repState f k)

/-- The word `w_1^{k_1} ⋯ w_t^{k_t}` of an exponent list. -/
def expWord {C : Type} {letterOf : C → Fin V.pieces} :
    List (V.ColouredGen C letterOf) → List ℕ → List (Fin V.pieces)
  | g :: gs, k :: ks => repWord g.word k ++ expWord gs ks
  | _, _ => []

/-- The classes of the word of an exponent list. -/
def expColours {C : Type} {letterOf : C → Fin V.pieces} :
    List (V.ColouredGen C letterOf) → List ℕ → List C
  | g :: gs, k :: ks => repColours (List.ofFn g.colour) k ++ expColours gs ks
  | _, _ => []

variable (V) in
/-- **The exponent product** `b_1^{k_1} ⋯ b_t^{k_t}`, the tensor product of the generator states in
generator order. -/
def expState {C : Type} {letterOf : C → Fin V.pieces} :
    ∀ (gs : List (V.ColouredGen C letterOf)) (ks : List ℕ), V.NMor [] (expWord gs ks)
  | g :: gs, k :: ks => (repState V g.state k).tensor (expState gs ks)
  | [], _ => NMor.id V []
  | _ :: _, [] => NMor.id V []

variable (V) in
/-- A map whose source word is rewritten along an equality of words. -/
def NMor.castSrc {W W' X : List (Fin V.pieces)} (h : W = W') (f : V.NMor W' X) : V.NMor W X :=
  h ▸ f

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerShared R laws)
variable {V}

/-- A word splits at position `q` as its first `q` pieces, the piece `u` there, and the rest. -/
theorem word_split (W : List (Fin V.pieces)) (q : ℕ) (u : Fin V.pieces) (hq : q < W.length)
    (hu : W[q] = u) : W = W.take q ++ u :: W.drop (q + 1) := by
  rw [← hu, ← List.drop_eq_getElem_cons hq, List.take_append_drop]

end VerShared

namespace VerificationData
open VerShared (classAverageOp opCoords word_split)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)
variable {V}

variable (V) in
/-- **The routing map of a placement**: for a word `W`, a target word `U` and, for each position of
`U` in order, the position of `W` of the letter sent there (`ord`), the structural map `W → U` that
carries these letters to the front one after the other by `moveLeft` (`none` if `ord` is not a
letter-preserving bijection of the positions). -/
def routeMor : ∀ (W U : List (Fin V.pieces)), List ℕ → Option (V.NMor W U)
  | W, [], [] => if h : W = [] then some (NMor.castSrc V h (NMor.id V [])) else none
  | W, u :: U, q :: ord =>
      if h : q < W.length ∧ W[q]? = some u then
        (routeMor (W.take q ++ W.drop (q + 1)) U
            (ord.map fun r => if r < q then r else r - 1)).map fun φ =>
          ((NMor.id V [u]).tensor φ).comp
            (NMor.castSrc V (word_split W q u h.1 (by
              have h2 := h.2
              rw [List.getElem?_eq_getElem h.1] at h2
              exact Option.some.inj h2)) (NMor.moveLeft V u (W.take q) (W.drop (q + 1))))
      else none
  | _, _, _ => none

/-- The rank of a position among the positions of its class (the number of earlier positions of the
same class). -/
def classRank {n : ℕ} {C : Type} [DecidableEq C] (cls : Fin n → C) (i : Fin n) : ℕ :=
  ((List.finRange n).filter fun j => j < i ∧ cls j = cls i).length

/-- The number of positions of a class. -/
def classCount {n : ℕ} {C : Type} [DecidableEq C] (cls : Fin n → C) (c : C) : ℕ :=
  ((List.finRange n).filter fun j => cls j = c).length

/-- The rank after the transposition variant: for a class with `b c` and at least two positions the
first two ranks are exchanged. -/
def swappedRank {n : ℕ} {C : Type} [DecidableEq C] (cls : Fin n → C) (b : C → Bool) (i : Fin n) : ℕ :=
  let r := classRank cls i
  if b (cls i) ∧ 2 ≤ classCount cls (cls i) then (if r = 0 then 1 else if r = 1 then 0 else r) else r

/-- The position of the `r`-th occurrence of `c` in a list (the length of the list if there is none). -/
def nthIndexOf {C : Type} [DecidableEq C] : List C → C → ℕ → ℕ
  | [], _, _ => 0
  | x :: xs, c, r =>
      if x = c then (if r = 0 then 0 else nthIndexOf xs c (r - 1) + 1) else nthIndexOf xs c r + 1

variable (V) in
/-- **The canonical placement of Lemma 15.24** (Section 15): for an exponent vector `n` and a choice
`b` of transposition variants, the exponent product `b_1^{n_1} ⋯ b_t^{n_t}` carried to `U` by the
stable placement sending the `r`-th factor position of class `c` to the `r`-th position of class `c`
of `U` (the first two exchanged on the classes with `b c`), if the class counts fit. -/
def canonicalPlacement {C : Type} [Fintype C] [DecidableEq C] {letterOf : C → Fin V.pieces}
    (U : List (Fin V.pieces)) (cls : Fin U.length → C) (gens : List (V.ColouredGen C letterOf)) :
    (Fin gens.length → ℕ) × (C → Bool) → Option (V.NMor [] U)
  | (n, b) =>
    let ks := List.ofFn n
    let col := expColours gens ks
    if ∀ c, col.count c = classCount cls c then
      (routeMor V (expWord gens ks) U
          (List.ofFn fun i => nthIndexOf col (cls i) (swappedRank cls b i))).map
        fun φ => φ.comp (expState V gens ks)
    else none

variable (V)

end VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace PhaseComp

open VerificationData (repColours classCount nthIndexOf swappedRank)
open VerShared (repWord word_split)

variable {V : VerShared R laws} {A : PhaseAction V} (C : PhaseComp A)

/-! ## The facts at a member of the phase calculation -/

/-- **The corner projections of the words of read pieces are actual at the member** (Section 15). -/
def CornerFacts : Prop :=
  ∀ (U : List (Fin V.pieces)) (Cl : Type) [Fintype Cl] [DecidableEq Cl] (cls : Fin U.length → Cl),
    (∀ i j, cls i = cls j → U.get i = U.get j) → C.LiveWord U →
      ∃ D : C.NMor [] U, D.ω = V.opCoords U (V.classAverageOp U cls)

variable {C}

/-- The cut `D f D` of a state by a state on both sides. -/
def cornerCut {U : List (Fin V.pieces)} (D f : C.NMor [] U) : C.NMor [] U := wordProd (wordProd D f) D

variable (C)

/-- **A generator state with class labels** at the member: a state of a word whose positions carry classes over the
letters of the word. -/
structure ColouredGen (Cl : Type) (letterOf : Cl → Fin V.pieces) where
  word : List (Fin V.pieces)
  colour : Fin word.length → Cl
  colour_letter : ∀ p, letterOf (colour p) = word.get p
  state : C.NMor [] word

/-- The `k`-th tensor power of a state. -/
def repState {w : List (Fin V.pieces)} (f : C.NMor [] w) : ∀ k : ℕ, C.NMor [] (repWord w k)
  | 0 => NMor.id C []
  | k + 1 => f.tensor (repState f k)

variable {C}

/-- The word `w_1^{k_1} ⋯ w_t^{k_t}` of an exponent list. -/
def expWord {Cl : Type} {letterOf : Cl → Fin V.pieces} : List (C.ColouredGen Cl letterOf) → List ℕ →
    List (Fin V.pieces)
  | g :: gs, k :: ks => repWord g.word k ++ expWord gs ks
  | _, _ => []

/-- The classes of the word of an exponent list. -/
def expColours {Cl : Type} {letterOf : Cl → Fin V.pieces} : List (C.ColouredGen Cl letterOf) → List ℕ → List Cl
  | g :: gs, k :: ks => repColours (List.ofFn g.colour) k ++ expColours gs ks
  | _, _ => []

variable (C)

/-- **The exponent product** `b_1^{k_1} ⋯ b_t^{k_t}`, the tensor product of the generator states in generator
order. -/
def expState {Cl : Type} {letterOf : Cl → Fin V.pieces} :
    ∀ (gs : List (C.ColouredGen Cl letterOf)) (ks : List ℕ), C.NMor [] (expWord gs ks)
  | g :: gs, k :: ks => (repState C g.state k).tensor (expState gs ks)
  | [], _ => NMor.id C []
  | _ :: _, [] => NMor.id C []

/-- A map whose source word is rewritten along an equality of words. -/
def NMor.castSrc {W W' X : List (Fin V.pieces)} (h : W = W') (f : C.NMor W' X) : C.NMor W X := h ▸ f

/-- **The routing map of a placement** at the member: the structural map `W → U` carrying the letters at the
positions `ord` to the front one after the other by `moveLeft`. -/
def routeMor : ∀ (W U : List (Fin V.pieces)), List ℕ → Option (C.NMor W U)
  | W, [], [] => if h : W = [] then some (NMor.castSrc C h (NMor.id C [])) else none
  | W, u :: U, q :: ord =>
      if h : q < W.length ∧ W[q]? = some u then
        (routeMor (W.take q ++ W.drop (q + 1)) U (ord.map fun r => if r < q then r else r - 1)).map fun φ =>
          ((NMor.id C [u]).tensor φ).comp
            (NMor.castSrc C (word_split W q u h.1 (by
              have h2 := h.2
              rw [List.getElem?_eq_getElem h.1] at h2
              exact Option.some.inj h2)) (NMor.moveLeft C u (W.take q) (W.drop (q + 1))))
      else none
  | _, _, _ => none

/-- **The canonical placement of Lemma 15.24** (Section 15) at the member. -/
def canonicalPlacement {Cl : Type} [Fintype Cl] [DecidableEq Cl] {letterOf : Cl → Fin V.pieces}
    (U : List (Fin V.pieces)) (cls : Fin U.length → Cl) (gens : List (C.ColouredGen Cl letterOf)) :
    (Fin gens.length → ℕ) × (Cl → Bool) → Option (C.NMor [] U)
  | (n, b) =>
    let ks := List.ofFn n
    let col := expColours gens ks
    if ∀ c, col.count c = classCount cls c then
      (routeMor C (expWord gens ks) U
          (List.ofFn fun i => nthIndexOf col (cls i) (swappedRank cls b i))).map
        fun φ => φ.comp (expState C gens ks)
    else none

end PhaseComp

namespace VerificationData

variable {V : VerificationData R laws}

/-! ## The verification data as one member -/

/-- The product of two states at the verification data is the one at the verification data as a member. -/
theorem wordProd_eq {U : List (Fin V.pieces)} (p q : V.NMor [] U) :
    PhaseComp.wordProd (C := V.phaseComp) p q = V.wordProd p q := by
  show (PhaseComp.NMor.wordMul V.phaseComp U).comp (p.tensor q) = (NMor.wordMul V U).comp (p.tensor q)
  rw [NMor.wordMul_eq]
  rfl

/-- The routing map at the verification data is the one at the verification data as a member. -/
theorem routeMor_eq : ∀ (W U : List (Fin V.pieces)) (ord : List ℕ),
    PhaseComp.routeMor V.phaseComp W U ord = V.routeMor W U ord
  | W, [], [] => by
    unfold PhaseComp.routeMor routeMor
    split_ifs with h
    · subst h
      rfl
    · rfl
  | W, u :: U, q :: ord => by
    unfold PhaseComp.routeMor routeMor
    split_ifs with h
    · rw [routeMor_eq]
      cases V.routeMor (W.take q ++ W.drop (q + 1)) U (ord.map fun r => if r < q then r else r - 1) with
      | none => rfl
      | some φ =>
        show some (((PhaseComp.NMor.id V.phaseComp [u]).tensor φ).comp _) = some (((NMor.id V [u]).tensor φ).comp _)
        rw [← NMor.moveLeft_eq]
        rfl
    · rfl
  | _, [], _ :: _ => rfl
  | _, _ :: _, [] => rfl

end VerificationData

end SymPlGH.Evaluation.Odd.Record
