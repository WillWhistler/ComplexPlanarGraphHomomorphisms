module

public import SymPlGH.Decision.Compile.Bal.Graded.OddSupplyLift
public import SymPlGH.Decision.Compile.Bal.OddBranchB
public import SymPlGH.Decision.Loops.Cut.OddBounds
public import SymPlGH.Decision.Bounded.PairSumInts
public import SymPlGH.Decision.Compile.Bal.OddPal.Carrier
public import SymPlGH.Decision.Compile.Bal.OddPal.RecordFibres
public import SymPlGH.Decision.Compile.Bal.OrdPal.RepSem
public import SymPlGH.Decision.ReplicaDatum.TwoPort
public import SymPlGH.Decision.ReplicaDatum.MixedTwoPort
public import SymPlGH.Decision.Compile.Bal.FlatE
public import SymPlGH.Decision.Spaces.Pair.TwistLines
public import SymPlGH.Decision.Loops.Cut.OddW
public import SymPlGH.Evaluation.Symmetric.ReadingUnitIdeal

@[expose] public section

attribute [local simp] Function.swap

/-!
# The inputs of the generic odd column supply

Section 44, Theorem 44.4, Section 43 and Theorems 41.3 and 45.2. The listed data of the sorted odd
branch at a realization (`OddListData`) are produced from the
following inputs, stated in the ambient category `C` of the detector data and its realization `G`, and in a second
category `Cw` of words in the carriers with its realization `Gw`:

* **the cyclic datum** `cc` of the certificate of Lemma 45.1;
* **the letters, positions and charts of the natural category** (`OddW`, Section 44), from which the cut setting, the
  loop graph and its facts of Section 44 follow (`OddW.cutFacts`, `OddW.loopLetterFacts`);
* **the table data** (Theorems 43.9 and 44.4): a chain datum in `Cw`, carried into the ambient by a
  dagger tensor functor
  `E` whose comparison maps are natural for the detectors, the letters of the chain datum going to the carriers `W`,
  `Wᵛ` of the natural category, with unitaries `G (E X) ≅ Gw X` natural and compatible with the tensorators
  (Section 44: the actual maps live on the products of letters, the formal sums are added afterwards); twisted lines
  over the chain datum realized by `Gw`, and the leaves `U_g = σ̂ π_g^*`, grouped by the leaf rows of the column form
  (`OddLeafRow`: the encoded palette states, their bent adjoints and the bent identities of the sorts, and the empty
  state); every product `u^† U` of two expressions on one line is the realization of an actual map (the full-power
  lift of Theorem 44.4), the images of the actual idempotents of the words pass the detectors (Lemma 15.16), the
  normalized passage tuples at the realized passages of the detectors (`tabPassages`) lie in a list of length at most
  `n` (Theorems 43.9 and 44.4), and the images of the cups of the carriers are natural (Section 44);
* **the encodings** (Section 43, `j(p) = η ⊗ p`; Theorem 44.2): vectors of the realized carriers, one per literal
  coordinate, orthonormal over the reference from the right, fixed by every twisted unitary of the
  lines (Lemma 13.27) and
  carrying the literal cups to the realized cups; the encodings `ι_{s,u}` of the sorts into carrier words,
  isometries; the columns of the leaves of a row sum to the encoded literal state of the row (Theorem 43.9);
* **the native states of the realized words** (`natStates`, Theorem 44.4: the span of the native diagrams at the
  boundary; the column of an expression is a restricted actual map evaluated at the unit of its line, so the native
  states are in general twisted by the slot automorphisms and not central) and **the odd realization** on them
  (`OddFibreRealization`, Sections 15 and 44): the realized natural maps between carrier words carry the
  native states along, the column of every expression is a native state, and every native state of the tested word
  `W^{2h}`, decoded by the adjoint of the encoding and pulled back by `ι_{L,0} ⊗ ι_{L,0}`, is the row-major chart of a
  generated state of the placed alphabet;
* **the replica** of the cyclic datum of the sheet (Section 41, the synchronised power): its finite raw type, the
  roots, the digit exponents and the mixed replica over the replicated datum, with the colours of the certificate;
* **the sizes** of the realized carriers and of the chains (Theorem 44.4).

`encVec` encodes a literal vector on a carrier word (row-major, the first letter most significant, as `fkron`) and
`wordEnc` is the encoding `J_X` of a carrier word as a flat matrix; `OddLeafRow` and `leafWordD`, `leafLit` give the
leaf rows of the column form with their carrier words and literal states (as the tokens of `oddLeafD` evaluate,
`odd_leafRow`), and `testedPull` the pull back `ι_{L,0} ⊗ ι_{L,0}` of the tested pair `V_{L,0} V_{L,0}` from `V^{2h}`.
`conjPassage` carries a passage along a unitary, and `tabPassages` are the realized passages of the detectors of the
ambient through the images of the carrier words, carried to their realizations in `Cw`.
-/

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open CategoryTheory MonoidalCategory Matrix MulOpposite
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal
open SymPlGH.Decision.Compile.Bal.OddPal SymPlGH.Decision.Compile.Bal.Graded SymPlGH.Decision.Branch
open SymPlGH.Decision.Run SymPlGH.Decision.Diagram SymPlGH.Decision.Loops.Cut
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat
open SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Replica SymPlGH.Decision.ReplicaDatum
open SymPlGH.Decision.Arithmetic (DetectsTorsion)
open SymPlGH.TwoSorted (Presentation ResiduePalette FramedProductData FramedCyclicPresentation)
open PlanarCounting.Statement (ExactFieldPresentation)

universe u v

/-! ### Flat vectors and matrices of the realization -/

section Flat

variable {α β : Type} [Fintype α] [Fintype β]

/-- The flat column of a vector in the coordinates of a realized object. -/
def vecFlat (v : α → ℂ) : FM := fun i j =>
  if h : i < Fintype.card α ∧ j = 0 then v ((Fintype.equivFin α).symm ⟨i, h.1⟩) else 0

end Flat

/-! ### The leaf rows of the column form -/

section Rows

variable (cc : CycCode) [NeZero cc.2.2.1]

/-- The coordinates of a literal letter (`q = n^d` of them). -/
abbrev litC : Type := Fin (repDeg cc) → Fin cc.2.2.1

/-- The literal size `q = n^d` of the carriers. -/
abbrev litQ : ℕ := cc.2.2.1 ^ repDeg cc

/-- **The leaf rows of the column form** (Section 43 with Theorem 44.2; `oddLeafD`): the encoded
state of a palette slot, the
bent encoded adjoint of a palette slot, and the bent encoded identity of a sort. -/
abbrev OddLeafRow : Type := Fin (oddGens cc).length ⊕ Fin (oddGens cc).length ⊕ OddSort (2 ^ (cc.1 + 1))

/-- The word of the sorts of the generator of a palette slot. -/
def palWord (k : Fin (oddGens cc).length) : Word (OddSort (2 ^ (cc.1 + 1)) ⊕ Empty) :=
  wT (sortO cc) ((oddGens cc)[k].zsorts (2 ^ (cc.1 + 1)))

/-- The literal state of a palette slot at `ζ = exp(2πi/2^t)`. -/
def palState (k : Fin (oddGens cc).length) : FM :=
  SymPlGH.Decision.Diagram.flat (C := litC cc) (oddGens cc)[k].len 0
    fun ys _ => ogState cc (repDeg cc) (oddGens cc)[k] ys

/-- The literal state of the palette slot `k`, at any index (`0` beyond the palette). -/
def palStateD (k : ℕ) : FM :=
  SymPlGH.Decision.Diagram.flat (C := litC cc) ((oddGens cc).getD k .unit).len 0
    fun ys _ => ogState cc (repDeg cc) ((oddGens cc).getD k .unit) ys

/-- **The literal cups of the carriers** (`oddCupsOK`): the palette cup of `V_{L,1}` on `V Vᵛ` (slot `1`) for the
letter `W` (`false`), and of `V_{L,-1}` on `Vᵛ V` (slot `h - 1`) for `Wᵛ` (`true`). -/
def cupLit (b : Bool) : FM := palStateD cc (if b then 2 ^ (cc.1 + 1) - 1 else 1)

/-- **The carrier word of a leaf row** in the letters of the chain datum (`false` the letter `W`, `true` the letter
`Wᵛ`): `W^{|Y|}` for the encoded state, `(Wᵛ)^{|X|}` for the bent adjoint, `(Wᵛ)^k W^k` for the bent identity of a
sort encoded in `V^k`, and the empty word for the empty state. -/
def leafWordD : Option (OddLeafRow cc) → List Bool
  | none => []
  | some (.inl k) => List.replicate (nK cc (palWord cc k)) false
  | some (.inr (.inl k)) => List.replicate (nK cc (palWord cc k)) true
  | some (.inr (.inr y)) => List.replicate (sortK cc y) true ++ List.replicate (sortK cc y) false

/-- The encodings of the sorts as a family on the letters of the sorts. -/
def sortEnc (iota : OddSort (2 ^ (cc.1 + 1)) → FM) : OddSort (2 ^ (cc.1 + 1)) ⊕ Empty → FM :=
  Sum.elim iota fun e => e.elim

/-- **The literal state of a leaf row** (Theorem 43.4, `σ_p = (1 ⊗ ι_Y p ι_X^*) cup`, as the tokens of `oddLeafD`
evaluate): the bent encoding of the palette state, of its adjoint, or of the identity of a sort, through the
encodings `iota` of the sorts; `1` for the empty state. -/
def leafLit (iota : OddSort (2 ^ (cc.1 + 1)) → FM) : Option (OddLeafRow cc) → FM
  | none => fid 1
  | some (.inl k) => bendF (litC cc) 0 (nK cc (palWord cc k))
      (carConj (oddNL cc) (carNL cc) (sortEW cc) (sortEnc cc iota) .empty (palWord cc k) (palState cc k))
  | some (.inr (.inl k)) => bendF (litC cc) (nK cc (palWord cc k)) 0
      (carConj (oddNL cc) (carNL cc) (sortEW cc) (sortEnc cc iota) (palWord cc k) .empty
        (fadj (wsize (oddNL cc) (palWord cc k)) 1 (palState cc k)))
  | some (.inr (.inr y)) => bendF (litC cc) (sortK cc y) (sortK cc y)
      (carConj (oddNL cc) (carNL cc) (sortEW cc) (sortEnc cc iota) (.letter (sortO cc y)) (.letter (sortO cc y))
        (fid (litQ cc)))

/-- **The pull back of the tested pair** (Theorem 44.2: both letters are pulled back): `ι_{L,0} ⊗ ι_{L,0}`. -/
def testedPull (iota : OddSort (2 ^ (cc.1 + 1)) → FM) : FM :=
  fkron (litQ cc ^ sortK cc eS) (litQ cc) (litQ cc ^ sortK cc eS) (litQ cc) (iota eS) (iota eS)

end Rows

/-! ### Encoded literal vectors on carrier words -/

section Enc

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-- **The encoded literal vector on a carrier word** (Section 43, `j(p) = η ⊗ p` with `j(p) ⋆ j(q) = j(p ⊗ q)`): the
column `σ` with `q^{|T|}` rows, row-major in the letters of `T` (the first letter most significant), spread over the
balanced products of the encodings of the letters, carried into the realized word by the tensorators. -/
def encVec (G : BimFunctor d F) (D : ChainData d act) {q : ℕ}
    (enc : ∀ b, Fin q → (G.obj (D.letter b)).bim.ι → ℂ) :
    ∀ T : List Bool, FM → (G.obj (D.wordObj T)).bim.ι → ℂ
  | [], σ => σ 0 0 • (mat G.ε.hom *ᵥ unitVec F)
  | b :: T, σ => mat (G.μ (D.letter b) (D.wordObj T)).hom *ᵥ ∑ i : Fin q,
      balancedVec (enc b i) (encVec G D enc T fun r c => σ (i * q ^ T.length + r) c)

/-- **The encoding of a carrier word** (Section 43, `J_X`): the flat matrix of `q^{|T|}` columns whose column `x` is the
encoding on `T` of the literal basis vector `e_x` (row-major), in the coordinates of the realized word. -/
def wordEnc (G : BimFunctor d F) (D : ChainData d act) {q : ℕ}
    (enc : ∀ b, Fin q → (G.obj (D.letter b)).bim.ι → ℂ) (T : List Bool) : FM :=
  fun i x => if x < q ^ T.length then vecFlat (encVec G D enc T fun r _ => if r = x then 1 else 0) i 0 else 0

end Enc

/-! ### Passages carried along unitaries -/

section Passages

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-- **A passage carried along a unitary**: the passage of `X` through `Y'` that passes through `Y` in between. -/
def conjPassage {X Y Y' : BimCat F} (φ : Y ≅ Y') (hφ : adj φ.hom = φ.inv) (p : Passage bimMonoidalDagger X Y) :
    Passage bimMonoidalDagger X Y' where
  map := X ◁ φ.inv ≫ p.map ≫ φ.hom ▷ X
  unitary_left := by
    have h1 : bimMonoidalDagger.adjoint φ.hom = φ.inv := hφ
    have h2 : bimMonoidalDagger.adjoint φ.inv = φ.hom := by
      rw [← h1]; exact bimMonoidalDagger.adjoint_adjoint _
    rw [bimMonoidalDagger.adjoint_comp, bimMonoidalDagger.adjoint_comp, bimMonoidalDagger.adjoint_whiskerRight,
      bimMonoidalDagger.adjoint_whiskerLeft, h1, h2]
    simp only [Category.assoc]
    rw [← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight, Category.id_comp, ← Category.assoc p.map,
      p.unitary_left, Category.id_comp, ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id,
      MonoidalCategory.whiskerLeft_id]
  unitary_right := by
    have h1 : bimMonoidalDagger.adjoint φ.hom = φ.inv := hφ
    have h2 : bimMonoidalDagger.adjoint φ.inv = φ.hom := by
      rw [← h1]; exact bimMonoidalDagger.adjoint_adjoint _
    rw [bimMonoidalDagger.adjoint_comp, bimMonoidalDagger.adjoint_comp, bimMonoidalDagger.adjoint_whiskerRight,
      bimMonoidalDagger.adjoint_whiskerLeft, h1, h2]
    simp only [Category.assoc]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id,
      Category.id_comp, ← Category.assoc (bimMonoidalDagger.adjoint p.map), p.unitary_right, Category.id_comp,
      ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {Cw : Type} [Category.{v} Cw] [MonoidalCategory Cw] [Preadditive Cw] [Linear ℂ Cw]
  [MonoidalPreadditive Cw] [MonoidalLinear ℂ Cw] {dw : MonoidalDagger Cw} {act : ActualClass dw}

/-- **The realized passages of a detector of the ambient through the carrier words of a table** (Theorem 43.9,
unitary passages `r^X_T` on carrier words; Theorem 44.4, with the detectors): the passage of the detector through the
image of the word, realized by `G` and carried to the realization of the word in `Cw` by the unitary. -/
def tabPassages (G : BimFunctor d F) (E : Cw ⥤ C) {D : ChainData dw act} {Gw : BimFunctor dw F}
    (ψ : ∀ X : Cw, G.obj (E.obj X) ≅ Gw.obj X) (hψ : ∀ X, adj (ψ X).hom = (ψ X).inv) (Tl : TwistLines D Gw)
    (m : ℕ) (ll : Fin m → Tl.Gl) (lw : Fin m → List Bool)
    (lst : ∀ i, lineObj F (Tl.aut (ll i)) ⟶ Gw.obj (D.wordObj (lw i))) (X : DetectorPassage d) :
    WordPassages bimMonoidalDagger (Tl.lineData m ll lw lst) :=
  ⟨G.obj X.obj, fun T => conjPassage (ψ (D.wordObj T)) (hψ _) (G.realizePassage (X.passageAt (E.obj (D.wordObj T))))⟩

end Passages

/-! ### The odd realization at the realized words -/

section Fibres

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {Cw : Type} [Category.{v} Cw] [MonoidalCategory Cw] [Preadditive Cw] [Linear ℂ Cw]
  [MonoidalPreadditive Cw] [MonoidalLinear ℂ Cw] {dw : MonoidalDagger Cw} {act : ActualClass dw}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

variable {q : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀} {Λ : Type} {Al : Alphabet Λ}

/-- **The odd realization at the realized carrier words** (Section 44, Theorems 44.2 and 44.4; Section 15), at native
states `natStates T` of the realized carrier words (Theorem 44.4: the span of the native diagrams at the boundary): the
realized natural maps of the ambient between the images of carrier words, carried to the realizations in `Cw` by the
unitaries, carry the native states along (Section 44: the ambient arrows are the spans of the native diagrams); the
column of every expression of the table is a native state (Theorem 44.4: each column is a restricted actual map up to
scale evaluated at the unit of its line; the column of an expression on the line of `g` is twisted by `a_g`, so the
native states are not central in general); the tested word `V_ℓ V_ℓ'` is the realized word of the word `Y` of the
alphabet `Al` placed by `Bk`; and every native state of the tested carrier word `T₀`, read by the adjoint of the
encoding `J₀` of `T₀` and pulled back by `Pi` (`ι_{L,0} ⊗ ι_{L,0}`, Theorem 44.2), is the row-major chart of a
generated state of `Y` (Theorem 44.4: the unit and its adjoint, the free presentations and the decoding are native on
the ambient legs). -/
structure OddFibreRealization (G : BimFunctor d F) (Od : OddDetectorData d) (E : Cw ⥤ C) (D : ChainData dw act)
    (Gw : BimFunctor dw F) (ψ : ∀ X : Cw, G.obj (E.obj X) ≅ Gw.obj X) (Tl : TwistLines D Gw) (m : ℕ)
    (ll : Fin m → Tl.Gl) (lw : Fin m → List Bool) (lst : ∀ i, lineObj F (Tl.aut (ll i)) ⟶ Gw.obj (D.wordObj (lw i)))
    (natStates : ∀ T : List Bool, Submodule ℂ ((Gw.obj (D.wordObj T)).bim.ι → ℂ))
    (T₀ : List Bool) (J₀ Pi : FM) (Dr : FramedProductData P₀ R₀) (Bk : BankLetters Al Dr.residuePalette)
    (Y : Word Λ) (ℓ ℓ' : Letter Dr.residuePalette) : Prop where
  /-- **The realized natural maps between the images of carrier words carry the native states along.** -/
  corner : ∀ (X Y' : List Bool) (f : E.obj (D.wordObj X) ⟶ E.obj (D.wordObj Y')), (∀ x, (Od.Xs x).Natural f) →
    ∀ v ∈ natStates X, mat ((ψ _).inv ≫ G.map f ≫ (ψ _).hom) *ᵥ v ∈ natStates Y'
  /-- **The palette field**: the column of every expression of the table is a native state of its word. -/
  palette : ∀ (g : Tl.Gl) (e : LineExpr (Tl.lineData m ll lw lst) g), mat e.ev *ᵥ unitVec F ∈ natStates e.wd
  /-- The tested word is the realized word `V_ℓ V_ℓ'` of `Y`. -/
  word : Bk.realization.realize Y = .tensor (.letter ℓ) (.letter ℓ')
  /-- **The chart of the tested word**: every native state of the tested carrier word, read by the adjoint of its
  encoding `J₀` and pulled back by `Pi`, is the row-major chart of a generated state of `Y`. -/
  chart : ∀ v ∈ natStates T₀, ∃ φ ∈ Al.homSpan .empty Y,
    fmul (q * q) (q ^ T₀.length) 1 (fadj (q ^ T₀.length) (q * q) Pi)
      (fmul (q ^ T₀.length) (Fintype.card (Gw.obj (D.wordObj T₀)).bim.ι) 1
        (fadj (Fintype.card (Gw.obj (D.wordObj T₀)).bim.ι) (q ^ T₀.length) J₀) (vecFlat v)) =
      matFM (dim := fun _ => q) (X := .empty) (Y := Bk.realization.realize Y) (Bk.realization.chart Y * φ)

end Fibres

/-! ### The inputs -/

section Inputs

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

open SymPlGH.Evaluation.Symmetric (DaggerTensorFunctor)

/-- **The inputs of the generic odd column supply** at the integers `x`, the code `c` and the certificate `w` of
Lemma 45.1, for odd detector data `Od` of the ambient and a realization `G` of the ambient
(Sections 43 and 44; Theorem 41.3):

* the cyclic datum `cc` of the certificate;
* the letters, positions and charts `W` of the natural category of the detectors (Section 44);
* the category `Cw` of the words of the table with its realization `Gw`, carried into the ambient by a dagger tensor
  functor `E` whose comparison maps are natural for the detectors, with unitaries `ψ X : G (E X) ≅ Gw X` natural in
  `X` and compatible with the tensorators and the units (Section 44: the actual maps live on the products of letters);
* the table data (Theorems 43.9 and 44.4): a chain datum `D` in `Cw` whose letters go to the carriers of `W`, twisted
  lines `Tl` over it realized by `Gw`, and the leaves `lst` on the lines `ll`, each in the group `grp` of a leaf row
  of the column form (`none` the empty state) and on the carrier word of that row; every product `u^† U` of two
  expressions on one line is the realization of an actual map, the image of every actual idempotent of a carrier word
  up to scale is natural for the detectors (Lemma 15.16), the normalized passage tuples of the nonzero expressions at
  the realized passages of the detectors lie in a list of length at most `n` (Theorems 43.9 and 44.4), and the images of
  the cups of the carriers are natural (Section 44);
* the encodings (Section 43 and Theorem 44.2): vectors `enc b x = j(e_x)` of the realized carriers, orthonormal over the
  reference from the right (`⟨j(e_x), j(e_y)⟩_K = δ_xy`), fixed by the twisted unitaries of the lines (Lemma 13.27),
  with the realized cups the encoded literal cups; the encodings `iota` of the sorts, isometries of the
  sizes of their carrier words; at every leaf row, the columns of its leaves summing to the encoded literal state of
  the row (Theorem 43.9);
* the framed product datum at the literal size with the bank of the placed alphabet, the native states `natStates` of
  the realized carrier words (Theorem 44.4: the span of the native diagrams at the boundary), and the odd realization on
  them (`OddFibreRealization`, Theorem 44.4 and Section 15) with the tested carrier word `W^{2h}`
and the encoded tested pair;
* the replica of the cyclic datum of the sheet over the framed product datum (Theorem 41.3: finite raw
  type, roots at `N`, the digit exponents `λ` detecting torsion, `q = q₀⁴` with `q₀` the colours of `w`);
* the sizes of the realized carriers and chains (Theorem 44.4), the period of the certificate, the leaf lengths, and the
  counts of the declared slots, of the literal entries and of the appended slots within `x`. -/
structure OddColumnInputs (x : OddInts) (c : SheetCode) (w : PrimCert) (Od : OddDetectorData d)
    (G : BimFunctor d F) where
  /-- The cyclic datum of the certificate of Lemma 45.1. -/
  cc : CycCode
  cc_eq : cycOf c w = some cc
  [nz : NeZero cc.2.2.1]
  /-- The letters, positions and charts of the natural category (Section 44). -/
  hL : ℕ
  hR : ℕ
  W : OddW Od hL hR
  /-- The category of the words of the table (Section 44) and its realization. -/
  Cw : Type
  [catCw : Category.{v} Cw]
  [monCw : MonoidalCategory Cw]
  [preCw : Preadditive Cw]
  [linCw : Linear ℂ Cw]
  [mpCw : MonoidalPreadditive Cw]
  [mlCw : MonoidalLinear ℂ Cw]
  dw : MonoidalDagger Cw
  Gw : BimFunctor dw F
  /-- The embedding of the words into the ambient, a dagger tensor functor with comparison maps natural for the
  detectors. -/
  E : Cw ⥤ C
  [monE : E.Monoidal]
  dagE : DaggerTensorFunctor dw d E
  μE_natural : ∀ (y : Od.Γ) (X Y : Cw), (Od.Xs y).Natural (Functor.Monoidal.μIso E X Y).hom
  εE_natural : ∀ y : Od.Γ, (Od.Xs y).Natural (Functor.Monoidal.εIso E).hom
  /-- **The realization of the ambient on the images of the words is the realization of the words.** -/
  ψ : ∀ X : Cw, G.obj (E.obj X) ≅ Gw.obj X
  ψ_unitary : ∀ X, adj (ψ X).hom = (ψ X).inv
  ψ_natural : ∀ {X Y : Cw} (f : X ⟶ Y), G.map (E.map f) ≫ (ψ Y).hom = (ψ X).hom ≫ Gw.map f
  ψ_μ : ∀ X Y : Cw, (G.μ (E.obj X) (E.obj Y)).hom ≫ G.map (Functor.Monoidal.μIso E X Y).hom ≫ (ψ (X ⊗ Y)).hom =
    ((ψ X).hom ⊗ₘ (ψ Y).hom) ≫ (Gw.μ X Y).hom
  ψ_ε : G.ε.hom ≫ G.map (Functor.Monoidal.εIso E).hom ≫ (ψ (𝟙_ Cw)).hom = Gw.ε.hom
  /-- The chain datum of the table (Theorem 44.4), on the carriers of `W`. -/
  act : ActualClass dw
  D : ChainData dw act
  letter_eq : ∀ u, (W.U u).obj = E.obj (D.letter (!u))
  /-- The twisted lines over the chain datum (Lemma 13.27 and Theorem 44.4). -/
  Tl : TwistLines D Gw
  /-- The leaves of the table, grouped by the leaf rows of the column form (Theorem 43.9: at a leaf, `U_g`). -/
  m : ℕ
  grp : Fin m → Option (OddLeafRow cc)
  ll : Fin m → Tl.Gl
  lst : ∀ i, lineObj F (Tl.aut (ll i)) ⟶ Gw.obj (D.wordObj (leafWordD cc (grp i)))
  /-- **The products of the expressions on one line are realized actual maps** (Theorem 44.4, the full-power lift:
  each expression is a single actual supported map up to scale). -/
  amb : ∀ (g : Tl.Gl) (e e' : LineExpr (Tl.lineData m ll (fun i => leafWordD cc (grp i)) lst) g),
    ∃ A : D.wordObj e'.wd ⟶ D.wordObj e.wd, A ∈ act.actual ∧ adj e'.ev ≫ e.ev = Gw.map A
  /-- **The projection rule** (Lemma 15.16): the image of every actual idempotent of a carrier word, up to a nonzero
  scale, is natural for the detectors. -/
  rule : ∀ (y : Od.Γ) (T : List Bool) (A : D.wordObj T ⟶ D.wordObj T) (s : ℂ), A ∈ act.actual → s ≠ 0 →
    (s⁻¹ • A) ≫ (s⁻¹ • A) = s⁻¹ • A → (Od.Xs y).Natural (E.map (s⁻¹ • A))
  /-- **The tuple bound** (Theorems 43.9 and 44.4) at the realized passages of the detectors through
  the carrier words. -/
  tup : WordPassages.LineTuples (fun y : Od.Γ => tabPassages G E ψ ψ_unitary Tl m ll
    (fun i => leafWordD cc (grp i)) lst (Od.Xs y)) (oddTableN (oddTableQ x.1 x.2.1) x.2.1)
  /-- The images of the cups of the carriers are natural for the detectors (Section 44). -/
  cup_natural : ∀ (b : Bool) (y : Od.Γ), (Od.Xs y).Natural (E.map (letterCup D b))
  /-- **The encodings of the literal coordinates** (Section 43, `j(p) = η ⊗ p`): vectors of the realized carriers. -/
  enc : ∀ b, Fin (litQ cc) → (Gw.obj (D.letter b)).bim.ι → ℂ
  /-- **The encodings are orthonormal over the reference from the right** (Section 43: in right-free coordinates
  `j(e_i) = e_i ⊗ η`, so `⟨j(e_i), j(e_k)⟩_K = δ_ik`): `⟨j(e_k), j(e_i)·x⟩ = δ_ik ⟨η, η·x⟩`. -/
  enc_rorth : ∀ b i j (x : K), star (enc b j) ⬝ᵥ ((Gw.obj (D.letter b)).bim.right (MulOpposite.op x) *ᵥ enc b i) =
    if i = j then star (unitVec F) ⬝ᵥ ((unitObj F).bim.right (MulOpposite.op x) *ᵥ unitVec F) else 0
  /-- **The realized cups are the encoded literal cups** (Section 43, the opened coordinate cups). -/
  cup_val : ∀ b, mat (TwistLines.realCup D Gw b) *ᵥ unitVec F =
    ∑ i : Fin (litQ cc), ∑ j : Fin (litQ cc), cupLit cc b (i * litQ cc + j) 0 • balancedVec (enc b i) (enc (!b) j)
  /-- **The twisted unitaries fix the encodings** (Lemma 13.27: the passage in the two free identifications is
  the identity). -/
  twist_fix : ∀ g b i, (Tl.twist g b).U *ᵥ enc b i = enc b i
  /-- **The encodings of the sorts** (Theorem 44.2: `ι_{L,u} e_x = e_x^{⊗k}`,
  `ι_{R,u} e_y = (U e_y)^{⊗k}`), isometries. -/
  iota : OddSort (2 ^ (cc.1 + 1)) → FM
  iota_boxed : ∀ y, Boxed (litQ cc ^ sortK cc y) (litQ cc) (iota y)
  iota_iso : ∀ y, fmul (litQ cc) (litQ cc ^ sortK cc y) (litQ cc)
    (fadj (litQ cc ^ sortK cc y) (litQ cc) (iota y)) (iota y) = fid (litQ cc)
  /-- **The columns of the leaves of a row sum to its encoded literal state** (Theorem 43.9: their columns sum to
  `j(σ)`). -/
  leaf_sum : ∀ ρ, ∑ i : {i : Fin m // grp i = ρ},
    mat (lst i.1 ≫ eqToHom (congrArg (fun r => Gw.obj (D.wordObj (leafWordD cc r))) i.2)) *ᵥ unitVec F =
      encVec Gw D enc (leafWordD cc ρ) (leafLit cc iota ρ)
  /-- The framed product datum at the literal size, the placed alphabet and its bank. -/
  P₀ : Presentation (litQ cc) (litQ cc)
  R₀ : ResiduePalette P₀
  Dr : FramedProductData P₀ R₀
  Λ : Type
  Al : Alphabet Λ
  Bk : BankLetters Al Dr.residuePalette
  Y : Word Λ
  ℓ : Letter Dr.residuePalette
  ℓ' : Letter Dr.residuePalette
  hℓ : ℓ.1 = false
  hℓ' : ℓ'.1 = false
  mem : ∀ {X Y' : Word Λ} (g' : Al.Gen X Y'), Al.read g' ∈
    Dr.residuePalette.currentCodeMapBank (shores (Bk.realization.realize X)) (shores (Bk.realization.realize Y'))
      (currents (Bk.realization.realize X)) (currents (Bk.realization.realize Y'))
      (Bk.tupleChart X) (Bk.tupleChart Y')
  /-- **The native states of the realized carrier words** (Theorem 44.4: the span of the native
  diagrams at the boundary;
  a column is a restricted actual map evaluated at the unit of its line). -/
  natStates : ∀ T : List Bool, Submodule ℂ ((Gw.obj (D.wordObj T)).bim.ι → ℂ)
  /-- **The odd realization at the realized carrier words** (Section 44). -/
  fib : OddFibreRealization G Od E D Gw ψ Tl m ll (fun i => leafWordD cc (grp i)) lst natStates
    (List.replicate (2 * 2 ^ (cc.1 + 1)) false) (wordEnc Gw D enc (List.replicate (2 * 2 ^ (cc.1 + 1)) false))
    (testedPull cc iota) Dr Bk Y ℓ ℓ'
  /-- **The replica of the cyclic datum of the sheet** (Theorem 41.3): `q₀` colours, finite raw type, roots at `N`,
  the digit exponents detecting torsion, and the mixed replica over the framed product datum at the literal size. -/
  q₀ : ℕ
  [nzq₀ : NeZero q₀]
  q₀_eq : q₀ = w.n
  Po : Presentation q₀ q₀
  Ro : ResiduePalette Po
  D₀ : FramedProductData Po Ro
  period₀ : ℕ
  C₀ : FramedCyclicPresentation D₀ period₀
  raw : C₀.HasFiniteRawType
  N : ℕ
  roots : RootsAt D₀.presentation N
  even : Even N
  lam : Fin (3 + 1) → ℕ
  detects : DetectsTorsion N lam
  coprime : ∀ i, (lam i).Coprime N
  lam_pos : ∀ i, 0 < lam i
  hq : q₀ ^ (3 + 1) = litQ cc
  rep : MixedReplicaOver D₀ Dr (fun i => lam (Fin.rev i)) hq
  theta : ThetaData Dr.residuePalette Dr.presentation.field.complexEmbedding
  mirror : ComplexMirror Dr.residuePalette Dr.presentation.field.complexEmbedding
  /-- The sizes of the realized carriers and chains (Theorem 44.4). -/
  card_letter : ∀ b, Fintype.card (Gw.obj (D.letter b)).bim.ι ≤ oddDimP (oddTableQ x.1 x.2.1)
  card_chain : ∀ p, Fintype.card (G.obj (Od.chain p).obj).bim.ι ≤ oddDimP (oddTableQ x.1 x.2.1)
  /-- The period of the certificate and the leaf lengths within the integers. -/
  period_eq : x.2.1 = 2 ^ (cc.1 + 1)
  leaf_len : ∀ ρ, (leafWordD cc ρ).length ≤ x.2.2.1
  two_le : 2 ≤ x.2.2.1

attribute [instance] OddColumnInputs.nz OddColumnInputs.nzq₀ OddColumnInputs.catCw OddColumnInputs.monCw
  OddColumnInputs.preCw OddColumnInputs.linCw OddColumnInputs.mpCw OddColumnInputs.mlCw OddColumnInputs.monE

end Inputs

end SymPlGH.Decision.Compile.Bal.OddCol
