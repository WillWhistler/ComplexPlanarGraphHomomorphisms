module

public import SymPlGH.Decision.Even.Open.SeedTotal

/-!
# The unmarked seed state (Lemma 14.21)

The diagram `D₀` of Lemma 14.21 has no protected vertex, so its open state carries no marks. On a seed map whose
records are those of a state and whose inner white faces and outer face are each listed from a dart of a vertex of the
shore `L` (`SeedMap.UGood`), the **unmarked seed state** (`SeedMap.ustate`) is the seed state without the leaves and
contents of the marks:

* the root tree of a vertex is the COPY vertex with the strips on its black corners `b_1, …, b_{m-1}` and the decoder
  of its vertex coupon; the corner leaf of the strip on `b_i` is named `cn b_i`, for a naming `cn` of the corners;
* the white corners hold the legs of the seed state and no mark;
* the outer face is read like an inner white face: its map is the product of the maps of its pairs of corners. The
  reading of the single outer piece is taken from just after the first mark (`Frame.outerReading`); without a mark this
  is the reading rotated by one item, and the outer map reads its legs rotated back (`SeedMap.uouterMap`).

The **colour sum** of the seed map (`SeedMap.umapSum`) is the sum over all colourings of the vertices of the fields
at the vertices and of a matrix on every black dart, read from its end of `L` to its end of `R`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open scoped BigOperators

namespace SeedMap

variable {V : Type} [Fintype V] [DecidableEq V] (SM : SeedMap V)

/-- **The laws of a seed map without marks**: its records are those of a state (one record per vertex, the face lists
partitioning the darts into cycles of the face walk of one colour), and every inner white face and the outer face are
listed from a dart of a vertex of the shore `L`. -/
structure UGood : Prop where
  records : RecInv SM.S SM.C ((Finset.univ.toList : List V).map fun v => (SM.root v, SM.rest v)) SM.blacks SM.whites
    [SM.outer]
  whiteStart : ∀ ds ∈ SM.whites, ∃ w ws, ds = w :: ws ∧ SM.shore w.1 = false
  outerStart : ∃ w ws, SM.outer = w :: ws ∧ SM.shore w.1 = false

/-- **A naming of the corners**: injective, and never a mark. -/
structure CornerNaming (cn : SM.D → ℕ) : Prop where
  inj : Function.Injective cn
  ne_markOne : ∀ d, cn d ≠ markOne
  ne_markTwo : ∀ d, cn d ≠ markTwo

variable {Kt : OpenKit} (EK : EntKit Kt) (vcp : V → VCoupon) (cn : SM.D → ℕ)

/-- **The root tree of a vertex without marks**: a COPY vertex with the strips on the black corners `b_1, …, b_{m-1}`
(the corner leaf of `b_i` named `cn b_i`) and the decoder of the vertex coupon. -/
def utree (v : V) : CTree :=
  .copy (CForest.ofList (((List.range (SM.half v - 1)).map fun i =>
      CTree.strip (WordNode.dualWord (SM.stripWord EK vcp v (i + 1))) (SM.stripA EK vcp v (i + 1))
        (SM.stripB EK vcp v (i + 1)) (.leaf (cn (SM.stripDart v (i + 1))))) ++
    [CTree.decoder (vcp v).dec (SM.decLegs Kt vcp v)]))

/-- **The contents of the corner of a dart without marks**: the legs of a white corner. -/
def usegOf (d : SM.D) : List Item := (SM.legsOf EK vcp d).map Sum.inl

/-- **The map of the outer region without marks**: the product of the maps of the pairs of corners of the outer face,
read on the legs rotated back by one (the outer reading starts one item after the reading of the face). -/
def uouterMap (l : List ℕ) : ℂ := SM.regionOf EK vcp (SM.readCorners SM.outer) (l.rotate (l.length - 1))

/-- **The unmarked seed state.** -/
def ustate : OState SM.D where
  S := SM.S
  C := SM.C
  verts := (Finset.univ.toList : List V).map fun v => ⟨SM.root v, SM.rest v, SM.utree EK vcp cn v⟩
  blacks := SM.blacks
  whites := SM.whites.map fun ds => ⟨ds, SM.regionOf EK vcp (SM.readCorners ds)⟩
  pieces := [.face SM.outer]
  outerMap := SM.uouterMap EK vcp
  cname := cn
  seg := SM.usegOf EK vcp
  fringes := fun _ => []
  ltr := SM.ltr EK vcp
  legs := (Finset.univ.toList : List V).flatMap fun v => (SM.utree EK vcp cn v).legs
  corners := SM.blacks.flatten.map fun e => cn (SM.right e)

/-- **The colour sum of a seed map without marks**: over all colourings of the vertices, the fields `F` at the
vertices and `B` on every black dart, read from its end of `L` to its end of `R`. -/
def umapSum {q : ℕ} (B : Matrix (Fin q) (Fin q) ℂ) (F : V → ℕ → ℂ) : ℂ :=
  ∑ x : V → Fin q, (∏ v, F v (x v).val) * (SM.blacks.flatten.map fun d => B (x (SM.lEnd d)) (x (SM.rEnd d))).prod

/-- **The value of the unmarked seed state** (Lemma 14.21): the constant of the seed
times the colour sum of the seed map with the fields of the coupons and `H`. -/
def UValueStatement : Prop :=
  ∀ {letters : List ℕ}, SM.UGood → SM.CornerNaming cn → EK.Laws letters →
    (∀ s, ∀ x : Letter, x.1 ∈ letters → ∀ j i a b, Kt.pass s (x.1, !x.2) j i a b = Kt.pass s x i j b a) →
    (∀ v, (vcp v).Law EK (SM.shore v)) → (∀ v, ChainGrades EK.N (SM.gr EK vcp v) (SM.half v)) →
    Kt.H.IsHadamard → ∀ m₁ m₂ : ℕ,
    (SM.ustate EK vcp cn).value Kt m₁ m₂ = SM.seedConst EK vcp * SM.umapSum Kt.H (fun v => (vcp v).field)

end SeedMap

end SymPlGH.Decision.Even.Open
