module

public import SymPlGH.Evaluation.Odd.Overlap.Programs.Skeleton
public import SymPlGH.Evaluation.Odd.Overlap.Programs.FieldChange
public import SymPlGH.Evaluation.Odd.Overlap.Programs.DoubledDensity

/-!
# The terminal case of (Section 15): statements

See Section 15.

* `Refinement`: every site type is identified, by an even isometry of spin spaces, with the ordered
  graded tensor product of `width` factor types; `RefinementLaw`: every block spinor is carried to
  a scalar times a product of block spinors of a second list on the factor word of its block.
* `TerminalForm`: the factor types are paired or labelled; a spinor of the second list is zero, a
  spinor on two paired sites, or a spinor on labelled sites with coset support and quadratic phase
  in fixed cyclic coordinates of the labelled spin bases, the parity being affine in them.
* `TerminalStructure` (Steps 4–5 of the text, the algebra): with full marginals and every site type
  geometrically unresolved, the spinors have a refinement in terminal form over an overfield.
* `TerminalFormEvaluation` (Step 5 and Theorem 15.22, the computation): spinor lists in terminal
  form have overlap programs.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators ComplexOrder

variable {L : ExactFieldPresentation} {S : SiteAlphabet}

/-- The valid index lists of a list of site types. -/
abbrev indexLists (S : SiteAlphabet) : List (Fin S.types) → Finset (List ℕ) :=
  blockMarginal.validLists (S := S)

/-- **A refinement of a site alphabet.** Every site type `t` of `S` is identified with the ordered
graded tensor product of the `width` factor types `factor t i` of `S'`: `iso t a y` is the
coordinate, at the list `y` of factor indices, of the image of the spin basis vector `a`. -/
structure Refinement (S S' : SiteAlphabet) (K : Type) [Field K] where
  width : ℕ
  factor : Fin S.types → Fin width → Fin S'.types
  iso : (t : Fin S.types) → Fin (S.spin t) → List ℕ → K

namespace Refinement

variable {S' : SiteAlphabet} {K : Type} [Field K] (R : Refinement S S' K)

/-- The factor word of a site type. -/
def factors (t : Fin S.types) : List (Fin S'.types) := List.ofFn (R.factor t)

/-- The factor word of a word of sites: the factor words of its letters, in order. -/
def factorWord (word : List (Fin S.types)) : List (Fin S'.types) := word.flatMap R.factors

/-- The identification is an isometry for the conjugation `conj`. -/
def Isometry (conj : K →+* K) : Prop :=
  ∀ t (a b : Fin (S.spin t)),
    ∑ y ∈ indexLists S' (R.factors t), conj (R.iso t a y) * R.iso t b y = if a = b then 1 else 0

/-- The identification is even: a basis vector goes to factor lists of its own parity. -/
def Even : Prop :=
  ∀ t (a : Fin (S.spin t)) (y : List ℕ), R.iso t a y ≠ 0 →
    S.parity t a.val = (letterParities S' (R.factors t) y).sum

/-- The coordinate of the transport of the product basis vector `ℓ` of a word at the factor list
`y`: the product of the identifications site by site, `y` read in consecutive chunks of length
`width`. -/
def transport : List (Fin S.types) → List ℕ → List ℕ → K
  | t :: ts, a :: as, y =>
      (if h : a < S.spin t then R.iso t ⟨a, h⟩ (y.take R.width) else 0) *
        transport ts as (y.drop R.width)
  | [], [], _ => 1
  | _, _, _ => 0

end Refinement

/-- **The law of a refinement on a spinor list**: every block spinor, carried to the factor word of
its block, is a scalar times the product of the blocks `blocks k` of a second spinor list on that
factor word, which they cover. -/
structure RefinementLaw {L' : ExactFieldPresentation} {S' : SiteAlphabet} (spinors : SpinorList L S)
    (ι : L.K →+* L'.K) (R : Refinement S S' L'.K) (spinors' : SpinorList L' S') where
  blocks : Fin spinors.size → List (Block spinors'.size)
  scalar : Fin spinors.size → L'.K
  cover : ∀ k, BlocksCover spinors' (R.factorWord (spinors.sites k)) (blocks k)
  law : ∀ k (x : Assignment (R.factorWord (spinors.sites k))),
    ∑ ℓ ∈ indexLists S (spinors.sites k),
        ι (spinors.coeff k ℓ) * R.transport (spinors.sites k) ℓ (List.ofFn fun i => (x i).val) =
      scalar k * productValue spinors' (blocks k) x

/-- The coordinates of a list of basis indices of a list of labelled types: the coordinate vectors
of the sites concatenated, as a finitely supported sequence. -/
def concatCoords {M : ℕ} {S' : SiteAlphabet} (rank : Fin S'.types → ℕ)
    (coord : (f : Fin S'.types) → ℕ → (Fin (rank f) → ZMod M)) :
    List (Fin S'.types) → List ℕ → ℕ → ZMod M
  | f :: fs, a :: as => fun i =>
      if h : i < rank f then coord f a ⟨i, h⟩ else concatCoords rank coord fs as (i - rank f)
  | _, _ => fun _ => 0

/-- A function on a finite additive group is a quadratic phase with values in `K` when its values
are roots of unity of order dividing `N` and `q(s + t) q(0) = q(s) q(t) b(s, t)` for a symmetric
bicharacter `b`. -/
structure IsRootQuadratic {G K : Type} [AddCommGroup G] [Field K] (N : ℕ) (q : G → K) : Prop where
  pow : ∀ s, q s ^ N = 1
  zero : q 0 = 1
  polar : ∃ b : G → G → K, (∀ s t, b s t = b t s) ∧ (∀ s t u, b (s + t) u = b s u * b t u) ∧
    ∀ s t, q (s + t) = q s * q t * b s t

/-- **The terminal form of a spinor list** (Theorem 15.22). The factor types are paired or
labelled. A labelled type has fixed coordinates `coord f a ∈ (ZMod M)^{rank f}` on its spin basis,
injective with image a subgroup, and affine parity: the sign `(-1)^{p(a)}` is `ζ_M` to an affine
function of the coordinates, written `(M/2) p(a) = c + ∑ e_i coord_i(a)` in `ZMod M`. Every spinor is zero, a spinor on two paired
sites, or a spinor on labelled sites whose coordinates are a nonzero scalar times the indicator of
a coset of a subgroup of the concatenated coordinate group times a quadratic phase of roots of
unity of order dividing `M`. -/
structure TerminalForm {L' : ExactFieldPresentation} {S' : SiteAlphabet}
    (spinors' : SpinorList L' S') where
  paired : Fin S'.types → Bool
  modulus : ℕ
  modulus_even : 2 ∣ modulus
  modulus_pos : 0 < modulus
  rank : Fin S'.types → ℕ
  coord : (f : Fin S'.types) → ℕ → (Fin (rank f) → ZMod modulus)
  coord_injective : ∀ f, paired f = false →
    ∀ a b, a < S'.spin f → b < S'.spin f → coord f a = coord f b → a = b
  coord_subgroup : ∀ f, paired f = false → ∃ G : AddSubgroup (Fin (rank f) → ZMod modulus),
    ∀ v, v ∈ G ↔ ∃ a, a < S'.spin f ∧ coord f a = v
  parity_affine : ∀ f, paired f = false → ∃ (e : Fin (rank f) → ZMod modulus) (c : ZMod modulus),
    ∀ a, a < S'.spin f →
      ((modulus / 2 : ℕ) : ZMod modulus) * ((S'.parity f a).val : ZMod modulus) =
        c + ∑ i, e i * coord f a i
  homogeneous : Doubling.Homogeneous spinors'
  shape : ∀ k,
    (∀ ℓ, spinors'.coeff k ℓ = 0) ∨
    (∃ f f', spinors'.sites k = [f, f'] ∧ paired f = true ∧ paired f' = true) ∨
    ((∀ f ∈ spinors'.sites k, paired f = false) ∧
      ∃ (c : L'.K) (o : ℕ → ZMod modulus) (J : AddSubgroup (ℕ → ZMod modulus))
        (q : (ℕ → ZMod modulus) → L'.K),
        c ≠ 0 ∧ IsRootQuadratic modulus (fun j : J => q j.val) ∧
        ∀ ℓ ∈ indexLists S' (spinors'.sites k),
          spinors'.coeff k ℓ = open Classical in
            if concatCoords rank coord (spinors'.sites k) ℓ ∈ (fun j => o + j) '' (J : Set _) then
              c * q (concatCoords rank coord (spinors'.sites k) ℓ - o)
            else 0)

/-- **The structure of the terminal case** (Lemma 15.21 and Theorem 15.22): with actual densities,
full marginals and every site type unresolved over every
overfield, the spinors read over an overfield `L'` have a refinement, isometric and even, onto a
spinor list in terminal form. -/
def TerminalStructure : Prop :=
  ∀ {L : ExactFieldPresentation} {S : SiteAlphabet} (conj : L.K →+* L.K)
    (C : ActualCollection L S conj) (spinors : SpinorList L S), C.SpinorsActual spinors →
    FullMarginals spinors conj → (∀ t, GeometricallyUnresolved C t) →
    ∃ (L' : ExactFieldPresentation) (ι : L.K →+* L'.K) (conj' : L'.K →+* L'.K)
      (S' : SiteAlphabet) (R : Refinement S S' L'.K) (spinors' : SpinorList L' S'),
      (∀ z, ι (conj z) = conj' (ι z)) ∧
      (∀ z, L'.complexEmbedding (conj' z) = starRingEnd ℂ (L'.complexEmbedding z)) ∧
      R.Isometry conj' ∧ R.Even ∧ Nonempty (RefinementLaw spinors ι R spinors') ∧
      Nonempty (TerminalForm spinors')

/-- **The computation of the terminal case** (for Theorem 15.22): a spinor list in
terminal form has an overlap program. -/
def TerminalFormEvaluation : Prop :=
  ∀ {L' : ExactFieldPresentation} {S' : SiteAlphabet} (conj' : L'.K →+* L'.K)
    (spinors' : SpinorList L' S'),
    (∀ z, L'.complexEmbedding (conj' z) = starRingEnd ℂ (L'.complexEmbedding z)) →
    TerminalForm spinors' → Nonempty (OverlapProgram spinors' conj')

/-- **Transport along a refinement** (the reduction of Theorem 15.22 to the factor word): an overlap
program for the refined list gives one for the original list read over `L'`. -/
def RefinementTransport : Prop :=
  ∀ {L L' : ExactFieldPresentation} {S S' : SiteAlphabet} (spinors : SpinorList L S)
    (ι : L.K →+* L'.K) (conj' : L'.K →+* L'.K) (R : Refinement S S' L'.K)
    (spinors' : SpinorList L' S'),
    R.Isometry conj' → R.Even → RefinementLaw spinors ι R spinors' →
    Doubling.Homogeneous spinors →
    OverlapProgram spinors' conj' → Nonempty (OverlapProgram (spinors.map ι) conj')

/-- **Steps 4–5 from the structure, the computation and the transport.** -/
theorem terminalCase_of (hs : TerminalStructure) (he : TerminalFormEvaluation)
    (hr : RefinementTransport) : TerminalCase := by
  intro L S conj C spinors hsp hfull hunres
  obtain ⟨L', ι, conj', S', R, spinors', hι, hconj', hiso, hev, ⟨law⟩, ⟨nf⟩⟩ :=
    hs conj C spinors hsp hfull hunres
  obtain ⟨P⟩ := he conj' spinors' hconj' nf
  obtain ⟨P'⟩ := hr spinors ι conj' R spinors' hiso hev law
    (Doubling.homogeneous_of_spinorsActual C spinors hsp) P
  exact ⟨overlapProgramOfMap spinors conj ι conj' hι P'⟩

end SymPlGH.Evaluation.Odd.Overlap
