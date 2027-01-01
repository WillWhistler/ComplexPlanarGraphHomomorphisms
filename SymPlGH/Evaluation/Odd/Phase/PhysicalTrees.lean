module

public import SymPlGH.Evaluation.Odd.Phase.TreeOverlap

/-!
# The coefficient of two physical trees, as a program

Lemma 15.24: when `u, v : R → T` are physical bimodule
maps, given by bounded tensor trees on consecutive intervals, and vectors `ψ_P` spanning the
range of `ω(P)` and `ψ_Q` spanning that of `ω(Q)` are given, then `v^* u`, an element of `e R`, is
computed in polynomial time for the fixed data.

The two trees and the two product states live on different words. The trees `u, v : R → T` are
physical: their leaves are the physical letters of `T` together with the output line of `R`, with
the ordinary dimensions of the letters. The product states of the realization condition live on the word of sites
`End(S_a)` of the neutral pieces `a` over the letters of `T`, with the spin dimensions. A
`PhaseFrame` fixes the two alphabets and the letter under each site.

* `PhaseFrame`: the physical alphabet with the line of `R`, the site alphabet and the letter of
  each site.
* `PhaseFrame.leafWord`: the leaf word of a tree over a word of sites: the line of `R`, then the
  letters of the sites.
* `PhysTreeInput`: the two trees and the product pair.
* `PhysTreeValid`: both trees evaluate with root type `R` and the leaf word of the pair, and both
  block lists of the pair cover its word.
* `physTreeCoefficient`: `ζ(v^* u) = ∑_{i,j} reading i j ∑_x conj(v(j,x)) u(i,x)`, the sum over
  the assignments of the leaf word.
* `PhysPhaseProgram`: a total program which, on valid inputs satisfying `admissible` (the tree and
  realization conditions of
  the application), returns `physTreeCoefficient`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Phase

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Overlap
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

/-- The two alphabets of Lemma 15.24: the physical letters with their ordinary dimensions and the
line of the coefficient algebra `R`, and the sites `End(S_a)` of the pieces, each over a
physical letter. -/
structure PhaseFrame where
  phys : SiteAlphabet
  rootLine : Fin phys.types
  sites : SiteAlphabet
  base : Fin sites.types → Fin phys.types

namespace PhaseFrame

variable (F : PhaseFrame)

/-- The leaf word of a tree over a word of sites: the line of `R`, then the letter under each
site. -/
def leafWord (word : List (Fin F.sites.types)) : List (Fin F.phys.types) :=
  F.rootLine :: word.map F.base

end PhaseFrame

variable {L : ExactFieldPresentation} {F : PhaseFrame}

/-- The input of Lemma 15.24: the tree of `u`, the tree of `v` and the product pair of spanning vectors on the
word of sites (the first block list for `ψ_P`, the second for `ψ_Q`). -/
abbrev PhysTreeInput (T : TreeAlphabet L F.phys) (m : ℕ) :=
  List (Fin T.nodes) × List (Fin T.nodes) × RawProductPair F.sites m

/-- Well-formed inputs: both trees evaluate with root type `R` and the leaf word of the pair,
and both block lists cover the word of sites. -/
def PhysTreeValid (T : TreeAlphabet L F.phys) (spinors : SpinorList L F.sites)
    (raw : PhysTreeInput T spinors.size) : Prop :=
  (∃ u, evalTree T raw.1 = some u ∧ u.1 = T.root ∧ u.2.1 = F.leafWord raw.2.2.1) ∧
  (∃ v, evalTree T raw.2.1 = some v ∧ v.1 = T.root ∧ v.2.1 = F.leafWord raw.2.2.1) ∧
  OverlapValid spinors raw.2.2

/-- **The coefficient of Lemma 15.24 read at a fixed functional** `ζ`:
`ζ(v^* u) = ∑_{i,j < dim R} reading i j ∑_x conj(v(j,x)) u(i,x)`, `x` running over the
assignments of the leaf word (zero on an ill-formed input). -/
def physTreeCoefficient (T : TreeAlphabet L F.phys) {m : ℕ} (conj : L.K →+* L.K)
    (reading : ℕ → ℕ → L.K) (raw : PhysTreeInput T m) : L.K :=
  match evalTree T raw.1, evalTree T raw.2.1 with
  | some u, some v =>
      ∑ i : Fin (T.edgeDim T.root), ∑ j : Fin (T.edgeDim T.root), reading i j *
        ∑ x : Overlap.Assignment (S := F.phys) (F.leafWord raw.2.2.1),
          conj (treeAt v j x) * treeAt u i x
  | _, _ => 0

/-- The encoding of the inputs. -/
def physTreeInputBits (T : TreeAlphabet L F.phys) (m : ℕ) : BitEncoding (PhysTreeInput T m) :=
  prodBitEncoding (listBitEncoding (finBitEncoding T.nodes))
    (prodBitEncoding (listBitEncoding (finBitEncoding T.nodes)) (rawProductPairBits F.sites m))

/-- **(for Lemma 15.24) as a program**: from the two physical trees and the product pair of the
realization condition, the
coefficient `ζ(v^* u)`, for the fixed alphabets, spinor list, conjugation and reading. The program is
total; its value is asked on the valid inputs satisfying `admissible` (the tree and realization conditions of the
application). -/
structure PhysPhaseProgram (T : TreeAlphabet L F.phys) (spinors : SpinorList L F.sites)
    (conj : L.K →+* L.K) (reading : ℕ → ℕ → L.K)
    (admissible : PhysTreeInput T spinors.size → Prop) where
  program : Program (PhysTreeInput T spinors.size) L.K (physTreeInputBits T spinors.size)
    L.toValueCodecPresentation.bitEncoding
  correct : ∀ raw, PhysTreeValid T spinors raw → admissible raw →
    program.run raw = physTreeCoefficient T conj reading raw

end SymPlGH.Evaluation.Odd.Phase
