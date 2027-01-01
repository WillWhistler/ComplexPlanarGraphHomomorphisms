module

public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.StructureStatements

/-!
# The spin-level assembly of the terminal case: complex form and number field

Theorem 15.22.

`AssemblyStatement` (StructureStatements.lean) is split in two:

* `ComplexAssemblyStatement`: the refinement in terminal form exists over `ℂ`
  (`ComplexTerminal`: a refinement `S → S'` with complex identifications, a complex spinor list on
  `S'`, the law and the terminal form, all numbers algebraic);
* `PullbackStatement`: complex terminal data with algebraic numbers are read in a number field `L'`
  holding them (`exists_commonConjugateField`), giving `TerminalOutput`.

`assembly_of` derives `AssemblyStatement` from the two.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Structure

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators ComplexOrder

variable {L : ExactFieldPresentation} {S : SiteAlphabet}

/-- A list of block spinors with complex coordinates. -/
structure CSpinors (S' : SiteAlphabet) where
  size : ℕ
  sites : Fin size → List (Fin S'.types)
  coeff : Fin size → List ℕ → ℂ

/-- The coordinate of a product state of complex block spinors (as `productValue`). -/
def cProductValue {S' : SiteAlphabet} (sp : CSpinors S') {word : List (Fin S'.types)}
    (blocks : List (Block sp.size)) (x : Assignment word) : ℂ :=
  sgn ℂ (koszulExponent x (positions blocks)) *
    (blocks.map fun block => sp.coeff block.1 (block.2.map (letterAt x))).prod

/-- The blocks cover the word (as `BlocksCover`). -/
def CBlocksCover {S' : SiteAlphabet} (sp : CSpinors S') (word : List (Fin S'.types))
    (blocks : List (Block sp.size)) : Prop :=
  (positions blocks).Nodup ∧
    (∀ block ∈ blocks, block.2.map (fun p => word[p]?) = (sp.sites block.1).map some) ∧
    ∀ p, p ∈ positions blocks ↔ p < word.length

/-- **The terminal form over `ℂ`** (as `TerminalForm`, with the zero shape on valid lists and the
constants of the labelled shape algebraic). -/
structure CTerminalForm {S' : SiteAlphabet} (sp : CSpinors S') where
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
  homogeneous : ∀ k ℓ ℓ', Doubling.ValidLetters (sp.sites k) ℓ →
    Doubling.ValidLetters (sp.sites k) ℓ' → sp.coeff k ℓ ≠ 0 → sp.coeff k ℓ' ≠ 0 →
    (letterParities S' (sp.sites k) ℓ).sum = (letterParities S' (sp.sites k) ℓ').sum
  shape : ∀ k,
    (∀ ℓ ∈ indexLists S' (sp.sites k), sp.coeff k ℓ = 0) ∨
    (∃ f f', sp.sites k = [f, f'] ∧ paired f = true ∧ paired f' = true) ∨
    ((∀ f ∈ sp.sites k, paired f = false) ∧
      ∃ (c : ℂ) (o : ℕ → ZMod modulus) (J : AddSubgroup (ℕ → ZMod modulus))
        (q : (ℕ → ZMod modulus) → ℂ),
        c ≠ 0 ∧ IsAlgebraic ℚ c ∧ IsRootQuadratic modulus (fun j : J => q j.val) ∧
        ∀ ℓ ∈ indexLists S' (sp.sites k),
          sp.coeff k ℓ = open Classical in
            if concatCoords rank coord (sp.sites k) ℓ ∈ (fun j => o + j) '' (J : Set _) then
              c * q (concatCoords rank coord (sp.sites k) ℓ - o)
            else 0)

/-- **Complex terminal data** for a spinor list: a refinement of the site alphabet with complex
identifications, isometric and even, carrying every block spinor to a scalar times a product of
complex block spinors in terminal form, all numbers algebraic. -/
structure ComplexTerminal (spinors : SpinorList L S) where
  S' : SiteAlphabet
  R : Refinement S S' ℂ
  sp : CSpinors S'
  isometry : R.Isometry (starRingEnd ℂ)
  even : R.Even
  iso_alg : ∀ t a, ∀ y ∈ indexLists S' (R.factors t), IsAlgebraic ℚ (R.iso t a y)
  iso_zero : ∀ t a y, y ∉ indexLists S' (R.factors t) → R.iso t a y = 0
  coeff_alg : ∀ k, ∀ ℓ ∈ indexLists S' (sp.sites k), IsAlgebraic ℚ (sp.coeff k ℓ)
  coeff_zero : ∀ k ℓ, ℓ ∉ indexLists S' (sp.sites k) → sp.coeff k ℓ = 0
  blocks : Fin spinors.size → List (Block sp.size)
  scalar : Fin spinors.size → ℂ
  scalar_alg : ∀ k, IsAlgebraic ℚ (scalar k)
  cover : ∀ k, CBlocksCover sp (R.factorWord (spinors.sites k)) (blocks k)
  law : ∀ k (x : Assignment (R.factorWord (spinors.sites k))),
    ∑ ℓ ∈ indexLists S (spinors.sites k),
        L.complexEmbedding (spinors.coeff k ℓ) *
          R.transport (spinors.sites k) ℓ (List.ofFn fun i => (x i).val) =
      scalar k * cProductValue sp (blocks k) x
  form : CTerminalForm sp

/-- **The spin-level assembly over `ℂ`.** -/
def ComplexAssemblyStatement : Prop :=
  CoordinateStatement →
  ∀ {L : ExactFieldPresentation} {S : SiteAlphabet} (conj : L.K →+* L.K)
    (C : ActualCollection L S conj) (spinors : SpinorList L S), C.SpinorsActual spinors →
    FullMarginals spinors conj → (∀ t, GeometricallyUnresolved C t) →
    ∀ F : ∀ t, SiteFactorization C t, PairClaim C spinors F → LabelledClaim C spinors F →
      Nonempty (ComplexTerminal spinors)

/-- **Reading complex terminal data in a number field.** -/
def PullbackStatement : Prop :=
  ∀ {L : ExactFieldPresentation} {S : SiteAlphabet} (conj : L.K →+* L.K)
    (spinors : SpinorList L S),
    (∀ z, L.complexEmbedding (conj z) = starRingEnd ℂ (L.complexEmbedding z)) →
    ComplexTerminal spinors → TerminalOutput (conj := conj) spinors

/-- **The assembly from its complex form and the pull-back.** -/
theorem assembly_of (h1 : ComplexAssemblyStatement) (h2 : PullbackStatement) :
    AssemblyStatement := by
  intro hco L S conj C spinors hsp hfull hunres F hpair hlab
  obtain ⟨T⟩ := h1 hco conj C spinors hsp hfull hunres F hpair hlab
  exact h2 conj spinors C.conj_embedding T

end Structure

end SymPlGH.Evaluation.Odd.Overlap
