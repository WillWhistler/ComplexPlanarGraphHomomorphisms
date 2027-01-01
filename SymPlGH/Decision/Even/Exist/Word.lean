module

public import SymPlGH.Decision.Even.Exist.NatRead
public import SymPlGH.Decision.Even.Exist.Parts
public import SymPlGH.Decision.Even.CertDecLink

/-!
# The word tests of an even certificate from a native class

Theorem 42.2 (one name is chosen for each class of simple summands of old words, with
the tensor unit for zero, and native unitary decompositions; the finite tests of Lemma 43.2 hold
since every transition is native, hence block scalar by simplicity) with Section 43.

In the slot model of a shape with the reference `ℂ`, no symmetric letters and no maps `b`, the listed
checks of Lemma 43.2 hold as soon as (`WordLaws`):

* the decompositions are isometric, their blocks have the words `[0]` and target names;
* the blocks and the generators of the whole category are native for a native class of flat matrices
  whose letter sizes are the dimensions of the remainders;
* Schur's lemma holds at the names: a native matrix between two names is a scalar multiple of the
  identity, zero between different names;
* the slots have the sizes of their words, and the queries list the coherence diagrams of the towers
  (`queriesOf`).

Native maps between normal words at names lie in the spaces `H` (`mem_H_of_natR`); the range tests and
the context tests at the reached remainders follow, and the coherence diagrams span the symmetric maps
between the towers that the tests use (`listedChecksAt_of_wordLaws`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Exist

open CategoryTheory MonoidalCategory SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Even.Cert

/-! ### Coherence maps between words without symmetric letters -/

section Coh

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {Λ : Type} [IsEmpty Λ] {D : Λ → C}

/-- The coherence map from a word without symmetric letters to the unit. -/
def toUnit : (U : Word Λ) → (real D U ⟶ 𝟙_ C)
  | .empty => 𝟙 _
  | .letter a => (IsEmpty.false a).elim
  | .tensor U V => (toUnit U ⊗ₘ toUnit V) ≫ (λ_ (𝟙_ C)).hom

/-- The map from a symmetric word to the unit lies in the symmetric spaces. -/
theorem toUnit_mem (𝒮 : SymmetricSpaces D d) : ∀ U : Word Λ, toUnit U ∈ 𝒮.S U .empty
  | .empty => 𝒮.id_mem .empty
  | .letter a => (IsEmpty.false a).elim
  | .tensor U V => 𝒮.comp_mem (𝒮.tensor_mem (toUnit_mem 𝒮 U) (toUnit_mem 𝒮 V)) (𝒮.leftUnitor_mem .empty)

/-- The coherence map `U → 1 ⊗ V` between words without symmetric letters. -/
def cohMap (U V : Word Λ) : real D U ⟶ real D (.tensor .empty V) :=
  toUnit U ≫ (λ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ d.adjoint (toUnit V)

/-- The coherence map between two symmetric words lies in every family of symmetric spaces. -/
theorem cohMap_mem (𝒮 : SymmetricSpaces D d) (U V : Word Λ) : cohMap (d := d) U V ∈ 𝒮.S U (.tensor .empty V) :=
  𝒮.comp_mem (toUnit_mem 𝒮 U) (𝒮.comp_mem (𝒮.leftUnitor_inv_mem .empty)
    (𝒮.whiskerLeft_mem .empty (𝒮.adjoint_mem (toUnit_mem 𝒮 V))))

variable {r : FlatCat d} (h : TrivFlat r)
include h

/-- The map from a symmetric word to the unit reads as the identity of size one. -/
theorem read_toUnit : ∀ U : Word Λ, r.read (toUnit (D := D) U) = fid 1
  | .empty => by rw [toUnit, read_id' h, osz_unit' h]
  | .letter a => (IsEmpty.false a).elim
  | .tensor U V => by
    rw [toUnit, read_comp' h, read_tensor' h, read_toUnit U, read_toUnit V, read_leftUnitor_hom h,
      osz_real h U, osz_real h V, osz_unit' h, fkron_fid]
    simp only [osz_tensor' h, osz_unit' h, osz_real h, mul_one]
    exact fmul_fid_left (boxed_fid 1)

/-- The coherence map between two symmetric words reads as the identity. -/
theorem read_cohMap (U V : Word Λ) : r.read (cohMap (D := D) (d := d) U V) = fid 1 := by
  have hV : r.read (d.adjoint (toUnit (D := D) V)) = fid 1 := by
    rw [r.read_adjoint, read_toUnit h V]
    show fadj (szL r.dim (r.ol (𝟙_ C))) (szL r.dim (r.ol (real D V))) (fid 1) = fid 1
    rw [show szL r.dim (r.ol (𝟙_ C)) = 1 from osz_unit' h, show szL r.dim (r.ol (real D V)) = 1 from
      osz_real h V, fadj_fid]
  rw [cohMap, read_comp' h, read_comp' h, read_whiskerLeft' h, hV, read_leftUnitor_inv h, read_toUnit h U]
  simp only [osz_tensor' h, osz_unit' h, osz_real h, mul_one, fkron_fid]
  rw [fmul_fid_left (boxed_fid 1), fmul_fid_left (boxed_fid 1)]

end Coh

/-! ### The word laws -/

/-- The flat size of the word of a flat code list at the dimensions of a shape (the unit code `0` of size
one). -/
def gsz (t : Shape) (l : List ℕ) : ℕ := (l.map (dimC t)).prod

variable {sz : ELtr → ℕ}

/-- **The word laws of an even shape** at its matrices `B` and a native class `N` (Section 42 and Theorem 42.2): the
decompositions are isometric, their blocks have the empty symmetric word, target names and are native,
the generators of the whole category are native, the slots have the sizes of their words, and Schur's
lemma holds at the names. -/
structure WordLaws (t : Shape) (B : ℕ → FM) (N : NClass sz) (nN : ℕ) : Prop where
  szRem : ∀ c, sz (.rem c) = dimC t c
  nN_le : nN ≤ t.nrem
  blockWord : ∀ c l, ∀ e ∈ t.eblk c l, e.2.1 = [0]
  blockTgt : ∀ c l, ∀ e ∈ t.eblk c l, e.1 ≤ nN
  blockSize : ∀ c ≤ t.nrem, ∀ l < t.nrem, ∀ e ∈ t.eblk c l,
    t.rows e.2.2 = dimC t e.1 ∧ t.cols e.2.2 = dimC t c * dimC t (l + 1)
  blockN : ∀ c ≤ t.nrem, ∀ l < t.nrem, ∀ e ∈ t.eblk c l, t.mat B e.2.2 ∈ N.N [.rem c, .rem (l + 1)] [.rem e.1]
  iso : ∀ c ≤ t.nrem, ∀ l < t.nrem,
    ((t.eblk c l).map fun e => fmul (dimC t c * dimC t (l + 1)) (dimC t e.1) (dimC t c * dimC t (l + 1))
      (fadj (dimC t e.1) (dimC t c * dimC t (l + 1)) (t.mat B e.2.2)) (t.mat B e.2.2)).sum =
      fid (dimC t c * dimC t (l + 1))
  genCodes : ∀ g ∈ t.catGens, ∀ c ∈ g.1 ++ g.2.1, c ≤ t.nrem
  genSize : ∀ g ∈ t.catGens, t.rows g.2.2 = gsz t g.2.1 ∧ t.cols g.2.2 = gsz t g.1
  genN : ∀ g ∈ t.catGens, t.mat B g.2.2 ∈ N.N (g.1.map .rem) (g.2.1.map .rem)
  schur : ∀ k k', k ≤ nN → k' ≤ nN → ∀ F ∈ N.N [.rem k] [.rem k'],
    ∃ c : ℂ, F = if k = k' then c • fid (dimC t k) else 0

end SymPlGH.Decision.Even.Exist
