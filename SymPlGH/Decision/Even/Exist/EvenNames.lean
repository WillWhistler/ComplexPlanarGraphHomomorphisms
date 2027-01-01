module

public import SymPlGH.Even.Support.TableNames

/-!
# The names of the old words of an even table

Theorem 42.2: the old words are dominated by one finite family, so their simple summands fall into
finitely many classes, and one name is chosen for each class of simple summands of old words, with the
tensor unit for zero, and native unitary decompositions.

The names of an even table (`EvenNames`) are finitely many minimal native projections `p i` on old words `Z i`,
pairwise inequivalent, to one of which every minimal native projection on every old word is equivalent: the
representatives that `NativeObject.exists_nameDecomposition` takes. Every old word then has a native unitary
decomposition into the names (`EvenNames.decomposition`), and the blocks of a native map between two such
decompositions are scalar (`NativeObject.blockScalar_eq`, `NativeObject.blockScalar_ne`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Even.Support SymPlGH.Even.Support.NativeObject SymPlGH.TwoSorted SymPlGH.Record.Direct
open scoped Matrix BigOperators

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}

/-- **The names of an even table** (Theorem 42.2): minimal native projections `p i` on old words `Z i`, finitely many
and pairwise inequivalent, such that every minimal native projection on an old word is equivalent to one of them. -/
def EvenNames (E : EvenTableLetters D DL DR C) : Prop :=
  ∃ (n : ℕ) (Z : Fin n → Word) (p : ∀ i, Matrix (WordAssign E.dim (Z i)) (WordAssign E.dim (Z i)) ℂ),
    (∀ i, (OldTable.flatObj E (Z i)).IsMinimal (p i)) ∧
    (∀ i j, Equivalent (OldTable.flatObj E (Z i)) (OldTable.flatObj E (Z j)) (p i) (p j) → i = j) ∧
    ∀ V (e : Matrix (WordAssign E.dim V) (WordAssign E.dim V) ℂ), (OldTable.flatObj E V).IsMinimal e →
      ∃ i, Equivalent (OldTable.flatObj E V) (OldTable.flatObj E (Z i)) e (p i)

/-- **The native unitary decompositions of the old words into the names** (Lemma 14.20): for names `p i` on `Z i` that
every minimal native projection on an old word is equivalent to, every old word `V` has native partial isometries
`u k` from the names with `(u k)ᴴ u k = p (lab k)`, pairwise orthogonal, with `∑ u k (u k)ᴴ = 1`. -/
theorem EvenNames.decomposition (E : EvenTableLetters D DL DR C) (Mi : MirrorData D.residuePalette) {n : ℕ}
    (Z : Fin n → Word) (p : ∀ i, Matrix (WordAssign E.dim (Z i)) (WordAssign E.dim (Z i)) ℂ)
    (complete : ∀ V (e : Matrix (WordAssign E.dim V) (WordAssign E.dim V) ℂ), (OldTable.flatObj E V).IsMinimal e →
      ∃ i, Equivalent (OldTable.flatObj E V) (OldTable.flatObj E (Z i)) e (p i)) (V : Word) :
    ∃ (m : ℕ) (lab : Fin m → Fin n) (u : ∀ k, Matrix (WordAssign E.dim V) (WordAssign E.dim (Z (lab k))) ℂ),
      (∀ k, u k ∈ (OldTable.flatObj E (Z (lab k))).Hom (OldTable.flatObj E V)) ∧ (∀ k, (u k)ᴴ * u k = p (lab k)) ∧
      (∀ k k', k ≠ k' → (u k)ᴴ * u k' = 0) ∧ ∑ k, u k * (u k)ᴴ = 1 :=
  exists_nameDecomposition Mi (OldTable.flatObj E) Z p complete V

end SymPlGH.Decision.Even.Exist
