module

public import SymPlGH.Core.Finite.FiniteRootOfUnityNumberField
public import SymPlGH.Core.NumberFieldPositiveMatrixTracePump
public import SymPlGH.Bridge.Palette.PaletteOperatorTrace
public import SymPlGH.Core.OrdinaryConjugateNormSUnits
public import SymPlGH.Bridge.Palette.PaletteOrdinaryContractionNorm

/-!
# Finite norm factors for actual ordinary contraction sequences

The sequence certificate records physical one-wire joins and adjacent
caps. The planar construction of such sequences is a separate input.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Diagram SymPlGH.Diagram.OrderedGadget
open scoped BigOperators Classical

variable {F : Type} [Field F] {d : ℕ} {palette : Palette F d}

/-- An actual diagram built from a collection of allowed primitive
norms. A reindexing must witness the exact tensor equation on two
certified actual boundary presentations. -/
inductive CertifiedOrdinaryContractionAssembly
    (palette : Palette F d) (conjugate : F →+* F) (primitiveNorms : Set F) :
    {ports : ℕ} → {word : Fin ports → Bool} → PaletteFormalBoundary palette word → Prop
  | primitive {ports : ℕ} {word : Fin ports → Bool}
      (diagram : PaletteFormalBoundary palette word)
      (norm_mem : diagram.ordinaryBoundarySquaredNorm conjugate ∈ primitiveNorms) :
      CertifiedOrdinaryContractionAssembly palette conjugate primitiveNorms diagram
  | reindex {m n : ℕ} {first : Fin m → Bool} {second : Fin n → Bool}
      {source : PaletteFormalBoundary palette first}
      (target : PaletteFormalBoundary palette second) (index : Fin m ≃ Fin n)
      (value_eq : ∀ x, target.sourceValue x = source.sourceValue (x ∘ index))
      (assembled : CertifiedOrdinaryContractionAssembly palette conjugate primitiveNorms source) :
      CertifiedOrdinaryContractionAssembly palette conjugate primitiveNorms target
  | juxtapose {m n : ℕ} {first : Fin m → Bool} {last : Fin n → Bool}
      {source : PaletteFormalBoundary palette first}
      {context : PaletteFormalBoundary palette last}
      (assembledSource : CertifiedOrdinaryContractionAssembly palette conjugate primitiveNorms source)
      (assembledContext : CertifiedOrdinaryContractionAssembly palette conjugate primitiveNorms context) :
      CertifiedOrdinaryContractionAssembly palette conjugate primitiveNorms (source.juxtapose context)
  | join {a c : ℕ} (first : Fin a → Bool) (wire : Fin 1 → Bool) (last : Fin c → Bool)
      {source : PaletteFormalBoundary palette (Fin.append first wire)}
      {context : PaletteFormalBoundary palette (Fin.append (oppositeReversedWord wire) last)}
      (assembledSource : CertifiedOrdinaryContractionAssembly palette conjugate primitiveNorms source)
      (assembledContext : CertifiedOrdinaryContractionAssembly palette conjugate primitiveNorms context) :
      CertifiedOrdinaryContractionAssembly palette conjugate primitiveNorms
        (PaletteFormalBoundary.mirrorMiddleCompose first wire last source context)
  | cap {c : ℕ} (pair : Fin 2 → Bool) (last : Fin c → Bool)
      (hcolour : pair 0 ≠ pair 1)
      {diagram : PaletteFormalBoundary palette (Fin.append pair last)}
      (assembled : CertifiedOrdinaryContractionAssembly palette conjugate primitiveNorms diagram) :
      CertifiedOrdinaryContractionAssembly palette conjugate primitiveNorms
        (PaletteFormalBoundary.capInitialPair pair last hcolour diagram)

private abbrev PortGram (F : Type) (d ports : ℕ) :=
  Matrix (Fin ports → Domain d) (Fin ports → Domain d) F

private def joinNormFactor (pair : PortGram F d 1 × PortGram F d 1) : F :=
  (pair.1 * pair.2.transpose).trace

private def capNormFactor (gram : PortGram F d 2) : F :=
  ((PaletteFormalBoundary.initialPairCup F d * gram) *
    (PaletteFormalBoundary.initialPairCup F d).transpose).trace

private def NormIn (G : Subgroup Fˣ) (x : F) : Prop :=
  x = 0 ∨ ∃ u ∈ G, (u : F) = x

private theorem NormIn.mul {G : Subgroup Fˣ} {x y : F}
    (hx : NormIn G x) (hy : NormIn G y) : NormIn G (x * y) := by
  rcases hx with rfl | ⟨u, hu, rfl⟩
  · exact Or.inl (zero_mul y)
  rcases hy with rfl | ⟨v, hv, rfl⟩
  · exact Or.inl (mul_zero _)
  exact Or.inr ⟨u * v, G.mul_mem hu hv, Units.val_mul u v⟩

end SymPlGH.Bridge
