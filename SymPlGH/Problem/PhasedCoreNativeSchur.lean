module

public import SymPlGH.Problem.PhasedCoreNativeData
public import SymPlGH.Problem.NeutralSchurCapGram
public import SymPlGH.Problem.BoundaryGraphValue
public import PlanarHom.RankOne
public import SymPlGH.Problem.Source.SourceTypedGadgetAppendBatch
public import SymPlGH.Problem.Actual.ActualNeutralSchurUnary
public import SymPlGH.Problem.NeutralUnaryObstruction
public import SymPlGH.Problem.Binary.BinaryFiniteType
public import SymPlGH.Problem.SchurFeatureClosure

/-!
# The short-boundary tests of the native phased core

The one original interaction pays for the typed tests through the
public symmetric-block oracle. On a nonhard core, the uniformity
theorem removes the nonflat unary branch.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement
open SymPlGH.GHStatement
open PlanarHom PlanarHom.TypedGadgetAppend PlanarHom.PrescribedDomains
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.FiniteLanguageAliases
open PlanarHom.HomogeneousSourceOrientation SymPlGH.TypedPendant
open SymPlGH
open scoped Classical Matrix

variable {F : ExactFieldPresentation} {l r c d p e : ℕ}
    (D : TwinPhaseCompletionData F l r c d)

abbrev primitiveFamily : Fin 1 → Matrix (Fin (l + r)) (Fin (l + r)) F.K :=
  fun _ => D.nativeTable

/-- A native rooted graph read at one exposed colour. -/
def nativeRootedValue (G : PlanarHom.MultiGraph (Unit ⊕ Fin p) (Fin e))
    (privateTag : Fin p → Fin 2) : Fin (l + r) → F.K :=
  rootedDomainUnary G (fun _ => 0) privateTag D.primitiveFamily (crossDomains l r)

/-- A native interaction read at two distinct exposed vertices. -/
def nativeBinaryValue (G : TwoTerminal (Fin p) (Fin e)) (privateTag : Fin p → Fin 2) :
    Matrix (Fin (l + r)) (Fin (l + r)) F.K :=
  coloredDomainInteraction G (fun _ => 0) privateTag D.primitiveFamily (crossDomains l r)

/-- The native binary constructions used by the short-boundary
tests. A scalar normalization of an actual tensor is another actual
representative. The Gram is the series of the
rectangle with its reversed copy at a summed vertex of the
intermediate tag. -/
inductive NativeSchurBinary :
    Fin 2 → Fin 2 → Matrix (Fin (l + r)) (Fin (l + r)) F.K → Prop
  | primitive {s t} (cross : s ≠ t) : NativeSchurBinary s t D.nativeTable
  | actual {p e : ℕ} (G : TwoTerminal (Fin p) (Fin e)) (privateTag : Fin p → Fin 2)
      {s t} (plane : TwoTerminal.PlanarEdgeGadget G)
      (edges : ∀ k, TwoTerminal.extend s t privateTag (G.src k) ≠
        TwoTerminal.extend s t privateTag (G.dst k)) :
      NativeSchurBinary s t (D.nativeBinaryValue G privateTag)
  | hadamard {p e : ℕ} (G : TwoTerminal (Fin p) (Fin e)) (privateTag : Fin p → Fin 2)
      {s t N} (plane : TwoTerminal.PlanarEdgeGadget G)
      (edges : ∀ k, TwoTerminal.extend s t privateTag (G.src k) ≠
        TwoTerminal.extend s t privateTag (G.dst k))
      (scale : F.Kˣ)
      (specialization : (fun ij : Fin (l + r) × Fin (l + r) => N ij.1 ij.2) ∈
        polynomialClosure (positiveHadamardPowers
          (fun ij => D.nativeBinaryValue G privateTag ij.1 ij.2 / (scale : F.K)))) :
      NativeSchurBinary s t N
  | gram {s t A} (source : NativeSchurBinary s t A) :
      NativeSchurBinary s s (restrictedGramTable A (crossDomains l r t))

/-- A pump made by the constructive native operations used in
Schur interpolation. Its two terminals have the same shore tag. -/
def HasNativeSchurPump : Prop :=
  ∃ tag A, D.NativeSchurBinary tag tag A ∧
    HasNeutralGramLabel F.complexEmbedding (crossDomains l r) D.NativeTwins
      (fun _ : Fin 1 => A) (fun _ s t => s = tag ∧ t = tag)

/-- The neutral Gram is paid together with the original language,
and its placement has a constructive native certificate. -/
def HasNativeSchurPumpWithPayment : Prop :=
  ∃ b u : ℕ,
    ∃ M : Fin b → Matrix (Fin (l + r)) (Fin (l + r)) F.K,
    ∃ U : Fin u → Fin (l + r) → F.K,
    ∃ B : Fin b → Fin 2 → Fin 2 → Prop,
    ∃ T : Fin u → Fin 2 → Prop, ∃ original : Fin b,
      M original = D.nativeTable ∧ B original = sidePolicies 0 ∧
      Nonempty (DomainProductQuery F.planarHomBasis M U (fun _ => 1) (crossDomains l r) B T
        SymPlGH.GHStatement.publicInputBits.toFinEncoding (numberFieldEncoding F.planarHomBasis).toFinEncoding
        (value D.originalPresentation.symmetricBlockPresentation)) ∧
      HasNeutralGramLabel F.complexEmbedding (crossDomains l r) D.NativeTwins M B ∧
      ∀ i s t, B i s t → D.NativeSchurBinary s t (M i)

/-- A native Schur pump with payment is a native Schur pump. -/
theorem HasNativeSchurPumpWithPayment.native
    (h : D.HasNativeSchurPumpWithPayment) : D.HasNativeSchurPump := by
  obtain ⟨_, _, M, _, B, _, _, _, _, _, ⟨j, tag, hj, pump⟩, construct⟩ := h
  exact ⟨tag, M j, construct j tag tag hj, 0, tag, ⟨rfl, rfl⟩, pump⟩

variable [Nonempty (crossDomains l r 0)] [Nonempty (crossDomains l r 1)]

end SymPlGH.TwoSorted.TwinPhaseCompletionData
