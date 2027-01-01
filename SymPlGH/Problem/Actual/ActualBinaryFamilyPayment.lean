module

public import SymPlGH.Problem.Native.NativeSchurPayment

/-!
# Joint payment of finitely many actual bipartite returns

Each source graph is a two-terminal plane gadget in the original
primitive. Its substitution is allowed at the declared ordered pair
of shores. A finite roster is adjoined by composing substitutions
that preserve all previously named binary labels.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement SymPlGH.GHStatement
open PlanarHom PlanarHom.TypedGadgetAppend PlanarHom.PrescribedDomains
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.FiniteLanguageAliases
open PlanarHom.HomogeneousSourceOrientation SymPlGH.TypedPendant
open SymPlGH
open scoped Classical Matrix

/-- An actual bipartite two-terminal gadget with terminals on shores `s` and `t`. -/
structure ActualBipartiteBinary (s t : Fin 2) where
  privateVertices : ℕ
  edges : ℕ
  graph : TwoTerminal (Fin privateVertices) (Fin edges)
  privateTag : Fin privateVertices → Fin 2
  plane : TwoTerminal.PlanarEdgeGadget graph
  cross : ∀ k, TwoTerminal.extend s t privateTag (graph.src k) ≠
    TwoTerminal.extend s t privateTag (graph.dst k)

namespace TwinPhaseCompletionData

variable {F : ExactFieldPresentation} {l r c d : ℕ} (D : TwinPhaseCompletionData F l r c d)

/-- The binary value matrix of an actual gadget. -/
def actualBinaryValue {s t : Fin 2} (A : ActualBipartiteBinary s t) :
    Matrix (Fin (l+r)) (Fin (l+r)) F.K :=
  D.nativeBinaryValue A.graph A.privateTag

/-- Keep the original primitive and any fixed roster of its actual
binary gadgets at one ordered pair of endpoint sorts. -/
def actualBinaryFamilyPublicQuery {s t : Fin 2} {a : ℕ}
    (family : Fin a → ActualBipartiteBinary s t) :
    DomainProductQuery F.planarHomBasis
      (appendFamily (fun _ : Fin 1 => Matrix.of D.nativeTable) (fun i => D.actualBinaryValue (family i)))
      (fun i : Fin 0 => Fin.elim0 i) (fun _ => 1) (crossDomains l r)
      (appendFamily sidePolicies (fun (_ : Fin a) x y => x = s ∧ y = t)) emptyPolicies
      SymPlGH.GHStatement.publicInputBits.toFinEncoding
      (numberFieldEncoding F.planarHomBasis).toFinEncoding
      (value D.originalPresentation.symmetricBlockPresentation) := by
  induction a with
  | zero =>
    rw [appendFamily_zero, appendFamily_zero]
    exact crossDomainProductQuery D.originalPresentation
  | succ a ih =>
    let prev := fun i : Fin a => family i.castSucc
    let last := family (Fin.last a)
    let tables := appendFamily (fun _ : Fin 1 => Matrix.of D.nativeTable) (fun i => D.actualBinaryValue (prev i))
    let policies := appendFamily sidePolicies (fun (_ : Fin a) x y => x = s ∧ y = t)
    let placed (x y : Fin 2) := x = s ∧ y = t
    let original : Fin (1+a) := (0 : Fin 1).castAdd a
    have keepTable : tables original = D.nativeTable := appendFamily_old _ _ _
    have keepPolicy : policies original = sidePolicies 0 := appendFamily_old _ _ _
    have crossRead (x y : Fin 2) (h : placed x y) (k : Fin last.edges) :
        policies original (TwoTerminal.extend x y last.privateTag (last.graph.src k))
          (TwoTerminal.extend x y last.privateTag (last.graph.dst k)) := by
      obtain ⟨rfl, rfl⟩ := h
      rw [keepPolicy]
      exact last.cross k
    have actualRead (x y : Fin 2) (h : placed x y) (i j : Fin (l+r))
        (hi : i ∈ crossDomains l r x) (hj : j ∈ crossDomains l r y) :
        D.actualBinaryValue last i j =
          coloredDomainInteraction last.graph (fun _ => original) last.privateTag tables (crossDomains l r) i j := by
      simp only [actualBinaryValue, nativeBinaryValue, coloredDomainInteraction, keepTable]
    let extended := coloredAppendStructuredFiniteQuery_on_domains
      F.planarHomBasis last.graph (fun _ => original) last.privateTag last.plane
      tables (fun i : Fin 0 => Fin.elim0 i) (crossDomains l r) policies emptyPolicies
      placed s (fun x y h => crossRead x y h) (D.actualBinaryValue last)
      (fun x y h i hi j hj => (actualRead x y h i j hi hj).symm)
    rw [appendFamily_succ (fun _ : Fin 1 => Matrix.of D.nativeTable)
      (fun i => D.actualBinaryValue (family i)),
      appendFamily_succ sidePolicies (fun _ x y => x = s ∧ y = t)]
    exact (ih prev).comp extended

end TwinPhaseCompletionData
end SymPlGH.TwoSorted
