module

public import SymPlGH.Problem.Source.SourceTypedTransposeGramBatch
public import SymPlGH.Problem.Source.SourceDomainAliasBatch
public import PlanarHom.WheatstonePlanarGadget

@[expose] public section

attribute [local simp] Function.swap

/-!
# The directed conjugate bridge

The cofacial Wheatstone graph uses the same directed interaction
on every edge. The four edges at the terminals point towards one
terminal and away from the other. The private chord gives the
two internal vertices opposite signed degrees.
-/

noncomputable section

namespace SymPlGH.TypedIncidence

open PlanarHom
open PlanarHom.Complexity
open PlanarHom.Complexity.MixedCode
open PlanarHom.PrescribedDomains
open PlanarHom.FiniteLanguageAliases
open PlanarHom.TypedBipartiteContext
open PlanarHom.TypedGadgetAppend
open SymPlGH.Reduction.Exact
open scoped BigOperators Classical Matrix

variable {C K : Type} [Fintype C] [Field K]

/-- Sum of the directed bridge over its two private domain colours. -/
def directedConjugateBridgeTable (A : Matrix C C K) (domain : Set C) : Matrix C C K :=
  fun i j => ∑ p : C, ∑ q : C,
    (indicator domain p * indicator domain q) *
      (A p i * A j p * A q i * A j q * A p q)

def conjugateBridgeGraph : TwoTerminal (Fin 2) (Fin 5) :=
  TwoTerminal.wheatstone.reindexInternal finTwoEquiv.symm (Equiv.refl _)

theorem conjugateBridgeGraph_planar : TwoTerminal.PlanarEdgeGadget conjugateBridgeGraph :=
  TwoTerminal.reindexInternal_planar _ _ _ TwoTerminal.wheatstone_planarEdgeGadget

def conjugateBridgeLabels {b : ℕ} (f rev : Fin b) : Fin 5 → Fin b :=
  fun e => if e.val = 4 then f else rev

theorem directedConjugateBridge_value [Algebra ℚ K]
    {b dt : ℕ} (M : Fin b → Matrix C C K) (D : Fin dt → Set C)
    (f rev : Fin b) (tag : Fin dt) (hrev : M rev = (M f)ᵀ) (i j : C) :
    coloredDomainInteraction conjugateBridgeGraph (conjugateBridgeLabels f rev)
      (fun _ => tag) M D i j = directedConjugateBridgeTable (M f) (D tag) i j := by
  unfold coloredDomainInteraction directedConjugateBridgeTable
  rw [← Fintype.sum_prod_type (fun uv : C × C =>
    (indicator (D tag) uv.1 * indicator (D tag) uv.2) *
      (M f uv.1 i * M f j uv.1 * M f uv.2 i * M f j uv.2 * M f uv.1 uv.2))]
  apply Fintype.sum_equiv (finTwoArrowEquiv C)
  intro η
  simp [conjugateBridgeGraph, conjugateBridgeLabels, hrev, TwoTerminal.wheatstone,
    TwoTerminal.reindexInternal, MultiGraph.reindex, TwoTerminal.extend,
    finTwoArrowEquiv, finTwoEquiv, Fin.prod_univ_succ, mul_assoc]

/-- Adjoin the fixed two-private-vertex bridge on the declared tag,
while preserving the original directed labels and unaries. -/
def directedConjugateBridgeAppendStructuredFiniteQuery [Algebra ℚ K]
    {b u dt dimension : ℕ}
    (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin b → Matrix C C K) (U : Fin u → C → K) (D : Fin dt → Set C)
    (B : Fin b → Fin dt → Fin dt → Prop) (T : Fin u → Fin dt → Prop)
    (f : Fin b) (tag : Fin dt) (placed : B f tag tag) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (EncodedGraph (appendOne B (fun x y => x = tag ∧ y = tag)) T))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph B T))
      (numberFieldEncoding basis).toFinEncoding (numberFieldEncoding basis).toFinEncoding
      (fun g : {g : MixedCode // EncodedGraph (appendOne B (fun x y => x = tag ∧ y = tag)) T g} =>
        totalEvaluation (appendOne M (directedConjugateBridgeTable (M f) (D tag)))
          (extendedUnaries U D) (fun _ => 1) g.val)
      (fun g : {g : MixedCode // EncodedGraph B T g} =>
        totalEvaluation M (extendedUnaries U D) (fun _ => 1) g.val) := by
  let X := directedConjugateBridgeTable (M f) (D tag)
  let allowed (x y : Fin dt) := x = tag ∧ y = tag
  let M' := appendOne M (M f)ᵀ
  let B' := appendOne B (fun x y => B f y x)
  let f' := f.castAdd 1
  let rev := Fin.last b
  let addTranspose := SymPlGH.TypedPendant.transposeAppendStructuredFiniteQuery
    basis M U D B T f tag
  have main : M' f' = M f := appendOne_old _ _ _
  have reverse : M' rev = (M' f')ᵀ := by
    rw [main]
    exact appendOne_aux _ _
  have hforward : B' f' tag tag := by
    simpa only [B', f', appendOne_old] using placed
  have hreverse : B' rev tag tag := by
    simpa only [B', rev, appendOne_aux] using placed
  have addBridge := coloredAppendStructuredFiniteQuery_on_domains basis conjugateBridgeGraph
    (conjugateBridgeLabels f' rev) (fun _ => tag) conjugateBridgeGraph_planar M' U D B' T
    allowed tag (by
      intro x y h e
      obtain ⟨hx, hy⟩ := h
      subst x
      subst y
      have all (v : Bool ⊕ Fin 2) : TwoTerminal.extend tag tag (fun _ => tag) v = tag := by
        rcases v with b | i
        · cases b <;> rfl
        · rfl
      rw [all, all]
      by_cases last : e.val = 4
      · simpa [conjugateBridgeLabels, last] using hforward
      · simpa [conjugateBridgeLabels, last] using hreverse)
    X (by
      intro x y h i hi j hj
      obtain ⟨hx, hy⟩ := h
      subst x
      subst y
      rw [directedConjugateBridge_value M' D f' rev tag reverse, main])
  let into : Fin (b + 1) → Fin (b + 1 + 1) :=
    appendOne (fun e => (e.castAdd 1).castAdd 1) (Fin.last (b + 1))
  have policy (e : Fin (b + 1)) (x y : Fin dt) :
      appendOne B allowed e x y → appendOne B' allowed (into e) x y := by
    refine Fin.lastCases ?_ ?_ e
    · simp only [into, appendOne_aux, imp_self]
    · intro k
      rw [show k.castSucc = k.castAdd 1 from Fin.ext rfl]
      simp only [into, B', appendOne_old, imp_self]
  have tables : appendOne M' X ∘ into = appendOne M X := by
    funext e
    refine Fin.lastCases ?_ ?_ e
    · simp only [Function.comp_apply, into, appendOne_aux]
    · intro k
      rw [show k.castSucc = k.castAdd 1 from Fin.ext rfl]
      simp only [Function.comp_apply, into, M', appendOne_old]
  have relabel := domainBinaryRelabelStructuredFiniteQuery basis into (appendOne M' X)
    U (fun _ => 1) D (appendOne B allowed) (appendOne B' allowed) T policy
  rw [tables] at relabel
  exact addTranspose.comp (addBridge.comp relabel)

end SymPlGH.TypedIncidence
