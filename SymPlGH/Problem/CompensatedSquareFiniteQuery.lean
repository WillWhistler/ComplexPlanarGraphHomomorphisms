module

public import SymPlGH.Problem.Ordered.OrderedPathFiniteQuery
public import SymPlGH.Problem.Source.SourceDomainBinaryProductBatch
public import SymPlGH.Core.Finite.FiniteProductInverseCompatibility
public import PlanarHom.TwoTerminalSeriesStrip
public import PlanarHom.TwoTerminalParallelStrip
public import Mathlib.LinearAlgebra.Matrix.Hadamard

/-!
# A paid compensated series square

Each of the two series legs holds two parallel labels. A third
parallel pair supplies the inverse of the original root table and
the lifted modulus. The single private vertex uses the same domain
as the two exposed ends.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom PlanarHom.TwoTerminal PlanarHom.TypedGadgetAppend
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.PrescribedDomains PlanarHom.FiniteLanguageAliases
open SymPlGH.Reduction.Exact
open scoped Matrix

def compensatedMiddleEquiv :
    ((PUnit ⊕ (Empty ⊕ Empty)) ⊕ Empty) ≃ Fin 1 where
  toFun _ := 0
  invFun _ := .inl (.inl PUnit.unit)
  left_inv
    | .inl (.inl .unit) => rfl
    | .inl (.inr (.inl e)) => e.elim
    | .inl (.inr (.inr e)) => e.elim
    | .inr e => e.elim
  right_inv _ := Subsingleton.elim _ _

def compensatedEdgeEquiv : ((Fin 2 ⊕ Fin 2) ⊕ Fin 2) ≃ Fin 6 :=
  (Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin 2))).trans finSumFinEquiv

def compensatedSquareGraph : TwoTerminal (Fin 1) (Fin 6) :=
  reindexInternal (((parallelEdges 2).series (parallelEdges 2)).parallel (parallelEdges 2))
    compensatedMiddleEquiv compensatedEdgeEquiv

theorem compensatedSquareGraph_planar : PlanarEdgeGadget compensatedSquareGraph :=
  let edgePair := StripDrawing.parallelEdges_planarEdgeGadget 2
  reindexInternal_planar _ _ _ ((edgePair.series edgePair).parallel edgePair)

private theorem compensatedSquareGraph_source (e : Fin 6) :
    compensatedSquareGraph.src e =
      ![.inl false, .inl false, .inr 0, .inr 0, .inl false, .inl false] e := by
  fin_cases e <;> rfl

private theorem compensatedSquareGraph_target (e : Fin 6) :
    compensatedSquareGraph.dst e =
      ![.inr 0, .inr 0, .inl true, .inl true, .inl true, .inl true] e := by
  fin_cases e <;> rfl

variable {C K : Type} [Fintype C] [Field K]
variable {b u dt dimension : ℕ}

/-- The sum over the actual private domain with its two outer
compensating factors. -/
def restrictedCompensatedSquare (G H inv T : Matrix C C K) (domain : Set C) :
    Matrix C C K :=
  fun x y => restrictedOrderedPath (G ⊙ H) (G ⊙ H) domain x y * (inv x y * T x y)

theorem compensatedSquareGraph_value
    (M : Fin b → Matrix C C K) (D : Fin dt → Set C)
    (g h inv t : Fin b) (tag : Fin dt) (x y : C) :
    coloredDomainInteraction compensatedSquareGraph ![g, h, g, h, inv, t]
      (fun _ : Fin 1 => tag) M D x y =
      restrictedCompensatedSquare (M g) (M h) (M inv) (M t) (D tag) x y := by
  unfold coloredDomainInteraction restrictedCompensatedSquare restrictedOrderedPath
  rw [Finset.sum_mul]
  apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) C)
  intro η
  simp [compensatedSquareGraph_source, compensatedSquareGraph_target,
    TwoTerminal.extend, Fin.prod_univ_succ, Equiv.funUnique, Equiv.piUnique]
  ac_rfl

variable [Algebra ℚ K]

/-- Realize the compensated square when all four indicated labels are
already placed on the tag used for both ends and the middle vertex. -/
def compensatedSquareAppendStructuredFiniteQuery
    (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin b → Matrix C C K) (U : Fin u → C → K) (D : Fin dt → Set C)
    (B : Fin b → Fin dt → Fin dt → Prop) (T : Fin u → Fin dt → Prop)
    (g h inv t : Fin b) (tag : Fin dt)
    (hg : B g tag tag) (hh : B h tag tag) (hinv : B inv tag tag) (ht : B t tag tag) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (EncodedGraph (appendOne B (fun x y => x = tag ∧ y = tag)) T))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph B T))
      (numberFieldEncoding basis).toFinEncoding (numberFieldEncoding basis).toFinEncoding
      (fun graph : {graph : MixedCode //
        EncodedGraph (appendOne B (fun x y => x = tag ∧ y = tag)) T graph} =>
        totalEvaluation
          (appendOne M (restrictedCompensatedSquare (M g) (M h) (M inv) (M t) (D tag)))
          (extendedUnaries U D) (fun _ => 1) graph.val)
      (fun graph : {graph : MixedCode // EncodedGraph B T graph} =>
        totalEvaluation M (extendedUnaries U D) (fun _ => 1) graph.val) := by
  refine coloredAppendStructuredFiniteQuery_on_domains basis
    compensatedSquareGraph ![g, h, g, h, inv, t] (fun _ : Fin 1 => tag)
    compensatedSquareGraph_planar M U D B T (fun x y => x = tag ∧ y = tag) tag ?_ _ ?_
  · intro x y legal e
    obtain ⟨rfl, rfl⟩ := legal
    fin_cases e
    · exact hg
    · exact hh
    · exact hg
    · exact hh
    · exact hinv
    · exact ht
  · intro _ _ _ x _ y _
    exact compensatedSquareGraph_value M D g h inv t tag x y

variable {q : ℕ}

/-- The entrywise inverse is paid from the original label. The
compensated square then needs just the original placed table and
the two simultaneously placed class lifts. -/
def compensatedSquareFromOriginalStructuredFiniteQuery
    (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin b → Matrix (Fin q) (Fin q) K) (U : Fin u → Fin q → K)
    (D : Fin dt → Set (Fin q))
    (B : Fin b → Fin dt → Fin dt → Prop) (T : Fin u → Fin dt → Prop)
    (g h t : Fin b) (tag : Fin dt) (hg : B g tag tag) (hh : B h tag tag) (ht : B t tag tag) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (EncodedGraph (appendOne B (fun x y => x = tag ∧ y = tag)) T))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph B T))
      (numberFieldEncoding basis).toFinEncoding (numberFieldEncoding basis).toFinEncoding
      (fun graph : {graph : MixedCode //
        EncodedGraph (appendOne B (fun x y => x = tag ∧ y = tag)) T graph} =>
        totalEvaluation
          (appendOne M (restrictedCompensatedSquare (M g) (M h) ((M g).map Inv.inv) (M t) (D tag)))
          (extendedUnaries U D) (fun _ => 1) graph.val)
      (fun graph : {graph : MixedCode // EncodedGraph B T graph} =>
        totalEvaluation M (extendedUnaries U D) (fun _ => 1) graph.val) := by
  let same : Fin dt → Fin dt → Prop := fun x y => x = tag ∧ y = tag
  let V := (M g).map Inv.inv
  let M' := appendOne M V
  let B' := appendOne B same
  let H := restrictedCompensatedSquare (M g) (M h) V (M t) (D tag)
  have inverse := domainBinaryAppendProductStructuredFiniteQuery basis M U (fun _ => 1)
    D B T same V g
    (fun x y legal => by
      obtain ⟨rfl, rfl⟩ := legal
      exact hg)
    (fun x y zero => by simp [V, zero])
    (SymPlGH.inverse_hasProductMaps (fun p : Fin q × Fin q => M g p.1 p.2))
  have paid := compensatedSquareAppendStructuredFiniteQuery basis M' U D B' T
    (Fin.castAdd 1 g) (Fin.castAdd 1 h) (Fin.last b) (Fin.castAdd 1 t) tag
    (by simpa only [B', appendOne_old] using hg)
    (by simpa only [B', appendOne_old] using hh)
    (by simp only [B', appendOne_aux, same, and_self])
    (by simpa only [B', appendOne_old] using ht)
  rw [show M' (Fin.castAdd 1 g) = M g from appendOne_old _ _ _,
      show M' (Fin.castAdd 1 h) = M h from appendOne_old _ _ _,
      show M' (Fin.last b) = V from appendOne_aux _ _,
      show M' (Fin.castAdd 1 t) = M t from appendOne_old _ _ _] at paid
  let M'' := appendOne M' H
  let B'' := appendOne B' same
  let keep : Fin (b + 1) → Fin (b + 2) :=
    appendOne (fun l : Fin b => Fin.castAdd 1 (Fin.castAdd 1 l)) (Fin.last (b + 1))
  have keepLegal (l : Fin (b + 1)) (x y : Fin dt) : appendOne B same l x y → B'' (keep l) x y := by
    refine Fin.lastCases ?_ ?_ l
    · simp only [keep, B'', appendOne_aux]
      exact id
    · intro l
      rw [show l.castSucc = Fin.castAdd 1 l from Fin.ext rfl]
      simp only [keep, B'', B', appendOne_old]
      exact id
  have read : M'' ∘ keep = appendOne M H := by
    funext l
    refine Fin.lastCases ?_ ?_ l
    · simp only [Function.comp_apply, M'', keep, appendOne_aux]
    · intro j
      rw [show j.castSucc = Fin.castAdd 1 j from Fin.ext rfl]
      simp only [Function.comp_apply, M'', keep, appendOne_old, M']
  have use := domainBinaryRelabelStructuredFiniteQuery basis keep M'' U (fun _ => 1)
    D (appendOne B same) B'' T keepLegal
  rw [read] at use
  exact inverse.comp (paid.comp use)

end SymPlGH.TwoSorted
