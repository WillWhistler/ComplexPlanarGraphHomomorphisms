module

public import SymPlGH.Problem.Balanced.BalancedIndexedGadgetQuery
public import SymPlGH.Problem.Balanced.BalancedProductInterpolation

/-!
# Balanced queries for a product of specialized neutral labels

First adjoin every factor in the same language. A planar parallel
template then appends the product while retaining all original labels.
The case of an empty product keeps the two isolated terminals.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.Complexity.MixedCode

open PlanarHom.ProductCompatibility PlanarHom.FiniteLanguageAliases
open PlanarHom.EdgeSubstitution PlanarHom.MultiGraph PlanarHom.FixedGadgetNetwork
open SymPlGH.Reduction.Exact
open scoped Classical BigOperators Matrix

variable {C K : Type} [Fintype C] [Field K] [Algebra ℚ K] {dimension a b : ℕ}

/-- The balanced query for a finite product of neutral labels. -/
def balancedFiniteNeutralProductStructuredFiniteQuery
    (basis : Module.Basis (Fin dimension) ℚ K) (M : Fin b → Matrix C C K)
    (charge : Fin b → ℤ) (N : Fin a → Matrix C C K) (old : Fin a → Fin b)
    (neutral : ∀ i, charge (old i) = 0)
    (zero : ∀ i x y, M (old i) x y = 0 → N i x y = 0)
    (products : ∀ i, HasProductMaps (fun p : C × C => M (old i) p.1 p.2)
      (fun p => N i p.1 p.2)) :
    BalancedGraphQuery basis (appendFamily M N) (appendFamily charge (fun _ => 0)) M charge := by
  induction a with
  | zero =>
    simpa only [appendFamily_zero, Function.comp_id] using
      (balancedRelabelStructuredFiniteQuery basis (id : Fin b → Fin b) M charge)
  | succ a ih =>
    let prev := ih (fun i => N i.castSucc) (fun i => old i.castSucc)
      (fun i => neutral i.castSucc) (fun i => zero i.castSucc) (fun i => products i.castSucc)
    let add := balancedAppendNeutralProductStructuredFiniteQuery basis
      (appendFamily M (fun i : Fin a => N i.castSucc))
      (appendFamily charge (fun _ : Fin a => 0)) ((old (Fin.last a)).castAdd a)
      (by simpa only [appendFamily_old] using neutral (Fin.last a))
      (N (Fin.last a))
      (by simpa only [appendFamily_old] using zero (Fin.last a))
      (by simpa only [appendFamily_old] using products (Fin.last a))
    rw [appendFamily_succ M N, appendFamily_succ charge (fun _ : Fin (a + 1) => 0)]
    exact prev.comp add

/-- Parallel placement of a fixed neutral word pays its entrywise
product, including the all-ones table supplied by the empty word. -/
theorem exists_balancedAppendParallelProductQuery
    (basis : Module.Basis (Fin dimension) ℚ K) (M : Fin b → Matrix C C K)
    (charge : Fin b → ℤ) (word : Fin a → Fin b) (neutral : ∀ i, charge (word i) = 0) :
    Nonempty (BalancedGraphQuery basis (appendOne M (fun x y => ∏ i, M (word i) x y))
      (appendOne charge 0) M charge) := by
  let G := TwoTerminal.parallelEdges a
  let empty : Empty ≃ Fin 0 := Fintype.equivFin Empty
  let H := G.reindexInternal empty (Equiv.refl (Fin a))
  let T := ofColoredTwoTerminal H word
  have plane : TwoTerminal.PlanarEdgeGadget H :=
    G.reindexInternal_planar empty (Equiv.refl _) (TwoTerminal.StripDrawing.parallelEdges_planarEdgeGadget a)
  have balance (v : Bool ⊕ Fin 0) : chargeDivergence H (charge ∘ word) v = terminalCharge 0 v := by
    have each (f : Fin a) (t : Bool ⊕ Fin 0) : (if t = v then charge (word f) else 0) = 0 := by
      simp [neutral f]
    rw [chargeDivergence_eq_sub]
    simp only [Function.comp_apply, each, Finset.sum_const_zero, sub_zero]
    rcases v with u | impossible
    · cases u <;> simp [terminalCharge]
    · exact impossible.elim0
  have read : templateInteraction T M Fin.elim0 = fun x y => ∏ i, M (word i) x y := by
    rw [templateInteraction_colored]
    have rename : TwoTerminal.coloredSignature H (M ∘ word) (fun _ => 1) =
        TwoTerminal.coloredSignature G (M ∘ word) (fun _ => 1) :=
      G.coloredSignature_reindexInternal empty (Equiv.refl (Fin a)) (M ∘ word) (fun _ => 1)
    exact rename.trans (by
      funext x y
      simp [G, TwoTerminal.parallelEdges, TwoTerminal.coloredSignature, TwoTerminal.extend])
  have pay := exists_paidNeutralTemplateFamily basis M charge (fun _ : Fin 1 => T)
    (fun _ => ofColoredTwoTerminal_valid H word) (fun _ => ofColoredTwoTerminal_boundary H word)
    (fun _ => 1) (fun _ => ofColoredTwoTerminal_planar H word plane)
    (fun _ => ofColoredTwoTerminal_carriesCharge H word charge 0 balance)
  have readScaled : (1 : K) • templateInteraction T M Fin.elim0 = fun x y => ∏ i, M (word i) x y :=
    (one_smul K _).trans read
  rw [appendFamily_succ (r := 0) M, appendFamily_succ (r := 0) charge,
    appendFamily_zero M, appendFamily_zero charge] at pay
  simpa only [readScaled] using pay

/-- Restrict a balanced language to the old labels and its final appended
label, without exposing the intervening auxiliary labels. -/
def balancedRetainAppendedStructuredFiniteQuery
    (basis : Module.Basis (Fin dimension) ℚ K) (M : Fin b → Matrix C C K)
    (N : Fin a → Matrix C C K) (T : Matrix C C K)
    (charge : Fin b → ℤ) (extra : Fin a → ℤ) (grade : ℤ) :
    BalancedGraphQuery basis (appendOne M T) (appendOne charge grade)
      (appendOne (appendFamily M N) T) (appendOne (appendFamily charge extra) grade) := by
  let keep : Fin (b + 1) → Fin (b + a + 1) :=
    appendOne (fun j : Fin b => (j.castAdd a).castAdd 1) (Fin.last (b + a))
  have read {B : Type} (old : Fin b → B) (factors : Fin a → B) (x : B) :
      appendOne (appendFamily old factors) x ∘ keep = appendOne old x := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Function.comp_apply, keep, appendOne_old, appendFamily_old]
    · have hj : j = 0 := Subsingleton.elim _ _
      subst j
      have last : (0 : Fin 1).natAdd b = Fin.last b := Fin.ext rfl
      simp only [Function.comp_apply, last, keep, appendOne_aux]
  have select := balancedRelabelStructuredFiniteQuery basis keep
    (appendOne (appendFamily M N) T) (appendOne (appendFamily charge extra) grade)
  rw [read M N T, read charge extra grade] at select
  exact select

/-- Pay one product of separately interpolated factors without
exposing the auxiliary factor labels in the final problem. -/
theorem exists_balancedAppendSpecializedProductQuery
    (basis : Module.Basis (Fin dimension) ℚ K) (M : Fin b → Matrix C C K)
    (charge : Fin b → ℤ) (N : Fin a → Matrix C C K) (old : Fin a → Fin b)
    (neutral : ∀ i, charge (old i) = 0)
    (zero : ∀ i x y, M (old i) x y = 0 → N i x y = 0)
    (products : ∀ i, HasProductMaps (fun p : C × C => M (old i) p.1 p.2)
      (fun p => N i p.1 p.2)) :
    Nonempty (BalancedGraphQuery basis (appendOne M (fun x y => ∏ i, N i x y))
      (appendOne charge 0) M charge) := by
  let labels := appendFamily M N
  let charges := appendFamily charge (fun _ : Fin a => 0)
  let word (i : Fin a) := i.natAdd b
  let table : Matrix C C K := fun x y => ∏ i, N i x y
  let pay := balancedFiniteNeutralProductStructuredFiniteQuery basis M charge N old neutral zero products
  obtain ⟨parallel⟩ := exists_balancedAppendParallelProductQuery basis labels charges word
    (fun j => appendFamily_new charge (fun _ => 0) j)
  have product : (fun x y => ∏ i, labels (word i) x y) = table := by
    funext x y
    simp only [labels, word, table, appendFamily_new]
  rw [product] at parallel
  let select := balancedRetainAppendedStructuredFiniteQuery basis M N table charge (fun _ => 0) 0
  exact ⟨pay.comp (parallel.comp select)⟩

end PlanarHom.Complexity.MixedCode
