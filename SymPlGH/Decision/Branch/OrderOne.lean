module

public import SymPlGH.Decision.Branch.Choice
public import SymPlGH.Hardness.Ordinary.OrderOne
public import SymPlGH.FiniteType.SortedAlgebra

/-!
# Order one: accept directly

Lemma 45.1 (at core order one accept directly; at `q = 1` the
edge has rank one, giving finite type directly), in both modes.

* `sorted_frt_of_order_one`: a sorted sheet whose lift has core order one
  has FRT. At the period every exact-degree table at two row marks is
  constant: by the sorted phase factorization its complex image is
  `c^{|E|}` times the mark phases to the period, which are one, times a
  class tensor of the single row class.
* `frt_of_orderOneB`: at a code passing `orderOneB` the denoted sheet has
  FRT, in both modes.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Decision.Branch

open SymPlGH.Decision.Run SymPlGH.Assembly SymPlGH.FiniteType PlanarCounting.Statement
open SymPlGH PlanarHom

/-- **Sorted order one**: a sorted sheet whose chosen lift has core order one
has FRT. -/
theorem sorted_frt_of_order_one {l r : ℕ} (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K)
    (h : (EdgeProblem.sorted F B).IsSheet) (hord : (Classical.choice h).order = 1) :
    (EdgeProblem.sorted F B).FRT := by
  rw [EdgeProblem.sorted_frt_iff_exactFlat F B h]
  set P := Classical.choice h
  intro t ht p p' hp hp'
  obtain ⟨V, E, _, _, G, -, -, hdeg, sort, rfl⟩ := ht
  have hcl : ∀ x, P.rowClass x = ⟨0, by omega⟩ := fun x => Fin.ext (by
    have := (P.rowClass x).isLt
    omega)
  have key : ∀ x y : Fin l, F.complexEmbedding
      (typedBoundaryGraphValue G (fun _ => doubleTable (Matrix.of B)) shoreOf
        (Sum.elim (fun _ => 0) sort) ![Sum.inl x, Sum.inl y]) =
      P.scale ^ Fintype.card E *
        sortedClassValue F.complexEmbedding P G (Sum.elim (fun _ => 0) sort)
          (fun _ => Sum.inl ⟨0, by omega⟩) := by
    intro x y
    rw [sorted_phase_factorization F.complexEmbedding P G _ _ (by
      intro i; fin_cases i <;> rfl)]
    have hph : ∏ i : Fin 2, sPhase F.complexEmbedding P (![Sum.inl x, Sum.inl y] i) ^
        G.degree (.inl i) = 1 := by
      rw [Fin.prod_univ_two, hdeg 0, hdeg 1]
      exact by
        rw [show (EdgeProblem.sorted F B).sheetPeriod h = P.period from rfl]
        rw [sPhase_pow_period, sPhase_pow_period, one_mul]
    rw [hph, mul_one]
    congr 2
    funext i
    fin_cases i <;> simp [sClass, hcl]
  have heq : Matrix.of (fun x y => typedBoundaryGraphValue G (fun _ => doubleTable (Matrix.of B))
      shoreOf (Sum.elim (fun _ => 0) sort) ![Sum.inl x, Sum.inl y]) p.1 p.2 =
      Matrix.of (fun x y => typedBoundaryGraphValue G (fun _ => doubleTable (Matrix.of B))
      shoreOf (Sum.elim (fun _ => 0) sort) ![Sum.inl x, Sum.inl y]) p'.1 p'.2 := by
    apply F.complexEmbedding.injective
    simp only [Matrix.of_apply]
    rw [key, key]
  have hval : Matrix.of (fun x y => typedBoundaryGraphValue G (fun _ => doubleTable (Matrix.of B))
      shoreOf (Sum.elim (fun _ => 0) sort) ![Sum.inl x, Sum.inl y]) p.1 p.2 /
      Matrix.of (fun x y => typedBoundaryGraphValue G (fun _ => doubleTable (Matrix.of B))
      shoreOf (Sum.elim (fun _ => 0) sort) ![Sum.inl x, Sum.inl y]) p'.1 p'.2 = 1 := by
    rw [heq]; exact div_self hp'
  beta_reduce
  rw [hval]
  exact IsOfFinOrder.one

/-- **Accept at order one** (for Theorem 45.2): a code passing `orderOneB`
denotes a sheet with FRT, in both modes. -/
theorem frt_of_orderOneB {c : SheetCode} {S : EdgeProblem} (hd : Denotes c S) (hs : S.IsSheet)
    (h1 : orderOneB c = true) : S.FRT := by
  cases S with
  | ordinary P =>
    exact SymPlGH.Hardness.Ordinary.ordinary_frt_of_order_one P (Classical.choice hs)
      ((ordinary_orderOneB_iff hd (Classical.choice hs).toPeriodicLift).1 h1)
  | sorted F B =>
    exact sorted_frt_of_order_one F B hs ((sorted_orderOneB_iff hd (Classical.choice hs)).1 h1)

end SymPlGH.Decision.Branch
