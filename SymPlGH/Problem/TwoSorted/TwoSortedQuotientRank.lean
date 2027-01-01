module

public import SymPlGH.Problem.Paid.PaidOriginalQuotientRank
public import SymPlGH.Problem.TwoSorted.TwoSortedTypedPublicFiniteQuery

/-!
# Full quotient rank of a two-sorted presentation

The typed public comparison pays the original cross-shore roster.
The declared shore domains are in bijection with the literal colour
indices, which preserves rank and the actual proportional classes.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open PlanarHom.FixedRealRootRestrictions.Bipartite (domains)
open PlanarHom.HomogeneousSourceOrientation (sidePolicies emptyPolicies)
open scoped Classical Matrix

abbrev blockDomains (l r : ℕ) := domains (@colourSide l r)

/-- Number the physical left colours in the corresponding sorted domain. -/
def leftDomainNumbering (l r : ℕ) : Fin l ≃ blockDomains l r 0 := by
  let cast (i : Fin l) : blockDomains l r 0 :=
    ⟨Fin.castAdd r i, by simp [blockDomains, domains]⟩
  refine Equiv.ofBijective cast ⟨?_, ?_⟩
  · intro i j same
    exact Fin.ext (congrArg (fun x : blockDomains l r 0 => x.val.val) same)
  · intro i
    obtain ⟨h, code⟩ := (finSumFinEquiv : Fin l ⊕ Fin r ≃ Fin (l + r)).surjective i.val
    cases h with
    | inl a => exact ⟨a, Subtype.ext code⟩
    | inr b =>
      have h := i.property
      change colourSide i.val = false at h
      rw [← code] at h
      simp [colourSide] at h

/-- Number the physical right colours in the corresponding sorted domain. -/
def rightDomainNumbering (l r : ℕ) : Fin r ≃ blockDomains l r 1 := by
  let cast (i : Fin r) : blockDomains l r 1 :=
    ⟨Fin.natAdd l i, by simp [blockDomains, domains]⟩
  refine Equiv.ofBijective cast ⟨?_, ?_⟩
  · intro i j same
    have vals := congrArg (fun x : blockDomains l r 1 => x.val.val) same
    change l + i.val = l + j.val at vals
    exact Fin.ext (Nat.add_left_cancel vals)
  · intro i
    obtain ⟨h, code⟩ := (finSumFinEquiv : Fin l ⊕ Fin r ≃ Fin (l + r)).surjective i.val
    cases h with
    | inl a =>
      have h := i.property
      change colourSide i.val = true at h
      rw [← code] at h
      simp [colourSide] at h
    | inr b => exact ⟨b, Subtype.ext code⟩

private def proportionalRowClassSubmatrixEquiv
    {I I' J J' : Type*} (A : Matrix I J ℂ) (e : I' ≃ I) (f : J' ≃ J) :
    ProportionalRowClass (A.submatrix e f) ≃ ProportionalRowClass A :=
  Quotient.congr e (fun x y => by
    change FlatRowsProportional (A.submatrix e f) x y ↔ FlatRowsProportional A (e x) (e y)
    constructor
    · rintro ⟨c, hc, rows⟩
      refine ⟨c, hc, ?_⟩
      intro j
      obtain ⟨j', rfl⟩ := f.surjective j
      exact rows j'
    · rintro ⟨c, hc, rows⟩
      exact ⟨c, hc, fun j => rows (f j)⟩)

/-- For a zero-free two-sorted interaction, public nonhardness forces
rank equal to the counts of proportional rows and columns and
dividing the sizes of both shores. -/
theorem zeroFreeTwoSorted_fullQuotientRank
    {l r : ℕ} [Nonempty (Fin l)] [Nonempty (Fin r)] (P : Presentation l r)
    (zeroFree : ∀ i j, P.block i j ≠ 0)
    (notHard : ¬ SymPlGH.GHStatement.IsTuringHard P.symmetricBlockPresentation) :
    let A : Matrix (Fin l) (Fin r) ℂ := fun i j => P.field.complexEmbedding (P.block i j)
    A.rank = Fintype.card (ProportionalRowClass A) ∧
      A.rank = Fintype.card (ProportionalRowClass Aᵀ) ∧
      A.rank ∣ l ∧ A.rank ∣ r := by
  let M : Fin 1 → Matrix (Fin (l + r)) (Fin (l + r)) P.field.K :=
    fun _ => P.symmetricBlockPresentation.interaction.table
  let D := blockDomains l r
  let e := leftDomainNumbering l r
  let f := rightDomainNumbering l r
  let _ : Nonempty (D 0) := ⟨e (Classical.choice inferInstance)⟩
  let _ : Nonempty (D 1) := ⟨f (Classical.choice inferInstance)⟩
  have block (i : Fin l) (j : Fin r) : M 0 (e i).val (f j).val = P.block i j :=
    symmetricBlock_left_right P.block i j
  have live (i : D 0) (j : D 1) : M 0 i.val j.val ≠ 0 := by
    obtain ⟨a, rfl⟩ := e.surjective i
    obtain ⟨b, rfl⟩ := f.surjective j
    rw [block]
    exact zeroFree a b
  have rank := paidZeroFreeBlock_fullQuotientRank P.symmetricBlockPresentation P.field M
    Fin.elim0 D sidePolicies emptyPolicies 0 0 1 (show (0 : Fin 2) ≠ 1 from zero_ne_one) live
    (crossTypedPublicFieldFiniteQuery P) notHard
  let W : Matrix (D 0) (D 1) ℂ := fun i j => P.field.complexEmbedding (M 0 i.val j.val)
  let A : Matrix (Fin l) (Fin r) ℂ := fun i j => P.field.complexEmbedding (P.block i j)
  change W.rank = Fintype.card (ProportionalRowClass W) ∧
    W.rank = Fintype.card (ProportionalRowClass Wᵀ) ∧
    W.rank ∣ Fintype.card (D 0) ∧ W.rank ∣ Fintype.card (D 1) at rank
  have table : W.submatrix e f = A := by
    funext i j
    exact congrArg P.field.complexEmbedding (block i j)
  have transposed : Wᵀ.submatrix f e = Aᵀ := by
    rw [← Matrix.transpose_submatrix, table]
  have rowCount := Fintype.card_congr (proportionalRowClassSubmatrixEquiv W e f)
  have columnCount := Fintype.card_congr (proportionalRowClassSubmatrixEquiv Wᵀ f e)
  rw [table] at rowCount
  rw [transposed] at columnCount
  have rankTable : A.rank = W.rank := by
    rw [← table, Matrix.rank_submatrix]
  have leftSize := Fintype.card_congr e
  have rightSize := Fintype.card_congr f
  rw [Fintype.card_fin] at leftSize rightSize
  rw [← rankTable, ← rowCount, ← columnCount, ← leftSize, ← rightSize] at rank
  exact rank

end SymPlGH.TwoSorted
