module

public import SymPlGH.Hardness.Sorted.ShoreAccess
public import SymPlGH.Problem.Native.NativeSchurPayment
public import SymPlGH.Hardness.Sorted.PumpAtomData
public import SymPlGH.Problem.Native.NativeOrientedBoundary

/-!
# Access of the physical labels of the pump from the paid language

See Section 28. Every physical label `M j` reads, on each pair of
shores, as zero, the identity, a label of the paid native language placed on
that pair, or a Hadamard power of such a label (`PaidPiece`, stated with
`PumpAtomData`), and its nonzero entries follow a permutation of the shores. Then plane graphs over the
physical labels reduce to the public problem of the sorted edge through the
query of the paid language (`binaryPaletteAccessOn_of_paidPieces`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SymPlGH.Hardness.Sorted.Pump

open PlanarHom PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.PrescribedDomains
open SymPlGH SymPlGH.TwoSorted SymPlGH.TwoSorted.TwinPhaseCompletionData PlanarCounting.Statement
open SymPlGH.Hardness.Sorted.ShoreRewrite
open scoped Classical

variable {F : ExactFieldPresentation} {l r q : ℕ}

variable {D : TwinPhaseCompletionData F l r q q} {s₁ s₂ : Fin 2}
  {A : Matrix (Fin (l + r)) (Fin (l + r)) F.K} (Q : D.PaidNativeSchurBinary s₁ s₂ A) {b : ℕ}
  (M : Fin b → Matrix (Fin (l + r)) (Fin (l + r)) F.K)

/-- The piece read by a label on a pair of shores, with its policy. -/
def PieceFits (j : Fin b) (s t : Fin 2) (k : PieceKind Q.count) : Prop :=
  (∀ x y, nativeColourTag x = s → nativeColourTag y = t → M j x y = pieceTable Q.tables k x y) ∧
    match k with
    | .placed i => Q.policy i s t
    | .power i _ => Q.policy i s t
    | _ => True

/-- Every paid piece fits some placed label. -/
theorem exists_pieceFits {j : Fin b} {s t : Fin 2} (h : PaidPiece Q M j s t) :
    ∃ k, PieceFits Q M j s t k := by
  cases h with
  | zero h => exact ⟨.zero, fun x y hx hy => by rw [h x y hx hy]; rfl, trivial⟩
  | identity h => exact ⟨.identity, fun x y hx hy => by rw [h x y hx hy, pieceTable, Matrix.one_apply], trivial⟩
  | placed i hp h => exact ⟨.placed i, fun x y hx hy => by rw [h x y hx hy]; rfl, hp⟩
  | power i p hp h => exact ⟨.power i p, fun x y hx hy => by rw [h x y hx hy]; rfl, hp⟩

/-- **Access of the physical labels from the paid language** (the hypothesis `BinaryPaletteAccessOn` of the
pump assembly). -/
theorem binaryPaletteAccessOn_of_paidPieces (pieces : ∀ j s t, PaidPiece Q M j s t)
    (shores : ∀ j, ∃ π : Equiv.Perm (Fin 2), ∀ x y, M j x y ≠ 0 →
      nativeColourTag y = π (nativeColourTag x)) :
    SymPlGH.Hardness.Ordinary.BinaryPaletteAccessOn
      (SymPlGH.HolantNetwork.UndirectedTallyPlaneValid (0 : Fin b → ℤ))
      D.originalPresentation.symmetricBlockPresentation F M := by
  let kind : Fin b → Fin 2 → Fin 2 → PieceKind Q.count := fun j s t =>
    Classical.choose (exists_pieceFits Q M (pieces j s t))
  have fits : ∀ j s t, PieceFits Q M j s t (kind j s t) := fun j s t =>
    Classical.choose_spec (exists_pieceFits Q M (pieces j s t))
  let π : Fin b → Equiv.Perm (Fin 2) := fun j => Classical.choose (shores j)
  have hπ : ∀ j x y, M j x y ≠ 0 → nativeColourTag y = π j (nativeColourTag x) := fun j =>
    Classical.choose_spec (shores j)
  have spec : KindSpec nativeColourTag M Q.tables kind := fun j x y =>
    (fits j (nativeColourTag x) (nativeColourTag y)).1 x y rfl rfl
  have policy : ∀ j s t i, (kind j s t = .placed i ∨ ∃ p, kind j s t = .power i p) → Q.policy i s t := by
    intro j s t i h
    have := (fits j s t).2
    rcases h with h | ⟨p, h⟩ <;> rw [h] at this <;> exact this
  have hD : crossDomains l r = shoreDomains nativeColourTag := by
    funext s
    ext x
    exact (nativeColourTag_eq_iff x s).symm
  refine binaryPaletteAccessOn_of_typed _ F nativeColourTag M Q.tables (crossDomains l r) hD Q.policy
    PlanarHom.HomogeneousSourceOrientation.emptyPolicies kind spec policy π hπ Q.access _ (fun g hg => hg.1) ?_
  intro g c hg hc
  refine ⟨(GraphComponentCode.components_promises g hg.1 c hc).1, fun v => ?_⟩
  simp [SymPlGH.HolantNetwork.listTally, encodedEdgeCharge]

end SymPlGH.Hardness.Sorted.Pump
