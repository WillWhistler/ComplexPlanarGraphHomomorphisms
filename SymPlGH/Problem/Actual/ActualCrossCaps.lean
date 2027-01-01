module

public import SymPlGH.Problem.Actual.ActualCrossTwinResponse
public import SymPlGH.Problem.Paid.PaidNeutralReturnReadouts
public import SymPlGH.Problem.TypedCrossCapValue

/-!
# Uniform caps of a positive saturated cross table

Pay the table together with the original primitive. The two
planar pendants keep the cross label at its ordered placement.
Their positive unary reads are constant on twin classes, so
public nonhardness forces one value on each shore.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.TypedPendant
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.FiniteLanguageAliases PlanarHom.HomogeneousSourceOrientation
open SymPlGH.Bridge
open scoped Classical Matrix BigOperators

variable {F : ExactFieldPresentation} {l r c d : ℕ} (D : TwinPhaseCompletionData F l r c d)
local notation "Dom" => crossDomains l r

private def realCap (N : Dom 0 → Dom 1 → ℝ) (onRight : Bool) : Dom (crossCapRoot onRight) → ℝ :=
  match onRight with
  | false => fun x => ∑ y : Dom 1, N x y
  | true => fun y => ∑ x : Dom 0, N x y

set_option backward.isDefEq.respectTransparency false in
/-- Both cap sums of a paid positive cross table are constant if
the table is invariant under the primitive's two twin relations. -/
theorem positiveCaps_constant_of_paidCross
    [Nonempty (Dom 0)] [Nonempty (Dom 1)]
    (reduced : D.HasReducedCore) (zeroFree : ∀ i j, D.core i j ≠ 0)
    (notHard : ¬ IsTuringHard D.originalPresentation.symmetricBlockPresentation)
    (E : ExactFieldPresentation) (embed : F.K →+* E.K) {b u : ℕ}
    (M : Fin b → Matrix (Fin (l+r)) (Fin (l+r)) E.K)
    (U : Fin u → Fin (l+r) → E.K)
    (B : Fin b → Fin 2 → Fin 2 → Prop) (T : Fin u → Fin 2 → Prop)
    (original selected : Fin b)
    (fieldRead : ∀ a, E.intoQbar (embed a) = F.intoQbar a)
    (old : M original = Matrix.of (fun x y => embed (D.nativeTable x y)))
    (primitivePlaced : B original 0 1) (placed : B selected 0 1)
    (access : DomainProductQuery E.planarHomBasis M U (fun _ => 1) Dom B T
      SymPlGH.GHStatement.publicInputBits.toFinEncoding (numberFieldEncoding F.planarHomBasis).toFinEncoding
      (value D.originalPresentation.symmetricBlockPresentation))
    (N : Dom 0 → Dom 1 → ℝ) (positive : ∀ x y, 0 < N x y)
    (entry : ∀ (x : Dom 0) (y : Dom 1), E.complexEmbedding (M selected x.val y.val) = (N x y : ℂ))
    (twinRead : ∀ (x x' : Dom 0) (y y' : Dom 1), D.NativeTwins 0 x x' →
      D.NativeTwins 1 y y' → N x y = N x' y') :
    (∀ x x' : Dom 0, (∑ y : Dom 1, N x y) = ∑ y : Dom 1, N x' y) ∧
    (∀ y y' : Dom 1, (∑ x : Dom 0, N x y) = ∑ x : Dom 0, N x y') := by
  have capRead (side : Bool) (x : Dom (crossCapRoot side)) :
      E.complexEmbedding (rootedDomainUnary (crossCapGraph side) (fun _ => selected)
        (fun _ => crossCapRoot (!side)) M Dom x.val) = (realCap N side x : ℂ) := by
    rw [rootedDomainUnary_crossCapGraph]
    cases side
    · simp only [crossCapSum, realCap, map_sum, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun y _ => entry x y
    · simp only [crossCapSum, realCap, map_sum, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun z _ => entry z x
  have capPos (side : Bool) (x : Dom (crossCapRoot side)) : 0 < realCap N side x := by
    cases side
    · exact Finset.sum_pos (fun y _ => positive x y) Finset.univ_nonempty
    · exact Finset.sum_pos (fun y _ => positive y x) Finset.univ_nonempty
  have capNeutral (side : Bool) (x y : Dom (crossCapRoot side))
      (same : D.NativeTwins (crossCapRoot side) x y) : realCap N side x = realCap N side y := by
    cases side
    · exact Finset.sum_congr rfl (fun i _ => twinRead x y i i same rfl)
    · exact Finset.sum_congr rfl (fun i _ => twinRead i i x y rfl same)
  have constant (side : Bool) (x y : Dom (crossCapRoot side)) :
      realCap N side x = realCap N side y := by
    let root := crossCapRoot side
    let G := crossCapGraph side
    let leaf := fun _ : Fin 1 => crossCapRoot (!side)
    let unary := rootedDomainUnary G (fun _ => selected) leaf M Dom
    let M₁ := appendOne M (fun x _ => unary x)
    let U₁ := appendOne U unary
    let B₁ := appendOne B (fun s t => s = root ∧ t = root)
    let T₁ := appendOne T (· = root)
    let mark := Fin.last u
    let : Nonempty (Dom root) := ⟨x⟩
    have edges (e : Fin 1) :
        B selected (Sum.elim (fun _ => root) leaf (G.src e))
          (Sum.elim (fun _ => root) leaf (G.dst e)) := by
      change B selected (Sum.elim (fun _ => crossCapRoot side) leaf ((crossCapGraph side).src e))
        (Sum.elim (fun _ => crossCapRoot side) leaf ((crossCapGraph side).dst e))
      rw [crossCapGraph_src, crossCapGraph_dst]
      exact placed
    have cap := rootedDomainUnaryAppendStructuredFiniteQuery
      E.planarHomBasis G (fun _ => selected) leaf (crossCapGraph_planar side)
      M U Dom B T root edges access
    exact D.eq_of_overfieldPaidNeutralUnary_positive reduced zeroFree notHard E embed
      fieldRead M₁ U₁ B₁ T₁ (original.castAdd 1)
      ((appendOne_old _ _ _).trans old)
      (by change appendOne B _ (original.castAdd 1) 0 1; rw [appendOne_old]; exact primitivePlaced)
      cap mark root (by rw [show T₁ mark = (· = root) from appendOne_aux _ _])
      (realCap N side) (fun z => by rw [show U₁ mark = unary from appendOne_aux _ _]; exact capRead side z)
      (fun z => (capPos side z).le) (capNeutral side) x y (capPos side x) (capPos side y)
  exact ⟨constant false, constant true⟩


set_option backward.isDefEq.respectTransparency false in
/-- The actual cross relations force constant positive caps. -/
theorem positiveCaps_constant_of_actualCrossRelations
    [Nonempty (Dom 0)] [Nonempty (Dom 1)]
    (reduced : D.HasReducedCore) (zeroFree : ∀ i j, D.core i j ≠ 0)
    (notHard : ¬ IsTuringHard D.originalPresentation.symmetricBlockPresentation)
    (target : Dom 0 × Dom 1 → Qbarˣ) (relations : D.RespectsActualCrossRelations target)
    (N : Dom 0 → Dom 1 → ℝ) (positive : ∀ x y, 0 < N x y)
    (read : ∀ x y, qbarComplexEmbedding (target (x,y) : Qbar) = (N x y : ℂ)) :
    (∀ x x' : Dom 0, (∑ y : Dom 1, N x y) = ∑ y : Dom 1, N x' y) ∧
    (∀ y y' : Dom 1, (∑ x : Dom 0, N x y) = ∑ x : Dom 0, N x y') := by
  obtain ⟨a, roster, E, embed, result, fieldRead, values, ⟨access⟩⟩ :=
    D.exists_actualCrossTorusPointQuery target relations
  let primitive := Matrix.of (fun x y => embed (D.nativeTable x y))
  let tables := appendFamily (fun _ : Fin 1 => primitive)
    (fun i => Matrix.of (fun x y => embed (D.actualBinaryValue (roster i).val x y)))
  let policy (x y : Fin 2) := x = 0 ∧ y = 1
  let M := appendOne tables result
  let B := appendOne (appendFamily sidePolicies (fun (_ : Fin a) => policy)) policy
  let selected := Fin.last (1+a)
  let original := ((0 : Fin 1).castAdd a).castAdd 1
  let U : Fin 0 → Fin (l+r) → E.K := Fin.elim0
  have old : M original = primitive := (appendOne_old _ _ _).trans (appendFamily_old _ _ _)
  have placed : B selected 0 1 := by
    change appendOne _ policy (Fin.last (1+a)) 0 1
    rw [appendOne_aux]
    exact ⟨rfl,rfl⟩
  have primitivePlaced : B original 0 1 := by
    change appendOne (appendFamily sidePolicies _) policy
      (((0 : Fin 1).castAdd a).castAdd 1) 0 1
    rw [appendOne_old, appendFamily_old]
    simp [sidePolicies, PlanarHom.TypedBipartiteContext.crossPolicy]
  have atSelected : M selected = result := appendOne_aux _ _
  have entry (x : Dom 0) (y : Dom 1) : E.complexEmbedding (result x.val y.val) = (N x y : ℂ) := by
    change qbarComplexEmbedding (E.intoQbar (result x.val y.val)) = _
    rw [values, read]
  have twinRead (x x' : Dom 0) (y y' : Dom 1)
      (xl : D.NativeTwins 0 x x') (yr : D.NativeTwins 1 y y') : N x y = N x' y' := by
    apply Complex.ofReal_injective
    rw [← read x y, ← read x' y', relations.twin_constant D xl yr]
  exact D.positiveCaps_constant_of_paidCross reduced zeroFree notHard E embed.toRingHom
    M U B emptyPolicies original selected fieldRead old primitivePlaced placed access N positive
    (fun x y => by rw [atSelected]; exact entry x y) twinRead

end SymPlGH.TwoSorted.TwinPhaseCompletionData
