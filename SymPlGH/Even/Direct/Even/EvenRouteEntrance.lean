module

public import SymPlGH.Even.Direct.Route.RouteFrameAt
public import SymPlGH.Even.Direct.EntrancePointedExchanges
public import SymPlGH.Even.Direct.BankCodeFamily
public import SymPlGH.Even.Direct.ClassVariants
public import SymPlGH.Even.Resources.ReplayBanks
public import SymPlGH.Problem.RouteSAssembly
public import SymPlGH.Structure.Primary.RootedEntrance

/-!
# The entrance of the route at an even datum

Section 14 (the banks, the carriers and the host passage), Lemmas 14.24 and 14.32 (the exchanges of the three codes,
their probe placements and the mirror placement).

At an even datum with a framed cyclic presentation of finite raw type and a conjugation with the roots of the copy
scales, `q` is positive (the square root of `q` is the reading of a nonzero root, `FramedCyclicPresentation.q_pos`), and
the route has its entrance (`exists_evenRouteEntrance`): the uniform code models with their bank data and the right
entrance carriers at the tag period and the entry period (`banksOfCyclic`), the placed exchanges of the three codes
with the root flips of the maximal codes (`exists_pointedEntranceExchanges`), their probe placements through the right
strand (`exists_codeProbes_right`), the mirror placement and the conjugation of the right control, the finiteness of the
rays at every contour (the rays of the local palette, `finite_markedRays_of_rawType`), and the entry period dividing the
tag period, a power of two. The variants of the class code are finitely many (`classVariants_finite`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted FieldReaderCycle

/-- **The square root of `q` is the reading of a nonzero root, so `q` is positive.** -/
theorem _root_.SymPlGH.TwoSorted.FramedCyclicPresentation.q_pos {q : ℕ} {P : Presentation q q}
    {R : ResiduePalette P} {D : FramedProductData P R} {n : ℕ} (Cy : FramedCyclicPresentation D n) : 0 < q := by
  rcases Nat.eq_zero_or_pos q with h | h
  · refine absurd (Cy.field.complexEmbedding.injective ?_) Cy.rootNonzero
    rw [Cy.readRoot, map_zero, h, Nat.cast_zero, Real.sqrt_zero, Complex.ofReal_zero]
  · exact h

/-- **The entrance of the route at an even datum** Lemmas 14.24 and 14.32: the uniform code models of the
two shores with their bank data, the right entrance carriers at the tag period of the cyclic presentation and its entry
period, the entrance data of the route on them, and the finiteness and decidable equality of the variants of the class
code. -/
structure EvenRouteEntrance {q : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀} (D : FramedProductData P₀ R₀)
    {n : ℕ} (Cy : FramedCyclicPresentation D n) where
  [nonempty : Nonempty (Fin q)]
  L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding
  T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true (FieldReaderCycle.rightCarryColour q q)
    D.presentation.field.complexEmbedding
  DL : NativeBankShoreData L
  DR : NativeBankShoreData T
  C : D.RightEntranceCarriers DR.control Cy.tagPeriod n
  X : RouteEntrance D DL DR C
  [fintype : Fintype (ClassVariant D DL DR C)]
  [decEq : DecidableEq (ClassVariant D DL DR C)]

attribute [instance] EvenRouteEntrance.fintype EvenRouteEntrance.decEq

/-- **The route has its entrance at every even datum** Lemmas 14.24 and 14.32 with a framed cyclic
presentation of finite raw type and a conjugation with the roots of the copy scales. -/
theorem exists_evenRouteEntrance {q : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
    {D : FramedProductData P₀ R₀} {n : ℕ} (Cy : FramedCyclicPresentation D n)
    (even : FramedCyclicPresentation.IsEvenDatum D n) (raw : Cy.HasFiniteRawType) (roots : D.ConjugationRoots) :
    0 < q ∧ Nonempty (EvenRouteEntrance D Cy) := by
  have pos : 0 < q := Cy.q_pos
  have : Nonempty (Fin q) := ⟨⟨0, pos⟩⟩
  obtain ⟨conj, compat⟩ := roots.1
  obtain ⟨⟨B⟩, -⟩ := banksOfCyclic D Cy pos conj compat raw
  have finite : ∀ m (word : Fin m → Bool), (ResidueBoundaryGadget.rays D.residuePalette word).Finite := by
    intro m w
    rw [← ResidueBoundaryGadget.phaseLoosened_rays_eq D.residuePalette n w Cy.entryPeriodic]
    exact Cy.finite_markedRays_of_rawType raw w
  obtain ⟨ex, opposite, fixes, colR, colL⟩ :=
    exists_pointedEntranceExchanges D B.left B.right B.carry roots.lower.2 finite
      (nativeSourceOne B.carry.large)
  obtain ⟨pR, pL, pD⟩ := D.exists_codeProbes_right B.left B.right B.carry roots.lower.2
    ((B.carry.source B.left.control (nativeSourceOne B.carry.large)).mirrorSource B.left.control)
  have probes : ∀ c, Nonempty (NativeProbePlacement D.residuePalette (FieldReaderCycle.rightCarryColour q q)
      D.presentation.field.complexEmbedding true (entranceCodeWord c) (entranceCodeChart D B.left B.right B.carry c)) :=
    fun c => match c with
      | .right => pR
      | .left => pL
      | .classCode => pD
  let X : RouteEntrance D B.left B.right B.carry :=
    { ex := ex, opposite := opposite, fixes := fixes, probes := probes, M := B.right.control.mirror,
      edge := B.right.control.edge, left := B.right.control.left, right := B.right.control.right,
      conjK := B.right.control.conjugate, keep := B.right.control.compatible, finite := finite, fixed := roots.lower.2,
      colR := colR, colL := colL, divides := Cy.entryDivides,
      twoPower := even.entryPower }
  let _ : Fintype (ClassVariant D B.left B.right B.carry) :=
    (classVariants_finite D B.left B.right B.carry finite).fintype
  classical
  exact ⟨pos, ⟨⟨B.A, B.B, B.left, B.right, B.carry, X⟩⟩⟩

end SymPlGH.Record.Direct
