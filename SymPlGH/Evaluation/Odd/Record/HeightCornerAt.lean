module

public import SymPlGH.Evaluation.Odd.Record.HeightCorner
public import SymPlGH.Evaluation.Odd.Record.Corner.CornerRankAt

/-!
# The corner projection as an average of products of class three-cycles, at a member

See Section 15.

At a member `C` of the phase calculation over an abstract action, on a word of read pieces: for a class map with at
least one class three-cycle `c₀`, every member `σ` of the class group is a nonempty product of at most `max N 3` class
three-cycles (`VerificationData.cycleList`). With states of the class three-cycles (`PhaseComp.classCycleState`) and
(P1), the action of the corner projection at the unit is

  `𝔇 = |G|⁻¹ ∑_{σ ∈ G} ∏_{g ∈ cycleList σ} W_g`, `W_g` the action of the state of `g`

(`PhaseComp.stateMat_corner_eq_sum`): both sides are actions of actual states with the same fibre, the class average,
and the fibre is faithful.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix Equiv
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Statement
open RecordDatum
open scoped BigOperators

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace PhaseComp

open VerificationData (classThreeCycles classThreeCycles_classEven ClassEven classEven_mul cycleList cycleList_spec)
open VerShared (opCoords classAverageOp permOp permOp_mul letters_of_classEven classPerms mem_classPerms opCoords_smul
  opCoords_finset_sum)

variable {V : VerShared R laws} {A : PhaseAction V} {C : PhaseComp A}

section States

variable (C) in
open Classical in
/-- **A state of a class three-cycle** at the member: on a word of read pieces, a state whose fibre is the graded
place permutation of `g` (the unit word off the class three-cycles and on the other words). -/
def classCycleState (U : List (Fin V.pieces)) {Cl : Type} [Fintype Cl] [DecidableEq Cl] (cls : Fin U.length → Cl)
    (hcls : ∀ i j, cls i = cls j → U.get i = U.get j) (g : Perm (Fin U.length)) : C.NMor [] U :=
  if hg : g ∈ classThreeCycles cls ∧ C.LiveWord U then
    Classical.choose (permState_exists (C := C) U hg.2 cls hcls g (classThreeCycles_classEven cls hg.1))
  else NMor.unitWord C U

/-- At a member, the state of a class three-cycle has the coordinates of the permutation operator of the cycle. -/
theorem classCycleState_ω (U : List (Fin V.pieces)) {Cl : Type} [Fintype Cl] [DecidableEq Cl]
    (cls : Fin U.length → Cl) (hcls : ∀ i j, cls i = cls j → U.get i = U.get j) (hU : C.LiveWord U)
    {g : Perm (Fin U.length)} (hg : g ∈ classThreeCycles cls) :
    (classCycleState C U cls hcls g).ω = opCoords U (V.permOp U g) := by
  classical
  unfold classCycleState
  rw [dite_eq_left_of_eq_true (eq_true ⟨hg, hU⟩)]
  exact (Classical.choose_spec (permState_exists (C := C) U hU cls hcls g (classThreeCycles_classEven cls hg))).2

variable (C) in
/-- **The word product of the states of a nonempty list of class three-cycles.** -/
def cycleChainState (U : List (Fin V.pieces)) {Cl : Type} [Fintype Cl] [DecidableEq Cl] (cls : Fin U.length → Cl)
    (hcls : ∀ i j, cls i = cls j → U.get i = U.get j) :
    Perm (Fin U.length) → List (Perm (Fin U.length)) → C.NMor [] U
  | g, [] => classCycleState C U cls hcls g
  | g, h :: l => wordProd (classCycleState C U cls hcls g) (cycleChainState U cls hcls h l)

/-- At a member, the state of a chain of class three-cycles has the coordinates of the permutation operator of their
product and the product of their state matrices. -/
theorem cycleChainState_spec (hAL : C.ActionLaws) (U : List (Fin V.pieces)) {Cl : Type} [Fintype Cl] [DecidableEq Cl]
    (cls : Fin U.length → Cl) (hcls : ∀ i j, cls i = cls j → U.get i = U.get j) (hU : C.LiveWord U) :
    ∀ (l : List (Perm (Fin U.length))) (g : Perm (Fin U.length)),
      (∀ h ∈ g :: l, h ∈ classThreeCycles cls) →
        ClassEven cls (g :: l).prod ∧
        (cycleChainState C U cls hcls g l).ω = opCoords U (V.permOp U (g :: l).prod) ∧
        stateMat U (cycleChainState C U cls hcls g l) =
          ((g :: l).map fun h => stateMat U (classCycleState C U cls hcls h)).prod
  | [], g, hmem => by
    have hg := hmem g (by simp)
    refine ⟨?_, ?_, ?_⟩
    · simpa using classThreeCycles_classEven cls hg
    · simpa [cycleChainState] using classCycleState_ω U cls hcls hU hg
    · simp [cycleChainState]
  | h :: l, g, hmem => by
    have hg := hmem g (by simp)
    obtain ⟨hev, hω, hst⟩ := cycleChainState_spec hAL U cls hcls hU l h (fun h' hh' => hmem h' (by simp [hh']))
    have hgev := classThreeCycles_classEven cls hg
    refine ⟨?_, ?_, ?_⟩
    · rw [List.prod_cons]
      exact classEven_mul cls hgev hev
    · simp only [cycleChainState]
      rw [ω_wordProd hU (classCycleState_ω U cls hcls hU hg) hω,
        V.permOp_mul U _ g (letters_of_classEven U cls hcls hev) (letters_of_classEven U cls hcls hgev)]
      simp only [List.prod_cons]
    · simp only [cycleChainState]
      rw [stateMat_wordProd hAL, hst]
      simp only [List.map_cons, List.prod_cons]

end States

variable (C) in
/-- **The state of a member of the class group** at the member: the word product of the states of `cycleList σ`. -/
def groupState (U : List (Fin V.pieces)) {Cl : Type} [Fintype Cl] [DecidableEq Cl] (cls : Fin U.length → Cl)
    (hcls : ∀ i j, cls i = cls j → U.get i = U.get j) (c₀ σ : Perm (Fin U.length)) : C.NMor [] U :=
  cycleChainState C U cls hcls ((cycleList cls c₀ σ).headD 1) (cycleList cls c₀ σ).tail

/-- At a member, the state of a class-even permutation has the coordinates of its permutation operator and is the
product of the states of a chain of class three-cycles. -/
theorem groupState_spec (hAL : C.ActionLaws) (U : List (Fin V.pieces)) {Cl : Type} [Fintype Cl] [DecidableEq Cl]
    (cls : Fin U.length → Cl) (hcls : ∀ i j, cls i = cls j → U.get i = U.get j) (hU : C.LiveWord U)
    {c₀ : Perm (Fin U.length)} (hc₀ : c₀ ∈ classThreeCycles cls) {σ : Perm (Fin U.length)} (hσ : ClassEven cls σ) :
    (groupState C U cls hcls c₀ σ).ω = opCoords U (V.permOp U σ) ∧
      stateMat U (groupState C U cls hcls c₀ σ) =
        ((cycleList cls c₀ σ).map fun g => stateMat U (classCycleState C U cls hcls g)).prod := by
  obtain ⟨hne, -, hmem, hprod⟩ := cycleList_spec cls hc₀ hσ
  have hcons : (cycleList cls c₀ σ).headD 1 :: (cycleList cls c₀ σ).tail = cycleList cls c₀ σ := by
    cases h : cycleList cls c₀ σ with
    | nil => exact absurd h hne
    | cons g l => rfl
  have hspec := cycleChainState_spec hAL U cls hcls hU (cycleList cls c₀ σ).tail ((cycleList cls c₀ σ).headD 1)
    (by rw [hcons]; exact hmem)
  rw [hcons] at hspec
  exact ⟨hspec.2.1.trans (by rw [hprod]), hspec.2.2⟩

/-- **The action of the corner projection is the average of the products of the actions of the class three-cycles**
(Section 15), on a word of read pieces. -/
theorem stateMat_corner_eq_sum (hAL : C.ActionLaws) (U : List (Fin V.pieces)) (hU : C.LiveWord U) {Cl : Type}
    [Fintype Cl] [DecidableEq Cl] (cls : Fin U.length → Cl) (hcls : ∀ i j, cls i = cls j → U.get i = U.get j)
    (D : C.NMor [] U) (hD : D.ω = opCoords U (V.classAverageOp U cls)) {c₀ : Perm (Fin U.length)}
    (hc₀ : c₀ ∈ classThreeCycles cls) :
    stateMat U D = (((V.classPerms U cls).card : L.K))⁻¹ •
      ∑ σ ∈ V.classPerms U cls,
        ((cycleList cls c₀ σ).map fun g => stateMat U (classCycleState C U cls hcls g)).prod := by
  classical
  have hmemY : (((V.classPerms U cls).card : L.K))⁻¹ •
      ∑ σ ∈ V.classPerms U cls, (groupState C U cls hcls c₀ σ).1 ∈ C.actual [] U :=
    Submodule.smul_mem _ _ (Submodule.sum_mem _ fun σ _ => (groupState C U cls hcls c₀ σ).2)
  have hY : D = ⟨_, hmemY⟩ := by
    apply NMor.ω_injective
    rw [hD]
    change opCoords U (V.classAverageOp U cls) = C.omega [] U (cplx ((((V.classPerms U cls).card : L.K))⁻¹ •
      ∑ σ ∈ V.classPerms U cls, (groupState C U cls hcls c₀ σ).1))
    have hc : cplx ((((V.classPerms U cls).card : L.K))⁻¹ •
        ∑ σ ∈ V.classPerms U cls, (groupState C U cls hcls c₀ σ).1) =
        (((V.classPerms U cls).card : ℂ))⁻¹ • ∑ σ ∈ V.classPerms U cls, cplx (groupState C U cls hcls c₀ σ).1 := by
      ext p q
      simp [cplx, Matrix.map_apply, Matrix.sum_apply, map_sum, map_inv₀, map_natCast]
    rw [hc, map_smul, map_sum, classAverageOp, opCoords_smul, opCoords_finset_sum]
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
    refine Finset.sum_congr rfl fun σ hσ => ?_
    exact (groupState_spec hAL U cls hcls hU hc₀ ((mem_classPerms U cls σ).mp hσ)).1.symm
  have h1 : stateMat U D = atUnit (R.regAlgebra laws) (A.act U
      ((((V.classPerms U cls).card : L.K))⁻¹ • ∑ σ ∈ V.classPerms U cls, (groupState C U cls hcls c₀ σ).1)) := by
    rw [hY]
  rw [h1, map_smul, map_sum, atUnit_smul (R.regAlgebra laws), atUnit_sum]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  exact Finset.sum_congr rfl fun σ hσ =>
    (groupState_spec hAL U cls hcls hU hc₀ ((mem_classPerms U cls σ).mp hσ)).2

end PhaseComp

end SymPlGH.Evaluation.Odd.Record
