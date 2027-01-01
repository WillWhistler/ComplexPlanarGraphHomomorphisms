module

public import SymPlGH.Evaluation.Odd.Record.HeightKeys
public import SymPlGH.Evaluation.Odd.Record.ClassCycleLength
public import SymPlGH.Evaluation.Odd.Record.Corner.CornerProof
public import SymPlGH.Evaluation.Odd.Record.Corner.CornerTables
public import SymPlGH.Evaluation.Odd.Record.TermAdjointValue
public import SymPlGH.Evaluation.Odd.Record.VerificationLinear

/-!
# The corner projection as an average of products of class three-cycles

See Section 15.

For a class map with at least one class three-cycle `c₀`, every member `σ` of the class group is a nonempty product
of at most `max N 3` class three-cycles (`cycleList`: the short product of `exists_classThreeCycles_prod_le`, or
`c₀ c₀ c₀` for `σ = 1`). With states of the class three-cycles (`classCycleState`) and the product law, the action of
the corner projection at the unit is

  `𝔇 = |G|⁻¹ ∑_{σ ∈ G} ∏_{g ∈ cycleList σ} W_g`, `W_g` the action of the state of `g`

(`stateMat_corner_eq_sum`): both sides are actions of actual states with the same fibre (the class average), and the
fibre is faithful. When the class map has no class three-cycle, its class group is trivial and the class average is
`1` (`classAverageOp_eq_one`).

`matBound_corner_mul`: **with the actions of the class three-cycles keys of level `N`, `𝔇 v` has an explicit
coordinate bound**, the products padded to `N + 3` factors so that all terms share one denominator.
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

namespace VerificationData
open VerShared (classAverageOp classPerms letters_of_classEven mem_classPerms one_mem_classPerms opCoords
  opCoords_finset_sum opCoords_smul permOp permOp_mul permOp_one)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

section States

variable (V) in
open Classical in
/-- **A state of a class three-cycle**: on a word of live pieces, a state whose fibre is the graded place permutation
of `g` (the unit state off the class three-cycles and on the other words). -/
def classCycleState (U : List (Fin V.pieces)) {C : Type} [Fintype C] [DecidableEq C] (cls : Fin U.length → C)
    (hcls : ∀ i j, cls i = cls j → U.get i = U.get j) (g : Perm (Fin U.length)) : V.NMor [] U :=
  if hg : g ∈ classThreeCycles cls ∧ V.LiveWord U then
    Classical.choose (permState_exists U hg.2 cls hcls g (classThreeCycles_classEven cls hg.1))
  else NMor.unitWord V U

/-- The state of a class three-cycle has the coordinates of the permutation operator of the cycle. -/
theorem classCycleState_ω (U : List (Fin V.pieces)) {C : Type} [Fintype C] [DecidableEq C] (cls : Fin U.length → C)
    (hcls : ∀ i j, cls i = cls j → U.get i = U.get j) (hU : V.LiveWord U) {g : Perm (Fin U.length)}
    (hg : g ∈ classThreeCycles cls) :
    (classCycleState V U cls hcls g).ω = opCoords U (V.permOp U g) := by
  classical
  unfold classCycleState
  rw [dite_eq_left_of_eq_true (eq_true ⟨hg, hU⟩)]
  exact (Classical.choose_spec (permState_exists U hU cls hcls g (classThreeCycles_classEven cls hg))).2

variable (V) in
/-- **The word product of the states of a nonempty list of class three-cycles.** -/
def cycleChainState (U : List (Fin V.pieces)) {C : Type} [Fintype C] [DecidableEq C] (cls : Fin U.length → C)
    (hcls : ∀ i j, cls i = cls j → U.get i = U.get j) :
    Perm (Fin U.length) → List (Perm (Fin U.length)) → V.NMor [] U
  | g, [] => classCycleState V U cls hcls g
  | g, h :: l => V.wordProd (classCycleState V U cls hcls g) (cycleChainState U cls hcls h l)

/-- The state of a chain of class three-cycles has the coordinates of the permutation operator of their product and
the product of their state matrices. -/
theorem cycleChainState_spec (U : List (Fin V.pieces)) {C : Type} [Fintype C] [DecidableEq C]
    (cls : Fin U.length → C) (hcls : ∀ i j, cls i = cls j → U.get i = U.get j) (hU : V.LiveWord U) (hM : V.ActMul) :
    ∀ (l : List (Perm (Fin U.length))) (g : Perm (Fin U.length)),
      (∀ h ∈ g :: l, h ∈ classThreeCycles cls) →
        ClassEven cls (g :: l).prod ∧
        (cycleChainState V U cls hcls g l).ω = opCoords U (V.permOp U (g :: l).prod) ∧
        V.stateMat U (cycleChainState V U cls hcls g l) =
          ((g :: l).map fun h => V.stateMat U (classCycleState V U cls hcls h)).prod
  | [], g, hmem => by
    have hg := hmem g (by simp)
    refine ⟨?_, ?_, ?_⟩
    · simpa using classThreeCycles_classEven cls hg
    · simpa [cycleChainState] using classCycleState_ω U cls hcls hU hg
    · simp [cycleChainState]
  | h :: l, g, hmem => by
    have hg := hmem g (by simp)
    obtain ⟨hev, hω, hst⟩ := cycleChainState_spec U cls hcls hU hM l h (fun h' hh' => hmem h' (by simp [hh']))
    have hgev := classThreeCycles_classEven cls hg
    refine ⟨?_, ?_, ?_⟩
    · rw [List.prod_cons]
      exact classEven_mul cls hgev hev
    · simp only [cycleChainState]
      rw [ω_wordProd (classCycleState_ω U cls hcls hU hg) hω,
        V.permOp_mul U _ g (letters_of_classEven U cls hcls hev) (letters_of_classEven U cls hcls hgev)]
      simp only [List.prod_cons]
    · simp only [cycleChainState]
      rw [stateMat_wordProd hM, hst]
      simp only [List.map_cons, List.prod_cons]

end States

section Lists

variable {n : ℕ} {C : Type} [DecidableEq C] (cls : Fin n → C)

open Classical in
/-- **A nonempty short list of class three-cycles with product `σ`**: the list of `exists_classThreeCycles_prod_le`,
or `c₀ c₀ c₀` when that list is empty. -/
def cycleList (c₀ σ : Perm (Fin n)) : List (Perm (Fin n)) :=
  if hσ : ClassEven cls σ then
    (if Classical.choose (exists_classThreeCycles_prod_le cls σ hσ) = [] then [c₀, c₀, c₀]
      else Classical.choose (exists_classThreeCycles_prod_le cls σ hσ))
  else [c₀]

/-- A class-even permutation is the product of a nonempty list of at most `n + 3` class three-cycles. -/
theorem cycleList_spec {c₀ : Perm (Fin n)} (hc₀ : c₀ ∈ classThreeCycles cls) {σ : Perm (Fin n)}
    (hσ : ClassEven cls σ) :
    cycleList cls c₀ σ ≠ [] ∧ (cycleList cls c₀ σ).length ≤ n + 3 ∧
      (∀ g ∈ cycleList cls c₀ σ, g ∈ classThreeCycles cls) ∧ (cycleList cls c₀ σ).prod = σ := by
  classical
  obtain ⟨hlen, hmem, hprod⟩ := Classical.choose_spec (exists_classThreeCycles_prod_le cls σ hσ)
  unfold cycleList
  rw [dite_eq_left_of_eq_true (eq_true hσ)]
  by_cases he : Classical.choose (exists_classThreeCycles_prod_le cls σ hσ) = []
  · simp only [he, ↓reduceIte]
    rw [he, List.prod_nil] at hprod
    refine ⟨by simp, by simp, ?_, ?_⟩
    · intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hg
      exact hg ▸ hc₀
    · have h3 : c₀ ^ 3 = 1 := by
        rw [← hc₀.1.orderOf]
        exact pow_orderOf_eq_one c₀
      rw [← hprod]
      simpa [pow_succ, mul_assoc] using h3
  · simp only [he, ↓reduceIte]
    exact ⟨he, by omega, hmem, hprod⟩

omit [DecidableEq C] in
/-- With no class three-cycles, the only class-even permutation is the identity. -/
theorem eq_one_of_no_cycles [DecidableEq C] (hno : ∀ g, g ∉ classThreeCycles cls) {σ : Perm (Fin n)}
    (hσ : ClassEven cls σ) : σ = 1 := by
  obtain ⟨l, -, hmem, hprod⟩ := exists_classThreeCycles_prod_le cls σ hσ
  cases l with
  | nil => simpa using hprod.symm
  | cons g l => exact absurd (hmem g (by simp)) (hno g)

end Lists

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}
open VerificationData (classThreeCycles eq_one_of_no_cycles)

/-- **Without class three-cycles the class average is the identity.** -/
theorem classAverageOp_eq_one (U : List (Fin V.pieces)) {C : Type} [DecidableEq C] (cls : Fin U.length → C)
    (hno : ∀ g, g ∉ classThreeCycles cls) : V.classAverageOp U cls = 1 := by
  classical
  have hG : V.classPerms U cls = {1} := by
    ext σ
    rw [mem_classPerms, Finset.mem_singleton]
    exact ⟨eq_one_of_no_cycles cls hno, fun h => h ▸ (mem_classPerms U cls 1).mp (one_mem_classPerms U cls)⟩
  rw [classAverageOp, hG, Finset.card_singleton, Finset.sum_singleton, permOp_one]
  simp

end VerShared

namespace VerificationData

open VerShared (classAverageOp classPerms letters_of_classEven mem_classPerms one_mem_classPerms opCoords
  opCoords_finset_sum opCoords_smul permOp permOp_mul permOp_one)
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

variable (V) in
/-- **The state of a member of the class group**: the word product of the states of `cycleList σ`. -/
def groupState (U : List (Fin V.pieces)) {C : Type} [Fintype C] [DecidableEq C] (cls : Fin U.length → C)
    (hcls : ∀ i j, cls i = cls j → U.get i = U.get j) (c₀ σ : Perm (Fin U.length)) : V.NMor [] U :=
  cycleChainState V U cls hcls ((cycleList cls c₀ σ).headD 1) (cycleList cls c₀ σ).tail

/-- The state of a class-even permutation has the coordinates of its permutation operator and is the product of the
states of a chain of class three-cycles. -/
theorem groupState_spec (hM : V.ActMul) (U : List (Fin V.pieces)) {C : Type} [Fintype C] [DecidableEq C]
    (cls : Fin U.length → C) (hcls : ∀ i j, cls i = cls j → U.get i = U.get j) (hU : V.LiveWord U)
    {c₀ : Perm (Fin U.length)}
    (hc₀ : c₀ ∈ classThreeCycles cls) {σ : Perm (Fin U.length)} (hσ : ClassEven cls σ) :
    (groupState V U cls hcls c₀ σ).ω = opCoords U (V.permOp U σ) ∧
      V.stateMat U (groupState V U cls hcls c₀ σ) =
        ((cycleList cls c₀ σ).map fun g => V.stateMat U (classCycleState V U cls hcls g)).prod := by
  obtain ⟨hne, -, hmem, hprod⟩ := cycleList_spec cls hc₀ hσ
  have hcons : (cycleList cls c₀ σ).headD 1 :: (cycleList cls c₀ σ).tail = cycleList cls c₀ σ := by
    cases h : cycleList cls c₀ σ with
    | nil => exact absurd h hne
    | cons g l => rfl
  have hspec := cycleChainState_spec U cls hcls hU hM (cycleList cls c₀ σ).tail ((cycleList cls c₀ σ).headD 1)
    (by rw [hcons]; exact hmem)
  rw [hcons] at hspec
  exact ⟨hspec.2.1.trans (by rw [hprod]), hspec.2.2⟩

/-- **The action of the corner projection is the average of the products of the actions of the class three-cycles**
(Section 15). -/
theorem stateMat_corner_eq_sum (hM : V.ActMul) (U : List (Fin V.pieces)) {C : Type} [Fintype C] [DecidableEq C]
    (cls : Fin U.length → C) (hcls : ∀ i j, cls i = cls j → U.get i = U.get j) (D : V.NMor [] U)
    (hD : D.ω = opCoords U (V.classAverageOp U cls)) {c₀ : Perm (Fin U.length)} (hc₀ : c₀ ∈ classThreeCycles cls) :
    V.stateMat U D = (((V.classPerms U cls).card : L.K))⁻¹ •
      ∑ σ ∈ V.classPerms U cls,
        ((cycleList cls c₀ σ).map fun g => V.stateMat U (classCycleState V U cls hcls g)).prod := by
  classical
  have hU : V.LiveWord U := liveWord_of_corner hcls hD
  have hmemY : (((V.classPerms U cls).card : L.K))⁻¹ •
      ∑ σ ∈ V.classPerms U cls, (groupState V U cls hcls c₀ σ).1 ∈ V.actual [] U :=
    Submodule.smul_mem _ _ (Submodule.sum_mem _ fun σ _ => (groupState V U cls hcls c₀ σ).2)
  have hY : D = ⟨_, hmemY⟩ := by
    apply NMor.ω_injective
    rw [hD]
    change opCoords U (V.classAverageOp U cls) = V.omega [] U (cplx ((((V.classPerms U cls).card : L.K))⁻¹ •
      ∑ σ ∈ V.classPerms U cls, (groupState V U cls hcls c₀ σ).1))
    have hc : cplx ((((V.classPerms U cls).card : L.K))⁻¹ •
        ∑ σ ∈ V.classPerms U cls, (groupState V U cls hcls c₀ σ).1) =
        (((V.classPerms U cls).card : ℂ))⁻¹ • ∑ σ ∈ V.classPerms U cls, cplx (groupState V U cls hcls c₀ σ).1 := by
      ext p q
      simp [cplx, Matrix.map_apply, Matrix.sum_apply, map_sum, map_inv₀, map_natCast]
    rw [hc, map_smul, map_sum, classAverageOp, opCoords_smul, opCoords_finset_sum]
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
    refine Finset.sum_congr rfl fun σ hσ => ?_
    exact (groupState_spec hM U cls hcls hU hc₀ ((mem_classPerms U cls σ).mp hσ)).1.symm
  have h1 : V.stateMat U D = atUnit (R.regAlgebra laws) (act laws V.pass U
      ((((V.classPerms U cls).card : L.K))⁻¹ • ∑ σ ∈ V.classPerms U cls, (groupState V U cls hcls c₀ σ).1)) := by
    rw [hY]
  have hact : act laws V.pass U ((((V.classPerms U cls).card : L.K))⁻¹ •
      ∑ σ ∈ V.classPerms U cls, (groupState V U cls hcls c₀ σ).1) =
      (((V.classPerms U cls).card : L.K))⁻¹ •
        ∑ σ ∈ V.classPerms U cls, act laws V.pass U (groupState V U cls hcls c₀ σ).1 := by
    have h := map_smul (V.actLin U) ((((V.classPerms U cls).card : L.K))⁻¹)
      (∑ σ ∈ V.classPerms U cls, (groupState V U cls hcls c₀ σ).1)
    rw [map_sum] at h
    exact h
  rw [h1, hact, atUnit_smul (R.regAlgebra laws), atUnit_sum]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  exact Finset.sum_congr rfl fun σ hσ => (groupState_spec hM U cls hcls hU hc₀ ((mem_classPerms U cls σ).mp hσ)).2

end VerificationData

end SymPlGH.Evaluation.Odd.Record
