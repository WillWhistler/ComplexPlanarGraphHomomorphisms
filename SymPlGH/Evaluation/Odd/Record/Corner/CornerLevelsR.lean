module

public import SymPlGH.Evaluation.Odd.Record.ElemFactsR
public import SymPlGH.Evaluation.Odd.Record.HeightLevelsAt

/-!
# The coordinate bounds of the families of a join over a representation

Lemma 15.24 (every ambient projector at a word of length at most `N` is an average over a subgroup of
the place permutations of size at most `N!`. Each even permutation is a product of `O(N)` three-cycles; this gives
polynomial height directly for all these matrix elements), Lemma 15.24.

Over a representation `ρ` with its laws at a member `C`, on a word of read pieces with a class three-cycle `c₀`:

* the left action of the corner state is the average over the class group of the products of the left actions of
  the class three-cycles of `cycleList σ`, and the right action the average of the products in the reverse order
  (`PhaseComp.ElemRep.rep_corner_eq_sum`, `PhaseComp.ElemRep.repR_corner_eq_sum`), by multiplicativity of the left
  action and anti-multiplicativity and affinity of the right action;
* so the corner projection `X ↦ D X D` applied to a bounded matrix is bounded through two averages of products of
  keys of a level `σ` padded to `σ + 3` factors (`PhaseComp.ElemRep.matBound_cor_mul_level`);
* and the family of a join is bounded at the sum of the levels of its halves when those of its halves are bounded at
  their levels, the levels bounding the lengths of the word and of its word under the word map
  (`PhaseComp.ElemRep.famBounded_join_levelR`): one join costs `O(σ²)` bits twice.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix Equiv
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Statement
open RecordDatum JoinAlg JoinCore
open scoped BigOperators

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace PhaseComp

open VerificationData (classThreeCycles classThreeCycles_classEven ClassEven classEven_mul cycleList cycleList_spec)
open VerShared (classAverageOp_eq_one)
open VerShared (opCoords classAverageOp permOp permOp_mul letters_of_classEven classPerms mem_classPerms
  one_mem_classPerms opCoords_smul opCoords_finset_sum blockAverageOp classAverageOp_mul_average blockGroup
  blockGroup_subset blockGroup_nonempty)
open _root_.SymPlGH.Evaluation.Odd.Record.Height (MatBound keyDen keyNum KeyBounded sDen sNum sDen_pos FamBounded
  famConst heightBase two_le_heightBase pow_heightBase_le sDen_le_heightBase card_le_heightBase dim_le_heightBase
  sNum_le_heightBase card_classPerms_le keyDen_le_heightBase keyNum_le_heightBase card_reg_wordIdx_le den_join_le
  num_join_le join_le_two_pow matBound_chainComp)

variable {V : VerShared R laws} {A : PhaseAction V} {C : PhaseComp A}

/-! ## The fibres of the states of the class group -/

/-- The coordinates of the cycle chain state. -/
theorem cycleChainState_ω (U : List (Fin V.pieces)) {Cl : Type} [Fintype Cl] [DecidableEq Cl]
    (cls : Fin U.length → Cl) (hcls : ∀ i j, cls i = cls j → U.get i = U.get j) (hU : C.LiveWord U) :
    ∀ (l : List (Perm (Fin U.length))) (g : Perm (Fin U.length)),
      (∀ h ∈ g :: l, h ∈ classThreeCycles cls) →
        ClassEven cls (g :: l).prod ∧
        (cycleChainState C U cls hcls g l).ω = opCoords U (V.permOp U (g :: l).prod)
  | [], g, hmem => by
    have hg := hmem g (by simp)
    refine ⟨?_, ?_⟩
    · simpa using classThreeCycles_classEven cls hg
    · simpa [cycleChainState] using classCycleState_ω U cls hcls hU hg
  | h :: l, g, hmem => by
    have hg := hmem g (by simp)
    obtain ⟨hev, hω⟩ := cycleChainState_ω U cls hcls hU l h (fun h' hh' => hmem h' (by simp [hh']))
    have hgev := classThreeCycles_classEven cls hg
    refine ⟨?_, ?_⟩
    · rw [List.prod_cons]
      exact classEven_mul cls hgev hev
    · simp only [cycleChainState]
      rw [ω_wordProd hU (classCycleState_ω U cls hcls hU hg) hω,
        V.permOp_mul U _ g (letters_of_classEven U cls hcls hev) (letters_of_classEven U cls hcls hgev)]
      simp only [List.prod_cons]

/-- A nonempty cycle list is its head followed by its tail. -/
theorem cycleList_headD_tail {n : ℕ} {Cl : Type} [DecidableEq Cl] {cls : Fin n → Cl} {c₀ σ : Perm (Fin n)}
    (hne : cycleList cls c₀ σ ≠ []) :
    (cycleList cls c₀ σ).headD 1 :: (cycleList cls c₀ σ).tail = cycleList cls c₀ σ := by
  cases h : cycleList cls c₀ σ with
  | nil => exact absurd h hne
  | cons g l => rfl

/-- **The fibre of the state of a member of the class group** is its graded place permutation. -/
theorem groupState_ω (U : List (Fin V.pieces)) {Cl : Type} [Fintype Cl] [DecidableEq Cl]
    (cls : Fin U.length → Cl) (hcls : ∀ i j, cls i = cls j → U.get i = U.get j) (hU : C.LiveWord U)
    {c₀ : Perm (Fin U.length)} (hc₀ : c₀ ∈ classThreeCycles cls) {σ : Perm (Fin U.length)} (hσ : ClassEven cls σ) :
    (groupState C U cls hcls c₀ σ).ω = opCoords U (V.permOp U σ) := by
  obtain ⟨hne, -, hmem, hprod⟩ := cycleList_spec cls hc₀ hσ
  have hcons := cycleList_headD_tail hne
  have hspec := cycleChainState_ω (C := C) U cls hcls hU (cycleList cls c₀ σ).tail
    ((cycleList cls c₀ σ).headD 1) (by rw [hcons]; exact hmem)
  rw [hcons] at hspec
  exact hspec.2.trans (by rw [hprod])

/-- **The corner state is the average of the states of the class group.** -/
theorem corner_eq_avg_groupState (U : List (Fin V.pieces)) (hU : C.LiveWord U) {Cl : Type} [Fintype Cl]
    [DecidableEq Cl] (cls : Fin U.length → Cl) (hcls : ∀ i j, cls i = cls j → U.get i = U.get j) (D : C.NMor [] U)
    (hD : D.ω = opCoords U (V.classAverageOp U cls)) {c₀ : Perm (Fin U.length)} (hc₀ : c₀ ∈ classThreeCycles cls) :
    D.1 = ∑ σ ∈ V.classPerms U cls, (((V.classPerms U cls).card : L.K))⁻¹ • (groupState C U cls hcls c₀ σ).1 := by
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
    exact (groupState_ω U cls hcls hU hc₀ ((mem_classPerms U cls σ).mp hσ)).symm
  exact (congrArg Subtype.val hY).trans Finset.smul_sum

/-- The number of class permutations is nonzero. -/
theorem card_classPerms_ne_zero (U : List (Fin V.pieces)) {Cl : Type} [DecidableEq Cl] (cls : Fin U.length → Cl) :
    (((V.classPerms U cls).card : L.K)) ≠ 0 := by
  intro h0
  have := congrArg L.complexEmbedding h0
  rw [map_natCast, map_zero, Nat.cast_eq_zero] at this
  exact Finset.card_ne_zero_of_mem (one_mem_classPerms U cls) this

namespace ElemRep

variable {ρ : ElemRep A} {G : List (Fin V.pieces) → Prop}

/-! ## The two actions of the corner state -/

/-- **The left action of a word product of class three-cycles is the product of their left actions.** -/
theorem rep_cycleChainState (hA : A.Laws) (hρ : ρ.Laws C G) (U : List (Fin V.pieces)) {Cl : Type} [Fintype Cl]
    [DecidableEq Cl] (cls : Fin U.length → Cl) (hcls : ∀ i j, cls i = cls j → U.get i = U.get j) :
    ∀ (l : List (Perm (Fin U.length))) (g : Perm (Fin U.length)),
      ρ.rep U (cycleChainState C U cls hcls g l).1 =
        ((g :: l).map fun h => ρ.rep U (classCycleState C U cls hcls h).1).prod
  | [], g => by simp [cycleChainState]
  | h :: l, g => by
    simp only [cycleChainState]
    rw [rep_wordProd hA hρ, rep_cycleChainState hA hρ U cls hcls l h]
    simp only [List.map_cons, List.prod_cons]

/-- **The right action of a word product of class three-cycles is the product of their right actions in the reverse
order.** -/
theorem repR_cycleChainState (hρ : ρ.Laws C G) (U : List (Fin V.pieces)) {Cl : Type} [Fintype Cl] [DecidableEq Cl]
    (cls : Fin U.length → Cl) (hcls : ∀ i j, cls i = cls j → U.get i = U.get j) :
    ∀ (l : List (Perm (Fin U.length))) (g : Perm (Fin U.length)),
      ρ.repR U (cycleChainState C U cls hcls g l).1 =
        ((g :: l).map fun h => ρ.repR U (classCycleState C U cls hcls h).1).reverse.prod
  | [], g => by simp [cycleChainState]
  | h :: l, g => by
    simp only [cycleChainState]
    rw [repR_wordProd hρ, repR_cycleChainState hρ U cls hcls l h]
    simp only [List.map_cons, List.reverse_cons, List.prod_append, List.prod_cons, List.prod_nil, mul_one]

/-- **The left action of the corner state is the average of the products of the left actions of the class
three-cycles** (Section 15), on a word of read pieces. -/
theorem rep_corner_eq_sum (hA : A.Laws) (hρ : ρ.Laws C G) (U : List (Fin V.pieces)) (hU : C.LiveWord U)
    {Cl : Type} [Fintype Cl] [DecidableEq Cl] (cls : Fin U.length → Cl)
    (hcls : ∀ i j, cls i = cls j → U.get i = U.get j) (D : C.NMor [] U)
    (hD : D.ω = opCoords U (V.classAverageOp U cls)) {c₀ : Perm (Fin U.length)} (hc₀ : c₀ ∈ classThreeCycles cls) :
    ρ.rep U D.1 = (((V.classPerms U cls).card : L.K))⁻¹ •
      ∑ σ ∈ V.classPerms U cls,
        ((cycleList cls c₀ σ).map fun g => ρ.rep U (classCycleState C U cls hcls g).1).prod := by
  rw [corner_eq_avg_groupState U hU cls hcls D hD hc₀, ← repL_apply hρ, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  rw [map_smul, repL_apply]
  congr 1
  obtain ⟨hne, -, -, -⟩ := cycleList_spec cls hc₀ ((mem_classPerms U cls σ).mp hσ)
  unfold groupState
  rw [rep_cycleChainState hA hρ U cls hcls, cycleList_headD_tail hne]

/-- **The right action of the corner state is the average of the products of the right actions of the class
three-cycles in the reverse order**, on a word of read pieces. -/
theorem repR_corner_eq_sum (hρ : ρ.Laws C G) (U : List (Fin V.pieces)) (hU : C.LiveWord U)
    {Cl : Type} [Fintype Cl] [DecidableEq Cl] (cls : Fin U.length → Cl)
    (hcls : ∀ i j, cls i = cls j → U.get i = U.get j) (D : C.NMor [] U)
    (hD : D.ω = opCoords U (V.classAverageOp U cls)) {c₀ : Perm (Fin U.length)} (hc₀ : c₀ ∈ classThreeCycles cls) :
    ρ.repR U D.1 = (((V.classPerms U cls).card : L.K))⁻¹ •
      ∑ σ ∈ V.classPerms U cls,
        ((cycleList cls c₀ σ).map fun g => ρ.repR U (classCycleState C U cls hcls g).1).reverse.prod := by
  have hsum : ∑ _σ ∈ V.classPerms U cls, (((V.classPerms U cls).card : L.K))⁻¹ = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (card_classPerms_ne_zero U cls)]
  rw [hρ.repR_affine U (V.classPerms U cls) _ (groupState C U cls hcls c₀) D hsum
    (corner_eq_avg_groupState U hU cls hcls D hD hc₀), Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  obtain ⟨hne, -, -, -⟩ := cycleList_spec cls hc₀ ((mem_classPerms U cls σ).mp hσ)
  unfold groupState
  rw [repR_cycleChainState hρ U cls hcls, cycleList_headD_tail hne]

/-! ## The corner projection applied to a bounded matrix -/

/-- **An average of products of at most `σ + 3` keys applied to a bounded matrix.** -/
theorem matBound_avg_mul {m k ι : Type} [Fintype m] [DecidableEq m] (s : Finset ι) (hs : 0 < s.card)
    (l : ι → List (Matrix m m L.K)) {kD kB σ : ℕ} (hkD : 0 < kD)
    (hl : ∀ i ∈ s, (l i).length ≤ σ + 3 ∧ ∀ W ∈ l i, MatBound (recPres L) kD kB W)
    {vD vB : ℕ} {v : Matrix m k L.K} (hv : MatBound (recPres L) vD vB v) :
    MatBound (recPres L) (kD ^ (σ + 3) * sDen (recPres L) ^ (σ + 3) * vD * s.card)
      (s.card * (((Fintype.card m * ((recPres L).dimension * (recPres L).dimension * kB * sNum (recPres L)) + 1) *
        kD * sDen (recPres L)) ^ (σ + 3) * vB))
      (((((s.card : ℕ) : L.K))⁻¹ • ∑ i ∈ s, (l i).prod) * v) := by
  rw [Matrix.smul_mul, Matrix.sum_mul]
  refine Height.MatBound.natInv_smul (Height.MatBound.sum _ _ (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hkD)
    (Nat.pow_pos (sDen_pos _))) hv.pos) fun i hi => ?_) _ hs
  have hb := Height.MatBound.listProd_mul (P := recPres L) (kD := kD) (kB := kB) (l i) v (hl i hi).2 hv
  exact hb.pad (hl i hi).1 hkD (sDen_pos _)

/-- **The corner projection applied to a bounded matrix with the keys of a level `σ` at least the length of the
word** (Theorem 15.20), on a word of read pieces with a class three-cycle: two averages of products of the left and the
right actions of the class three-cycles, each padded to `σ + 3` factors. -/
theorem matBound_cor_mul_level (hA : A.Laws) (hρ : ρ.Laws C G) (U : List (Fin V.pieces)) (hU : C.LiveWord U)
    {Cl : Type} [Fintype Cl] [DecidableEq Cl] (cls : Fin U.length → Cl)
    (hcls : ∀ i j, cls i = cls j → U.get i = U.get j) (D : C.NMor [] U)
    (hD : D.ω = opCoords U (V.classAverageOp U cls)) {c₀ : Perm (Fin U.length)} (hc₀ : c₀ ∈ classThreeCycles cls)
    {D₀ B₀ T σ : ℕ} (hσ : U.length ≤ σ)
    (htest : ∀ g ∈ classThreeCycles cls, KeyBounded D₀ B₀ T σ (ρ.rep U (classCycleState C U cls hcls g).1) ∧
      KeyBounded D₀ B₀ T σ (ρ.repR U (classCycleState C U cls hcls g).1))
    {k : Type} {vD vB : ℕ} {v : Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w U)) k L.K}
    (hv : MatBound (recPres L) vD vB v) :
    MatBound (recPres L)
      (keyDen L D₀ σ ^ (σ + 3) * sDen (recPres L) ^ (σ + 3) *
        (keyDen L D₀ σ ^ (σ + 3) * sDen (recPres L) ^ (σ + 3) * vD * (V.classPerms U cls).card) *
          (V.classPerms U cls).card)
      ((V.classPerms U cls).card * (((Fintype.card (R.Reg × WordIdx R.letterDim (ρ.wm.w U)) *
        ((recPres L).dimension * (recPres L).dimension * keyNum L B₀ T σ * sNum (recPres L)) + 1) *
        keyDen L D₀ σ * sDen (recPres L)) ^ (σ + 3) * ((V.classPerms U cls).card *
          (((Fintype.card (R.Reg × WordIdx R.letterDim (ρ.wm.w U)) *
            ((recPres L).dimension * (recPres L).dimension * keyNum L B₀ T σ * sNum (recPres L)) + 1) *
              keyDen L D₀ σ * sDen (recPres L)) ^ (σ + 3) * vB))))
      (ρ.cor U D.1 * v) := by
  classical
  have hkD : 0 < keyDen L D₀ σ := (htest c₀ hc₀).1.pos
  have hG : 0 < (V.classPerms U cls).card := Finset.card_pos.mpr ⟨1, one_mem_classPerms U cls⟩
  have hlen : ∀ τ ∈ V.classPerms U cls, (cycleList cls c₀ τ).length ≤ σ + 3 := fun τ hτ =>
    (cycleList_spec cls hc₀ ((mem_classPerms U cls τ).mp hτ)).2.1.trans (by omega)
  have hmem : ∀ τ ∈ V.classPerms U cls, ∀ g ∈ cycleList cls c₀ τ, g ∈ classThreeCycles cls := fun τ hτ =>
    (cycleList_spec cls hc₀ ((mem_classPerms U cls τ).mp hτ)).2.2.1
  have hR := matBound_avg_mul (V.classPerms U cls) hG
    (fun τ => ((cycleList cls c₀ τ).map fun g => ρ.repR U (classCycleState C U cls hcls g).1).reverse) hkD
    (fun τ hτ => ⟨by rw [List.length_reverse, List.length_map]; exact hlen τ hτ, fun W hW => by
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hW)
      exact (htest g (hmem τ hτ g hg)).2⟩) hv
  have hL := matBound_avg_mul (V.classPerms U cls) hG
    (fun τ => (cycleList cls c₀ τ).map fun g => ρ.rep U (classCycleState C U cls hcls g).1) hkD
    (fun τ hτ => ⟨by rw [List.length_map]; exact hlen τ hτ, fun W hW => by
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hW
      exact (htest g (hmem τ hτ g hg)).1⟩) hR
  rw [cor, Matrix.mul_assoc, rep_corner_eq_sum hA hρ U hU cls hcls D hD hc₀,
    repR_corner_eq_sum hρ U hU cls hcls D hD hc₀]
  exact hL

/-! ## The families of the joins -/

/-- **Without class three-cycles the members of the family of a join are the candidates**: the class group is
trivial, so the joined corner state acting as `𝔇₁ ⋆ 𝔇₂` is the corner state. -/
theorem cor_mul_chainOn_of_no_cycles (A₁ B₁ : List (Fin V.pieces)) {Cl : Type} [Fintype Cl] [DecidableEq Cl]
    (cls : Fin (A₁ ++ B₁).length → Cl) (hcls : ∀ i j, cls i = cls j → (A₁ ++ B₁).get i = (A₁ ++ B₁).get j)
    (hno : ∀ g, g ∉ classThreeCycles cls)
    (D : C.NMor [] (A₁ ++ B₁)) (hD : D.ω = opCoords (A₁ ++ B₁) (V.classAverageOp (A₁ ++ B₁) cls))
    (y : C.NMor [] (A₁ ++ B₁)) (hy : y.ω = opCoords (A₁ ++ B₁) (blockAverageOp A₁ B₁ cls))
    (𝔇₁ : Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w A₁)) (R.Reg × WordIdx R.letterDim (ρ.wm.w A₁)) L.K)
    (𝔇₂ : Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w B₁)) (R.Reg × WordIdx R.letterDim (ρ.wm.w B₁)) L.K)
    (hjoin : ∀ X₁ X₂, R.RightLinVec laws X₁ → R.RightLinVec laws X₂ →
      ρ.cor (A₁ ++ B₁) y.1 * ρ.wm.chainOn A₁ B₁ X₁ X₂ = ρ.wm.chainOn A₁ B₁ (𝔇₁ * X₁) (𝔇₂ * X₂))
    {X₁ : Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w A₁)) (R.Reg × Unit) L.K}
    {X₂ : Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w B₁)) (R.Reg × Unit) L.K}
    (h₁ : R.RightLinVec laws X₁ ∧ 𝔇₁ * X₁ = X₁) (h₂ : R.RightLinVec laws X₂ ∧ 𝔇₂ * X₂ = X₂) :
    ρ.cor (A₁ ++ B₁) D.1 * ρ.wm.chainOn A₁ B₁ X₁ X₂ = ρ.wm.chainOn A₁ B₁ X₁ X₂ := by
  have h1 : V.classAverageOp (A₁ ++ B₁) cls = 1 := classAverageOp_eq_one (A₁ ++ B₁) cls hno
  have hav := (classAverageOp_mul_average (A₁ ++ B₁) cls hcls (blockGroup A₁ B₁ cls) (blockGroup_subset A₁ B₁ cls)
    (blockGroup_nonempty A₁ B₁ cls)).1
  rw [h1, Matrix.one_mul] at hav
  have hyD : y = D := by
    apply NMor.ω_injective
    rw [hy, hD, h1]
    exact congrArg (opCoords (A₁ ++ B₁)) hav
  rw [← hyD, hjoin X₁ X₂ h₁.1 h₂.1, h₁.2, h₂.2]

/-- **The family of a join over a representation is bounded at the sum of the levels of its halves** (Section 15),
on a word of read pieces, when the families of the halves are the families of their nodes and bounded at their
levels, the levels at least `1` with sum at least the lengths of the word and of its word under the word map, and
the left and right actions of the class three-cycles are keys of the sum of the levels. The family is any family of
projected candidates; the bound costs twice the bits of a one-sided join. -/
theorem famBounded_join_levelR (hA : A.Laws) (hρ : ρ.Laws C G) (A₁ B₁ : List (Fin V.pieces))
    (hU : C.LiveWord (A₁ ++ B₁)) {σ₁ σ₂ : ℕ} (hl₁ : 1 ≤ σ₁) (hl₂ : 1 ≤ σ₂) (hσ : (A₁ ++ B₁).length ≤ σ₁ + σ₂)
    (hσw : (ρ.wm.w (A₁ ++ B₁)).length ≤ σ₁ + σ₂) {Cl : Type} [Fintype Cl] [DecidableEq Cl]
    (cls : Fin (A₁ ++ B₁).length → Cl) (hcls : ∀ i j, cls i = cls j → (A₁ ++ B₁).get i = (A₁ ++ B₁).get j)
    (D : C.NMor [] (A₁ ++ B₁)) (hD : D.ω = opCoords (A₁ ++ B₁) (V.classAverageOp (A₁ ++ B₁) cls))
    (y : C.NMor [] (A₁ ++ B₁)) (hy : y.ω = opCoords (A₁ ++ B₁) (blockAverageOp A₁ B₁ cls))
    (𝔇₁ : Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w A₁)) (R.Reg × WordIdx R.letterDim (ρ.wm.w A₁)) L.K)
    (𝔇₂ : Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w B₁)) (R.Reg × WordIdx R.letterDim (ρ.wm.w B₁)) L.K)
    (hjoin : ∀ X₁ X₂, R.RightLinVec laws X₁ → R.RightLinVec laws X₂ →
      ρ.cor (A₁ ++ B₁) y.1 * ρ.wm.chainOn A₁ B₁ X₁ X₂ = ρ.wm.chainOn A₁ B₁ (𝔇₁ * X₁) (𝔇₂ * X₂))
    {n₁ n₂ : ℕ} (f₁ : Fin n₁ → Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w A₁)) (R.Reg × Unit) L.K)
    (f₂ : Fin n₂ → Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w B₁)) (R.Reg × Unit) L.K)
    (hf₁ : IsNodeFamily laws 𝔇₁ f₁) (hf₂ : IsNodeFamily laws 𝔇₂ f₂)
    {Kf D₀ B₀ T dmax : ℕ} (hdmax : ∀ a, R.letterDim a ≤ dmax) (hKf : 2 * famConst L R D₀ B₀ T dmax ≤ Kf)
    (hb₁ : FamBounded Kf σ₁ f₁) (hb₂ : FamBounded Kf σ₂ f₂)
    (htest : ∀ g ∈ classThreeCycles cls, ∀ S : C.NMor [] (A₁ ++ B₁),
      S.ω = opCoords (A₁ ++ B₁) (V.permOp (A₁ ++ B₁) g) →
        KeyBounded D₀ B₀ T (σ₁ + σ₂) (ρ.rep (A₁ ++ B₁) S.1) ∧ KeyBounded D₀ B₀ T (σ₁ + σ₂) (ρ.repR (A₁ ++ B₁) S.1))
    {k : ℕ} (g : Fin k → Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w (A₁ ++ B₁))) (R.Reg × Unit) L.K)
    (hg : ∀ s, ∃ α, g s = ρ.cor (A₁ ++ B₁) D.1 * ρ.wm.candFam A₁ B₁ f₁ f₂ α) :
    FamBounded Kf (σ₁ + σ₂) g := by
  classical
  obtain ⟨D₁, B₁', hm₁, hD₁, hD₁le, hB₁le⟩ := hb₁
  obtain ⟨D₂, B₂, hm₂, hD₂, hD₂le, hB₂le⟩ := hb₂
  set M := heightBase L R D₀ B₀ T dmax with hMdef
  have hM2 : 2 ≤ M := two_le_heightBase
  have hMm : ∀ e, M ^ e ≤ 2 ^ (Nat.size M * e) := pow_heightBase_le
  have hMm2 : ∀ e, (M ^ 2) ^ e ≤ 2 ^ ((2 * Nat.size M) * e) := fun e => by
    rw [← pow_mul]
    exact (hMm (2 * e)).trans_eq (by ring_nf)
  have hKf' : 30 * (2 * Nat.size M) ≤ Kf := by
    have : famConst L R D₀ B₀ T dmax = 30 * Nat.size M := rfl
    omega
  have hσ2 : 2 ≤ σ₁ + σ₂ := by omega
  have hc : ∀ α, MatBound (recPres L) (D₁ * D₂ * sDen (recPres L))
      (Fintype.card R.Reg * ((recPres L).dimension * (recPres L).dimension * B₁' * B₂ * sNum (recPres L)))
      (ρ.wm.candFam A₁ B₁ f₁ f₂ α) := fun α => (matBound_chainComp (hm₁ _) (hm₂ _)).submatrix _ _
  have hs : sDen (recPres L) ≤ M := sDen_le_heightBase
  have hconst : Fintype.card R.Reg * ((recPres L).dimension * (recPres L).dimension) * sNum (recPres L) ≤ M ^ 4 := by
    calc Fintype.card R.Reg * ((recPres L).dimension * (recPres L).dimension) * sNum (recPres L) ≤ M * (M * M) * M :=
          Nat.mul_le_mul (Nat.mul_le_mul card_le_heightBase (Nat.mul_le_mul dim_le_heightBase dim_le_heightBase))
            sNum_le_heightBase
      _ = M ^ 4 := by ring
  have hvB : Fintype.card R.Reg * ((recPres L).dimension * (recPres L).dimension * B₁' * B₂ * sNum (recPres L)) ≤
      M ^ 4 * (B₁' * B₂) := by
    calc Fintype.card R.Reg * ((recPres L).dimension * (recPres L).dimension * B₁' * B₂ * sNum (recPres L))
        = Fintype.card R.Reg * ((recPres L).dimension * (recPres L).dimension) * sNum (recPres L) * (B₁' * B₂) := by
          ring
      _ ≤ M ^ 4 * (B₁' * B₂) := Nat.mul_le_mul_right _ hconst
  have hvD : D₁ * D₂ * sDen (recPres L) ≤ M * (D₁ * D₂) := by
    rw [mul_comm M]; exact Nat.mul_le_mul_left _ hs
  have hpow : ∀ {a b : ℕ}, a ≤ b → M ^ a ≤ M ^ b := fun h => Nat.pow_le_pow_right (by omega) h
  have hsq : ∀ x : ℕ, M ^ (30 * (σ₁ + σ₂) ^ 2) * (M ^ (30 * (σ₁ + σ₂) ^ 2) * x) =
      (M ^ 2) ^ (30 * (σ₁ + σ₂) ^ 2) * x := fun x => by
    rw [← pow_mul, ← mul_assoc, ← pow_add]
    ring_nf
  by_cases h3 : ∃ c₀, c₀ ∈ classThreeCycles cls
  · obtain ⟨c₀, hc₀⟩ := h3
    have htest' : ∀ g ∈ classThreeCycles cls,
        KeyBounded D₀ B₀ T (σ₁ + σ₂) (ρ.rep (A₁ ++ B₁) (classCycleState C (A₁ ++ B₁) cls hcls g).1) ∧
          KeyBounded D₀ B₀ T (σ₁ + σ₂) (ρ.repR (A₁ ++ B₁) (classCycleState C (A₁ ++ B₁) cls hcls g).1) :=
      fun g hg => htest g hg _ (classCycleState_ω (A₁ ++ B₁) cls hcls hU hg)
    have hfam := fun α => matBound_cor_mul_level hA hρ (A₁ ++ B₁) hU cls hcls D hD hc₀ hσ htest' (hc α)
    have hkD0 : 0 < keyDen L D₀ (σ₁ + σ₂) := (htest' c₀ hc₀).1.pos
    have hGpos : 0 < (V.classPerms (A₁ ++ B₁) cls).card := Finset.card_pos.mpr ⟨1, one_mem_classPerms _ cls⟩
    have hG : (V.classPerms (A₁ ++ B₁) cls).card ≤ M ^ ((σ₁ + σ₂) * (σ₁ + σ₂)) :=
      (card_classPerms_le (A₁ ++ B₁) cls hM2).trans (hpow (Nat.mul_le_mul hσ hσ))
    have hkD : keyDen L D₀ (σ₁ + σ₂) ≤ M ^ (2 * (σ₁ + σ₂)) := keyDen_le_heightBase _
    have hX : Fintype.card (R.Reg × WordIdx R.letterDim (ρ.wm.w (A₁ ++ B₁))) *
        ((recPres L).dimension * (recPres L).dimension * keyNum L B₀ T (σ₁ + σ₂) * sNum (recPres L)) ≤
        M ^ (6 * (σ₁ + σ₂) + 4) := by
      have hcard := card_reg_wordIdx_le (L := L) (R := R) (D₀ := D₀) (B₀ := B₀) (T := T) hdmax
        (ρ.wm.w (A₁ ++ B₁))
      have hcard' := hcard.trans (hpow (Nat.succ_le_succ hσw))
      have hkB : keyNum L B₀ T (σ₁ + σ₂) ≤ M ^ (5 * (σ₁ + σ₂)) := keyNum_le_heightBase _
      calc Fintype.card (R.Reg × WordIdx R.letterDim (ρ.wm.w (A₁ ++ B₁))) *
            ((recPres L).dimension * (recPres L).dimension * keyNum L B₀ T (σ₁ + σ₂) * sNum (recPres L))
          ≤ M ^ (σ₁ + σ₂ + 1) * (M * M * M ^ (5 * (σ₁ + σ₂)) * M) :=
            Nat.mul_le_mul hcard' (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul dim_le_heightBase
              dim_le_heightBase) hkB) sNum_le_heightBase)
        _ = M ^ (6 * (σ₁ + σ₂) + 4) := by ring
    have hD0 : 0 < keyDen L D₀ (σ₁ + σ₂) ^ (σ₁ + σ₂ + 3) * sDen (recPres L) ^ (σ₁ + σ₂ + 3) *
        (keyDen L D₀ (σ₁ + σ₂) ^ (σ₁ + σ₂ + 3) * sDen (recPres L) ^ (σ₁ + σ₂ + 3) *
          (D₁ * D₂ * sDen (recPres L)) * (V.classPerms (A₁ ++ B₁) cls).card) *
            (V.classPerms (A₁ ++ B₁) cls).card :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hkD0) (Nat.pow_pos (sDen_pos _)))
        (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hkD0) (Nat.pow_pos (sDen_pos _)))
          (Nat.mul_pos (Nat.mul_pos hD₁ hD₂) (sDen_pos _))) hGpos)) hGpos
    -- the inner and the outer averages
    have hin := den_join_le hM2 hkD hs hvD hG (by omega)
    have hinB := num_join_le hM2 hX hkD hs hvB hG hσ2
    have h30 : 4 ≤ 30 * (σ₁ + σ₂) ^ 2 := by nlinarith
    have hin' : keyDen L D₀ (σ₁ + σ₂) ^ (σ₁ + σ₂ + 3) * sDen (recPres L) ^ (σ₁ + σ₂ + 3) *
        (D₁ * D₂ * sDen (recPres L)) * (V.classPerms (A₁ ++ B₁) cls).card ≤
        M * (M ^ (30 * (σ₁ + σ₂) ^ 2) * (D₁ * D₂)) := by
      refine hin.trans ?_
      calc M ^ (30 * (σ₁ + σ₂) ^ 2) * (D₁ * D₂) ≤ M * M ^ (30 * (σ₁ + σ₂) ^ 2) * (D₁ * D₂) :=
            Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by omega))
        _ = M * (M ^ (30 * (σ₁ + σ₂) ^ 2) * (D₁ * D₂)) := by ring
    have hinB' : (V.classPerms (A₁ ++ B₁) cls).card *
        (((Fintype.card (R.Reg × WordIdx R.letterDim (ρ.wm.w (A₁ ++ B₁))) *
          ((recPres L).dimension * (recPres L).dimension * keyNum L B₀ T (σ₁ + σ₂) * sNum (recPres L)) + 1) *
            keyDen L D₀ (σ₁ + σ₂) * sDen (recPres L)) ^ (σ₁ + σ₂ + 3) *
          (Fintype.card R.Reg * ((recPres L).dimension * (recPres L).dimension * B₁' * B₂ * sNum (recPres L)))) ≤
        M ^ 4 * (M ^ (30 * (σ₁ + σ₂) ^ 2) * (B₁' * B₂)) := by
      refine hinB.trans ?_
      calc M ^ (30 * (σ₁ + σ₂) ^ 2) * (B₁' * B₂) ≤ M ^ 4 * M ^ (30 * (σ₁ + σ₂) ^ 2) * (B₁' * B₂) :=
            Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega)))
        _ = M ^ 4 * (M ^ (30 * (σ₁ + σ₂) ^ 2) * (B₁' * B₂)) := by ring
    have hout := den_join_le hM2 hkD hs hin' hG (by omega)
    have houtB := num_join_le hM2 hX hkD hs hinB' hG hσ2
    refine ⟨_, _, fun s => by obtain ⟨α, hα⟩ := hg s; rw [hα]; exact hfam α, hD0, ?_, ?_⟩
    · calc _ ≤ M ^ (30 * (σ₁ + σ₂) ^ 2) * (M ^ (30 * (σ₁ + σ₂) ^ 2) * (D₁ * D₂)) := hout
        _ = (M ^ 2) ^ (30 * (σ₁ + σ₂) ^ 2) * (D₁ * D₂) := hsq _
        _ ≤ 2 ^ (Kf * (σ₁ + σ₂) ^ 3) := join_le_two_pow hMm2 hKf' hl₁ hl₂ hD₁le hD₂le
    · calc _ ≤ M ^ (30 * (σ₁ + σ₂) ^ 2) * (M ^ (30 * (σ₁ + σ₂) ^ 2) * (B₁' * B₂)) := houtB
        _ = (M ^ 2) ^ (30 * (σ₁ + σ₂) ^ 2) * (B₁' * B₂) := hsq _
        _ ≤ 2 ^ (Kf * (σ₁ + σ₂) ^ 3) := join_le_two_pow hMm2 hKf' hl₁ hl₂ hB₁le hB₂le
  · push Not at h3
    have hfam : ∀ α, ρ.cor (A₁ ++ B₁) D.1 * ρ.wm.candFam A₁ B₁ f₁ f₂ α = ρ.wm.candFam A₁ B₁ f₁ f₂ α := fun α =>
      cor_mul_chainOn_of_no_cycles A₁ B₁ cls hcls h3 D hD y hy 𝔇₁ 𝔇₂ hjoin (hf₁.1 _) (hf₂.1 _)
    refine ⟨_, _, fun s => by obtain ⟨α, hα⟩ := hg s; rw [hα, hfam α]; exact hc α,
      Nat.mul_pos (Nat.mul_pos hD₁ hD₂) (sDen_pos _), ?_, ?_⟩
    · calc D₁ * D₂ * sDen (recPres L) ≤ M * (D₁ * D₂) := hvD
        _ ≤ (M ^ 2) ^ (30 * (σ₁ + σ₂) ^ 2) * (D₁ * D₂) :=
          Nat.mul_le_mul_right _ ((pow_one M).symm.le.trans (by rw [← pow_mul]; exact hpow (by nlinarith)))
        _ ≤ 2 ^ (Kf * (σ₁ + σ₂) ^ 3) := join_le_two_pow hMm2 hKf' hl₁ hl₂ hD₁le hD₂le
    · calc Fintype.card R.Reg * ((recPres L).dimension * (recPres L).dimension * B₁' * B₂ * sNum (recPres L))
          ≤ M ^ 4 * (B₁' * B₂) := hvB
        _ ≤ (M ^ 2) ^ (30 * (σ₁ + σ₂) ^ 2) * (B₁' * B₂) :=
          Nat.mul_le_mul_right _ (by rw [← pow_mul]; exact hpow (by nlinarith))
        _ ≤ 2 ^ (Kf * (σ₁ + σ₂) ^ 3) := join_le_two_pow hMm2 hKf' hl₁ hl₂ hB₁le hB₂le

end ElemRep

end PhaseComp

end SymPlGH.Evaluation.Odd.Record
