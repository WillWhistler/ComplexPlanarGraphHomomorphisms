module

public import SymPlGH.Evaluation.Odd.Record.Corner.CornerTestsAt
public import SymPlGH.Evaluation.Odd.Record.PhaseTablesAt

@[expose] public section

attribute [local simp] Function.swap

/-!
# The basis of the corner at a node of the tree of intervals, at a member

See Section 15.

At a member `C` of the phase calculation over an abstract action, write `𝔇 = stateMat U D` for the action of a state
read at the unit. A node `A₁ ++ B₁` is read at the member; its two halves enter only through the matrices `𝔇₁`, `𝔇₂`
of their corners and a state `y` of `A₁ ++ B₁` whose fibre operator is the block-group average and which acts on chain
composites of right-linear maps as `𝔇₁ ⋆ 𝔇₂`. With spanning families `F₁`, `F₂` of the corners of the halves, take
candidates `c_j`, chain composites `f₁ ⋆ f₂` spanning all of them. On words of read pieces, with the laws of the
action (the product law and the adjoint law) and of the member's action on bimodule maps:

* `rightLinVec_stateMat_mul`: the action of a state preserves right-linear maps.
* `adj_stateMat_mul_self`: a class-even place permutation acts unitarily on the vectors fixed by the unit state.
* `tensor_span_join`: `y RL` lies in the span of the chain composites of the two families.
* `nodeTests_iff`: **for `v = ∑ x_j c_j`, the compressed three-cycle equations `c_i^* W v = c_i^* v` hold iff
  `𝔇 v = v`**: the candidates are fixed by `y`, hence by the unit state; the three-cycles are unitary there, so the
  compressed test is exact (`fixed_of_compressed_trace`), and the corner is the common fixed space of the three-cycles
  (`corner_fixed_iff`).
* `node_family`: **a basis `K` of the solutions of the compressed tests gives the family `g_k = ∑ K_{kj} c_j` of the
  node**: its members are right-linear and fixed by `𝔇`, and they span `𝔇 RL`.
* `leaf_family`: the family `𝔇 · extend δ_p` of all projected basis vectors, at any word of read pieces.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix Equiv
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum RightLinVec
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace PhaseComp

open VerificationData (ClassEven classThreeCycles classEven_inv classThreeCycles_classEven fixed_of_compressed_trace
  rightLinVec_sum)
open VerShared (classAverageOp classAverageOp_conjTranspose classAverageOp_mul_average classPerms permOp permOp_mul
  permOp_one permOp_conjTranspose letters_of_classEven letters_inv opCoords chainOn mapAppend blockGroup
  blockGroup_subset blockGroup_nonempty blockAverageOp blockAverage_idem rightLinVec_chainOn)

variable {V : VerShared R laws} {A : PhaseAction V} {C : PhaseComp A}

/-- The state matrix of a word product, at a member, is the product of the state matrices. -/
theorem stateMat_wordProd (hAL : C.ActionLaws) {U : List (Fin V.pieces)} (p q : C.NMor [] U) :
    stateMat U (wordProd p q) = stateMat U p * stateMat U q := by
  simp only [stateMat]
  rw [hAL.act_wordProd U p q]
  exact atUnit_compNode _ _ _

/-- **The action of a state preserves right-linear maps** (the action of an actual state is a bimodule map). -/
theorem rightLinVec_stateMat_mul (hA : A.Laws) {U : List (Fin V.pieces)} (y : C.NMor [] U)
    {κ : Type} [Fintype κ] [DecidableEq κ] {P : RefPassage R.Reg κ L.K}
    {X : Matrix (R.Reg × WordIdx R.letterDim (U.map V.base)) (R.Reg × κ) L.K}
    (hX : RightLin (R.regAlgebra laws) P (wordPassage (R.refPassage laws) (U.map V.base)) X) :
    RightLin (R.regAlgebra laws) P (wordPassage (R.refPassage laws) (U.map V.base)) (stateMat U y * X) :=
  RightLin.mul (hA.obimod_act U y.1 (C.actual_bimodule y.1 y.2)).2.2 hX

/-- A state whose fibre operator fixes that of `q` fixes every vector fixed by `q`, on a word of read pieces. -/
theorem stateMat_mul_fix (hAL : C.ActionLaws) {U : List (Fin V.pieces)} (hU : C.LiveWord U) {p q : C.NMor [] U}
    {X Y : Matrix (WordIdx V.spin U) (WordIdx V.spin U) ℂ} (hp : p.ω = opCoords U X) (hq : q.ω = opCoords U Y)
    (hXY : X * Y = Y) {κ : Type} {v : Matrix (R.Reg × WordIdx R.letterDim (U.map V.base)) κ L.K}
    (hv : stateMat U q * v = v) : stateMat U p * v = v := by
  have e : wordProd p q = q := NMor.ω_injective (by rw [ω_wordProd hU hp hq, hXY, hq])
  rw [← hv, ← Matrix.mul_assoc, ← stateMat_wordProd hAL, e]

/-- **The corner projection is idempotent at the unit**, on a word of read pieces. -/
theorem stateMat_corner_idem (hAL : C.ActionLaws) {U : List (Fin V.pieces)} (hU : C.LiveWord U) {Cl : Type}
    [Fintype Cl] [DecidableEq Cl] (cls : Fin U.length → Cl) (hcls : ∀ i j, cls i = cls j → U.get i = U.get j)
    (D : C.NMor [] U) (hD : D.ω = opCoords U (V.classAverageOp U cls)) :
    stateMat U D * stateMat U D = stateMat U D := by
  rw [← stateMat_wordProd hAL, wordProd_corner_self hU cls hcls D hD]

/-- **The corner projection is self-adjoint at the unit** (the adjoint law; the class average is self-adjoint). -/
theorem stateMat_corner_adj (hAL : C.ActionLaws) {U : List (Fin V.pieces)} {Cl : Type} [Fintype Cl] [DecidableEq Cl]
    (cls : Fin U.length → Cl) (hcls : ∀ i j, cls i = cls j → U.get i = U.get j) (D : C.NMor [] U)
    (hD : D.ω = opCoords U (V.classAverageOp U cls)) : R.adj (stateMat U D) = stateMat U D := by
  have h := hAL.act_adj U D D (V.classAverageOp U cls) hD (by rw [classAverageOp_conjTranspose U cls hcls, hD]; rfl)
  simp only [stateMat]
  rw [← atUnit_oadj, ← h]

/-- **A class-even place permutation acts unitarily on the vectors fixed by the unit state** (the product law and the
adjoint law), on a word of read pieces. -/
theorem adj_stateMat_mul_self (hAL : C.ActionLaws) {U : List (Fin V.pieces)} (hU : C.LiveWord U) {Cl : Type}
    [Fintype Cl] [DecidableEq Cl] (cls : Fin U.length → Cl) (hcls : ∀ i j, cls i = cls j → U.get i = U.get j)
    {σ : Perm (Fin U.length)} (hσ : ClassEven cls σ) (S : C.NMor [] U) (hS : S.ω = opCoords U (V.permOp U σ))
    {κ : Type} {v : Matrix (R.Reg × WordIdx R.letterDim (U.map V.base)) κ L.K}
    (h1 : ∀ S₁ : C.NMor [] U, S₁.ω = opCoords U 1 → stateMat U S₁ * v = v) :
    R.adj (stateMat U S) * (stateMat U S * v) = v := by
  have hlet := letters_of_classEven U cls hcls hσ
  obtain ⟨q, -, hq⟩ := permState_exists U hU cls hcls σ⁻¹ (classEven_inv cls hσ)
  have hq' : q.ω = opCoords U (V.permOp U σ)ᴴ := by rw [hq, permOp_conjTranspose U σ hlet]
  have hadj : stateMat U q = R.adj (stateMat U S) := by
    simp only [stateMat]
    rw [← atUnit_oadj, ← hAL.act_adj U S q _ hS hq']
  have hlet' : ∀ i, U.get (σ⁻¹⁻¹ i) = U.get i := by simpa using letters_inv U σ hlet
  have hω : (wordProd q S).ω = opCoords U 1 := by
    rw [ω_wordProd hU hq hS, V.permOp_mul U σ σ⁻¹ hlet hlet', inv_mul_cancel, permOp_one]
  rw [← hadj, ← Matrix.mul_assoc, ← stateMat_wordProd hAL]
  exact h1 _ hω

/-- **The joined corner state applied to `RL` lies in the span of the chain composites of the two
families** (Lemma 15.24:
the joined state lies inside the tensor product of the two child bases): a state `y` of `A₁ ++ B₁` acting on chain
composites of right-linear maps as `𝔇₁ ⋆ 𝔇₂`. -/
theorem tensor_span_join (A₁ B₁ : List (Fin V.pieces)) (y : C.NMor [] (A₁ ++ B₁))
    (𝔇₁ : Matrix (R.Reg × WordIdx R.letterDim (A₁.map V.base)) (R.Reg × WordIdx R.letterDim (A₁.map V.base)) L.K)
    (𝔇₂ : Matrix (R.Reg × WordIdx R.letterDim (B₁.map V.base)) (R.Reg × WordIdx R.letterDim (B₁.map V.base)) L.K)
    (hjoin : ∀ X₁ X₂, R.RightLinVec laws X₁ → R.RightLinVec laws X₂ →
      stateMat (A₁ ++ B₁) y * chainOn A₁ B₁ X₁ X₂ = chainOn A₁ B₁ (𝔇₁ * X₁) (𝔇₂ * X₂))
    (F₁ : Set (Matrix (R.Reg × WordIdx R.letterDim (A₁.map V.base)) (R.Reg × Unit) L.K))
    (F₂ : Set (Matrix (R.Reg × WordIdx R.letterDim (B₁.map V.base)) (R.Reg × Unit) L.K))
    (hF₁ : ∀ X, R.RightLinVec laws X → 𝔇₁ * X ∈ Submodule.span L.K F₁)
    (hF₂ : ∀ X, R.RightLinVec laws X → 𝔇₂ * X ∈ Submodule.span L.K F₂)
    (Y : Matrix (R.Reg × WordIdx R.letterDim ((A₁ ++ B₁).map V.base)) (R.Reg × Unit) L.K)
    (hY : R.RightLinVec laws Y) :
    stateMat (A₁ ++ B₁) y * Y ∈ Submodule.span L.K (Set.image2 (fun f₁ f₂ => chainOn A₁ B₁ f₁ f₂) F₁ F₂) := by
  set Q := stateMat (A₁ ++ B₁) y
  let T : Matrix (R.Reg × WordIdx R.letterDim ((A₁ ++ B₁).map V.base)) (R.Reg × Unit) L.K →ₗ[L.K]
      Matrix (R.Reg × WordIdx R.letterDim ((A₁ ++ B₁).map V.base)) (R.Reg × Unit) L.K :=
    { toFun := fun M => Q * M, map_add' := fun M N => Matrix.mul_add _ _ _,
      map_smul' := fun k M => Matrix.mul_smul _ _ _ }
  let f := chainBil R (V.mapAppend A₁ B₁)
  have hf : ∀ a b, f a b = chainOn A₁ B₁ a b := fun a b => rfl
  have hspan := mem_span_chainComp_cast laws (A₁.map V.base) (B₁.map V.base) _ (V.mapAppend A₁ B₁) Y hY
  have hT := Submodule.mem_map_of_mem (f := T) hspan
  rw [Submodule.map_span] at hT
  refine (Submodule.span_le.mpr ?_) hT
  rintro _ ⟨_, ⟨⟨X₁, X₂⟩, ⟨h₁, h₂⟩, rfl⟩, rfl⟩
  change Q * chainOn A₁ B₁ X₁ X₂ ∈ _
  rw [hjoin X₁ X₂ h₁ h₂, ← hf]
  have hm := Submodule.apply_mem_map₂ f (hF₁ X₁ h₁) (hF₂ X₂ h₂)
  rw [Submodule.map₂_span_span] at hm
  exact hm

variable (C) in
/-- **The compressed three-cycle equations** at a word at the member (Lemma 15.24: the kernels of `B^*WB - G` are
intersected): for coefficients `x` of candidates `c`, `c_i^* W (∑ x_j c_j) = c_i^* (∑ x_j c_j)` for the state `W` of
every class three-cycle. -/
def NodeTests (U : List (Fin V.pieces)) {Cl : Type} [DecidableEq Cl] (cls : Fin U.length → Cl) {n : ℕ}
    (c : Fin n → Matrix (R.Reg × WordIdx R.letterDim (U.map V.base)) (R.Reg × Unit) L.K) (x : Fin n → L.K) : Prop :=
  ∀ g ∈ classThreeCycles cls, ∀ S : C.NMor [] U, S.ω = opCoords U (V.permOp U g) →
    ∀ i, R.adj (c i) * (stateMat U S * ∑ j, x j • c j) = R.adj (c i) * ∑ j, x j • c j

/-- **The compressed tests are exact** (Section 15) at the member, on a word of read pieces: on
combinations of candidates fixed by the unit state, the compressed three-cycle equations hold iff the combination is
fixed by the corner projection. -/
theorem nodeTests_iff (hAL : C.ActionLaws) (U : List (Fin V.pieces)) (hU : C.LiveWord U) {Cl : Type} [Fintype Cl]
    [DecidableEq Cl] (cls : Fin U.length → Cl) (hcls : ∀ i j, cls i = cls j → U.get i = U.get j)
    (D : C.NMor [] U) (hD : D.ω = opCoords U (V.classAverageOp U cls)) {n : ℕ}
    (c : Fin n → Matrix (R.Reg × WordIdx R.letterDim (U.map V.base)) (R.Reg × Unit) L.K) (x : Fin n → L.K)
    (h1 : ∀ S₁ : C.NMor [] U, S₁.ω = opCoords U 1 → stateMat U S₁ * ∑ j, x j • c j = ∑ j, x j • c j) :
    C.NodeTests U cls c x ↔ stateMat U D * ∑ j, x j • c j = ∑ j, x j • c j := by
  have hfix := corner_fixed_iff U hU cls hcls D hD (hAL.act_wordProd U) (∑ j, x j • c j) h1
  constructor
  · intro ht
    refine hfix.mpr fun g hg S hS => ?_
    refine fixed_of_compressed_trace (laws := laws) (stateMat U S) c x ?_ (ht g hg S hS)
    rw [R.adj_mul, Matrix.mul_assoc,
      adj_stateMat_mul_self hAL hU cls hcls (classThreeCycles_classEven cls hg) S hS h1]
  · intro hv g hg S hS i
    rw [hfix.mp hv g hg S hS]

/-- **The corner of `A₁ ++ B₁` absorbs the joined corner state** (Section 15), on a word of read pieces. -/
theorem wordProd_corner_block (A₁ B₁ : List (Fin V.pieces)) (hU : C.LiveWord (A₁ ++ B₁)) {Cl : Type}
    [DecidableEq Cl] (cls : Fin (A₁ ++ B₁).length → Cl)
    (hcls : ∀ i j, cls i = cls j → (A₁ ++ B₁).get i = (A₁ ++ B₁).get j)
    (D : C.NMor [] (A₁ ++ B₁)) (hD : D.ω = opCoords (A₁ ++ B₁) (V.classAverageOp (A₁ ++ B₁) cls))
    (y : C.NMor [] (A₁ ++ B₁)) (hy : y.ω = opCoords (A₁ ++ B₁) (blockAverageOp A₁ B₁ cls)) :
    wordProd D y = D ∧ wordProd y D = D := by
  have hav := classAverageOp_mul_average (A₁ ++ B₁) cls hcls (blockGroup A₁ B₁ cls) (blockGroup_subset A₁ B₁ cls)
    (blockGroup_nonempty A₁ B₁ cls)
  refine ⟨NMor.ω_injective ?_, NMor.ω_injective ?_⟩
  · rw [ω_wordProd hU hD hy, hav.1, hD]
  · rw [ω_wordProd hU hy hD, hav.2, hD]

/-- **The candidates of a join are fixed by the unit state** (they are fixed by the joined corner state, whose fibre
operator is fixed by the unit), on a word of read pieces. -/
theorem node_unit_fix (hAL : C.ActionLaws) (A₁ B₁ : List (Fin V.pieces)) (hU : C.LiveWord (A₁ ++ B₁)) {Cl : Type}
    [DecidableEq Cl] (cls : Fin (A₁ ++ B₁).length → Cl) (y : C.NMor [] (A₁ ++ B₁))
    (hy : y.ω = opCoords (A₁ ++ B₁) (blockAverageOp A₁ B₁ cls))
    (𝔇₁ : Matrix (R.Reg × WordIdx R.letterDim (A₁.map V.base)) (R.Reg × WordIdx R.letterDim (A₁.map V.base)) L.K)
    (𝔇₂ : Matrix (R.Reg × WordIdx R.letterDim (B₁.map V.base)) (R.Reg × WordIdx R.letterDim (B₁.map V.base)) L.K)
    (hjoin : ∀ X₁ X₂, R.RightLinVec laws X₁ → R.RightLinVec laws X₂ →
      stateMat (A₁ ++ B₁) y * chainOn A₁ B₁ X₁ X₂ = chainOn A₁ B₁ (𝔇₁ * X₁) (𝔇₂ * X₂))
    (F₁ : Set (Matrix (R.Reg × WordIdx R.letterDim (A₁.map V.base)) (R.Reg × Unit) L.K))
    (F₂ : Set (Matrix (R.Reg × WordIdx R.letterDim (B₁.map V.base)) (R.Reg × Unit) L.K))
    (hF₁ : ∀ f ∈ F₁, R.RightLinVec laws f ∧ 𝔇₁ * f = f)
    (hF₂ : ∀ f ∈ F₂, R.RightLinVec laws f ∧ 𝔇₂ * f = f) {n : ℕ}
    (c : Fin n → Matrix (R.Reg × WordIdx R.letterDim ((A₁ ++ B₁).map V.base)) (R.Reg × Unit) L.K)
    (hc : ∀ j, ∃ f₁ ∈ F₁, ∃ f₂ ∈ F₂, c j = chainOn A₁ B₁ f₁ f₂) (x : Fin n → L.K)
    (S₁ : C.NMor [] (A₁ ++ B₁)) (hS₁ : S₁.ω = opCoords (A₁ ++ B₁) 1) :
    stateMat (A₁ ++ B₁) S₁ * ∑ j, x j • c j = ∑ j, x j • c j := by
  have hQ : stateMat (A₁ ++ B₁) y * ∑ j, x j • c j = ∑ j, x j • c j := by
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    obtain ⟨f₁, h₁, f₂, h₂, e⟩ := hc j
    rw [Matrix.mul_smul, e, hjoin f₁ f₂ (hF₁ f₁ h₁).1 (hF₂ f₂ h₂).1, (hF₁ f₁ h₁).2, (hF₂ f₂ h₂).2]
  exact stateMat_mul_fix hAL hU hS₁ hy (blockAverage_idem A₁ B₁ cls) hQ

/-- **The family of a join** at the member (Lemma 15.24: the kernels are intersected, giving an independent
column matrix `K` of solutions), on a word of read pieces: through a state `y` of `A₁ ++ B₁` with the block-group
average as fibre operator acting on chain composites as `𝔇₁ ⋆ 𝔇₂`, for candidates `c_j = f₁ ⋆ f₂` from families of
the halves, spanning all such chain composites, and coefficient vectors `K_k` that solve the compressed tests and span
all their solutions, the combinations `g_k = ∑ K_{kj} c_j` are right-linear, fixed by `𝔇`, and span `𝔇 RL`. -/
theorem node_family (hA : A.Laws) (hAL : C.ActionLaws) (A₁ B₁ : List (Fin V.pieces)) (hU : C.LiveWord (A₁ ++ B₁))
    {Cl : Type} [Fintype Cl] [DecidableEq Cl] (cls : Fin (A₁ ++ B₁).length → Cl)
    (hcls : ∀ i j, cls i = cls j → (A₁ ++ B₁).get i = (A₁ ++ B₁).get j)
    (D : C.NMor [] (A₁ ++ B₁)) (hD : D.ω = opCoords (A₁ ++ B₁) (V.classAverageOp (A₁ ++ B₁) cls))
    (y : C.NMor [] (A₁ ++ B₁)) (hy : y.ω = opCoords (A₁ ++ B₁) (blockAverageOp A₁ B₁ cls))
    (𝔇₁ : Matrix (R.Reg × WordIdx R.letterDim (A₁.map V.base)) (R.Reg × WordIdx R.letterDim (A₁.map V.base)) L.K)
    (𝔇₂ : Matrix (R.Reg × WordIdx R.letterDim (B₁.map V.base)) (R.Reg × WordIdx R.letterDim (B₁.map V.base)) L.K)
    (hjoin : ∀ X₁ X₂, R.RightLinVec laws X₁ → R.RightLinVec laws X₂ →
      stateMat (A₁ ++ B₁) y * chainOn A₁ B₁ X₁ X₂ = chainOn A₁ B₁ (𝔇₁ * X₁) (𝔇₂ * X₂))
    (F₁ : Set (Matrix (R.Reg × WordIdx R.letterDim (A₁.map V.base)) (R.Reg × Unit) L.K))
    (F₂ : Set (Matrix (R.Reg × WordIdx R.letterDim (B₁.map V.base)) (R.Reg × Unit) L.K))
    (hF₁ : ∀ f ∈ F₁, R.RightLinVec laws f ∧ 𝔇₁ * f = f)
    (hF₂ : ∀ f ∈ F₂, R.RightLinVec laws f ∧ 𝔇₂ * f = f)
    (hF₁s : ∀ X, R.RightLinVec laws X → 𝔇₁ * X ∈ Submodule.span L.K F₁)
    (hF₂s : ∀ X, R.RightLinVec laws X → 𝔇₂ * X ∈ Submodule.span L.K F₂) {n : ℕ}
    (c : Fin n → Matrix (R.Reg × WordIdx R.letterDim ((A₁ ++ B₁).map V.base)) (R.Reg × Unit) L.K)
    (hc : ∀ j, ∃ f₁ ∈ F₁, ∃ f₂ ∈ F₂, c j = chainOn A₁ B₁ f₁ f₂)
    (hcs : ∀ f₁ ∈ F₁, ∀ f₂ ∈ F₂, chainOn A₁ B₁ f₁ f₂ ∈ Submodule.span L.K (Set.range c))
    {m : ℕ} (K : Fin m → Fin n → L.K) (hKsol : ∀ k, C.NodeTests (A₁ ++ B₁) cls c (K k))
    (hKspan : ∀ x, C.NodeTests (A₁ ++ B₁) cls c x → x ∈ Submodule.span L.K (Set.range K)) :
    (∀ k, R.RightLinVec laws (∑ j, K k j • c j) ∧
      stateMat (A₁ ++ B₁) D * ∑ j, K k j • c j = ∑ j, K k j • c j) ∧
    ∀ X, R.RightLinVec laws X →
      stateMat (A₁ ++ B₁) D * X ∈ Submodule.span L.K (Set.range fun k => ∑ j, K k j • c j) := by
  have hcRL : ∀ j, R.RightLinVec laws (c j) := fun j => by
    obtain ⟨f₁, h₁, f₂, h₂, e⟩ := hc j
    rw [e]
    exact rightLinVec_chainOn A₁ B₁ (hF₁ f₁ h₁).1 (hF₂ f₂ h₂).1
  have h1 := node_unit_fix hAL A₁ B₁ hU cls y hy 𝔇₁ 𝔇₂ hjoin F₁ F₂ hF₁ hF₂ c hc
  have hiff := fun x => nodeTests_iff hAL (A₁ ++ B₁) hU cls hcls D hD c x (h1 x)
  refine ⟨fun k => ⟨rightLinVec_sum _ _ _ fun j _ => hcRL j, (hiff (K k)).mp (hKsol k)⟩, fun X hX => ?_⟩
  set Y := stateMat (A₁ ++ B₁) D * X
  have hYRL : R.RightLinVec laws Y := rightLinVec_stateMat_mul hA D hX
  have hQY : stateMat (A₁ ++ B₁) y * Y = Y := by
    simp only [Y]
    rw [← Matrix.mul_assoc, ← stateMat_wordProd hAL, (wordProd_corner_block A₁ B₁ hU cls hcls D hD y hy).2]
  have hYc : Y ∈ Submodule.span L.K (Set.range c) := by
    rw [← hQY]
    refine (Submodule.span_le.mpr ?_) (tensor_span_join A₁ B₁ y 𝔇₁ 𝔇₂ hjoin F₁ F₂ hF₁s hF₂s Y hYRL)
    rintro _ ⟨f₁, h₁, f₂, h₂, rfl⟩
    exact hcs f₁ h₁ f₂ h₂
  obtain ⟨x, hx⟩ := (Submodule.mem_span_range_iff_exists_fun L.K).mp hYc
  have hDY : stateMat (A₁ ++ B₁) D * Y = Y := by
    simp only [Y]
    rw [← Matrix.mul_assoc, stateMat_corner_idem hAL hU cls hcls D hD]
  have ht : C.NodeTests (A₁ ++ B₁) cls c x := (hiff x).mpr (by rw [hx]; exact hDY)
  have hmem := Submodule.mem_map_of_mem (f := Fintype.linearCombination L.K c) (hKspan x ht)
  rw [Submodule.map_span, ← Set.range_comp, Fintype.linearCombination_apply] at hmem
  change Y ∈ _
  rw [← hx]
  convert hmem using 3
  funext k
  simp [Fintype.linearCombination_apply]

/-- **The family of all projected basis vectors** at the member (Lemma 15.24: at a leaf of fixed dimension the matrix
is stored): at any word of read pieces, the maps `𝔇 · extend δ_p` are right-linear, fixed
by `𝔇`, and span `𝔇 RL`. -/
theorem leaf_family (hA : A.Laws) (hAL : C.ActionLaws) (U : List (Fin V.pieces)) (hU : C.LiveWord U) {Cl : Type}
    [Fintype Cl] [DecidableEq Cl] (cls : Fin U.length → Cl) (hcls : ∀ i j, cls i = cls j → U.get i = U.get j)
    (D : C.NMor [] U) (hD : D.ω = opCoords U (V.classAverageOp U cls)) :
    (∀ p, R.RightLinVec laws (stateMat U D * RightLinVec.extend laws (wordPassage (R.refPassage laws) (U.map V.base))
        (Pi.single p 1)) ∧
      stateMat U D * (stateMat U D * RightLinVec.extend laws (wordPassage (R.refPassage laws) (U.map V.base))
        (Pi.single p 1)) =
      stateMat U D * RightLinVec.extend laws (wordPassage (R.refPassage laws) (U.map V.base)) (Pi.single p 1)) ∧
    ∀ X, R.RightLinVec laws X → stateMat U D * X ∈ Submodule.span L.K (Set.range fun p =>
      stateMat U D * RightLinVec.extend laws (wordPassage (R.refPassage laws) (U.map V.base)) (Pi.single p 1)) := by
  classical
  set P := wordPassage (R.refPassage laws) (U.map V.base)
  refine ⟨fun p => ⟨rightLinVec_stateMat_mul hA D (rightLin_extend laws P _), ?_⟩, fun X hX => ?_⟩
  · rw [← Matrix.mul_assoc, stateMat_corner_idem hAL hU cls hcls D hD]
  · have hval : value X = ∑ p, value X p • (Pi.single p (1 : L.K) : _ → L.K) := by
      funext q
      simp [Finset.sum_apply, Pi.single_apply]
    have hX' : X = ∑ p, value X p • RightLinVec.extend laws P (Pi.single p 1) := by
      refine (rightLin_eq_extend laws P X hX).trans ?_
      rw [show RightLinVec.extend laws P (value X) = RightLinVec.extend laws P (∑ p, value X p • (Pi.single p (1 : L.K) : _ → L.K)) from
        congrArg _ hval, extend_sum]
      exact Finset.sum_congr rfl fun p _ => extend_smul laws P _ _
    let T : Matrix (R.Reg × WordIdx R.letterDim (U.map V.base)) (R.Reg × Unit) L.K →ₗ[L.K]
        Matrix (R.Reg × WordIdx R.letterDim (U.map V.base)) (R.Reg × Unit) L.K :=
      { toFun := fun M => stateMat U D * M, map_add' := fun M N => Matrix.mul_add _ _ _,
        map_smul' := fun k M => Matrix.mul_smul _ _ _ }
    change T X ∈ _
    rw [hX', map_sum]
    refine Submodule.sum_mem _ fun p _ => ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)

end PhaseComp

end SymPlGH.Evaluation.Odd.Record
