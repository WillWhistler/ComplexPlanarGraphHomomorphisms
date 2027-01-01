module

public import SymPlGH.Evaluation.Odd.Record.Corner.CornerTests
public import SymPlGH.Evaluation.Odd.Record.Corner.CornerFamily
public import SymPlGH.Evaluation.Odd.Record.Corner.CornerAverageFacts
public import SymPlGH.Evaluation.Odd.Record.PhysicalAdjoint

@[expose] public section

attribute [local simp] Function.swap

/-!
# The basis of the corner at a node of the tree of intervals

See Section 15.

Write `𝔇 = stateMat D` for the action of a state read at the unit. A node `A ++ B` is read at one member; its first
half at the same member, its second half at the member reached after the first half (Lemma 15.24: the support
choices are kept at the inner cuts). The two halves enter only through the matrices `𝔇₁`, `𝔇₂` of their corners and a
state `y` of `A ++ B` whose fibre operator is the block-group average and which acts on chain composites of
right-linear maps as `𝔇₁ ⋆ 𝔇₂` (the juxtaposition of the two corner states). With spanning families `F₁`, `F₂` of
the corners of the halves (members right-linear and fixed by `𝔇₁`, `𝔇₂`, spanning `𝔇₁ RL`, `𝔇₂ RL`), take
candidates `c_j`, chain composites `f₁ ⋆ f₂` spanning all of them.

* `rightLinVec_stateMat_mul`: the action of a state preserves right-linear maps (the action is a bimodule map).
* `adj_stateMat_mul_self`: a class-even place permutation acts unitarily on the vectors fixed by the unit state
  (the product law and the adjoint law).
* `tensor_span_join`: `y RL` lies in the span of the chain composites of the two families.
* `nodeTests_iff`: **for `v = ∑ x_j c_j`, the compressed three-cycle equations `c_i^* W v = c_i^* v` hold iff
  `𝔇 v = v`**: the candidates are fixed by `y`, hence by the unit state; the three-cycles are unitary there,
  so the compressed test is exact (`fixed_of_compressed_trace`), and the corner is the common fixed space of the
  three-cycles (`corner_fixed_iff`).
* `node_family`: **a basis `K` of the solutions of the compressed tests gives the family `g_k = ∑ K_{kj} c_j` of the
  node**: its members are right-linear and fixed by `𝔇`, and they span `𝔇 RL`.
* `leaf_family`: the family `𝔇 · extend δ_p` of all projected basis vectors, at any word.
* `adj_corner_pairing`: for a corner operator `X` (`𝔇 X 𝔇 = X`) and `𝔇` self-adjoint, `(𝔇 a)^* X (𝔇 b) = a^* X b`.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix Equiv
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum RightLinVec
open SymPlGH.Evaluation.Odd.Overlap (siteKron)
open scoped BigOperators Kronecker

namespace VerificationData
open VerShared (chainOn classAverageOp classAverageOp_conjTranspose letters_inv letters_of_classEven opCoords permOp
  permOp_conjTranspose permOp_mul permOp_one)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

variable (V) in
/-- **The action of a state of a word read at the unit.** -/
abbrev stateMat (U : List (Fin V.pieces)) (y : V.NMor [] U) :
    Matrix (R.Reg × WordIdx R.letterDim (U.map V.base)) (R.Reg × WordIdx R.letterDim (U.map V.base)) L.K :=
  atUnit (R.regAlgebra laws) (act laws V.pass U y.1)

/-- The state matrix of a word product is the product of the state matrices. -/
theorem stateMat_wordProd (hM : V.ActMul) {U : List (Fin V.pieces)} (p q : V.NMor [] U) :
    V.stateMat U (V.wordProd p q) = V.stateMat U p * V.stateMat U q := by
  simp only [stateMat]
  rw [hM U p q]
  exact atUnit_compNode _ _ _

/-- **The action of a state preserves right-linear maps** (the action is a bimodule map). -/
theorem rightLinVec_stateMat_mul {U : List (Fin V.pieces)} (y : V.NMor [] U)
    {κ : Type} [Fintype κ] [DecidableEq κ] {P : RefPassage R.Reg κ L.K}
    {X : Matrix (R.Reg × WordIdx R.letterDim (U.map V.base)) (R.Reg × κ) L.K}
    (hX : RightLin (R.regAlgebra laws) P (wordPassage (R.refPassage laws) (U.map V.base)) X) :
    RightLin (R.regAlgebra laws) P (wordPassage (R.refPassage laws) (U.map V.base)) (V.stateMat U y * X) :=
  RightLin.mul (V.obimod_act U y.2).2.2 hX

/-- A state whose fibre operator fixes that of `q` fixes every vector fixed by `q`. -/
theorem stateMat_mul_fix (hM : V.ActMul) {U : List (Fin V.pieces)} {p q : V.NMor [] U}
    {X Y : Matrix (WordIdx V.spin U) (WordIdx V.spin U) ℂ} (hp : p.ω = opCoords U X) (hq : q.ω = opCoords U Y)
    (hXY : X * Y = Y) {κ : Type} {v : Matrix (R.Reg × WordIdx R.letterDim (U.map V.base)) κ L.K}
    (hv : V.stateMat U q * v = v) : V.stateMat U p * v = v := by
  have e : V.wordProd p q = q := NMor.ω_injective (by rw [ω_wordProd hp hq, hXY, hq])
  rw [← hv, ← Matrix.mul_assoc, ← stateMat_wordProd hM, e]

/-- **The corner projection is idempotent at the unit.** -/
theorem stateMat_corner_idem (hM : V.ActMul) {U : List (Fin V.pieces)} {C : Type} [Fintype C] [DecidableEq C]
    (cls : Fin U.length → C) (hcls : ∀ i j, cls i = cls j → U.get i = U.get j) (D : V.NMor [] U)
    (hD : D.ω = opCoords U (V.classAverageOp U cls)) : V.stateMat U D * V.stateMat U D = V.stateMat U D := by
  rw [← stateMat_wordProd hM, wordProd_corner_self cls hcls D hD]

/-- **The corner projection is self-adjoint at the unit** (the adjoint law; the class average is self-adjoint). -/
theorem stateMat_corner_adj (hA : V.ActAdj) {U : List (Fin V.pieces)} {C : Type} [Fintype C] [DecidableEq C]
    (cls : Fin U.length → C) (hcls : ∀ i j, cls i = cls j → U.get i = U.get j) (D : V.NMor [] U)
    (hD : D.ω = opCoords U (V.classAverageOp U cls)) : R.adj (V.stateMat U D) = V.stateMat U D := by
  have h := hA U D D (V.classAverageOp U cls) hD (by rw [classAverageOp_conjTranspose U cls hcls, hD])
  simp only [stateMat]
  rw [← atUnit_oadj, ← h]

/-- **A class-even place permutation acts unitarily on the vectors fixed by the unit state** (the product law and the
adjoint law). -/
theorem adj_stateMat_mul_self (hM : V.ActMul) (hA : V.ActAdj) {U : List (Fin V.pieces)} {C : Type} [Fintype C]
    [DecidableEq C] (cls : Fin U.length → C) (hcls : ∀ i j, cls i = cls j → U.get i = U.get j)
    {σ : Perm (Fin U.length)} (hσ : ClassEven cls σ) (S : V.NMor [] U) (hS : S.ω = opCoords U (V.permOp U σ))
    {κ : Type} {v : Matrix (R.Reg × WordIdx R.letterDim (U.map V.base)) κ L.K}
    (h1 : ∀ S₁ : V.NMor [] U, S₁.ω = opCoords U 1 → V.stateMat U S₁ * v = v) :
    R.adj (V.stateMat U S) * (V.stateMat U S * v) = v := by
  have hlet := letters_of_classEven U cls hcls hσ
  obtain ⟨q, -, hq⟩ := permState_exists U (liveWord_of_permState hlet hS) cls hcls σ⁻¹ (classEven_inv cls hσ)
  have hq' : q.ω = opCoords U (V.permOp U σ)ᴴ := by rw [hq, permOp_conjTranspose U σ hlet]
  have hadj : V.stateMat U q = R.adj (V.stateMat U S) := by
    simp only [stateMat]
    rw [← atUnit_oadj, ← hA U S q _ hS hq']
  have hlet' : ∀ i, U.get (σ⁻¹⁻¹ i) = U.get i := by simpa using letters_inv U σ hlet
  have hω : (V.wordProd q S).ω = opCoords U 1 := by
    rw [ω_wordProd hq hS, V.permOp_mul U σ σ⁻¹ hlet hlet', inv_mul_cancel, permOp_one]
  rw [← hadj, ← Matrix.mul_assoc, ← stateMat_wordProd hM]
  exact h1 _ hω

/-- **The joined corner state applied to `RL` lies in the span of the chain composites of the two
families** (Lemma 15.24:
the joined state lies inside the tensor product of the two child bases): a state `y` of `A ++ B` acting on chain
composites of right-linear maps as `𝔇₁ ⋆ 𝔇₂`. -/
theorem tensor_span_join (A B : List (Fin V.pieces)) (y : V.NMor [] (A ++ B))
    (𝔇₁ : Matrix (R.Reg × WordIdx R.letterDim (A.map V.base)) (R.Reg × WordIdx R.letterDim (A.map V.base)) L.K)
    (𝔇₂ : Matrix (R.Reg × WordIdx R.letterDim (B.map V.base)) (R.Reg × WordIdx R.letterDim (B.map V.base)) L.K)
    (hjoin : ∀ X₁ X₂, R.RightLinVec laws X₁ → R.RightLinVec laws X₂ →
      V.stateMat (A ++ B) y * chainOn A B X₁ X₂ = chainOn A B (𝔇₁ * X₁) (𝔇₂ * X₂))
    (F₁ : Set (Matrix (R.Reg × WordIdx R.letterDim (A.map V.base)) (R.Reg × Unit) L.K))
    (F₂ : Set (Matrix (R.Reg × WordIdx R.letterDim (B.map V.base)) (R.Reg × Unit) L.K))
    (hF₁ : ∀ X, R.RightLinVec laws X → 𝔇₁ * X ∈ Submodule.span L.K F₁)
    (hF₂ : ∀ X, R.RightLinVec laws X → 𝔇₂ * X ∈ Submodule.span L.K F₂)
    (Y : Matrix (R.Reg × WordIdx R.letterDim ((A ++ B).map V.base)) (R.Reg × Unit) L.K) (hY : R.RightLinVec laws Y) :
    V.stateMat (A ++ B) y * Y ∈ Submodule.span L.K (Set.image2 (fun f₁ f₂ => chainOn A B f₁ f₂) F₁ F₂) := by
  set Q := V.stateMat (A ++ B) y
  let T : Matrix (R.Reg × WordIdx R.letterDim ((A ++ B).map V.base)) (R.Reg × Unit) L.K →ₗ[L.K]
      Matrix (R.Reg × WordIdx R.letterDim ((A ++ B).map V.base)) (R.Reg × Unit) L.K :=
    { toFun := fun M => Q * M, map_add' := fun M N => Matrix.mul_add _ _ _,
      map_smul' := fun k M => Matrix.mul_smul _ _ _ }
  let f := chainBil R (V.mapAppend A B)
  have hf : ∀ a b, f a b = chainOn A B a b := fun a b => rfl
  have hspan := mem_span_chainComp_cast laws (A.map V.base) (B.map V.base) _ (V.mapAppend A B) Y hY
  have hT := Submodule.mem_map_of_mem (f := T) hspan
  rw [Submodule.map_span] at hT
  refine (Submodule.span_le.mpr ?_) hT
  rintro _ ⟨_, ⟨⟨X₁, X₂⟩, ⟨h₁, h₂⟩, rfl⟩, rfl⟩
  change Q * chainOn A B X₁ X₂ ∈ _
  rw [hjoin X₁ X₂ h₁ h₂, ← hf]
  have hm := Submodule.apply_mem_map₂ f (hF₁ X₁ h₁) (hF₂ X₂ h₂)
  rw [Submodule.map₂_span_span] at hm
  exact hm

/-- Right-linear maps are closed under linear combinations. -/
theorem rightLinVec_sum {w : List (Fin R.letters)} {ι : Type} (s : Finset ι) (a : ι → L.K)
    (X : ι → Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K) (hX : ∀ i ∈ s, R.RightLinVec laws (X i)) :
    R.RightLinVec laws (∑ i ∈ s, a i • X i) := by
  intro z
  rw [Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, hX i hi z]

/-- Right-linearity along an equality of words. -/
theorem rightLinVec_cast {w w' : List (Fin R.letters)} (h : w = w')
    {X : Matrix (R.Reg × WordIdx R.letterDim w') (R.Reg × Unit) L.K} (hX : R.RightLinVec laws X) :
    R.RightLinVec laws (X.submatrix (Equiv.prodCongr (Equiv.refl _) (Equiv.cast (congrArg (WordIdx R.letterDim) h)))
      id) := by
  subst h
  exact hX

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}
open VerificationData (rightLinVec_cast)

/-- **A chain composite of right-linear maps of the halves is right-linear on `A ++ B`.** -/
theorem rightLinVec_chainOn (A B : List (Fin V.pieces))
    {X₁ : Matrix (R.Reg × WordIdx R.letterDim (A.map V.base)) (R.Reg × Unit) L.K}
    {X₂ : Matrix (R.Reg × WordIdx R.letterDim (B.map V.base)) (R.Reg × Unit) L.K}
    (h₁ : R.RightLinVec laws X₁) (h₂ : R.RightLinVec laws X₂) : R.RightLinVec laws (chainOn A B X₁ X₂) :=
  rightLinVec_cast (V.mapAppend A B) (rightLinVec_chainComp laws h₁ h₂)

end VerShared

namespace VerificationData
open VerShared (classAverageOp opCoords permOp)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

variable (V) in
/-- **The compressed three-cycle equations** at a word (Lemma 15.24: the kernels of `B^*WB - G` are intersected): for
coefficients `x` of candidates `c`, `c_i^* W (∑ x_j c_j) = c_i^* (∑ x_j c_j)` for the state `W` of every class
three-cycle. -/
def NodeTests (U : List (Fin V.pieces)) {C : Type} [DecidableEq C] (cls : Fin U.length → C) {n : ℕ}
    (c : Fin n → Matrix (R.Reg × WordIdx R.letterDim (U.map V.base)) (R.Reg × Unit) L.K) (x : Fin n → L.K) : Prop :=
  ∀ g ∈ classThreeCycles cls, ∀ S : V.NMor [] U, S.ω = opCoords U (V.permOp U g) →
    ∀ i, R.adj (c i) * (V.stateMat U S * ∑ j, x j • c j) = R.adj (c i) * ∑ j, x j • c j

/-- **The compressed tests are exact** (Section 15): on combinations of candidates fixed by the unit
state, the compressed three-cycle equations hold iff the combination is fixed by the corner projection. -/
theorem nodeTests_iff (hM : V.ActMul) (hA : V.ActAdj) (U : List (Fin V.pieces)) {C : Type} [Fintype C]
    [DecidableEq C] (cls : Fin U.length → C) (hcls : ∀ i j, cls i = cls j → U.get i = U.get j)
    (D : V.NMor [] U) (hD : D.ω = opCoords U (V.classAverageOp U cls)) {n : ℕ}
    (c : Fin n → Matrix (R.Reg × WordIdx R.letterDim (U.map V.base)) (R.Reg × Unit) L.K) (x : Fin n → L.K)
    (h1 : ∀ S₁ : V.NMor [] U, S₁.ω = opCoords U 1 → V.stateMat U S₁ * ∑ j, x j • c j = ∑ j, x j • c j) :
    V.NodeTests U cls c x ↔ V.stateMat U D * ∑ j, x j • c j = ∑ j, x j • c j := by
  have hfix := corner_fixed_iff U cls hcls D hD (hM U) (∑ j, x j • c j) h1
  constructor
  · intro ht
    refine hfix.mpr fun g hg S hS => ?_
    refine fixed_of_compressed_trace (laws := laws) (V.stateMat U S) c x ?_ (ht g hg S hS)
    rw [R.adj_mul, Matrix.mul_assoc,
      adj_stateMat_mul_self hM hA cls hcls (classThreeCycles_classEven cls hg) S hS h1]
  · intro hv g hg S hS i
    rw [hfix.mp hv g hg S hS]

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}

/-- The block-group average: the fibre operator of the joined corner state of a node. -/
abbrev blockAverageOp (A B : List (Fin V.pieces)) {C : Type} [DecidableEq C] (cls : Fin (A ++ B).length → C) :
    Matrix (WordIdx V.spin (A ++ B)) (WordIdx V.spin (A ++ B)) ℂ :=
  ((blockGroup A B cls).card : ℂ)⁻¹ • ∑ h ∈ blockGroup A B cls, V.permOp (A ++ B) h

end VerShared

namespace VerificationData
open VerShared (blockAverageOp blockGroup blockGroup_nonempty blockGroup_subset classAverageOp
  classAverageOp_mul_average opCoords)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

/-- **The corner of `A ++ B` absorbs the joined corner state** (Section 15). -/
theorem wordProd_corner_block (A B : List (Fin V.pieces)) {C : Type} [DecidableEq C]
    (cls : Fin (A ++ B).length → C) (hcls : ∀ i j, cls i = cls j → (A ++ B).get i = (A ++ B).get j)
    (D : V.NMor [] (A ++ B)) (hD : D.ω = opCoords (A ++ B) (V.classAverageOp (A ++ B) cls))
    (y : V.NMor [] (A ++ B)) (hy : y.ω = opCoords (A ++ B) (blockAverageOp A B cls)) :
    V.wordProd D y = D ∧ V.wordProd y D = D := by
  have hav := classAverageOp_mul_average (A ++ B) cls hcls (blockGroup A B cls) (blockGroup_subset A B cls)
    (blockGroup_nonempty A B cls)
  refine ⟨NMor.ω_injective ?_, NMor.ω_injective ?_⟩
  · rw [ω_wordProd hD hy, hav.1, hD]
  · rw [ω_wordProd hy hD, hav.2, hD]

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}

/-- The block-group average is fixed by the unit. -/
theorem blockAverage_idem (A B : List (Fin V.pieces)) {C : Type} [DecidableEq C]
    (cls : Fin (A ++ B).length → C) : (1 : Matrix (WordIdx V.spin (A ++ B)) (WordIdx V.spin (A ++ B)) ℂ) *
      blockAverageOp A B cls = blockAverageOp A B cls := Matrix.one_mul _

end VerShared

namespace VerificationData
open VerShared (blockAverageOp blockAverage_idem chainOn classAverageOp clsL clsR idxParity kron_classAverageOp opCoords
  rightLinVec_chainOn siteKron_opCoords)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

/-- **The candidates of a join are fixed by the unit state** (they are fixed by the joined corner state, whose fibre
operator is fixed by the unit). -/
theorem node_unit_fix (hM : V.ActMul) (A B : List (Fin V.pieces)) {C : Type} [DecidableEq C]
    (cls : Fin (A ++ B).length → C) (y : V.NMor [] (A ++ B))
    (hy : y.ω = opCoords (A ++ B) (blockAverageOp A B cls))
    (𝔇₁ : Matrix (R.Reg × WordIdx R.letterDim (A.map V.base)) (R.Reg × WordIdx R.letterDim (A.map V.base)) L.K)
    (𝔇₂ : Matrix (R.Reg × WordIdx R.letterDim (B.map V.base)) (R.Reg × WordIdx R.letterDim (B.map V.base)) L.K)
    (hjoin : ∀ X₁ X₂, R.RightLinVec laws X₁ → R.RightLinVec laws X₂ →
      V.stateMat (A ++ B) y * chainOn A B X₁ X₂ = chainOn A B (𝔇₁ * X₁) (𝔇₂ * X₂))
    (F₁ : Set (Matrix (R.Reg × WordIdx R.letterDim (A.map V.base)) (R.Reg × Unit) L.K))
    (F₂ : Set (Matrix (R.Reg × WordIdx R.letterDim (B.map V.base)) (R.Reg × Unit) L.K))
    (hF₁ : ∀ f ∈ F₁, R.RightLinVec laws f ∧ 𝔇₁ * f = f)
    (hF₂ : ∀ f ∈ F₂, R.RightLinVec laws f ∧ 𝔇₂ * f = f) {n : ℕ}
    (c : Fin n → Matrix (R.Reg × WordIdx R.letterDim ((A ++ B).map V.base)) (R.Reg × Unit) L.K)
    (hc : ∀ j, ∃ f₁ ∈ F₁, ∃ f₂ ∈ F₂, c j = chainOn A B f₁ f₂) (x : Fin n → L.K)
    (S₁ : V.NMor [] (A ++ B)) (hS₁ : S₁.ω = opCoords (A ++ B) 1) :
    V.stateMat (A ++ B) S₁ * ∑ j, x j • c j = ∑ j, x j • c j := by
  have hQ : V.stateMat (A ++ B) y * ∑ j, x j • c j = ∑ j, x j • c j := by
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    obtain ⟨f₁, h₁, f₂, h₂, e⟩ := hc j
    rw [Matrix.mul_smul, e, hjoin f₁ f₂ (hF₁ f₁ h₁).1 (hF₂ f₂ h₂).1, (hF₁ f₁ h₁).2, (hF₂ f₂ h₂).2]
  exact stateMat_mul_fix hM hS₁ hy (blockAverage_idem A B cls) hQ

/-- **The family of a join** (Lemma 15.24: the kernels are intersected, giving an independent column
matrix `K` of solutions): the node `A ++ B` is read at one member; its first half at the same member and its second
half at the member reached after the first half, through a state `y` of `A ++ B` with the block-group average as
fibre operator acting on chain composites as `𝔇₁ ⋆ 𝔇₂`. For candidates `c_j = f₁ ⋆ f₂` from families of the halves,
spanning all such chain composites, and coefficient vectors `K_k` that solve the compressed tests and span all their
solutions, the combinations `g_k = ∑ K_{kj} c_j` are right-linear, fixed by `𝔇`, and span `𝔇 RL`. -/
theorem node_family (hM : V.ActMul) (hA : V.ActAdj) (A B : List (Fin V.pieces)) {C : Type} [Fintype C]
    [DecidableEq C] (cls : Fin (A ++ B).length → C) (hcls : ∀ i j, cls i = cls j → (A ++ B).get i = (A ++ B).get j)
    (D : V.NMor [] (A ++ B)) (hD : D.ω = opCoords (A ++ B) (V.classAverageOp (A ++ B) cls))
    (y : V.NMor [] (A ++ B)) (hy : y.ω = opCoords (A ++ B) (blockAverageOp A B cls))
    (𝔇₁ : Matrix (R.Reg × WordIdx R.letterDim (A.map V.base)) (R.Reg × WordIdx R.letterDim (A.map V.base)) L.K)
    (𝔇₂ : Matrix (R.Reg × WordIdx R.letterDim (B.map V.base)) (R.Reg × WordIdx R.letterDim (B.map V.base)) L.K)
    (hjoin : ∀ X₁ X₂, R.RightLinVec laws X₁ → R.RightLinVec laws X₂ →
      V.stateMat (A ++ B) y * chainOn A B X₁ X₂ = chainOn A B (𝔇₁ * X₁) (𝔇₂ * X₂))
    (F₁ : Set (Matrix (R.Reg × WordIdx R.letterDim (A.map V.base)) (R.Reg × Unit) L.K))
    (F₂ : Set (Matrix (R.Reg × WordIdx R.letterDim (B.map V.base)) (R.Reg × Unit) L.K))
    (hF₁ : ∀ f ∈ F₁, R.RightLinVec laws f ∧ 𝔇₁ * f = f)
    (hF₂ : ∀ f ∈ F₂, R.RightLinVec laws f ∧ 𝔇₂ * f = f)
    (hF₁s : ∀ X, R.RightLinVec laws X → 𝔇₁ * X ∈ Submodule.span L.K F₁)
    (hF₂s : ∀ X, R.RightLinVec laws X → 𝔇₂ * X ∈ Submodule.span L.K F₂) {n : ℕ}
    (c : Fin n → Matrix (R.Reg × WordIdx R.letterDim ((A ++ B).map V.base)) (R.Reg × Unit) L.K)
    (hc : ∀ j, ∃ f₁ ∈ F₁, ∃ f₂ ∈ F₂, c j = chainOn A B f₁ f₂)
    (hcs : ∀ f₁ ∈ F₁, ∀ f₂ ∈ F₂, chainOn A B f₁ f₂ ∈ Submodule.span L.K (Set.range c))
    {m : ℕ} (K : Fin m → Fin n → L.K) (hKsol : ∀ k, V.NodeTests (A ++ B) cls c (K k))
    (hKspan : ∀ x, V.NodeTests (A ++ B) cls c x → x ∈ Submodule.span L.K (Set.range K)) :
    (∀ k, R.RightLinVec laws (∑ j, K k j • c j) ∧
      V.stateMat (A ++ B) D * ∑ j, K k j • c j = ∑ j, K k j • c j) ∧
    ∀ X, R.RightLinVec laws X →
      V.stateMat (A ++ B) D * X ∈ Submodule.span L.K (Set.range fun k => ∑ j, K k j • c j) := by
  have hcRL : ∀ j, R.RightLinVec laws (c j) := fun j => by
    obtain ⟨f₁, h₁, f₂, h₂, e⟩ := hc j
    rw [e]
    exact rightLinVec_chainOn A B (hF₁ f₁ h₁).1 (hF₂ f₂ h₂).1
  have h1 := node_unit_fix hM A B cls y hy 𝔇₁ 𝔇₂ hjoin F₁ F₂ hF₁ hF₂ c hc
  have hiff := fun x => nodeTests_iff hM hA (A ++ B) cls hcls D hD c x (h1 x)
  refine ⟨fun k => ⟨rightLinVec_sum _ _ _ fun j _ => hcRL j, (hiff (K k)).mp (hKsol k)⟩, fun X hX => ?_⟩
  set Y := V.stateMat (A ++ B) D * X
  have hYRL : R.RightLinVec laws Y := rightLinVec_stateMat_mul D hX
  have hQY : V.stateMat (A ++ B) y * Y = Y := by
    simp only [Y]
    rw [← Matrix.mul_assoc, ← stateMat_wordProd hM, (wordProd_corner_block A B cls hcls D hD y hy).2]
  have hYc : Y ∈ Submodule.span L.K (Set.range c) := by
    rw [← hQY]
    refine (Submodule.span_le.mpr ?_) (tensor_span_join A B y 𝔇₁ 𝔇₂ hjoin F₁ F₂ hF₁s hF₂s Y hYRL)
    rintro _ ⟨f₁, h₁, f₂, h₂, rfl⟩
    exact hcs f₁ h₁ f₂ h₂
  obtain ⟨x, hx⟩ := (Submodule.mem_span_range_iff_exists_fun L.K).mp hYc
  have hDY : V.stateMat (A ++ B) D * Y = Y := by
    simp only [Y]
    rw [← Matrix.mul_assoc, stateMat_corner_idem hM cls hcls D hD]
  have ht : V.NodeTests (A ++ B) cls c x := (hiff x).mpr (by rw [hx]; exact hDY)
  have hmem := Submodule.mem_map_of_mem (f := Fintype.linearCombination L.K c) (hKspan x ht)
  rw [Submodule.map_span, ← Set.range_comp, Fintype.linearCombination_apply] at hmem
  change Y ∈ _
  rw [← hx]
  convert hmem using 3
  funext k
  simp [Fintype.linearCombination_apply]

/-- **The family of all projected basis vectors** (Lemma 15.24: at a leaf of fixed dimension the matrix is
stored): at any word, the maps `𝔇 · extend δ_p` are right-linear, fixed by `𝔇`, and span
`𝔇 RL`. -/
theorem leaf_family (hM : V.ActMul) (U : List (Fin V.pieces)) {C : Type} [Fintype C] [DecidableEq C]
    (cls : Fin U.length → C) (hcls : ∀ i j, cls i = cls j → U.get i = U.get j) (D : V.NMor [] U)
    (hD : D.ω = opCoords U (V.classAverageOp U cls)) :
    (∀ p, R.RightLinVec laws (V.stateMat U D * RightLinVec.extend laws (wordPassage (R.refPassage laws) (U.map V.base))
        (Pi.single p 1)) ∧
      V.stateMat U D * (V.stateMat U D * RightLinVec.extend laws (wordPassage (R.refPassage laws) (U.map V.base))
        (Pi.single p 1)) =
      V.stateMat U D * RightLinVec.extend laws (wordPassage (R.refPassage laws) (U.map V.base)) (Pi.single p 1)) ∧
    ∀ X, R.RightLinVec laws X → V.stateMat U D * X ∈ Submodule.span L.K (Set.range fun p =>
      V.stateMat U D * RightLinVec.extend laws (wordPassage (R.refPassage laws) (U.map V.base)) (Pi.single p 1)) := by
  classical
  set P := wordPassage (R.refPassage laws) (U.map V.base)
  refine ⟨fun p => ⟨rightLinVec_stateMat_mul D (rightLin_extend laws P _), ?_⟩, fun X hX => ?_⟩
  · rw [← Matrix.mul_assoc, stateMat_corner_idem hM cls hcls D hD]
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
      { toFun := fun M => V.stateMat U D * M, map_add' := fun M N => Matrix.mul_add _ _ _,
        map_smul' := fun k M => Matrix.mul_smul _ _ _ }
    change T X ∈ _
    rw [hX', map_sum]
    refine Submodule.sum_mem _ fun p _ => ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)

/-- **The pairings of combinations** (Lemma 15.24: sandwiched with the stored child-basis inclusions on both sides):
`(∑_j a_j c_j)^* X (∑_l b_l c_l) = ∑_{j,l} conj(a_j) b_l (c_j^* X c_l)`. -/
theorem adj_sum_mul_sum {m k : Type} [Fintype m] [Fintype k] {n : ℕ} (c : Fin n → Matrix m k L.K)
    (X : Matrix m m L.K) (a b : Fin n → L.K) :
    R.adj (∑ j, a j • c j) * X * (∑ l, b l • c l) =
      ∑ j, ∑ l, (R.conj (a j) * b l) • (R.adj (c j) * X * c l) := by
  have hadj : R.adj (∑ j, a j • c j) = ∑ j, R.conj (a j) • R.adj (c j) := by
    ext p q
    simp [RecordDatum.adj, Matrix.sum_apply, map_sum]
  rw [hadj, Matrix.sum_mul, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

end VerificationData

end SymPlGH.Evaluation.Odd.Record
