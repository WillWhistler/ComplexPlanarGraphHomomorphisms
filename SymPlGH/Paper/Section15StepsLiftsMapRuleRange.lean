module

public import SymPlGH.Paper.Section15StepsLiftsMapRule
public import SymPlGH.Decision.Spaces.Pair.RangeIsometry
public import SymPlGH.Paper.Section15StepsStringPassagesProofHerm

@[expose] public section

attribute [local simp] Function.swap

/-!
# Section 15.11, Lemma 15.41 (Step 8): the map rule on the ranges of projections

The wires `T^c` of Lemma 15.39 are ranges of projections `Q` (the strings returning to a place) inside the strings
with lists adjoined, and the passages through them are passages on the range. The map rule (15.maprule) holds for
them as it does for whole wires: compressed by isometries onto the ranges, the passages are those of whole wires.

* `compPass J c`: the passage `c` compressed by the isometry `J` onto the range, `(J^* ⊗ 1) c (1 ⊗ J)`;
  `passageBlock_compPass`, `objectPassPair_compPass`.
* `map_rule_range`, `map_rule_unit_range`: (15.maprule) on the ranges, from the cup of the range `bentVec Q₁`
  passed by the pair `(c₁, c̄₁)` and the bent vector `t_f` passed up to `V`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {X T T' R R' T₁ T₂ R₁ R₂ : Type} [Fintype X] [DecidableEq X] [Fintype T] [DecidableEq T]
  [Fintype T'] [DecidableEq T'] [Fintype R] [DecidableEq R] [Fintype R'] [DecidableEq R']
  [Fintype T₁] [DecidableEq T₁] [Fintype T₂] [DecidableEq T₂] [Fintype R₁] [DecidableEq R₁]
  [Fintype R₂] [DecidableEq R₂]

/-- **A passage compressed to a subspace**: `(J^* ⊗ 1) c (1 ⊗ J)`, for `J : R → T`. -/
def compPass (J : Matrix T R ℂ) (c : Matrix (T × X) (X × T) ℂ) : Matrix (R × X) (X × R) ℂ :=
  (Jᴴ ⊗ₖ (1 : Matrix X X ℂ)) * c * ((1 : Matrix X X ℂ) ⊗ₖ J)

theorem passageBlock_compPass (J : Matrix T R ℂ) (c : Matrix (T × X) (X × T) ℂ) (a b : X) :
    passageBlock (compPass J c) a b = Jᴴ * passageBlock c a b * J := by
  ext r r'
  show compPass J c (r, a) (b, r') = (Jᴴ * passageBlock c a b * J) r r'
  simp only [compPass, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, one_mul]
  simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero]
  rfl

/-- **Compression and the passage through `𝒯₂ ⊗ 𝒯̄₁` interchange.** -/
theorem objectPassPair_compPass (J : Matrix T R ℂ) (J' : Matrix T' R' ℂ) (c : Matrix (T × X) (X × T) ℂ)
    (cb : Matrix (T' × X) (X × T') ℂ) :
    objectPassPair (compPass J c) (compPass J' cb) = compPass (J ⊗ₖ J') (objectPassPair c cb) := by
  rw [objectPassPair_eq, objectPassPair_eq]
  refine passage_ext fun a b => ?_
  rw [passageBlock_successiveCarrierPassage, passageBlock_compPass, passageBlock_successiveCarrierPassage,
    Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [passageBlock_compPass, passageBlock_compPass, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul]

/-- The bent vector of `J₂ f' J₁^*`, read by `J₂ ⊗ J̄₁`. -/
theorem kron_mulVec_bentVec (J₂ : Matrix T₂ R₂ ℂ) (J₁ : Matrix T₁ R₁ ℂ) (f : Matrix R₂ R₁ ℂ) :
    (J₂ ⊗ₖ J₁.map star) *ᵥ bentVec f = bentVec (J₂ * f * J₁ᴴ) := by
  funext ⟨t₂, t₁⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.map_apply,
    bentVec, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  first
  | exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  | (rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)

/-- The bent vector of `f`, read back by `(J₂ ⊗ J̄₁)^*`, is that of `J₂^* f J₁`. -/
theorem kron_adj_mulVec_bentVec (J₂ : Matrix T₂ R₂ ℂ) (J₁ : Matrix T₁ R₁ ℂ) (f : Matrix T₂ T₁ ℂ) :
    (J₂ ⊗ₖ J₁.map star)ᴴ *ᵥ bentVec f = bentVec (J₂ᴴ * f * J₁) := by
  funext ⟨r₂, r₁⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    Matrix.map_apply, bentVec, Matrix.mul_apply, star_mul', star_star, Finset.sum_mul]
  first
  | exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  | (rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)

/-- **Passing a vector, read through a compression** by an isometry `K`: if `Rm (x ⊗ K w) = K w ⊗ V x`, then the
compressed passage carries `x ⊗ w` to `w ⊗ V x`. -/
theorem passesVectorOn_compPass {W Z : Type} [Fintype W] [DecidableEq W] [Fintype Z] [DecidableEq Z]
    (K : Matrix W Z ℂ) (hK : Kᴴ * K = 1) {Rm : Matrix (W × X) (X × W) ℂ} {P V : Matrix X X ℂ} {w : Z → ℂ}
    (h : PassesVectorOn P Rm (K *ᵥ w) V) : PassesVectorOn P (compPass K Rm) w V := by
  rw [passesVectorOn_iff] at h ⊢
  rw [compPass, Matrix.mul_assoc, kron_colIn_right, Matrix.mul_assoc, h, kron_colOut, Matrix.mulVec_mulVec, hK,
    Matrix.one_mulVec]

theorem kron_mul_kron_assoc {A B C D E F G H I : Type} [Fintype B] [Fintype D] [Fintype E] [Fintype F]
    (P₁ : Matrix A B ℂ) (P₂ : Matrix C D ℂ) (P₃ : Matrix B E ℂ) (P₄ : Matrix D F ℂ) (Z : Matrix (E × F) G ℂ) :
    (P₁ ⊗ₖ P₂) * ((P₃ ⊗ₖ P₄) * Z) = ((P₁ * P₃) ⊗ₖ (P₂ * P₄)) * Z := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul]

theorem passesVector_iff_on {W : Type} [Fintype W] (Rm : Matrix (W × X) (X × W) ℂ) (v : W → ℂ) (U : Matrix X X ℂ) :
    PassesVector Rm v U ↔ PassesVectorOn 1 Rm v U := by
  constructor
  · intro h w x' x
    rw [← h w x' x]
    simp [Matrix.one_apply]
  · intro h w x' x
    rw [← h w x' x]
    simp [Matrix.one_apply]

theorem wireCup_eq_bentVec : (wire_cup : R × R → ℂ) = bentVec (1 : Matrix R R ℂ) := by
  funext p
  simp [wire_cup, bentVec, Matrix.one_apply]

theorem map_star_isometry {J : Matrix T R ℂ} (hJ : Jᴴ * J = 1) : (J.map star)ᴴ * J.map star = 1 := by
  have e : (J.map star)ᴴ * J.map star = (Jᴴ * J).map star := by
    ext i j
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [e, hJ]
  ext i j
  simp [Matrix.one_apply]

theorem kron_isometry {J : Matrix T R ℂ} {J' : Matrix T' R' ℂ} (hJ : Jᴴ * J = 1) (hJ' : J'ᴴ * J' = 1) :
    (J ⊗ₖ J')ᴴ * (J ⊗ₖ J') = 1 := by
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hJ, hJ', Matrix.one_kronecker_one]

/-- **The map rule (15.maprule) on the ranges of projections**: for passages `c₁`, `c₂` of an object through the
ranges of `Q₁`, `Q₂` (supported there), a passage `c̄₁` through the dual of the first with which `c₁` passes the cup
`bentVec Q₁` of the range, and a map `f` between the ranges whose bent vector the object passes up to `V` on the
range of `P`: `c₂ (1 ⊗ f) (P ⊗ 1) = (f ⊗ 1) c₁ (V ⊗ 1)`. -/
theorem map_rule_range (c₁ cb₁ : Matrix (T₁ × X) (X × T₁) ℂ) (c₂ : Matrix (T₂ × X) (X × T₂) ℂ)
    {Q₁ : Matrix T₁ T₁ ℂ} {Q₂ : Matrix T₂ T₂ ℂ} (hQ₁ : Q₁ᴴ = Q₁) (hQ₁' : Q₁ * Q₁ = Q₁) (hQ₂ : Q₂ᴴ = Q₂)
    (hQ₂' : Q₂ * Q₂ = Q₂) (hc₁ : c₁ * ((1 : Matrix X X ℂ) ⊗ₖ Q₁) = c₁)
    (hc₂ : (Q₂ ⊗ₖ (1 : Matrix X X ℂ)) * c₂ = c₂)
    (hcup : PassesVector (objectPassPair c₁ cb₁) (bentVec Q₁) 1) (f : Matrix T₂ T₁ ℂ) (hf₁ : f * Q₁ = f)
    (hf₂ : Q₂ * f = f) (P : Matrix X X ℂ) {V : Matrix X X ℂ}
    (hf : PassesVectorOn P (objectPassPair c₂ cb₁) (bentVec f) V) :
    c₂ * ((1 : Matrix X X ℂ) ⊗ₖ f) * (P ⊗ₖ (1 : Matrix T₁ T₁ ℂ)) =
      (f ⊗ₖ (1 : Matrix X X ℂ)) * c₁ * (V ⊗ₖ (1 : Matrix T₁ T₁ ℂ)) := by
  obtain ⟨hJ₁, hJJ₁⟩ := SymPlGH.Decision.Spaces.Pair.isoMat_spec hQ₁ hQ₁'
  obtain ⟨hJ₂, hJJ₂⟩ := SymPlGH.Decision.Spaces.Pair.isoMat_spec hQ₂ hQ₂'
  set J₁ := SymPlGH.Decision.Spaces.Pair.isoMat Q₁
  set J₂ := SymPlGH.Decision.Spaces.Pair.isoMat Q₂
  have hJ₁' := map_star_isometry hJ₁
  have hcup' : PassesVector (objectPassPair (compPass J₁ c₁) (compPass (J₁.map star) cb₁)) wire_cup 1 := by
    rw [objectPassPair_compPass, passesVector_iff_on]
    refine passesVectorOn_compPass _ (kron_isometry hJ₁ hJ₁') ?_
    rw [wireCup_eq_bentVec, kron_mulVec_bentVec, Matrix.mul_one, hJJ₁, ← passesVector_iff_on]
    exact hcup
  have hf' : PassesVectorOn P (objectPassPair (compPass J₂ c₂) (compPass (J₁.map star) cb₁))
      (bentVec (J₂ᴴ * f * J₁)) V := by
    rw [objectPassPair_compPass]
    refine passesVectorOn_compPass _ (kron_isometry hJ₂ hJ₁') ?_
    rw [kron_mulVec_bentVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hJJ₂, Matrix.mul_assoc, hJJ₁, Matrix.mul_assoc, hf₁, hf₂]
    exact hf
  have rule := map_rule (compPass J₁ c₁) (compPass (J₁.map star) cb₁) (compPass J₂ c₂) hcup' (J₂ᴴ * f * J₁) P hf'
  have key := congrArg (fun A => (J₂ ⊗ₖ (1 : Matrix X X ℂ)) * A * ((1 : Matrix X X ℂ) ⊗ₖ J₁ᴴ)) rule
  simp only [compPass, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one] at key
  have hL : J₂ * (J₂ᴴ * (f * (J₁ * J₁ᴴ))) = f := by
    rw [hJJ₁, hf₁, ← Matrix.mul_assoc, hJJ₂, hf₂]
  have hR : J₂ * (J₂ᴴ * (f * J₁)) * J₁ᴴ = f := by
    simp only [Matrix.mul_assoc]
    rw [hJJ₁, hf₁, ← Matrix.mul_assoc, hJJ₂, hf₂]
  rw [hL, ← Matrix.mul_assoc (J₂ ⊗ₖ (1 : Matrix X X ℂ)), ← Matrix.mul_kronecker_mul, Matrix.one_mul, hJJ₂, ← Matrix.mul_assoc (Q₂ ⊗ₖ (1 : Matrix X X ℂ)) c₂, hc₂,
    ← Matrix.mul_assoc (J₂ ⊗ₖ (1 : Matrix X X ℂ)), ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    ← Matrix.mul_assoc _ (J₁ᴴ ⊗ₖ (1 : Matrix X X ℂ)), ← Matrix.mul_kronecker_mul, Matrix.one_mul, hR, hJJ₁] at key
  have eL : c₂ * ((1 : Matrix X X ℂ) ⊗ₖ f) * (P ⊗ₖ (1 : Matrix T₁ T₁ ℂ)) = c₂ * (P ⊗ₖ f) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have eV : V ⊗ₖ Q₁ = ((1 : Matrix X X ℂ) ⊗ₖ Q₁) * (V ⊗ₖ (1 : Matrix T₁ T₁ ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  rw [eL, key, eV, ← Matrix.mul_assoc c₁, hc₁, Matrix.mul_assoc]

/-- A sum of the matrices `X_i^* X_i` vanishes only if every `X_i` does. -/
theorem eq_zero_of_sum_conjTranspose_mul_self {ι m n : Type} [Fintype m] [Fintype n] (s : Finset ι)
    (Xs : ι → Matrix m n ℂ) (h : ∑ i ∈ s, (Xs i)ᴴ * Xs i = 0) : ∀ i ∈ s, Xs i = 0 := by
  have nonneg : ∀ i, 0 ≤ ((Xs i)ᴴ * Xs i).trace := by
    intro i
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => star_mul_self_nonneg _
  have ht : ∑ i ∈ s, ((Xs i)ᴴ * Xs i).trace = 0 := by rw [← Matrix.trace_sum, h, Matrix.trace_zero]
  intro i hi
  have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => nonneg j).1 ht i hi
  exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.1 this

/-- **The entries of a passage on a range along a row are orthogonal**: `B_{k b} B_{k a} = δ_{ab} B_{k b}`. -/
theorem PassageOnRange.rowProduct {D : Type} [Fintype D] [DecidableEq D] {Q : Matrix T T ℂ}
    {c : Matrix (T × D) (D × T) ℂ} (h : PassageOnRange Q c) (k a b : D) :
    passageBlock c k b * passageBlock c k a = if a = b then passageBlock c k b else 0 := by
  have herm := fun x y => h.block_herm x y
  obtain ⟨-, -, h3, h4, h5, -⟩ := h
  have idem : ∀ y, passageBlock c k y * passageBlock c k y = passageBlock c k y := fun y => by
    rw [h4 y k k, if_pos rfl]
  by_cases hab : a = b
  · subst hab; rw [if_pos rfl, idem]
  rw [if_neg hab]
  -- `A_b = A_b Q = Σ_y A_b A_y`, so the terms with `y ≠ b` sum to zero
  have hsum : ∑ y ∈ Finset.univ.erase b, passageBlock c k b * passageBlock c k y = 0 := by
    have e : passageBlock c k b = ∑ y, passageBlock c k b * passageBlock c k y := by
      rw [← Matrix.mul_sum, h5 k, (h3 k b).1]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b), idem] at e
    have := congrArg (fun A => A - passageBlock c k b) e
    simp only [sub_self, add_sub_cancel_left] at this
    exact this.symm
  have hsum2 : ∑ y ∈ Finset.univ.erase b,
      (passageBlock c k y * passageBlock c k b)ᴴ * (passageBlock c k y * passageBlock c k b) = 0 := by
    have e : ∀ y, (passageBlock c k y * passageBlock c k b)ᴴ * (passageBlock c k y * passageBlock c k b) =
        passageBlock c k b * passageBlock c k y * passageBlock c k b := by
      intro y
      rw [Matrix.conjTranspose_mul, herm, herm, Matrix.mul_assoc, ← Matrix.mul_assoc (passageBlock c k y),
        idem, Matrix.mul_assoc]
    simp only [e]
    rw [← Finset.sum_mul, hsum, Matrix.zero_mul]
  have z := eq_zero_of_sum_conjTranspose_mul_self _ _ hsum2 a (Finset.mem_erase.2 ⟨hab, Finset.mem_univ a⟩)
  have := congrArg Matrix.conjTranspose z
  rw [Matrix.conjTranspose_mul, herm, herm, Matrix.conjTranspose_zero] at this
  exact this

/-- **The cup of the range is passed by a passage on the range and its mate**: for a passage `c` of a label
wire on the range of `Q`, the cup `bentVec Q = ∑ᵢ tᵢ ⊗ t̄ᵢ` of the range is transparent for `c` followed by its
mate. -/
theorem transparent_cup_onRange {D : Type} [Fintype D] [DecidableEq D] {Q : Matrix T T ℂ}
    {c : Matrix (T × D) (D × T) ℂ} (h : PassageOnRange Q c) :
    Transparent (successiveCarrierPassage c (SymPlGH.Paper.StepsDualYB.mate c)) (bentVec Q) := by
  have hm := SymPlGH.Paper.StepsDualYB.passageBlock_mate_of_hermitian c (fun a x => h.block_herm a x)
  have hrow := h.rowProduct
  obtain ⟨-, -, h3, -, -, h6⟩ := h
  intro a b
  rw [passageBlock_successiveCarrierPassage, Matrix.sum_mulVec]
  have key : ∀ k, (passageBlock c k b ⊗ₖ passageBlock (SymPlGH.Paper.StepsDualYB.mate c) a k) *ᵥ bentVec Q =
      bentVec (passageBlock c k b * Q * passageBlock c k a) := by
    intro k
    rw [hm]
    funext ⟨x, y⟩
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.transpose_apply,
      bentVec, Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
  rw [Finset.sum_congr rfl fun k _ => key k]
  simp only [(h3 _ _).1, hrow]
  by_cases hab : a = b
  · subst hab
    simp only [if_true]
    rw [← h6 a]
    funext p
    simp [bentVec, Finset.sum_apply, Matrix.sum_apply]
  · simp only [hab, if_false]
    funext p
    simp [bentVec]

/-! ### Strings passing the cup of a range -/

/-- **The pair `(c, c̄)` carries the cup of the range of `Q` across**, read on the entries. -/
def CupRelOn {D : Type} [Fintype D] [DecidableEq D] (Q : Matrix T T ℂ) (c cb : Matrix (T × D) (D × T) ℂ) : Prop :=
  ∀ a b, ∑ h, passageBlock c h b * Q * (passageBlock cb a h)ᵀ = if a = b then Q else 0

theorem passesVector_bentVec_of_cupRelOn {D : Type} [Fintype D] [DecidableEq D] {Q : Matrix T T ℂ}
    {c cb : Matrix (T × D) (D × T) ℂ} (h : CupRelOn Q c cb) : PassesVector (objectPassPair c cb) (bentVec Q) 1 := by
  intro w x' x
  have e := congrFun (congrFun (h x' x) w.1) w.2
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply, passageBlock, Matrix.of_apply] at e
  simp only [objectPassPair, bentVec, Matrix.of_apply, Fintype.sum_prod_type, Finset.sum_mul]
  refine ((Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm).trans
    ((Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => ?_)).trans (e.trans ?_))
  · rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · by_cases hx : x' = x <;> simp [hx, Matrix.one_apply]

theorem cupRelOn_cable {U V : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] {Q : Matrix T T ℂ}
    {c₁ cb₁ : Matrix (T × U) (U × T) ℂ} {c₂ cb₂ : Matrix (T × V) (V × T) ℂ}
    (h₁ : CupRelOn Q c₁ cb₁) (h₂ : CupRelOn Q c₂ cb₂) :
    CupRelOn Q (successiveCablePassage c₁ c₂) (successiveCablePassage cb₁ cb₂) := by
  rintro ⟨u', s'⟩ ⟨u₀, s₀⟩
  simp only [Fintype.sum_prod_type, passageBlock_successiveCablePassage, Matrix.transpose_mul]
  have e : ∀ u₁, ∑ s₁, passageBlock c₁ u₁ u₀ * passageBlock c₂ s₁ s₀ * Q *
      ((passageBlock cb₂ s' s₁)ᵀ * (passageBlock cb₁ u' u₁)ᵀ) =
      passageBlock c₁ u₁ u₀ * (∑ s₁, passageBlock c₂ s₁ s₀ * Q * (passageBlock cb₂ s' s₁)ᵀ) *
        (passageBlock cb₁ u' u₁)ᵀ := by
    intro u₁
    rw [Matrix.mul_sum, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun s₁ _ => by simp only [Matrix.mul_assoc]
  simp only [e, h₂ s' s₀]
  by_cases hs : s' = s₀
  · simp only [hs, if_true, h₁ u' u₀, Prod.mk.injEq, and_true]
  · simp [hs]

theorem cupRelOn_letter {D : Type} [Fintype D] [DecidableEq D] {Q : Matrix T T ℂ} {c : Matrix (T × D) (D × T) ℂ}
    (h : PassageOnRange Q c) : CupRelOn Q c (SymPlGH.Paper.StepsDualYB.mate c) := by
  have hm := SymPlGH.Paper.StepsDualYB.passageBlock_mate_of_hermitian c (fun a x => h.block_herm a x)
  have hrow := h.rowProduct
  obtain ⟨-, -, h3, -, -, h6⟩ := h
  intro a b
  simp only [hm, Matrix.transpose_transpose, (h3 _ _).1, hrow]
  by_cases hab : a = b
  · subst hab; simp only [if_true]; exact h6 a
  · simp [hab]

section Strings

open SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Fine SymPlGH.TwoSorted

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S' T' : Finset (Fin q)}
  {Xp : SupportFinePalette Hc S' T'}
  {CR : MaskedHadamardClassNumbering Hc S'} {CL : MaskedHadamardClassNumbering Hcᵀ T'}
  {d : FineCodeData Xp CR CL} {Tw : Type} [Fintype Tw] [DecidableEq Tw]

/-- **A string passes the cup of the range letter by letter**: for passages `c b` of the fine classes on the range
of `Q`, the pair of passages of a string through the range and through its dual (by the mates) carries the cup
of the range across. -/
theorem string_cupRelOn {Q : Matrix Tw Tw ℂ} {c : ∀ b : Bool, Matrix (Tw × fineWire d b) (fineWire d b × Tw) ℂ}
    (hc : ∀ b, PassageOnRange Q (c b)) :
    ∀ L : List FineLetter, CupRelOn Q (stringPass d c L)
      (stringPass d (fun b => SymPlGH.Paper.StepsDualYB.mate (c b)) L)
  | [] => by
      intro a b
      obtain rfl : a = b := Subsingleton.elim _ _
      rw [if_pos rfl, Fintype.sum_unique, FinePassedWire.stringPass_nil_block, FinePassedWire.stringPass_nil_block, Matrix.transpose_one,
        Matrix.one_mul, Matrix.mul_one]
  | l :: L => by
      show CupRelOn Q (successiveCablePassage (letterPass d c l) (stringPass d c L))
        (successiveCablePassage (letterPass d (fun b => SymPlGH.Paper.StepsDualYB.mate (c b)) l)
          (stringPass d (fun b => SymPlGH.Paper.StepsDualYB.mate (c b)) L))
      have h1 : letterPass d c l = c l.1 := by
        unfold letterPass
        split_ifs
        · exact letterPassDual_eq_self fun a x => (hc l.1).block_herm a x
        · rfl
      have h2 : letterPass d (fun b => SymPlGH.Paper.StepsDualYB.mate (c b)) l =
          SymPlGH.Paper.StepsDualYB.mate (c l.1) := by
        unfold letterPass
        split_ifs
        · exact letterPassDual_eq_self (mate_blocks_hermitian fun a x => (hc l.1).block_herm a x)
        · rfl
      rw [h1, h2]
      exact cupRelOn_cable (cupRelOn_letter (hc l.1)) (string_cupRelOn hc L)

/-- The entries of the passage of a nonempty string through the range of `Q` are supported on the range. -/
theorem string_blocks_support {Q : Matrix Tw Tw ℂ} {c : ∀ b : Bool, Matrix (Tw × fineWire d b) (fineWire d b × Tw) ℂ}
    (hc : ∀ b, PassageOnRange Q (c b)) :
    ∀ (l : FineLetter) (L : List FineLetter) (a b : stringWire d (l :: L)),
      Q * passageBlock (stringPass d c (l :: L)) a b = passageBlock (stringPass d c (l :: L)) a b ∧
        passageBlock (stringPass d c (l :: L)) a b * Q = passageBlock (stringPass d c (l :: L)) a b := by
  intro l L
  have h1 : letterPass d c l = c l.1 := by
    unfold letterPass
    split_ifs
    · exact letterPassDual_eq_self fun a x => (hc l.1).block_herm a x
    · rfl
  rintro ⟨u, s⟩ ⟨u', s'⟩
  have e : passageBlock (stringPass d c (l :: L)) (u, s) (u', s') =
      passageBlock (c l.1) u u' * passageBlock (stringPass d c L) s s' := by
    show passageBlock (successiveCablePassage (letterPass d c l) (stringPass d c L)) (u, s) (u', s') = _
    rw [passageBlock_successiveCablePassage, h1]
  rw [e]
  obtain ⟨-, -, h3, -, -, -⟩ := hc l.1
  refine ⟨by rw [← Matrix.mul_assoc, (h3 u u').2], ?_⟩
  cases L with
  | nil =>
      rw [FinePassedWire.stringPass_nil_block, Matrix.mul_one, (h3 u u').1]
  | cons l' L' =>
      rw [Matrix.mul_assoc, (string_blocks_support hc l' L' s s').2]

theorem kron_mul_of_blocks_left {D : Type} [Fintype D] [DecidableEq D] {Q : Matrix Tw Tw ℂ}
    {c : Matrix (Tw × D) (D × Tw) ℂ} (h : ∀ a b, Q * passageBlock c a b = passageBlock c a b) :
    (Q ⊗ₖ (1 : Matrix D D ℂ)) * c = c := by
  ext ⟨t, a⟩ ⟨b, t'⟩
  have e := congrFun (congrFun (h a b) t) t'
  simp only [Matrix.mul_apply, passageBlock, Matrix.of_apply] at e
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true, ite_mul, zero_mul]
  exact e

theorem mul_kron_of_blocks_right {D : Type} [Fintype D] [DecidableEq D] {Q : Matrix Tw Tw ℂ}
    {c : Matrix (Tw × D) (D × Tw) ℂ} (h : ∀ a b, passageBlock c a b * Q = passageBlock c a b) :
    c * ((1 : Matrix D D ℂ) ⊗ₖ Q) = c := by
  ext ⟨t, a⟩ ⟨b, t'⟩
  have e := congrFun (congrFun (h a b) t) t'
  simp only [Matrix.mul_apply, passageBlock, Matrix.of_apply] at e
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true, mul_ite, mul_zero]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ,
    if_true]
  exact e

variable {Tw₁ Tw₂ : Type} [Fintype Tw₁] [DecidableEq Tw₁] [Fintype Tw₂] [DecidableEq Tw₂]

/-- **The map rule (15.maprule) for strings of fine classes through the ranges of projections**: for passages of
the fine classes on the ranges of `Q₁`, `Q₂` (as the wires `T^c` of Lemma 15.39 are passed), a nonempty string,
a map `f` between the ranges, and the passage of the string through `𝒯₂ ⊗ 𝒯̄₁` passing the bent vector `t_f` up
to `V` on the range of `P` ((15.neutral)): `c_X^{(2)} (1 ⊗ f) (P ⊗ 1) = (f ⊗ 1) c_X^{(1)} (V ⊗ 1)`. -/
theorem string_map_rule_range {Q₁ : Matrix Tw₁ Tw₁ ℂ} {Q₂ : Matrix Tw₂ Tw₂ ℂ} (hQ₁ : Q₁ᴴ = Q₁)
    (hQ₁' : Q₁ * Q₁ = Q₁) (hQ₂ : Q₂ᴴ = Q₂) (hQ₂' : Q₂ * Q₂ = Q₂)
    {c₁ : ∀ b : Bool, Matrix (Tw₁ × fineWire d b) (fineWire d b × Tw₁) ℂ}
    {c₂ : ∀ b : Bool, Matrix (Tw₂ × fineWire d b) (fineWire d b × Tw₂) ℂ}
    (hc₁ : ∀ b, PassageOnRange Q₁ (c₁ b)) (hc₂ : ∀ b, PassageOnRange Q₂ (c₂ b)) (l : FineLetter)
    (L : List FineLetter) (f : Matrix Tw₂ Tw₁ ℂ) (hf₁ : f * Q₁ = f) (hf₂ : Q₂ * f = f)
    (P V : Matrix (stringWire d (l :: L)) (stringWire d (l :: L)) ℂ)
    (hneutral : PassesVectorOn P (objectPassPair (stringPass d c₂ (l :: L))
      (stringPass d (fun b => SymPlGH.Paper.StepsDualYB.mate (c₁ b)) (l :: L))) (bentVec f) V) :
    stringPass d c₂ (l :: L) * ((1 : Matrix (stringWire d (l :: L)) (stringWire d (l :: L)) ℂ) ⊗ₖ f) *
        (P ⊗ₖ (1 : Matrix Tw₁ Tw₁ ℂ)) =
      (f ⊗ₖ (1 : Matrix (stringWire d (l :: L)) (stringWire d (l :: L)) ℂ)) * stringPass d c₁ (l :: L) *
        (V ⊗ₖ (1 : Matrix Tw₁ Tw₁ ℂ)) :=
  map_rule_range _ _ _ hQ₁ hQ₁' hQ₂ hQ₂'
    (mul_kron_of_blocks_right fun a b => (string_blocks_support hc₁ l L a b).2)
    (kron_mul_of_blocks_left fun a b => (string_blocks_support hc₂ l L a b).1)
    (passesVector_bentVec_of_cupRelOn (string_cupRelOn hc₁ (l :: L))) f hf₁ hf₂ P hneutral

end Strings

end SymPlGH.Paper.Section15Steps
