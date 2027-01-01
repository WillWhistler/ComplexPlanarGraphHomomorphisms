module

public import SymPlGH.Paper.Section14RecordPlusEntryPartialSums

/-!
# Plain maps in the lifted calculus (Lemma 14.37)

A **plain** map `d : Y → V` between two passages is a fixed matrix intertwining them,
`(d ⊗ I) c_Y = c_V (I ⊗ d)`; its completion read at the unit is `I ⊗ d` (`conjugate_of_plain`). In the composition
rule a plain map on the output or on the input of a partially summed map acts on its reading at the unit by
multiplication (`atUnit_compNode_plain_left`, `atUnit_compNode_plain_right`). In the tensor rule at two lifts a right
arm read at the unit as `I ⊗ d'` leaves the left arm in place (`tensorConjAt_right_plain`), and a left arm read at the
unit as `I ⊗ d`, with `d` plain at both lifts of its input word, is the identity arm on the output word followed by `d`
on the input (`tensorConjAt_left_plain`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open Matrix SymPlGH.Evaluation.Odd.Record
open scoped BigOperators Kronecker

variable {𝕜 : Type} [CommRing 𝕜] {Λ : Type} [Fintype Λ] [DecidableEq Λ]
variable {Y V W Y' V' : Type} [Fintype Y] [DecidableEq Y] [Fintype V] [DecidableEq V]
  [Fintype W] [DecidableEq W] [Fintype Y'] [DecidableEq Y'] [Fintype V'] [DecidableEq V']

/-- Four finite sums with the first and the last exchanged. -/
theorem sum_four_swap_ends {α β γ δ M : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [AddCommMonoid M]
    (f : α → β → γ → δ → M) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ d, ∑ b, ∑ c, ∑ a, f a b c d := by
  conv_lhs => enter [2, a, 2, b]; rw [Finset.sum_comm]
  conv_lhs => enter [2, a]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  conv_lhs => enter [2, d]; rw [Finset.sum_comm]
  conv_lhs => enter [2, d, 2, b]; rw [Finset.sum_comm]

/-- Four finite sums with the last brought to the front. -/
theorem sum_four_rot {α β γ δ M : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [AddCommMonoid M]
    (f : α → β → γ → δ → M) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ d, ∑ a, ∑ b, ∑ c, f a b c d := by
  conv_lhs => enter [2, a, 2, b]; rw [Finset.sum_comm]
  conv_lhs => enter [2, a]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

/-- **A plain map between two passages**: `(d ⊗ I) c_Y = c_V (I ⊗ d)`. -/
def Plain (PY : RefPassage Λ Y 𝕜) (PV : RefPassage Λ V 𝕜) (d : Matrix V Y 𝕜) : Prop :=
  (d ⊗ₖ (1 : Matrix Λ Λ 𝕜)) * PY.c = PV.c * ((1 : Matrix Λ Λ 𝕜) ⊗ₖ d)

/-- The inverse square of a plain map: `c_V⁻¹ (d ⊗ I) = (I ⊗ d) c_Y⁻¹`. -/
theorem Plain.cinv {PY : RefPassage Λ Y 𝕜} {PV : RefPassage Λ V 𝕜} {d : Matrix V Y 𝕜} (h : Plain PY PV d) :
    PV.cinv * (d ⊗ₖ (1 : Matrix Λ Λ 𝕜)) = ((1 : Matrix Λ Λ 𝕜) ⊗ₖ d) * PY.cinv := by
  have e := congrArg (fun M => PV.cinv * M * PY.cinv) h
  simp only [Matrix.mul_assoc, PY.c_cinv, Matrix.mul_one] at e
  rw [e, ← Matrix.mul_assoc, PV.cinv_c, Matrix.one_mul]

/-- **The completion of a plain map read at the unit is `I ⊗ d`.** -/
theorem conjugate_of_plain {PY : RefPassage Λ Y 𝕜} {PV : RefPassage Λ V 𝕜} {d : Matrix V Y 𝕜} (h : Plain PY PV d) :
    SymPlGH.Evaluation.Odd.Record.conjugate PY PV d = (1 : Matrix Λ Λ 𝕜) ⊗ₖ d := by
  unfold SymPlGH.Evaluation.Odd.Record.conjugate
  unfold Plain at h
  rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, PV.cinv_c, Matrix.one_mul]

theorem atUnit_completion_of_plain (A : RegAlgebra Λ 𝕜) {PY : RefPassage Λ Y 𝕜} {PV : RefPassage Λ V 𝕜}
    {d : Matrix V Y 𝕜} (h : Plain PY PV d) :
    atUnit A (completion A PY PV d) = (1 : Matrix Λ Λ 𝕜) ⊗ₖ d := by
  rw [completion_eq_leftExtend, atUnit_leftExtend, conjugate_of_plain h]

/-- The identity is plain between a passage and itself. -/
theorem plain_one (PY : RefPassage Λ Y 𝕜) : Plain PY PY (1 : Matrix Y Y 𝕜) := by
  unfold Plain
  rw [one_kronecker_one, one_kronecker_one, Matrix.one_mul, Matrix.mul_one]

/-- Plain maps compose. -/
theorem Plain.mul {PY : RefPassage Λ Y 𝕜} {PV : RefPassage Λ V 𝕜} {PW : RefPassage Λ W 𝕜} {d : Matrix V Y 𝕜}
    {d' : Matrix W V 𝕜} (h' : Plain PV PW d') (h : Plain PY PV d) : Plain PY PW (d' * d) := by
  unfold Plain at *
  rw [← Matrix.mul_one (1 : Matrix Λ Λ 𝕜), Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_assoc, h,
    ← Matrix.mul_assoc, h', Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one]

/-- **A plain map on the output of a partially summed map** multiplies its reading at the unit on the left. -/
theorem atUnit_compNode_plain_left (A : RegAlgebra Λ 𝕜) {PV : RefPassage Λ V 𝕜} {PW : RefPassage Λ W 𝕜}
    {d : Matrix W V 𝕜} (h : Plain PV PW d) (X : Matrix (Λ × V) ((Λ × Λ) × Y) 𝕜) :
    atUnit A (compNode A (completion A PV PW d) X) = ((1 : Matrix Λ Λ 𝕜) ⊗ₖ d) * atUnit A X := by
  rw [atUnit_compNode, atUnit_completion_of_plain A h]

/-- **A plain map on the input of a partially summed map** multiplies its reading at the unit on the right. -/
theorem atUnit_compNode_plain_right (A : RegAlgebra Λ 𝕜) {PY : RefPassage Λ Y 𝕜} {PV : RefPassage Λ V 𝕜}
    {d : Matrix V Y 𝕜} (h : Plain PY PV d) (Z : Matrix (Λ × W) ((Λ × Λ) × V) 𝕜) :
    atUnit A (compNode A Z (completion A PY PV d)) = atUnit A Z * ((1 : Matrix Λ Λ 𝕜) ⊗ₖ d) := by
  rw [atUnit_compNode, atUnit_completion_of_plain A h]

/-- **A right arm read at the unit as `I ⊗ d'`** leaves the left arm read at the unit, carried forward and back by
the two passages of the left word. -/
theorem tensorConjAt_right_plain (A : RegAlgebra Λ 𝕜) (PF PB : RefPassage Λ Y 𝕜) (Z : Matrix (Λ × V) ((Λ × Λ) × Y) 𝕜)
    {X : Matrix (Λ × V') ((Λ × Λ) × Y') 𝕜} {d' : Matrix V' Y' 𝕜}
    (hX : atUnit A X = (1 : Matrix Λ Λ 𝕜) ⊗ₖ d') (p : Λ × (V × V')) (q : Λ × (Y × Y')) :
    tensorConjAt A PF PB Z X p q = (atUnit A Z * PB.cinv * PF.c) (p.1, p.2.1) (q.1, q.2.1) * d' p.2.2 q.2.2 := by
  simp only [tensorConjAt, Matrix.of_apply, hX, kroneckerMap_apply, Matrix.one_apply]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_eq_single s]
  · simp only [ite_true, one_mul]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · intro s₂ _ hs
    have hs' : s ≠ s₂ := fun e => hs e.symm
    simp [hs']
  · simp

/-- With one passage both ways a right arm read at the unit as `I ⊗ d'` gives the tensor product with `d'`. -/
theorem tensorConjAt_self_right_plain (A : RegAlgebra Λ 𝕜) (P : RefPassage Λ Y 𝕜) (Z : Matrix (Λ × V) ((Λ × Λ) × Y) 𝕜)
    {X : Matrix (Λ × V') ((Λ × Λ) × Y') 𝕜} {d' : Matrix V' Y' 𝕜}
    (hX : atUnit A X = (1 : Matrix Λ Λ 𝕜) ⊗ₖ d') (p : Λ × (V × V')) (q : Λ × (Y × Y')) :
    tensorConjAt A P P Z X p q = atUnit A Z (p.1, p.2.1) (q.1, q.2.1) * d' p.2.2 q.2.2 := by
  rw [tensorConjAt_right_plain A P P Z hX, Matrix.mul_assoc, P.cinv_c, Matrix.mul_one]

/-- **A left arm read at the unit as `I ⊗ d`**, with `d` plain from the passages of the left input word at both of
its lifts to passages `PF'`, `PB'` of its output word, is the identity left arm on the output word, at these
passages, followed by `d` on the input. -/
theorem tensorConjAt_left_plain (A : RegAlgebra Λ 𝕜) {PF PB : RefPassage Λ Y 𝕜} {PF' PB' : RefPassage Λ V 𝕜}
    {d : Matrix V Y 𝕜} (hF : Plain PF PF' d) (hB : Plain PB PB' d) {Z : Matrix (Λ × V) ((Λ × Λ) × Y) 𝕜}
    {Z₁ : Matrix (Λ × V) ((Λ × Λ) × V) 𝕜} (hZ : atUnit A Z = (1 : Matrix Λ Λ 𝕜) ⊗ₖ d) (hZ₁ : atUnit A Z₁ = 1)
    (X : Matrix (Λ × V') ((Λ × Λ) × Y') 𝕜) :
    tensorConjAt A PF PB Z X =
      tensorConjAt A PF' PB' Z₁ X * ((1 : Matrix Λ Λ 𝕜) ⊗ₖ (d ⊗ₖ (1 : Matrix Y' Y' 𝕜))) := by
  have hB' := hB.cinv
  have hF' : ((d ⊗ₖ (1 : Matrix Λ Λ 𝕜)) * PF.c) = PF'.c * ((1 : Matrix Λ Λ 𝕜) ⊗ₖ d) := hF
  ext p q
  have hFe : ∀ (v₁ : V) (s : Λ), ∑ y₁ : Y, d v₁ y₁ * PF.c (y₁, s) (q.1, q.2.1) =
      ∑ y : V, PF'.c (v₁, s) (q.1, y) * d y q.2.1 := by
    intro v₁ s
    have e := congrFun (congrFun hF' (v₁, s)) (q.1, q.2.1)
    simp only [Matrix.mul_apply, kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, ite_mul, one_mul,
      zero_mul, mul_ite, mul_one, mul_zero] at e
    simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at e
    have r : (∑ x : Λ, ∑ x₁ : V, if x = q.1 then PF'.c (v₁, s) (x, x₁) * d x₁ q.2.1 else 0) =
        ∑ y, PF'.c (v₁, s) (q.1, y) * d y q.2.1 := by
      rw [Finset.sum_comm]
      simp
    rw [r] at e
    exact e
  have he1 : ∀ (y₁ : Y) (s₂ : Λ), (PB'.cinv * (d ⊗ₖ (1 : Matrix Λ Λ 𝕜))) (p.1, p.2.1) (y₁, s₂) =
      ∑ v, PB'.cinv (p.1, p.2.1) (v, s₂) * d v y₁ := by
    intro y₁ s₂
    simp only [Matrix.mul_apply, kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have lhs : tensorConjAt A PF PB Z X p q = ∑ v : V, ∑ s : Λ, ∑ s₂ : Λ,
      PB'.cinv (p.1, p.2.1) (v, s₂) * atUnit A X (s₂, p.2.2) (s, q.2.2) *
        ∑ y : V, PF'.c (v, s) (q.1, y) * d y q.2.1 := by
    simp only [tensorConjAt, Matrix.of_apply, hZ, ← hB', he1]
    simp only [← hFe, Finset.mul_sum, Finset.sum_mul]
    rw [sum_four_swap_ends]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  have rhs : (tensorConjAt A PF' PB' Z₁ X * ((1 : Matrix Λ Λ 𝕜) ⊗ₖ (d ⊗ₖ (1 : Matrix Y' Y' 𝕜)))) p q =
      ∑ y : V, tensorConjAt A PF' PB' Z₁ X p (q.1, (y, q.2.2)) * d y q.2.1 := by
    simp only [Matrix.mul_apply, kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, mul_ite, mul_one,
      mul_zero, ite_mul, one_mul, zero_mul]
    simp only [Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [lhs, rhs]
  simp only [tensorConjAt, Matrix.of_apply, hZ₁, Matrix.one_mul, Finset.mul_sum, Finset.sum_mul]
  rw [sum_four_rot]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

end SymPlGH.Paper.Section14Record
