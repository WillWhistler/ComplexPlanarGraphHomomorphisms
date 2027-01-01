module

public import SymPlGH.Evaluation.Odd.Fine.RegularCutBlock
public import SymPlGH.Evaluation.Odd.Fine.HostChartFlat
public import SymPlGH.Evaluation.Odd.Fine.HostCentre

@[expose] public section

attribute [local simp] Function.swap

/-!
# The host in its regular reading: the flat host as a graded standard Frobenius algebra
(Section 44)

Lemma 15.16 (`C` is a special dagger Frobenius algebra), Lemma 15.17 (the grades of `C` on every common unit
component, with coisometric products; the standard form on one common unit component).

For a graded host of the balanced word category whose product and unit satisfy the Frobenius laws
and whose flat unit has squared norm its dimension (`GradedHost.FlatStandard`), the flat algebra
(`hostFlatMul`, `hostFlatUnit`, `hostFlat_laws`) with the grade projections read flat
(`hostFlatProj g = mat Π_g`) is a `GradedFrobenius` (`hostFlatGraded`):

* the grade projections are self-adjoint, orthogonal and sum to `1`, as `Π_g` are
  (`hostFlatProj_herm`, `hostFlatProj_mul`, `hostFlatProj_sum`);
* the products add grades and the unit lies in grade `0` (`hostFlat_fusion`, `hostFlat_unit_zero`): the
  flat product is the matrix of `μ` after the balanced embedding, through which the Kronecker product of
  two intertwiners passes (`balancing_tensor_comm`);
* the column identity `μ^* (1 ⊗ Π_g) μ = σ 1` of the host reads `m (1 ⊗ P_g) mᴴ = σ 1`
  (`hostFlat_column`), and summing over the grades with `m mᴴ = 1` gives `σ = 1 / |Γ|` on a nonzero
  host (`hostFlat_column_card`).

On one common unit component the vacuum centre of the flat host is trivial (`GradedHost.FlatFactor`: an
element of grade `0` commuting with every element is a scalar). This is weaker than the trivial centre
`FlatSimple` (`GradedHost.flatFactor_of_flatSimple`); a commutative algebra can have it (`twoPointCut`,
the copy algebra on two points graded by `ZMod 2`). The left multiplications of the flat host form the
matching-cut algebra of the host (`hostMatchingCut`, on the flat coordinates, with Gram scalar `1 / |Γ|`);
with a trivial vacuum centre the host is a `GradedFrobeniusCut` (`hostFlatCut`) and a central element in its
vacuum is a scalar (`hostMatchingCut_factor`).

The flat product is a bimodule map (`hostFlat_left_kron_one`, `hostFlat_one_kron_right`). So a
projection `e` of the reference that passes the host literally, `l(e) = r(e)`, cuts the flat host into
the central block `l(e) H` (`hostFlatBlock`, through `GradedFrobenius.compress` in coordinates of the range
of `l(e)`); for a neutral host this is the corner block at each point `α`, on the common unit component
`α` (`hostFlatCorner`).

At the fine data (`FineCodeData.cutStrandsMatchingCut`) the host of the two opened fine strands at a
component is read in this way; its vacuum centre is trivial once the central elements of the flat host
are images of the corner (`FineCodeData.cutStrands_flatFactor`), the input of `cutComponentOfCentral`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat
open scoped Kronecker

section HostFlat

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {L : Type}
  {A : L → BimCat F} {Γ : Type} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]
  (Hs : GradedHost (BalObj.monoidalDagger A) Γ)

/-- **The grade projections of the host, read flat.** -/
def hostFlatProj (g : Γ) : Matrix Hs.H.bo.bim.ι Hs.H.bo.bim.ι ℂ := mat (BalObj.hom (Hs.proj g))

/-- The flat grade projections of the host are self-adjoint. -/
theorem hostFlatProj_herm (g : Γ) : (hostFlatProj Hs g)ᴴ = hostFlatProj Hs g :=
  congrArg (fun f : Hs.H ⟶ Hs.H => mat (BalObj.hom f)) (Hs.adj g)

/-- The flat grade projections of the host are orthogonal idempotents. -/
theorem hostFlatProj_mul (g h : Γ) :
    hostFlatProj Hs g * hostFlatProj Hs h = if g = h then hostFlatProj Hs g else 0 := by
  by_cases hgh : g = h
  · subst hgh
    have e : hostFlatProj Hs g * hostFlatProj Hs g = hostFlatProj Hs g := by
      have e' := congrArg (fun f : Hs.H ⟶ Hs.H => mat (BalObj.hom f)) (Hs.orth g g)
      simp only [ite_true] at e'
      exact e'
    rw [e, ite_eq_left rfl]
  · have e : hostFlatProj Hs g * hostFlatProj Hs h = 0 := by
      have e' := congrArg (fun f : Hs.H ⟶ Hs.H => mat (BalObj.hom f)) (Hs.orth h g)
      rw [ite_eq_right (Ne.symm hgh)] at e'
      exact e'
    rw [e, ite_eq_right hgh]

/-- The flat grade projections of the host sum to one. -/
theorem hostFlatProj_sum : ∑ g, hostFlatProj Hs g = 1 := by
  have e : mat (BalObj.hom (∑ g, Hs.proj g)) = 1 :=
    congrArg (fun f : Hs.H ⟶ Hs.H => mat (BalObj.hom f)) Hs.sum
  rw [← e]
  unfold hostFlatProj
  induction (Finset.univ : Finset Γ) using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; rfl
  | insert g s hg ih => rw [Finset.sum_insert hg, Finset.sum_insert hg, ih]; rfl

/-- The Kronecker product of two intertwiners passes the balanced embedding. -/
theorem Eb_adj_kron {X Y X' Y' : BimCat F} (f : X ⟶ X') (g : Y ⟶ Y') :
    (Eb X' Y')ᴴ * (mat f ⊗ₖ mat g) = mat (f ⊗ₘ g) * (Eb X Y)ᴴ := by
  rw [mat_tensor_Eb, Matrix.mul_assoc _ (Eb X Y), Eb_range, Matrix.mul_assoc,
    ← RefBimodule.balancing_tensor_comm F.toSeparability f g, ← Matrix.mul_assoc, Eb_adj_bal]

/-- **The products add grades**: `P_{g+h} m (P_g ⊗ P_h) = m (P_g ⊗ P_h)`. -/
theorem hostFlat_fusion (g h : Γ) :
    hostFlatProj Hs (g + h) * hostFlatMul Hs * (hostFlatProj Hs g ⊗ₖ hostFlatProj Hs h) =
      hostFlatMul Hs * (hostFlatProj Hs g ⊗ₖ hostFlatProj Hs h) := by
  have e0 : mat (BalObj.hom (Hs.proj (g + h))) * mat (BalObj.hom Hs.mul) *
      mat (BalObj.hom (Hs.proj g) ⊗ₘ BalObj.hom (Hs.proj h)) =
      mat (BalObj.hom Hs.mul) * mat (BalObj.hom (Hs.proj g) ⊗ₘ BalObj.hom (Hs.proj h)) :=
    congrArg (fun f => mat (BalObj.hom f)) (Hs.fusion g h)
  have e : mat (BalObj.hom (Hs.proj (g + h))) *
      (mat (BalObj.hom Hs.mul) * mat (BalObj.hom (Hs.proj g) ⊗ₘ BalObj.hom (Hs.proj h))) =
      mat (BalObj.hom Hs.mul) * mat (BalObj.hom (Hs.proj g) ⊗ₘ BalObj.hom (Hs.proj h)) := by
    rw [← Matrix.mul_assoc]; exact e0
  have k := Eb_adj_kron (BalObj.hom (Hs.proj g)) (BalObj.hom (Hs.proj h))
  unfold hostFlatMul hostFlatProj
  calc mat (BalObj.hom (Hs.proj (g + h))) * (mat (BalObj.hom Hs.mul) * (Eb Hs.H.bo Hs.H.bo)ᴴ) *
        (mat (BalObj.hom (Hs.proj g)) ⊗ₖ mat (BalObj.hom (Hs.proj h)))
      = mat (BalObj.hom (Hs.proj (g + h))) * (mat (BalObj.hom Hs.mul) *
          ((Eb Hs.H.bo Hs.H.bo)ᴴ * (mat (BalObj.hom (Hs.proj g)) ⊗ₖ mat (BalObj.hom (Hs.proj h))))) := by
        simp only [Matrix.mul_assoc]
    _ = mat (BalObj.hom (Hs.proj (g + h))) * (mat (BalObj.hom Hs.mul) *
          mat (BalObj.hom (Hs.proj g) ⊗ₘ BalObj.hom (Hs.proj h))) * (Eb Hs.H.bo Hs.H.bo)ᴴ := by
        rw [k]; simp only [Matrix.mul_assoc]
    _ = mat (BalObj.hom Hs.mul) * ((Eb Hs.H.bo Hs.H.bo)ᴴ *
          (mat (BalObj.hom (Hs.proj g)) ⊗ₖ mat (BalObj.hom (Hs.proj h)))) := by
        rw [e, k, Matrix.mul_assoc]
    _ = mat (BalObj.hom Hs.mul) * (Eb Hs.H.bo Hs.H.bo)ᴴ *
          (mat (BalObj.hom (Hs.proj g)) ⊗ₖ mat (BalObj.hom (Hs.proj h))) := by
        rw [Matrix.mul_assoc]

/-- The flat host unit lies in grade zero. -/
theorem hostFlat_unit_zero : hostFlatProj Hs 0 * hostFlatUnit Hs = hostFlatUnit Hs := by
  have e : mat (BalObj.hom (Hs.proj 0)) * mat (BalObj.hom Hs.unit) = mat (BalObj.hom Hs.unit) :=
    congrArg (fun f => mat (BalObj.hom f)) Hs.unit_zero
  unfold hostFlatUnit hostFlatProj
  rw [← Matrix.mul_assoc, e]

/-- **The column identity of the host, read flat**: `m (1 ⊗ P_b) mᴴ = σ 1`. -/
theorem hostFlat_column (b : Γ) :
    hostFlatMul Hs * ((1 : Matrix Hs.H.bo.bim.ι Hs.H.bo.bim.ι ℂ) ⊗ₖ hostFlatProj Hs b) *
      (hostFlatMul Hs)ᴴ = Hs.σ • 1 := by
  have e : mat (BalObj.hom Hs.mul) * ((Eb Hs.H.bo Hs.H.bo)ᴴ *
      ((1 : Matrix Hs.H.bo.bim.ι Hs.H.bo.bim.ι ℂ) ⊗ₖ mat (BalObj.hom (Hs.proj b))) *
      Eb Hs.H.bo Hs.H.bo) * (mat (BalObj.hom Hs.mul))ᴴ = Hs.σ • 1 :=
    congrArg (fun f => mat (BalObj.hom f)) (Hs.column b)
  unfold hostFlatMul hostFlatProj
  rw [conjTranspose_mul, conjTranspose_conjTranspose]
  calc mat (BalObj.hom Hs.mul) * (Eb Hs.H.bo Hs.H.bo)ᴴ *
        ((1 : Matrix Hs.H.bo.bim.ι Hs.H.bo.bim.ι ℂ) ⊗ₖ mat (BalObj.hom (Hs.proj b))) *
        (Eb Hs.H.bo Hs.H.bo * (mat (BalObj.hom Hs.mul))ᴴ)
      = mat (BalObj.hom Hs.mul) * ((Eb Hs.H.bo Hs.H.bo)ᴴ *
          ((1 : Matrix Hs.H.bo.bim.ι Hs.H.bo.bim.ι ℂ) ⊗ₖ mat (BalObj.hom (Hs.proj b))) *
          Eb Hs.H.bo Hs.H.bo) * (mat (BalObj.hom Hs.mul))ᴴ := by
        simp only [Matrix.mul_assoc]
    _ = Hs.σ • 1 := e

/-- **The column scalar is `1 / |Γ|`** on a nonzero host: summing the column identity over the grades
gives `m mᴴ = 1`. -/
theorem hostFlat_column_card (laws : Hs.FrobeniusLaws) [Nonempty Hs.H.bo.bim.ι] :
    Hs.σ = ((Fintype.card Γ : ℝ)⁻¹ : ℝ) := by
  have hsum : ∑ b, hostFlatMul Hs * ((1 : Matrix Hs.H.bo.bim.ι Hs.H.bo.bim.ι ℂ) ⊗ₖ hostFlatProj Hs b) *
      (hostFlatMul Hs)ᴴ = 1 := by
    rw [← Matrix.sum_mul, ← Matrix.mul_sum]
    have e : ∑ b, (1 : Matrix Hs.H.bo.bim.ι Hs.H.bo.bim.ι ℂ) ⊗ₖ hostFlatProj Hs b =
        (1 : Matrix Hs.H.bo.bim.ι Hs.H.bo.bim.ι ℂ) ⊗ₖ (1 : Matrix Hs.H.bo.bim.ι Hs.H.bo.bim.ι ℂ) := by
      rw [← hostFlatProj_sum Hs]
      ext p q
      simp only [kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]
    rw [e, one_kronecker_one, Matrix.mul_one]
    exact (hostFlat_laws Hs laws).special
  simp only [hostFlat_column Hs, Finset.sum_const, Finset.card_univ] at hsum
  have h1 : ((Fintype.card Γ : ℂ) * Hs.σ - 1) • (1 : Matrix Hs.H.bo.bim.ι Hs.H.bo.bim.ι ℂ) = 0 := by
    rw [sub_smul, one_smul, mul_smul, Nat.cast_smul_eq_nsmul, hsum, sub_self]
  obtain ⟨i⟩ := ‹Nonempty Hs.H.bo.bim.ι›
  have h2 := congrFun (congrFun h1 i) i
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Matrix.zero_apply] at h2
  have hΓ : (Fintype.card Γ : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  push_cast
  field_simp
  linear_combination h2

/-- **The flat host with its grades is a graded standard Frobenius algebra** (Lemma 15.17), with the column scalar `1 /
|Γ|`. -/
def hostFlatGraded (laws : Hs.FrobeniusLaws) (hstd : Hs.FlatStandard) :
    GradedFrobenius Hs.H.bo.bim.ι Γ where
  m := hostFlatMul Hs
  η := hostFlatUnit Hs
  laws := hostFlat_laws Hs laws
  unitNorm := hstd
  P := hostFlatProj Hs
  P_herm := hostFlatProj_herm Hs
  P_mul := hostFlatProj_mul Hs
  P_sum := hostFlatProj_sum Hs
  fusion := hostFlat_fusion Hs
  unit_zero := hostFlat_unit_zero Hs
  σ := (Fintype.card Γ : ℝ)⁻¹
  σ_pos := inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  column g := by
    rcases isEmpty_or_nonempty Hs.H.bo.bim.ι with h | h
    · ext i
      exact (IsEmpty.false i).elim
    · have := h
      rw [hostFlat_column Hs g, hostFlat_column_card Hs laws]

omit [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ] in
/-- The right multiplication by `b` is the product with `b` inserted on the right. -/
theorem frobRight_eq_mul_insertRightUnit {X : Type} [Fintype X] [DecidableEq X]
    (m : Matrix X (X × X) ℂ) (b : Matrix X Unit ℂ) : frobRight m b = m * insertRightUnit b := by
  ext i j
  show (∑ k, m i (j, k) * b k ()) = ∑ p : X × X, m i p * insertRightUnit b p j
  rw [Fintype.sum_prod_type]
  have hz : ∀ a, a ≠ j → ∑ c, m i (a, c) * insertRightUnit b (a, c) j = 0 := by
    intro a ha
    refine Finset.sum_eq_zero fun c _ => ?_
    simp [insertRightUnit, Matrix.one_apply_ne ha]
  rw [Finset.sum_eq_single j (fun a _ ha => hz a ha) (fun h => absurd (Finset.mem_univ j) h)]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp [insertRightUnit]

/-- **The matching-cut algebra of the host in its regular reading** (Lemma 15.17): the left
multiplications of the flat host by its vectors of grade `g` form the grade `g`. -/
def hostMatchingCut (laws : Hs.FrobeniusLaws) (hstd : Hs.FlatStandard) :
    SymPlGH.Evaluation.Odd.Selection.MatchingCutAlgebra :=
  (hostFlatGraded Hs laws hstd).toMatchingCutAlgebra

/-- The Gram scalar of the host matching cut is the inverse order of the grading group. -/
theorem hostMatchingCut_gramScalar (laws : Hs.FrobeniusLaws) (hstd : Hs.FlatStandard) :
    (hostMatchingCut Hs laws hstd).gramScalar = (Fintype.card Γ : ℝ)⁻¹ := rfl

/-! ### The blocks of the flat host at projections of the reference -/
/-- **The flat product is left linear over the reference**: `m (l(x) ⊗ 1) = l(x) m`. -/
theorem hostFlat_left_kron_one (laws : Hs.FrobeniusLaws) (x : K) :
    hostFlatMul Hs * (Hs.H.bo.bim.left x ⊗ₖ (1 : Matrix Hs.H.bo.bim.ι Hs.H.bo.bim.ι ℂ)) =
      Hs.H.bo.bim.left x * hostFlatMul Hs := by
  have h := frobeniusLeftAction_intertwines (hostFlatMul Hs) (Hs.H.bo.bim.left x * hostFlatUnit Hs)
    (hostFlat_laws Hs laws).assoc
  have hL : frobeniusLeftAction (hostFlatMul Hs) (Hs.H.bo.bim.left x * hostFlatUnit Hs) =
      Hs.H.bo.bim.left x := hostFlat_mulLeft Hs laws x
  change frobeniusLeftAction (hostFlatMul Hs) (Hs.H.bo.bim.left x * hostFlatUnit Hs) * hostFlatMul Hs =
    hostFlatMul Hs * (frobeniusLeftAction (hostFlatMul Hs) (Hs.H.bo.bim.left x * hostFlatUnit Hs) ⊗ₖ
      (1 : Matrix Hs.H.bo.bim.ι Hs.H.bo.bim.ι ℂ)) at h
  rw [hL] at h
  exact h.symm


/-- **The flat product is right linear over the reference**: `m (1 ⊗ r(x)) = r(x) m`. -/
theorem hostFlat_one_kron_right (laws : Hs.FrobeniusLaws) (x : K) :
    hostFlatMul Hs * ((1 : Matrix Hs.H.bo.bim.ι Hs.H.bo.bim.ι ℂ) ⊗ₖ Hs.H.bo.bim.right (op x)) =
      Hs.H.bo.bim.right (op x) * hostFlatMul Hs := by
  have h := mul_one_kron_frobRight (hostFlat_laws Hs laws).assoc
    (Hs.H.bo.bim.right (op x) * hostFlatUnit Hs)
  rwa [frobRight_eq_mul_insertRightUnit, hostFlat_mulRight Hs laws x] at h

end HostFlat

/-! ### The fine host at a component -/

section Fine

open SymPlGH SymPlGH.TwoSorted SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Codes
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Symmetric

attribute [local instance] StrandComponent.positionGroup

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCodeData

variable (d : FineCodeData X CR CL) {n : ℕ} {sort : Fin (n + 2) → Bool} {k : ℕ}
  (R : d.codeFamily.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  (pass : ∀ p : Bool, PassesCarrier (d.codeFamily.compMulOf sort R.ι) R.unitCol
      (d.codeFamily.compPass (d.strandCarrier p) sort R.ι) (V * Vᴴ))
  (hk : 0 < (cornerRefFrobenius hV).k)
  (full : ∀ s, d.codeFamily.slotCount sort s = Fintype.card (d.codeFamily.X s))
  (vacR : Fin (d.codeFamily.slotCount sort true)) (vacL : Fin (d.codeFamily.slotCount sort false))
  (hzR : Vᴴ * rightMulM (d.codeFamily.compMulOf sort R.ι) (slotIdem R true vacR (d.root true)) = Vᴴ)
  (hzL : Vᴴ * rightMulM (d.codeFamily.compMulOf sort R.ι) (slotIdem R false vacL (d.root false)) = Vᴴ)
  (hmin : ∀ z, PassingProj (d.codeFamily.compMulOf sort R.ι) R.unitCol R.specialDaggerFrobenius
      (d.strandPassages R) z → z * (V * Vᴴ) = V * Vᴴ ∨ z * (V * Vᴴ) = 0)

end FineCodeData

end Fine

end SymPlGH.Evaluation.Odd.Fine
