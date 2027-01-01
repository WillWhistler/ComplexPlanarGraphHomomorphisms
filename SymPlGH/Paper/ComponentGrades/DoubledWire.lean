module

public import SymPlGH.Evaluation.Odd.Record.FineCutGrades
public import SymPlGH.Paper.ComponentGrades.Host

@[expose] public section

attribute [local simp] Function.swap

/-!
# The doubled wire at a component of the fine opening, in coordinates

A graded algebra of matrices with coisometric products (`MatchingCutAlgebra`): parts `C_g`
indexed by a finite abelian group, with `C_g C_h ⊆ C_(g+h)`, the unit in `C_0`, the adjoint carrying
`C_g` to `C_(-g)`, distinct parts orthogonal for the trace form, and a Parseval frame of every part
with Gram a positive scalar. Then:

* `MatchingCutAlgebra.part_iSupIndep`: the parts are independent, so the algebra `⨆_g C_g` is their
  direct sum;
* `MatchingCutAlgebra.exists_unit_split`: for every grade `g` the unit is a sum `∑_i a_i a'_i` with
  `a_i ∈ C_g` and `a'_i ∈ C_(-g)`;
* `MatchingCutAlgebra.part_mul_part`: the product maps `C_g ⊗ C_h` onto `C_(g+h)`:
  `C_g C_h = C_(g+h)`; in particular `C_g C_(-g) = C_0`, so every `C_g` is an invertible bimodule
  over the grade-zero algebra `C_0` (`MatchingCutAlgebra.part_mul_part_neg`).

At a component of the fine opening (`FineCut`), the doubled wire in its regular reading is the
matching-cut algebra `FineCut.cutAlg` of the host of the two opened strands. Its grading group is the
product of the two groups of grades, constructed on the component (`FineCut.cutAlg_G`).

* `GradedHost.flat_gram`, `FineCut.flat_gram`: in the flat reading the product restricted to the
  parts of grades `g` and `h` is `(s_R s_L)⁻¹` times a coisometry onto the part of grade `g + h`:
  `m (P_g ⊗ P_h) mᴴ = (s_R s_L)⁻¹ P_(g+h)`;
* `FineCut.doubledWire_graded`: **the doubled wire is graded by the grading group** (Section 15,
  Step 2 of the pieces): it is the direct sum of its parts, the product maps the parts of grades
  `g` and `h` onto the part of grade `g + h` and is there a positive multiple of a coisometry, the
  unit lies in the part of grade `0`, the adjoint carries the part of grade `g` to the part of grade
  `-g`, and every part is an invertible bimodule over the part of grade `0`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.ComponentGrades

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat
open SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Selection
open scoped Kronecker ComplexOrder

namespace MatchingCutAlgebra

variable (A : SymPlGH.Evaluation.Odd.Selection.MatchingCutAlgebra)

/-- **The parts are independent**: the algebra `⨆_g C_g` is the direct sum of its parts, distinct
parts being orthogonal for the trace form. -/
theorem part_iSupIndep : iSupIndep A.part := by
  rw [iSupIndep_def]
  intro g
  rw [Submodule.disjoint_def]
  intro x hx hsup
  let W : Submodule ℂ (Matrix A.ι A.ι ℂ) :=
    LinearMap.ker ((Matrix.traceLinearMap A.ι ℂ ℂ).comp (LinearMap.mulLeft ℂ xᴴ))
  have hle : (⨆ (j : A.G) (_ : j ≠ g), A.part j) ≤ W := by
    refine iSup_le fun j => iSup_le fun hj => fun y hy => ?_
    change (xᴴ * y).trace = 0
    exact A.orthogonal (Ne.symm hj) hx hy
  have h0 : (xᴴ * x).trace = 0 := hle hsup
  exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp h0

/-- **The unit splits at every grade**: `1 = ∑_i a_i a'_i` with `a_i ∈ C_g` and `a'_i ∈ C_(-g)`. -/
theorem exists_unit_split (g : A.G) :
    ∃ (κ : Type) (_ : Fintype κ) (a a' : κ → Matrix A.ι A.ι ℂ),
      (∀ i, a i ∈ A.part g) ∧ (∀ i, a' i ∈ A.part (-g)) ∧ ∑ i, a i * a' i = 1 :=
  ⟨(A.split g).ι, inferInstance, (A.split g).x, (A.split g).y, (A.split g).x_mem, (A.split g).y_mem,
    (A.split g).sum⟩

/-- **The product maps `C_g ⊗ C_h` onto `C_(g+h)`**: `C_g C_h = C_(g+h)`. -/
theorem part_mul_part (g h : A.G) : A.part g * A.part h = A.part (g + h) := by
  refine le_antisymm (Submodule.mul_le.mpr fun a ha b hb => A.mul_mem ha hb) ?_
  intro x hx
  obtain ⟨κ, _, a, a', ha, ha', hsum⟩ := exists_unit_split A g
  have hx' : x = ∑ i, a i * (a' i * x) := by
    simp only [← Matrix.mul_assoc, ← Finset.sum_mul, hsum, Matrix.one_mul]
  rw [hx']
  refine Submodule.sum_mem _ fun i _ => Submodule.mul_mem_mul (ha i) ?_
  have e := A.mul_mem (ha' i) hx
  rwa [neg_add_cancel_left] at e

/-- **Every part is an invertible bimodule over the grade-zero algebra**: `C_g C_(-g) = C_0`. -/
theorem part_mul_part_neg (g : A.G) : A.part g * A.part (-g) = A.part 0 := by
  rw [part_mul_part, add_neg_cancel]

end MatchingCutAlgebra

section Flat

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {L : Type}
  {Aw : L → BimCat F} {Γ : Type} [AddCommGroup Γ] [Fintype Γ]
  [DecidableEq Γ]

/-- **The Gram of the product on two parts, read flat**: if `μ (Π_g ⊗ Π_h) μ^* = c Π_(g+h)` for the
host, then `m (P_g ⊗ P_h) mᴴ = c P_(g+h)` for its flat reading. -/
theorem GradedHost.flat_gram (Hs : GradedHost (BalObj.monoidalDagger Aw) Γ)
    (c : ℂ) (g h : Γ)
    (hg : (BalObj.monoidalDagger Aw).adjoint Hs.mul ≫
      (Hs.proj g ⊗ₘ Hs.proj h) ≫ Hs.mul = c • Hs.proj (g + h)) :
    hostFlatMul Hs * (hostFlatProj Hs g ⊗ₖ hostFlatProj Hs h) * (hostFlatMul Hs)ᴴ =
      c • hostFlatProj Hs (g + h) := by
  have e : mat (BalObj.hom Hs.mul) * ((Eb Hs.H.bo Hs.H.bo)ᴴ *
      (mat (BalObj.hom (Hs.proj g)) ⊗ₖ mat (BalObj.hom (Hs.proj h))) * Eb Hs.H.bo Hs.H.bo) *
      (mat (BalObj.hom Hs.mul))ᴴ = c • mat (BalObj.hom (Hs.proj (g + h))) :=
    congrArg (fun f => mat (BalObj.hom f)) hg
  unfold hostFlatMul hostFlatProj
  rw [conjTranspose_mul, conjTranspose_conjTranspose]
  calc mat (BalObj.hom Hs.mul) * (Eb Hs.H.bo Hs.H.bo)ᴴ *
        (mat (BalObj.hom (Hs.proj g)) ⊗ₖ mat (BalObj.hom (Hs.proj h))) *
        (Eb Hs.H.bo Hs.H.bo * (mat (BalObj.hom Hs.mul))ᴴ)
      = mat (BalObj.hom Hs.mul) * ((Eb Hs.H.bo Hs.H.bo)ᴴ *
          (mat (BalObj.hom (Hs.proj g)) ⊗ₖ mat (BalObj.hom (Hs.proj h))) * Eb Hs.H.bo Hs.H.bo) *
          (mat (BalObj.hom Hs.mul))ᴴ := by
        simp only [Matrix.mul_assoc]
    _ = c • mat (BalObj.hom (Hs.proj (g + h))) := e

end Flat

section FineCut

open SymPlGH SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Structure

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}
  {d : FineCodeData X CR CL} (c : FineCut d)

attribute [local instance] SymPlGH.Evaluation.Odd.Fine.StrandComponent.positionGroup

/-- **The grading group of the doubled wire at a component is the product of the two groups of
grades**, constructed on the component. -/
theorem FineCut.cutAlg_G : c.cutAlg.G = (c.strands.KR.ι × c.strands.KL.ι) := rfl

/-- **The product of the doubled wire on two parts, read flat**: `m (P_g ⊗ P_h) mᴴ = (s_R s_L)⁻¹
P_(g+h)`. -/
theorem FineCut.flat_gram (g h : c.strands.KR.ι × c.strands.KL.ι) :
    hostFlatMul c.strands.host * (hostFlatProj c.strands.host g ⊗ₖ hostFlatProj c.strands.host h) *
        (hostFlatMul c.strands.host)ᴴ =
      (((c.strands.KR.s : ℂ))⁻¹ * ((c.strands.KL.s : ℂ))⁻¹) • hostFlatProj c.strands.host (g + h) :=
  GradedHost.flat_gram _ _ g h (CutStrands.host_gram c.strands g h)

/-- **The doubled wire at a component of the fine opening is graded by the grading group** (Section 15,
Step 2 of the pieces): the grading group is the product of the groups of grades of the two sides, each
the only group law with the number of `P_0` as zero and the fusion rule; the doubled wire is the direct
sum of its parts; the product maps the parts of grades `g` and `h` onto the part of grade `g + h`, and
there it is `(s_R s_L)⁻¹` times a coisometry; the unit lies in the part of grade `0`; the adjoint
carries the part of grade `g` to the part of grade `-g`; for every grade the unit is a sum of products
of elements of the grades `g` and `-g`, so every part is an invertible bimodule over the part of
grade `0`. -/
theorem FineCut.doubledWire_graded :
    (∃! G : AddCommGroup c.strands.KR.ι,
      (@OfNat.ofNat c.strands.KR.ι 0 (@Zero.toOfNat0 c.strands.KR.ι G.toZero) = c.strands.KR.vac) ∧
        ∀ a b, (d.fineDagger c.R c.hV c.hp c.pass).adjoint c.strands.KR.A.mul ≫
          (c.strands.KR.proj a ⊗ₘ c.strands.KR.proj b) ≫ c.strands.KR.A.mul =
          ((c.strands.KR.s : ℂ))⁻¹ • c.strands.KR.proj
            (@HAdd.hAdd c.strands.KR.ι c.strands.KR.ι c.strands.KR.ι (@instHAdd c.strands.KR.ι G.toAdd) a b)) ∧
      (∃! G : AddCommGroup c.strands.KL.ι,
      (@OfNat.ofNat c.strands.KL.ι 0 (@Zero.toOfNat0 c.strands.KL.ι G.toZero) = c.strands.KL.vac) ∧
        ∀ a b, (d.fineDagger c.R c.hV c.hp c.pass).adjoint c.strands.KL.A.mul ≫
          (c.strands.KL.proj a ⊗ₘ c.strands.KL.proj b) ≫ c.strands.KL.A.mul =
          ((c.strands.KL.s : ℂ))⁻¹ • c.strands.KL.proj
            (@HAdd.hAdd c.strands.KL.ι c.strands.KL.ι c.strands.KL.ι (@instHAdd c.strands.KL.ι G.toAdd) a b)) ∧
      c.cutAlg.G = (c.strands.KR.ι × c.strands.KL.ι) ∧
      iSupIndep c.cutAlg.part ∧
      (∀ g h, c.cutAlg.part g * c.cutAlg.part h = c.cutAlg.part (g + h)) ∧
      (∀ g h : c.strands.KR.ι × c.strands.KL.ι,
        hostFlatMul c.strands.host * (hostFlatProj c.strands.host g ⊗ₖ hostFlatProj c.strands.host h) *
            (hostFlatMul c.strands.host)ᴴ =
          (((c.strands.KR.s : ℂ))⁻¹ * ((c.strands.KL.s : ℂ))⁻¹) • hostFlatProj c.strands.host (g + h)) ∧
      (1 : Matrix c.cutAlg.ι c.cutAlg.ι ℂ) ∈ c.cutAlg.part 0 ∧
      (∀ g a, a ∈ c.cutAlg.part g → aᴴ ∈ c.cutAlg.part (-g)) ∧
      (∀ g, ∃ (κ : Type) (_ : Fintype κ) (a a' : κ → Matrix c.cutAlg.ι c.cutAlg.ι ℂ),
        (∀ i, a i ∈ c.cutAlg.part g) ∧ (∀ i, a' i ∈ c.cutAlg.part (-g)) ∧ ∑ i, a i * a' i = 1) ∧
      ∀ g, c.cutAlg.part g * c.cutAlg.part (-g) = c.cutAlg.part 0 :=
  ⟨StrandComponent.existsUnique_grades c.strands.KR, StrandComponent.existsUnique_grades c.strands.KL,
    rfl, MatchingCutAlgebra.part_iSupIndep _, MatchingCutAlgebra.part_mul_part _, FineCut.flat_gram c,
    c.cutAlg.one_mem, fun _ _ ha => c.cutAlg.star_mem ha, MatchingCutAlgebra.exists_unit_split _,
    MatchingCutAlgebra.part_mul_part_neg _⟩

end FineCut

end SymPlGH.Paper.ComponentGrades
