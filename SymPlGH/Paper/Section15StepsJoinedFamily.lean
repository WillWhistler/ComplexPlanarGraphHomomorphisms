module

public import SymPlGH.Paper.Section15StepsJoined
public import SymPlGH.Paper.Section15StepsJoinedSelf
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodeLe
public import SymPlGH.Evaluation.Odd.Structure.ShoreCornerNative
public import SymPlGH.Evaluation.Odd.Structure.ShoreTwist
public import SymPlGH.Evaluation.Odd.Fine.CodeBraid

/-!
# Lemma 15.27(iii): the label wires of the grades join the family of the coarse classes

The label wires of `𝒜_L` and `𝒜_R` (the fine code family of `d`) and the coarse classes form one
family of label wires (Corollary 13.8): the coarse classes pass the label wire of `𝒜_t` by the
restriction of their passage through `D_t ⊗ D_t` (`coarseGradePass`). The passages of the label
wires of `𝒜` through the fine wires are compressions of the passages of the fine wires through one
another (Lemma 15.25), which the coarse classes pass (`fineExchange_corner_hom`); so the fine wires
are carriers of the joined family.

* `coarseGradeCrossing`: the mixed crossing of the coarse classes and the label wires of `𝒜`;
* `joinedFamily`: **Lemma 15.27(iii)**, the joined family;
* `joinedStrand p`: the fine wire `D_p` as a carrier of the joined family, extending its passages
  by the coarse classes and by the label wires of `𝒜`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Fine
open SymPlGH.ChannelProjection (entries)
open scoped Classical Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

theorem sum_rev3 {A B C : Type} [Fintype A] [Fintype B] [Fintype C] (f : A → B → C → ℂ) :
    (∑ a, ∑ b, ∑ c, f a b c) = ∑ c, ∑ b, ∑ a, f a b c := by
  calc (∑ a, ∑ b, ∑ c, f a b c) = ∑ b, ∑ a, ∑ c, f a b c := Finset.sum_comm
    _ = ∑ b, ∑ c, ∑ a, f a b c := Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ c, ∑ b, ∑ a, f a b c := Finset.sum_comm

/-- **A passage intertwining the passages of a code through two carriers in both orders is a
half-braid.** -/
theorem probeHalfBraid_of_blocks {U V X : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    [Fintype X] [DecidableEq X]
    (C : Matrix (V × U) (U × V) ℂ) (R : Matrix (X × U) (U × X) ℂ) (S : Matrix (X × V) (V × X) ℂ)
    (h : ∀ a b, passageBlock (successiveCarrierPassage R C) a b * S =
      S * passageBlock (successiveCarrierPassage C R) a b) :
    ProbeHalfBraid C R S := by
  intro p u q v
  ext x x'
  have e := congrFun (congrFun (h u p) (x, v)) (q, x')
  simp only [Matrix.mul_apply, passageBlock_successiveCarrierPassage, Matrix.sum_apply,
    Matrix.kroneckerMap_apply, Fintype.sum_prod_type] at e
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Fintype.sum_prod_type]
  refine Eq.trans ?_ (e.trans ?_)
  · simp only [Finset.mul_sum, Finset.sum_mul, passageBlock]
    rw [sum_rev3]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
    ring
  · simp only [Finset.mul_sum, Finset.sum_mul, passageBlock]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
    ring

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite charts)
  (d : FineCodeData M.X charts.right charts.left)

/-- The passage of the label wire of `𝒜_c` through the fine wire `D_p` is the compression to the chart
of the minimal projections of the passage of `D_c ⊗ D_c` through `D_p`, cut by the projection onto
`𝒜_c`. -/
theorem pass_eq_corner (c p : Bool) :
    d.pass c p = ((1 : Matrix (FineProbeLabel pair.rightSupport pair.leftSupport p)
        (FineProbeLabel pair.rightSupport pair.leftSupport p) ℂ) ⊗ₖ d.B c)ᴴ *
      cornerPairMat (d.exch c p) (d.D c).commutantChannel *
        (d.B c ⊗ₖ (1 : Matrix (FineProbeLabel pair.rightSupport pair.leftSupport p)
          (FineProbeLabel pair.rightSupport pair.leftSupport p) ℂ)) := by
  have fwd := d.pass_forward c p
  unfold MatrixPassNatural at fwd
  rw [cornerPairMat, pairCableMat_eq, ← d.B_projection c]
  have h1 : ((1 : Matrix (FineProbeLabel pair.rightSupport pair.leftSupport p)
        (FineProbeLabel pair.rightSupport pair.leftSupport p) ℂ) ⊗ₖ d.B c)ᴴ *
      ((1 : Matrix (FineProbeLabel pair.rightSupport pair.leftSupport p)
        (FineProbeLabel pair.rightSupport pair.leftSupport p) ℂ) ⊗ₖ (d.B c * (d.B c)ᴴ)) =
      ((1 : Matrix (FineProbeLabel pair.rightSupport pair.leftSupport p)
        (FineProbeLabel pair.rightSupport pair.leftSupport p) ℂ) ⊗ₖ d.B c)ᴴ := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul, ← Matrix.mul_assoc,
      d.B_isometry c, Matrix.one_mul]
  have h2 : ((d.B c * (d.B c)ᴴ) ⊗ₖ (1 : Matrix (FineProbeLabel pair.rightSupport pair.leftSupport p)
        (FineProbeLabel pair.rightSupport pair.leftSupport p) ℂ)) *
      (d.B c ⊗ₖ (1 : Matrix (FineProbeLabel pair.rightSupport pair.leftSupport p)
        (FineProbeLabel pair.rightSupport pair.leftSupport p) ℂ)) =
      d.B c ⊗ₖ (1 : Matrix (FineProbeLabel pair.rightSupport pair.leftSupport p)
        (FineProbeLabel pair.rightSupport pair.leftSupport p) ℂ) := by
    rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_assoc, d.B_isometry c, Matrix.mul_one]
  simp only [← Matrix.mul_assoc]
  rw [h1, Matrix.mul_assoc _ _ (d.B c ⊗ₖ (1 : Matrix (FineProbeLabel pair.rightSupport pair.leftSupport p)
    (FineProbeLabel pair.rightSupport pair.leftSupport p) ℂ)), h2, Matrix.mul_assoc, fwd, ← Matrix.mul_assoc,
    conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul, d.B_isometry c,
    Matrix.one_kronecker_one, Matrix.one_mul]

/-- The cut by the projection onto `𝒜_c` of the self-passage of `D_c` is that of the fine family of the
shore matrices (the two agree on the cut by the total-zero pair). -/
theorem corner_native (c : Bool) :
    cornerPairMat (d.exch c c) (d.D c).commutantChannel =
      cornerPairMat (M.family.exchange c c).exchange (d.D c).commutantChannel := by
  have : Nonempty (FineProbeLabel pair.rightSupport pair.leftSupport c) := by
    cases c
    · exact ‹Nonempty pair.rightSupport›
    · exact ‹Nonempty pair.leftSupport›
  have agree := d.exchange_pairAgree c (M.family_site d c) (M.family_chart_eq d c) rfl rfl
    (M.family.exchange c c) (d.F.exchange c c)
  have cut : ∀ g : Matrix (FineProbeLabel pair.rightSupport pair.leftSupport c ×
      FineProbeLabel pair.rightSupport pair.leftSupport c) (FineProbeLabel pair.rightSupport pair.leftSupport c ×
      FineProbeLabel pair.rightSupport pair.leftSupport c) ℂ,
      cornerPairMat g (d.D c).commutantChannel =
        ((1 : Matrix (FineProbeLabel pair.rightSupport pair.leftSupport c)
          (FineProbeLabel pair.rightSupport pair.leftSupport c) ℂ) ⊗ₖ (d.D c).commutantChannel) *
          cornerPairMat g (d.totalZeroPair c) * ((d.D c).commutantChannel ⊗ₖ (1 : Matrix
            (FineProbeLabel pair.rightSupport pair.leftSupport c)
            (FineProbeLabel pair.rightSupport pair.leftSupport c) ℂ)) := by
    intro g
    simp only [cornerPairMat, ← Matrix.mul_assoc]
    rw [← mul_kronecker_mul, Matrix.one_mul, d.codeProj_mul_totalZeroPair c]
    simp only [Matrix.mul_assoc]
    rw [← mul_kronecker_mul, Matrix.one_mul, d.totalZeroPair_mul_codeProj c]
  rw [cut, cut, agree]

theorem coarseStrand_false : coarseStrand M false = M.DL := rfl
theorem coarseStrand_true : coarseStrand M true = M.DR := rfl

/-- **The coarse classes pass the passages of the fine wires through the pairs of the fine wires**,
cut by the projections onto `𝒜` (Lemma 15.25 and Theorem 15.11). -/
theorem corner_hom (c p : Bool) :
    Carrier.Hom (((coarseStrand M c).tensor (coarseStrand M c)).tensor (coarseStrand M p))
      ((coarseStrand M p).tensor ((coarseStrand M c).tensor (coarseStrand M c)))
      (cornerPairMat (d.exch c p) (d.D c).commutantChannel) := by
  have hQ := codeProj_outerHom_strand M d c
  have tw : d.exch false true = (M.family.exchange false true).exchange := by
    change (d.F.exchange false true).exchange = _
    rw [d.twist, M.family_twist]
  cases c <;> cases p
  · rw [corner_native]
    exact cornerPairMat_hom M.RL_hom hQ
  · rw [tw]
    exact cornerPairMat_hom M.mixed_hom hQ
  · have bk : d.exch true false = (M.family.exchange false true).exchangeᴴ := by
      change (d.F.exchange true false).exchange = _
      rw [d.back]
      exact congrArg Matrix.conjTranspose tw
    rw [bk]
    exact cornerPairMat_hom M.mixed_hom.adjoint hQ
  · rw [corner_native]
    exact cornerPairMat_hom (M.RR_hom_plain) hQ

/-- **The coarse classes pass the passage of the label wire of `𝒜_c` through the fine wire `D_p`.** -/
theorem gradeStrand_hom (c p : Bool) :
    Carrier.Hom ((gradeCarrier M d c).tensor (coarseStrand M p)) ((coarseStrand M p).tensor (gradeCarrier M d c))
      (d.pass c p) := by
  have hB := Carrier.Hom.restrict ((coarseStrand M c).tensor (coarseStrand M c)) (d.B c) (d.B_isometry c)
    (gradeChart_keeps M d c)
  have h := ((hB.kron (Carrier.Hom.id (coarseStrand M p))).comp (corner_hom M d c p)).comp
    ((Carrier.Hom.id (coarseStrand M p)).kron hB).adjoint
  rw [pass_eq_corner, Matrix.mul_assoc]
  exact h

/-- The coarse classes `s`, the label wire of `𝒜_t` and the fine wire `D_p`: the half-braid. -/
theorem coarseGrade_strand_braid (s t p : Bool) :
    ProbeHalfBraid (coarseGradePass M d s t) ((coarseStrand M p).pass s) (d.pass t p) :=
  probeHalfBraid_of_blocks _ _ _ fun a b => gradeStrand_hom M d t p s a b

theorem coarseGrade_strand_braid_adj (s t p : Bool) :
    ProbeHalfBraid (coarseGradePass M d s t)ᴴ (d.pass t p) ((coarseStrand M p).pass s) :=
  (coarseGrade_strand_braid M d s t p).reversed (coarseGradePass_unitary M d s t).1
    (coarseGradePass_unitary M d s t).2

/-- The coarse classes `s` and the label wires of `𝒜_t`, `𝒜_u`: the half-braid. -/
theorem coarseGrade_grade_braid (s t u : Bool) :
    ProbeHalfBraid (coarseGradePass M d s t) (coarseGradePass M d s u) (d.cross t u) := by
  have h := (coarseGrade_strand_braid M d s t u).successiveCarrier (coarseGrade_strand_braid M d s t u)
  exact h.restrict (d.B u) (d.B_isometry u) (fun a b => gradeChart_keeps M d u s a b)
    (d.pass_block_slide t u)

/-- **The mixed crossing of the coarse classes and the label wires of `𝒜_L`, `𝒜_R`** (Corollary 13.8):
the passage of the coarse classes through the label wire of `𝒜_t` is the restriction of their passage
through `D_t ⊗ D_t`. -/
def coarseGradeCrossing : MixedCrossing (outerCodeFamily _ _ M.hL M.hR) d.codeFamily where
  mix s t := coarseGradePass M d s t
  unitary s t := coarseGradePass_unitary M d s t
  magic s t := coarseGradePass_magic M d s t
  magic_adj s t := coarseGradePass_magic_adj M d s t
  unitFlip s t a b := coarseGradePass_unitFlip M d s t a b
  unitFlip_adj s t a b := coarseGradePass_unitFlip_adj M d s t a b
  braid_oon s t u := (gradeCarrier M d u).braid s t
  braid_ono s t u := ((gradeCarrier M d t).braid s u).rotate (coarseGradePass_unitary M d u t).1
    (coarseGradePass_unitary M d u t).2
  braid_noo s t u := by
    have h := ((gradeCarrier M d s).braid u t).adjoint_all
    rwa [← (outerCodeFamily _ _ M.hL M.hR).opposite u t] at h
  braid_onn s t u := coarseGrade_grade_braid M d s t u
  braid_non s t u := (coarseGrade_grade_braid M d t s u).reversed (coarseGradePass_unitary M d t s).1
    (coarseGradePass_unitary M d t s).2
  braid_nno s t u := by
    have h := (coarseGrade_grade_braid M d u s t).adjoint_all
    have hu := d.cross_unitary s t
    have h' := h.reversed (by rw [conjTranspose_conjTranspose]; exact hu.2)
      (by rw [conjTranspose_conjTranspose]; exact hu.1)
    rwa [conjTranspose_conjTranspose] at h'

/-- **Lemma 15.27(iii): the label wires of `𝒜_L` and `𝒜_R` join the family of the coarse classes.**
Its codes of the old sorts are the coarse classes and those of the new sorts are the label wires of
the grades (`restrictSorts_inl_sum`, `restrictSorts_inr_sum`). -/
abbrev joinedFamily : CodeFamily (Bool ⊕ Bool) :=
  (outerCodeFamily _ _ M.hL M.hR).sum d.codeFamily (coarseGradeCrossing M d)

/-- **The fine wire `D_p` is a carrier of the joined family**, passed by the coarse classes by their
passages and by the label wires of `𝒜` by the passages of Lemma 15.25 restricted to them. -/
def joinedStrand (p : Bool) : (joinedFamily M d).Carrier (FineProbeLabel pair.rightSupport pair.leftSupport p) :=
  Carrier.sum (coarseGradeCrossing M d) (coarseStrand M p) (d.strandCarrier p)
    (fun s t => coarseGrade_strand_braid M d s t p) (fun s t => coarseGrade_strand_braid_adj M d s t p)

theorem joinedStrand_coarse (p : Bool) :
    Carrier.restrictSorts (joinedFamily M d) Sum.inl (joinedStrand M d p) = coarseStrand M p := rfl

theorem joinedStrand_grade (p : Bool) :
    Carrier.restrictSorts (joinedFamily M d) Sum.inr (joinedStrand M d p) = d.strandCarrier p := rfl

end SymPlGH.Paper.Section15Steps
