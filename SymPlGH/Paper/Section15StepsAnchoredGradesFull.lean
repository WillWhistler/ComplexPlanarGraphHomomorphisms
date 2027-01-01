module

public import SymPlGH.Paper.Section15StepsAnchoredUnitaryCurrents
public import SymPlGH.Paper.Section15StepsShoreFineData

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 15.28 at the fine wires of a support pair, with the numbering of the joined family

The setting of Lemma 15.28: the matrices `M` of the shores of a support pair, the fine wires `F_L`, `F_R` with their
maximal codes and the passages of the fine classes (a `FineCodeData` whose self-passages are those of the shores,
`ShoreSelfPassages`; one exists, `exists_shoreSelfPassages`), and the algebra of numberings `𝒩` of the family of the
coarse classes joined by the label wires of `𝒜_L` and `𝒜_R` (`joinedFamily`), adjoined to the strings of fine wires.

* `famTheta_intertwine`: a map that carries one family of projections to another carries the numbered parts.
* `lemma_15_28_full`: **Lemma 15.28**, the parts (i) to (v): (i) the coefficients of an anchored unitary lie in `𝒜`;
  (ii) so do those of `U (1 ⊗ q) U^*` for every realisable projection `q`; (iii) the square of the self-passage has
  its coefficients in `𝒜`, and the label wires of `𝒜_L`, `𝒜_R` join the family of the coarse classes: the joined
  family has the coarse classes and the label wires of the grades as its codes, the passages of the coarse classes
  through the label wires of the grades, self-passages of the grades that are symmetries fixing the copying tensor,
  the fine wires as carriers, and the `P_γ` as readers of the fine wires; (iv) with the numbering of the joined family
  adjoined, the parts `Π_γ` of each fine wire are orthogonal projections with the sum `1` that commute with the two
  actions of `𝒩` and with every passage of the fine classes, on either factor; (v) the components of the unit, and on
  each of them the closure of every map built from `μ`, `μ^*`, the `Π_γ` and the passages is a scalar.

Parts (i) and (ii) allow arbitrary port currents on the auxiliary wire. The projection in (ii) may vanish.

Paper: Lemma 15.28.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Paper.StepsNumberedAlgebra SymPlGH.Paper.StepsFamilyNumbering
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-- **A map that carries one family of projections to another carries the numbered parts**: if
`E Q_a = Q'_a E` for the projections `Q_a = θ(e_a ⊗ ·)` and `Q'_a = θ'(e_a ⊗ ·)`, then
`(1 ⊗ E) Θ_j = Θ'_j (1 ⊗ E)`. -/
theorem famTheta_intertwine {K : Type} [Fintype K] [DecidableEq K] {A : NumAlg K} {ι : Type} {X : ι → Type}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {J : ι → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    (W : NumWires A ι X J) {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y'] {i : ι}
    (E : Matrix Y' Y ℂ) (θ : Matrix Y (X i × Y) ℂ) (θ' : Matrix Y' (X i × Y') ℂ)
    (h : ∀ a, E * NumWires.decQ θ a = NumWires.decQ θ' a * E) (j : J i) :
    ((1 : Matrix K K ℂ) ⊗ₖ E) * W.Theta θ j = W.Theta θ' j * ((1 : Matrix K K ℂ) ⊗ₖ E) := by
  simp only [NumWires.Theta, Matrix.mul_sum, Matrix.sum_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one, h]

section Fine

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {Xp : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T}
  (d : FineCodeData Xp CR CL)

local notation "Ty" => FineObj.Ty S T

theorem decQ_leftTheta_letter (b p' : Bool) (x : d.codeFamily.X b) :
    NumWires.decQ (leftTheta ((FineObj.letter p').carrier d) b (readerTheta d b)) x = secondLabel d p' b x := by
  rw [decQ_leftTheta]
  simp only [secondLabel, decQ_readerTheta]
  refine Finset.sum_congr rfl fun y _ => ?_
  congr 1
  exact ((((d.strandCarrier p').magic b).hermitian y x).eq).symm

end Fine

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

theorem decQ_leftTheta_joined (M : pair.ShoreMatrices C finite charts) (e : FineCodeData M.X charts.right charts.left)
    (b p' : Bool) (x : e.codeFamily.X b) :
    NumWires.decQ (leftTheta ((FineObj.letter p').jcarrier M e) (Sum.inr b) (readerTheta e b)) x =
      secondLabel e p' b x :=
  decQ_leftTheta_letter e b p' x

theorem decQ_firstTheta_joined (M : pair.ShoreMatrices C finite charts) (e : FineCodeData M.X charts.right charts.left)
    (b p' : Bool) (x : e.codeFamily.X b) :
    @NumWires.decQ (Bool ⊕ Bool) (joinedFamily M e).X _ (Sum.inr b) (firstTheta e b (.letter p')) x =
      fineLabel e b x ⊗ₖ (1 : Matrix (fineWire e p') (fineWire e p') ℂ) := by
  have h := decQ_firstTheta e b (.letter p') x
  unfold NumWires.decQ at h ⊢
  exact h

/-- **The numbered part `Π_γ` of the first letter of `F_b ⊗ F_{p'}`**, the numbering of the joined family adjoined. -/
abbrev thetaFirstJ (M : pair.ShoreMatrices C finite charts) (e : FineCodeData M.X charts.right charts.left)
    {n : ℕ} {sort : Fin (n + 2) → Bool ⊕ Bool} {k : ℕ} (R : (joinedFamily M e).SlotResolution sort k)
    (full : ∀ s, (joinedFamily M e).slotCount sort s = Fintype.card ((joinedFamily M e).X s)) (b p' : Bool)
    (j : Fin ((joinedFamily M e).slotCount sort (Sum.inr b))) :
    Matrix (Fin k × (fineWire e b × fineWire e p')) (Fin k × (fineWire e b × fineWire e p')) ℂ :=
  (famWires R full).Theta (i := Sum.inr b) (firstTheta e b (.letter p')) j

/-- **The numbered part `Π_γ` of the second letter of `F_{p'} ⊗ F_b`**, the label of `F_b` read after it has passed
`F_{p'}`, the numbering of the joined family adjoined. -/
abbrev thetaSecondJ (M : pair.ShoreMatrices C finite charts) (e : FineCodeData M.X charts.right charts.left)
    {n : ℕ} {sort : Fin (n + 2) → Bool ⊕ Bool} {k : ℕ} (R : (joinedFamily M e).SlotResolution sort k)
    (full : ∀ s, (joinedFamily M e).slotCount sort s = Fintype.card ((joinedFamily M e).X s)) (b p' : Bool)
    (j : Fin ((joinedFamily M e).slotCount sort (Sum.inr b))) :
    Matrix (Fin k × (fineWire e p' × fineWire e b)) (Fin k × (fineWire e p' × fineWire e b)) ℂ :=
  (famWires R full).Theta (i := Sum.inr b) (leftTheta ((FineObj.letter p').jcarrier M e) (Sum.inr b) (readerTheta e b)) j

/-- **Lemma 15.28** (Step 3: the coefficients of an anchored unitary; the label wires of the grades), at the fine
wires of a support pair, with the passages of the fine classes (those of the shores) and the numbering of the family
of the coarse classes joined by the label wires of `𝒜_L` and `𝒜_R`.
(i) A realisable unitary on `F_i ⊗ U` that fixes `x ⊗ ξ` for one nonzero `ξ` and all `x`, and carries `𝟙 ⊗ c` to
`𝟙 ⊗ κ(c)`, has its coefficients on `F_i` in `𝒜`.
(ii) So has `U (1 ⊗ q) U^*`, for a realisable unitary `U : F_i ⊗ U → U ⊗ F_i` carrying `𝟙` across and a realisable
projection `q`.
(iii) The coefficients of the square of the self-passage lie in `𝒜`; the label wires of `𝒜_L` and `𝒜_R` join the
family of the coarse classes: in the joined family the coarse classes keep their passages, the label wires of the
grades pass each other by the restriction of the passages of the fine classes, with self-passages that are symmetries
fixing the copying tensor, the coarse classes pass the label wires of the grades by the restriction of their passage
through `D_t ⊗ D_t`, the fine wires are carriers of the joined family, and the `P_γ` are readers of the fine wires.
(iv) With the numbering of the joined family adjoined, the parts `Π_γ` of each fine wire `F_b` are orthogonal
projections with the sum `1` that commute with the two actions of `𝒩`, and every passage of the fine classes commutes
with them on either of its two factors.
(v) The components of the unit are central projections with the sum `1`, the minimal ones among the central `z` with
`l(z) = r(z)` on `𝒩 ⊗ F_L` and `𝒩 ⊗ F_R`; and on each component the closure of every map of `𝒩 ⊗ F_p` built from
`μ`, `μ^*`, the `Π_γ` and the passages of the fine classes is a scalar.
A fine code datum whose self-passages are those of the shores exists. -/
theorem lemma_15_28_full (M : pair.ShoreMatrices C finite charts) :
    (∃ d : FineCodeData M.X charts.right charts.left, ShoreSelfPassages M d) ∧
    ∀ (d : FineCodeData M.X charts.right charts.left) (h : ShoreSelfPassages M d),
    -- (i)
    type_of% (fine_anchoredUnitaryC d) ∧
    -- (ii)
    type_of% (fine_transportedProjectionC_all d) ∧
    -- (iii)
    type_of% (fine_selfPassage_square d) ∧
    ((∀ s t : Bool, (joinedFamily M d).cross (Sum.inl s) (Sum.inl t) = (outerCodeFamily _ _ M.hL M.hR).cross s t) ∧
      (∀ s t : Bool, (joinedFamily M d).cross (Sum.inr s) (Sum.inr t) = d.codeFamily.cross s t) ∧
      (∀ s t : Bool, (joinedFamily M d).cross (Sum.inl s) (Sum.inr t) = coarseGradePass M d s t) ∧
      (∀ s t : Bool, (joinedFamily M d).cross (Sum.inr t) (Sum.inl s) = (coarseGradePass M d s t)ᴴ) ∧
      (∀ b, d.codeFamily.X b = Fin (fineCount d b)) ∧
      (∀ b, (d.codeFamily.cross b b)ᴴ = d.codeFamily.cross b b ∧ d.codeFamily.cross b b * d.codeFamily.cross b b = 1) ∧
      (∀ b, d.codeFamily.cross b b * copyMatrix (d.codeFamily.X b) = copyMatrix (d.codeFamily.X b)) ∧
      (∀ b s, (joinedStrand M d b).pass (Sum.inl s) = (coarseStrand M b).pass s) ∧
      (∀ b t, (joinedStrand M d b).pass (Sum.inr t) = d.pass t b) ∧
      ∀ b γ, (joinedReader M d b).proj γ = fineLabel d b γ) ∧
    -- (iv)
    (∀ {n : ℕ} {sort : Fin (n + 2) → Bool ⊕ Bool} {k : ℕ} (R : (joinedFamily M d).SlotResolution sort k)
      (full : ∀ s, (joinedFamily M d).slotCount sort s = Fintype.card ((joinedFamily M d).X s)) (b : Bool),
      (∀ j, (famAlg R).IsMap ((famWires R full).Theta (i := Sum.inr b) (readerTheta d b) j)) ∧
      (∀ j, ((famWires R full).Theta (i := Sum.inr b) (readerTheta d b) j)ᴴ =
        (famWires R full).Theta (i := Sum.inr b) (readerTheta d b) j) ∧
      (∀ j j', (famWires R full).Theta (i := Sum.inr b) (readerTheta d b) j *
          (famWires R full).Theta (i := Sum.inr b) (readerTheta d b) j' =
        if j = j' then (famWires R full).Theta (i := Sum.inr b) (readerTheta d b) j else 0) ∧
      ∑ j, (famWires R full).Theta (i := Sum.inr b) (readerTheta d b) j = 1 ∧
      (∀ j, (famAlg R).Commutes ((joinedFamily M d).compPass (joinedStrand M d b) sort R.ι)
        ((joinedFamily M d).compPass (joinedStrand M d b) sort R.ι)
        ((famWires R full).Theta (i := Sum.inr b) (readerTheta d b) j)) ∧
      ∀ (p' : Bool) (j : Fin ((joinedFamily M d).slotCount sort (Sum.inr b))),
        ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ finePass d b p') * thetaFirstJ M d R full b p' j =
          thetaSecondJ M d R full b p' j * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ finePass d b p') ∧
        ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ finePass d p' b) * thetaSecondJ M d R full b p' j =
          thetaFirstJ M d R full b p' j * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ finePass d p' b)) ∧
    -- (v)
    ∀ {n : ℕ} {sort : Fin (n + 2) → Bool ⊕ Bool} {k : ℕ} (R : (joinedFamily M d).SlotResolution sort k)
      (full : ∀ s, (joinedFamily M d).slotCount sort s = Fintype.card ((joinedFamily M d).X s)) (p : Bool),
      type_of% (builtJ_closures M d R full h p) := by
  refine ⟨exists_shoreSelfPassages M, fun d h => ⟨fine_anchoredUnitaryC d, fine_transportedProjectionC_all d,
    fine_selfPassage_square d, ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl,
      d.cross_self, d.codeFamily.fixesCopy, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩, ?_,
    fun R full p => builtJ_closures M d R full h p⟩⟩
  intro n sort k R full b
  obtain ⟨h1, h2, h3, h4⟩ := fam_Theta_parts R full (Sum.inr b) (readerTheta d b)
    (fun a => (d.strandReader b).herm a)
    (fun a => ((d.strandReader b).orth a a).trans (ite_eq_left rfl))
    (d.strandReader b).sum
  refine ⟨h1, h2, h3, ?_, fun j => fam_Theta_commutes R full (Sum.inr b) _ _ (readerTheta_joinedHom M d b) j,
    fun p' j => ⟨?_, ?_⟩⟩
  · rw [h4]
    show (1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (1 : Matrix (FineObj.Ty pair.rightSupport pair.leftSupport (.letter b))
      (FineObj.Ty pair.rightSupport pair.leftSupport (.letter b)) ℂ) = 1
    exact Matrix.one_kronecker_one
  · refine famTheta_intertwine (famWires R full) (finePass d b p') _ _ (fun a => ?_) j
    convert finePass_passing d b p' a using 2
    · exact decQ_firstTheta_joined M d b p' a
    · exact decQ_leftTheta_joined M d b p' a
  · refine famTheta_intertwine (famWires R full) (finePass d p' b) _ _ (fun a => ?_) j
    convert finePass_passed d p' b a using 2
    · exact decQ_leftTheta_joined M d b p' a
    · exact decQ_firstTheta_joined M d b p' a

/-- **Lemma 15.28 (Step 3: the coefficients of an anchored unitary; the label wires of the grades).** The printed statement: `lemma_15_28_full`. -/
alias lemma_15_28 := lemma_15_28_full

end SymPlGH.Paper.Section15Steps
