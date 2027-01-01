module

public import SymPlGH.Evaluation.Odd.Fine.CutCrossings
public import SymPlGH.Evaluation.Odd.Fine.SelfMonodromy
public import SymPlGH.Evaluation.Odd.Fine.SHostLaws
public import SymPlGH.Core.ProbeHalfBraidRestriction

@[expose] public section

attribute [local simp] Function.swap

/-!
# The crossings of the fine cut (Lemmas 15.16 and 15.17)

Lemma 15.16 (the braid relations of the family, the monodromy in the
maximal code, the opened positions covariant under the passages, both unit flips and COPY naturality on
both strands) and Lemma 13.3 (the vacuum projection passes the passages).

* `braid3_of_probeHalfBraid`: the coefficient half-braid of three exchanges is the matrix braid;
  `tensorOpened_braid3`: its opening, the passage of `P` through `Q W` and `W Q` natural for the passage
  of `Q` past `W`.
* At a `FineCodeData` and a passing component: `fineDetector p`, the passages of the opened strand `p`
  through the words of the opened strands (cabled from the opened exchanges); its laws: naturality for the
  products, units, readers and passages of the strands (`fine_natMul`, `fine_natUnit`, `fine_natProj`,
  `fine_braid`), the passing-slot unit, product and vacuum laws (`fine_flipUnit`, `fine_flipMul`,
  `fine_flipVac`), the trivial monodromy of the vacuum (`fine_vacuumLeft`, `fine_vacuumRight`) and the
  scalar closed arrows (`fine_scalar`);
* `fineCutCrossings`: **the crossings of the fine cut**, a `CutCrossings` on `d.cutStrands`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix
open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces.Pair
open SymPlGH.Even.Record SymPlGH.Evaluation.Symmetric
open scoped Kronecker

section Matrices

variable {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

/-- **The braid of three exchanges from their coefficient half-braid**: `ProbeHalfBraid c r s` (`c` the
exchange of `P` past `Q`, `r` of `P` past `W`, `s` of `Q` past `W`) is the matrix braid on `P ⊗ Q ⊗ W`. -/
theorem braid3_of_probeHalfBraid {c : Matrix (Y × X) (X × Y) ℂ} {r : Matrix (Z × X) (X × Z) ℂ}
    {s : Matrix (Z × Y) (Y × Z) ℂ} (h : ProbeHalfBraid c r s) :
    Carrier.assocMat Z Y X * ((1 : Matrix Z Z ℂ) ⊗ₖ c) * (Carrier.assocMat Z X Y)ᴴ *
        (r ⊗ₖ (1 : Matrix Y Y ℂ)) * Carrier.assocMat X Z Y * ((1 : Matrix X X ℂ) ⊗ₖ s) =
      (s ⊗ₖ (1 : Matrix X X ℂ)) * Carrier.assocMat Y Z X * ((1 : Matrix Y Y ℂ) ⊗ₖ r) *
        (Carrier.assocMat Y X Z)ᴴ * (c ⊗ₖ (1 : Matrix Z Z ℂ)) * Carrier.assocMat X Y Z := by
  ext ⟨⟨z0, y0⟩, x0⟩ ⟨x, y, z⟩
  have e := congrFun (congrFun (h x x0 y y0) z0) z
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, passageBlock,
    Fintype.sum_prod_type] at e
  simp only [Matrix.mul_assoc]
  rw [Carrier.assocMat_mul_apply, oneKronMul_apply, kronOneMul_apply]
  simp only [Fintype.sum_prod_type, assocAdjMul_apply, kronOneMul_apply, Carrier.assocMat_mul_apply,
    oneKronMul_apply]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Carrier.assocMat,
    Matrix.of_apply, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero, ite_and]
  convert e using 1
  refine Finset.sum_congr rfl fun j1 _ => ?_
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j2 _ => Finset.sum_congr rfl fun w _ => ?_
  ring

end Matrices

section Opened

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} {R : F.SlotResolution sort k} {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  {hV : CornerData R.refAlg V} {hp : V * Vᴴ ∈ R.refAlg}
  {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

/-- **The braid of three opened passages** (Lemma 13.19): from the matrix braid of the exchanges `c`
of `P` past `Q`, `r` of `P` past `W` and `s` of `Q` past `W`, the opened passage of `P` through the words
`Q W` and `W Q` is natural for the opened passage of `Q` past `W`. -/
theorem tensorOpened_braid3 {P : F.Carrier X} {Q : F.Carrier Y} {W : F.Carrier Z}
    {c : Matrix (Y × X) (X × Y) ℂ} {r : Matrix (Z × X) (X × Z) ℂ} {s : Matrix (Z × Y) (Y × Z) ℂ}
    (hc : Carrier.Hom (P.tensor Q) (Q.tensor P) c) (hr : Carrier.Hom (P.tensor W) (W.tensor P) r)
    (hs : Carrier.Hom (Q.tensor W) (W.tensor Q) s) (pP : CPass R V P) (pQ : CPass R V Q)
    (pW : CPass R V W) (pPQ : CPass R V (P.tensor Q)) (pQP : CPass R V (Q.tensor P))
    (pPW : CPass R V (P.tensor W)) (pWP : CPass R V (W.tensor P)) (pQW : CPass R V (Q.tensor W))
    (pWQ : CPass R V (W.tensor Q)) (pP_QW : CPass R V (P.tensor (Q.tensor W)))
    (pPQ_W : CPass R V ((P.tensor Q).tensor W)) (pQP_W : CPass R V ((Q.tensor P).tensor W))
    (pQ_PW : CPass R V (Q.tensor (P.tensor W))) (pQ_WP : CPass R V (Q.tensor (W.tensor P)))
    (pQW_P : CPass R V ((Q.tensor W).tensor P)) (pP_WQ : CPass R V (P.tensor (W.tensor Q)))
    (pPW_Q : CPass R V ((P.tensor W).tensor Q)) (pWP_Q : CPass R V ((W.tensor P).tensor Q))
    (pW_PQ : CPass R V (W.tensor (P.tensor Q))) (pW_QP : CPass R V (W.tensor (Q.tensor P)))
    (pWQ_P : CPass R V ((W.tensor Q).tensor P))
    (hmat : Carrier.assocMat Z Y X * ((1 : Matrix Z Z ℂ) ⊗ₖ c) * (Carrier.assocMat Z X Y)ᴴ *
        (r ⊗ₖ (1 : Matrix Y Y ℂ)) * Carrier.assocMat X Z Y * ((1 : Matrix X X ℂ) ⊗ₖ s) =
      (s ⊗ₖ (1 : Matrix X X ℂ)) * Carrier.assocMat Y Z X * ((1 : Matrix Y Y ℂ) ⊗ₖ r) *
        (Carrier.assocMat Y X Z)ᴴ * (c ⊗ₖ (1 : Matrix Z Z ℂ)) * Carrier.assocMat X Y Z) :
    (FO R hV hp P pP ◁ tensorOpened R hV hp hs pQ pW pQW pW pQ pWQ) ≫
        (α_ (FO R hV hp P pP) (FO R hV hp W pW) (FO R hV hp Q pQ)).inv ≫
        (tensorOpened R hV hp hr pP pW pPW pW pP pWP ▷ FO R hV hp Q pQ) ≫
        (α_ (FO R hV hp W pW) (FO R hV hp P pP) (FO R hV hp Q pQ)).hom ≫
        (FO R hV hp W pW ◁ tensorOpened R hV hp hc pP pQ pPQ pQ pP pQP) ≫
        (α_ (FO R hV hp W pW) (FO R hV hp Q pQ) (FO R hV hp P pP)).inv =
      (α_ (FO R hV hp P pP) (FO R hV hp Q pQ) (FO R hV hp W pW)).inv ≫
        (tensorOpened R hV hp hc pP pQ pPQ pQ pP pQP ▷ FO R hV hp W pW) ≫
        (α_ (FO R hV hp Q pQ) (FO R hV hp P pP) (FO R hV hp W pW)).hom ≫
        (FO R hV hp Q pQ ◁ tensorOpened R hV hp hr pP pW pPW pW pP pWP) ≫
        (α_ (FO R hV hp Q pQ) (FO R hV hp W pW) (FO R hV hp P pP)).inv ≫
        (tensorOpened R hV hp hs pQ pW pQW pW pQ pWQ ▷ FO R hV hp P pP) := by
  have : IsIso (tripleL R hV hp W Q P pW pQ pP pWQ pWQ_P) := by unfold tripleL; infer_instance
  apply (cancel_mono (tripleL R hV hp W Q P pW pQ pP pWQ pWQ_P)).mp
  simp only [Category.assoc]
  rw [push_assocInv W Q P pW pQ pP pWQ pQP pWQ_P pW_QP,
    reassoc_of% (push_whiskerLeft W hc pW pP pQ pPQ pQ pP pQP pW_PQ pW_QP),
    reassoc_of% (push_assoc W P Q pW pP pQ pWP pPQ pWP_Q pW_PQ),
    reassoc_of% (push_whiskerRight Q hr pP pW pPW pW pP pWP pQ pPW_Q pWP_Q),
    reassoc_of% (push_assocInv P W Q pP pW pQ pPW pWQ pPW_Q pP_WQ),
    reassoc_of% (push_whiskerLeft P hs pP pQ pW pQW pW pQ pWQ pP_QW pP_WQ),
    push_whiskerRight P hs pQ pW pQW pW pQ pWQ pP pQW_P pWQ_P,
    reassoc_of% (push_assocInv Q W P pQ pW pP pQW pWP pQW_P pQ_WP),
    reassoc_of% (push_whiskerLeft Q hr pQ pP pW pPW pW pP pWP pQ_PW pQ_WP),
    reassoc_of% (push_assoc Q P W pQ pP pW pQP pPW pQP_W pQ_PW),
    reassoc_of% (push_whiskerRight W hc pP pQ pPQ pQ pP pQP pW pPQ_W pQP_W),
    reassoc_of% (push_assocInv P Q W pP pQ pW pPQ pQW pPQ_W pP_QW)]
  simp only [carrierHom_comp]
  congr 1
  apply carrierHom_congr
  simp only [Matrix.mul_assoc] at hmat ⊢
  exact hmat

end Opened

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

attribute [local instance] StrandComponent.positionGroup

namespace FineCodeData

variable (d : FineCodeData X CR CL) {n : ℕ} {sort : Fin (n + 2) → Bool} {k : ℕ}
  (R : d.codeFamily.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  (pass : ∀ p : Bool, PassesCarrier (d.codeFamily.compMulOf sort R.ι) R.unitCol
      (d.codeFamily.compPass (d.strandCarrier p) sort R.ι) (V * Vᴴ))

/-- The passage of the opened strand `p'` through the opened strand `l`, among the opened strands. -/
def fineLetterPass (p' l : Bool) :
    letterObj (openedLetters (d.strandLetters R hV hp pass)) p' ⊗
        letterObj (openedLetters (d.strandLetters R hV hp pass)) l ⟶
      letterObj (openedLetters (d.strandLetters R hV hp pass)) l ⊗
        letterObj (openedLetters (d.strandLetters R hV hp pass)) p' :=
  d.openedExch R hV hp pass p' l

/-- The fine letter passages are coisometries. -/
theorem fineLetterPass_unitary (p' l : Bool) :
    (d.fineDagger R hV hp pass).adjoint (d.fineLetterPass R hV hp pass p' l) ≫
      d.fineLetterPass R hV hp pass p' l = 𝟙 _ :=
  (d.openedExch_unitary R hV hp pass p' l).1

/-- The fine letter passages are isometries. -/
theorem fineLetterPass_unitary' (p' l : Bool) :
    d.fineLetterPass R hV hp pass p' l ≫
      (d.fineDagger R hV hp pass).adjoint (d.fineLetterPass R hV hp pass p' l) = 𝟙 _ :=
  (d.openedExch_unitary R hV hp pass p' l).2

/-- **The passages of the opened strand `p'` through every word of the opened strands.** -/
def fineDetector (p' : Bool) : DetectorPassage (d.fineDagger R hV hp pass) :=
  wordDetector (letterObj (openedLetters (d.strandLetters R hV hp pass)) p')
    (d.fineLetterPass R hV hp pass p') (d.fineLetterPass_unitary R hV hp pass p')
    (d.fineLetterPass_unitary' R hV hp pass p')

variable (hk : 0 < (cornerRefFrobenius hV).k)
  (full : ∀ s, d.codeFamily.slotCount sort s = Fintype.card (d.codeFamily.X s))
  (vacR : Fin (d.codeFamily.slotCount sort true)) (vacL : Fin (d.codeFamily.slotCount sort false))
  (hzR : Vᴴ * rightMulM (d.codeFamily.compMulOf sort R.ι) (slotIdem R true vacR (d.root true)) = Vᴴ)
  (hzL : Vᴴ * rightMulM (d.codeFamily.compMulOf sort R.ι) (slotIdem R false vacL (d.root false)) = Vᴴ)
  (hmin : ∀ z, PassingProj (d.codeFamily.compMulOf sort R.ι) R.unitCol R.specialDaggerFrobenius
      (d.strandPassages R) z → z * (V * Vᴴ) = V * Vᴴ ∨ z * (V * Vᴴ) = 0)

/-- **The detectors of the fine cut.** -/
def fineCutDetectors : CutDetectors (d.cutStrands R hV hp pass hk full vacR vacL hzR hzL hmin) where
  pass p T := match p with
    | true => (d.fineDetector R hV hp pass true).pass T
    | false => (d.fineDetector R hV hp pass false).pass T
  tensor p T T' := by cases p <;> exact (d.fineDetector R hV hp pass _).tensor T T'
  unit p := by cases p <;> exact (d.fineDetector R hV hp pass _).unit
  unitary p T := by cases p <;> exact (d.fineDetector R hV hp pass _).unitary T
  unitary' p T := by cases p <;> exact (d.fineDetector R hV hp pass _).unitary' T

/-- The passage of the first fine detector through the second strand is the twist. -/
theorem fineCutDetectors_twist :
    (d.fineCutDetectors R hV hp pass hk full vacR vacL hzR hzL hmin).pass false
        ((d.cutStrands R hV hp pass hk full vacR vacL hzR hzL hmin).strand true).A.obj =
      (d.cutStrands R hV hp pass hk full vacR vacL hzR hzL hmin).τ :=
  rfl

/-- The passage of the second fine detector through the first strand is the adjoint twist. -/
theorem fineCutDetectors_twistBack :
    (d.fineCutDetectors R hV hp pass hk full vacR vacL hzR hzL hmin).pass true
        ((d.cutStrands R hV hp pass hk full vacR vacL hzR hzL hmin).strand false).A.obj =
      (d.fineDagger R hV hp pass).adjoint (d.cutStrands R hV hp pass hk full vacR vacL hzR hzL hmin).τ :=
  d.openedExch_back R hV hp pass

/-- The fine detectors are natural for the fine multiplications. -/
theorem fine_natMul (p p' : Bool) :
    (d.fineDetector R hV hp pass p).Natural (d.fineAlgebra R hV hp pass p').mul :=
  d.mul_nat R hV hp pass p p'

/-- The fine detectors are natural for the fine units. -/
theorem fine_natUnit (p p' : Bool) :
    (d.fineDetector R hV hp pass p).Natural (d.fineAlgebra R hV hp pass p').unit :=
  d.unit_nat R hV hp pass p p'

/-- The fine detectors flip the units. -/
theorem fine_flipUnit (p : Bool) : ∀ T : BalObj (openedLetters (d.strandLetters R hV hp pass)),
    (d.fineDetector R hV hp pass p).UnitFlip (d.fineAlgebra R hV hp pass p).unit T
  | ⟨.empty⟩ => DetectorPassage.unitFlip_unit _ _
  | ⟨.letter l⟩ => d.unitFlip_strand R hV hp pass p l
  | ⟨.tensor U W⟩ => (fine_flipUnit p ⟨U⟩).tensor (fine_flipUnit p ⟨W⟩)

/-- The fine detectors flip the multiplications. -/
theorem fine_flipMul (p : Bool) : ∀ T : BalObj (openedLetters (d.strandLetters R hV hp pass)),
    (d.fineDetector R hV hp pass p).MulFlip (d.fineAlgebra R hV hp pass p).mul T
  | ⟨.empty⟩ => DetectorPassage.mulFlip_unit _ _
  | ⟨.letter l⟩ => by
    unfold DetectorPassage.MulFlip DetectorPassage.cablePass
    simp only [Category.assoc]
    exact d.mulFlip_strand R hV hp pass p l
  | ⟨.tensor U W⟩ => (fine_flipMul p ⟨U⟩).tensor (fine_flipMul p ⟨W⟩)

/-- With all slots present, the fine detectors are natural for the fine projections. -/
theorem fine_natProj (full : ∀ s, d.codeFamily.slotCount sort s = Fintype.card (d.codeFamily.X s))
    (p p' : Bool) (a : Fin (d.codeFamily.slotCount sort p')) :
    (d.fineDetector R hV hp pass p).Natural (d.fineProj R hV hp pass p' a) :=
  d.proj_nat R hV hp pass full p' p a

/-- The opened vacuum reader is the opening of the vacuum projection. -/
theorem fineProj_vac_eq (full : ∀ s, d.codeFamily.slotCount sort s = Fintype.card (d.codeFamily.X s))
    (p : Bool) (vac : Fin (d.codeFamily.slotCount sort p))
    (hz : Vᴴ * rightMulM (d.codeFamily.compMulOf sort R.ι) (slotIdem R p vac (d.root p)) = Vᴴ) :
    d.fineProj R hV hp pass p vac = carrierHom R hV hp (d.vacuumProj_hom p) (pass p) (pass p) := by
  apply BimCat.mat_injective
  rw [← bflat_letter_endo]
  refine (d.fineProj_vac_flat R hV hp pass full p vac hz).trans ?_
  rw [mat_carrierHom]
  rfl

/-- The vacuum of an opened strand passes every opened strand literally in the passing slot (Lemma 13.3). -/
theorem tensorOpened_exch_vacuum_passing (p l : Bool) :
    (carrierHom R hV hp (d.vacuumProj_hom p) (pass p) (pass p) ▷ FO R hV hp (d.strandCarrier l) (pass l)) ≫
        tensorOpened R hV hp (d.exch_hom p l) (pass p) (pass l) (d.pass_strands R hV hp pass p l) (pass l)
          (pass p) (d.pass_strands R hV hp pass l p) =
      tensorOpened R hV hp (d.exch_hom p l) (pass p) (pass l) (d.pass_strands R hV hp pass p l) (pass l)
          (pass p) (d.pass_strands R hV hp pass l p) ≫
        (FO R hV hp (d.strandCarrier l) (pass l) ◁ carrierHom R hV hp (d.vacuumProj_hom p) (pass p) (pass p)) := by
  have nl := nat_left (R := R) (hV := hV) (hp := hp) (d.strandCarrier l) (d.vacuumProj_hom p) (pass p) (pass p)
    (pass l) (d.pass_strands R hV hp pass p l) (d.pass_strands R hV hp pass p l)
  have nr := nat_right (R := R) (hV := hV) (hp := hp) (d.strandCarrier l) (d.vacuumProj_hom p) (pass l) (pass p)
    (pass p) (d.pass_strands R hV hp pass l p) (d.pass_strands R hV hp pass l p)
  apply (cancel_mono (carrierTensorIso R (d.strandCarrier l) (d.strandCarrier p) hV hp (pass l) (pass p)
    (d.pass_strands R hV hp pass l p)).hom).mp
  unfold tensorOpened
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [reassoc_of% nl, nr, Iso.inv_hom_id_assoc, carrierHom_comp, carrierHom_comp]
  congr 1
  apply carrierHom_congr
  exact d.exch_vacuumProj_passing p l

/-- With all slots present, the fine detectors flip the vacuum projection. -/
theorem fine_flipVac (full : ∀ s, d.codeFamily.slotCount sort s = Fintype.card (d.codeFamily.X s))
    (p : Bool) (vac : Fin (d.codeFamily.slotCount sort p))
    (hz : Vᴴ * rightMulM (d.codeFamily.compMulOf sort R.ι) (slotIdem R p vac (d.root p)) = Vᴴ) :
    ∀ T : BalObj (openedLetters (d.strandLetters R hV hp pass)),
      (d.fineDetector R hV hp pass p).EndoFlip (d.fineProj R hV hp pass p vac) T
  | ⟨.empty⟩ => DetectorPassage.endoFlip_unit _ _
  | ⟨.letter l⟩ => by
    unfold DetectorPassage.EndoFlip
    rw [d.fineProj_vac_eq R hV hp pass full p vac hz]
    exact d.tensorOpened_exch_vacuum_passing R hV hp pass p l
  | ⟨.tensor U W⟩ => (fine_flipVac full p vac hz ⟨U⟩).tensor (fine_flipVac full p vac hz ⟨W⟩)

/-- With all slots present, the vacuum is a left unit on the fine algebra. -/
theorem fine_vacuumLeft (full : ∀ s, d.codeFamily.slotCount sort s = Fintype.card (d.codeFamily.X s))
    (p : Bool) (vac : Fin (d.codeFamily.slotCount sort p))
    (hz : Vᴴ * rightMulM (d.codeFamily.compMulOf sort R.ι) (slotIdem R p vac (d.root p)) = Vᴴ) :
    (d.fineProj R hV hp pass p vac ▷ letterObj (openedLetters (d.strandLetters R hV hp pass)) p) ≫
        (d.fineDetector R hV hp pass p).pass (letterObj (openedLetters (d.strandLetters R hV hp pass)) p) ≫
        (d.fineDetector R hV hp pass p).pass (letterObj (openedLetters (d.strandLetters R hV hp pass)) p) =
      d.fineProj R hV hp pass p vac ▷ letterObj (openedLetters (d.strandLetters R hV hp pass)) p := by
  rw [d.fineProj_vac_eq R hV hp pass full p vac hz]
  exact d.tensorOpened_exch_self_vacuum_left R hV hp pass p

/-- With all slots present, the vacuum is a right unit on the fine algebra. -/
theorem fine_vacuumRight (full : ∀ s, d.codeFamily.slotCount sort s = Fintype.card (d.codeFamily.X s))
    (p : Bool) (vac : Fin (d.codeFamily.slotCount sort p))
    (hz : Vᴴ * rightMulM (d.codeFamily.compMulOf sort R.ι) (slotIdem R p vac (d.root p)) = Vᴴ) :
    (letterObj (openedLetters (d.strandLetters R hV hp pass)) p ◁ d.fineProj R hV hp pass p vac) ≫
        (d.fineDetector R hV hp pass p).pass (letterObj (openedLetters (d.strandLetters R hV hp pass)) p) ≫
        (d.fineDetector R hV hp pass p).pass (letterObj (openedLetters (d.strandLetters R hV hp pass)) p) =
      letterObj (openedLetters (d.strandLetters R hV hp pass)) p ◁ d.fineProj R hV hp pass p vac := by
  rw [d.fineProj_vac_eq R hV hp pass full p vac hz]
  exact d.tensorOpened_exch_self_vacuum_right R hV hp pass p

/-- Under the minimality hypothesis, unit endomorphisms of the fine category are scalars. -/
theorem fine_scalar (hk : 0 < (cornerRefFrobenius hV).k)
    (hmin : ∀ z, PassingProj (d.codeFamily.compMulOf sort R.ι) R.unitCol R.specialDaggerFrobenius
      (d.strandPassages R) z → z * (V * Vᴴ) = V * Vᴴ ∨ z * (V * Vᴴ) = 0)
    (z : 𝟙_ (BalObj (openedLetters (d.strandLetters R hV hp pass))) ⟶ 𝟙_ _)
    (hz : ∀ p, (d.fineDetector R hV hp pass p).Natural z) : ∃ a : ℂ, z = a • 𝟙 _ :=
  ⟨_, (d.codeExchange R hV hp pass).codeScalar hk hmin z hz⟩

/-- **The braid relation of three opened fine strands** (Lemma 15.16): the passage of the strand `p`
is natural for the passage of `p'` past `l`. -/
theorem fine_braid_letter (p p' l : Bool) :
    (d.fineDetector R hV hp pass p).Natural (d.fineLetterPass R hV hp pass p' l) := by
  unfold DetectorPassage.Natural
  simp only [fineDetector, wordDetector_pass_tensor, wordDetector_pass_letter, cablePass', Category.assoc]
  exact tensorOpened_braid3 (d.exch_hom p p') (d.exch_hom p l) (d.exch_hom p' l) (pass p) (pass p') (pass l)
    (d.pass_strands R hV hp pass p p') (d.pass_strands R hV hp pass p' p) (d.pass_strands R hV hp pass p l)
    (d.pass_strands R hV hp pass l p) (d.pass_strands R hV hp pass p' l) (d.pass_strands R hV hp pass l p')
    (passesCarrier_tensor R hV hp _ _ (pass p) (d.pass_strands R hV hp pass p' l))
    (passesCarrier_tensor R hV hp _ _ (d.pass_strands R hV hp pass p p') (pass l))
    (passesCarrier_tensor R hV hp _ _ (d.pass_strands R hV hp pass p' p) (pass l))
    (passesCarrier_tensor R hV hp _ _ (pass p') (d.pass_strands R hV hp pass p l))
    (passesCarrier_tensor R hV hp _ _ (pass p') (d.pass_strands R hV hp pass l p))
    (passesCarrier_tensor R hV hp _ _ (d.pass_strands R hV hp pass p' l) (pass p))
    (passesCarrier_tensor R hV hp _ _ (pass p) (d.pass_strands R hV hp pass l p'))
    (passesCarrier_tensor R hV hp _ _ (d.pass_strands R hV hp pass p l) (pass p'))
    (passesCarrier_tensor R hV hp _ _ (d.pass_strands R hV hp pass l p) (pass p'))
    (passesCarrier_tensor R hV hp _ _ (pass l) (d.pass_strands R hV hp pass p p'))
    (passesCarrier_tensor R hV hp _ _ (pass l) (d.pass_strands R hV hp pass p' p))
    (passesCarrier_tensor R hV hp _ _ (d.pass_strands R hV hp pass l p') (pass p))
    (braid3_of_probeHalfBraid (d.braid p p' l))

/-- **The braid relations of the opened fine strands on every word**: the passage of the strand `p` is
natural for the passage of `p'` through every word. -/
theorem fine_braid (p p' : Bool) : ∀ T : BalObj (openedLetters (d.strandLetters R hV hp pass)),
    (d.fineDetector R hV hp pass p).Natural ((d.fineDetector R hV hp pass p').pass T)
  | ⟨.empty⟩ => by
    change (d.fineDetector R hV hp pass p).Natural ((ρ_ _).hom ≫ (λ_ _).inv)
    refine DetectorPassage.natural_comp (DetectorPassage.natural_rightUnitor _) ?_
    have h := DetectorPassage.natural_adjoint (X := d.fineDetector R hV hp pass p)
      (DetectorPassage.natural_leftUnitor (letterObj (openedLetters (d.strandLetters R hV hp pass)) p'))
    rwa [(d.fineDagger R hV hp pass).adjoint_leftUnitor] at h
  | ⟨.letter l⟩ => d.fine_braid_letter R hV hp pass p p' l
  | ⟨.tensor U W⟩ => by
    change (d.fineDetector R hV hp pass p).Natural
      (cablePass' ((d.fineDetector R hV hp pass p').pass ⟨U⟩) ((d.fineDetector R hV hp pass p').pass ⟨W⟩))
    have ai : ∀ A B C : BalObj (openedLetters (d.strandLetters R hV hp pass)),
        (d.fineDetector R hV hp pass p).Natural (α_ A B C).inv := fun A B C => by
      have h := DetectorPassage.natural_adjoint (X := d.fineDetector R hV hp pass p)
        (DetectorPassage.natural_associator A B C)
      rwa [(d.fineDagger R hV hp pass).adjoint_associator] at h
    unfold cablePass'
    exact DetectorPassage.natural_comp (ai _ _ _) (DetectorPassage.natural_comp
      (DetectorPassage.natural_whiskerRight (fine_braid p p' ⟨U⟩) _) (DetectorPassage.natural_comp
        (DetectorPassage.natural_associator _ _ _) (DetectorPassage.natural_comp
          (DetectorPassage.natural_whiskerLeft _ (fine_braid p p' ⟨W⟩)) (ai _ _ _))))

/-- The detectors of the fine cut are the fine detectors. -/
theorem fineCutDetectors_X (p : Bool) :
    (d.fineCutDetectors R hV hp pass hk full vacR vacL hzR hzL hmin).X p = d.fineDetector R hV hp pass p := by
  cases p <;> rfl

/-- **The crossings of the fine cut** (Lemmas 15.16 and 15.17). -/
def fineCutCrossings : CutCrossings (d.cutStrands R hV hp pass hk full vacR vacL hzR hzL hmin) where
  toCutDetectors := d.fineCutDetectors R hV hp pass hk full vacR vacL hzR hzL hmin
  twist := d.fineCutDetectors_twist R hV hp pass hk full vacR vacL hzR hzL hmin
  twistBack := d.fineCutDetectors_twistBack R hV hp pass hk full vacR vacL hzR hzL hmin
  natMul p p' := by
    rw [d.fineCutDetectors_X]
    cases p' <;> exact d.fine_natMul R hV hp pass p _
  natUnit p p' := by
    rw [d.fineCutDetectors_X]
    cases p' <;> exact d.fine_natUnit R hV hp pass p _
  natProj p p' g := by
    rw [d.fineCutDetectors_X]
    cases p' <;> exact d.fine_natProj R hV hp pass full p _ g
  braid p p' T := by
    rw [d.fineCutDetectors_X]
    cases p' <;> exact d.fine_braid R hV hp pass p _ T
  flipUnit p T := by
    cases p <;> exact d.fine_flipUnit R hV hp pass _ T
  flipMul p T := by
    cases p <;> exact d.fine_flipMul R hV hp pass _ T
  flipVac p T := by
    cases p
    · exact d.fine_flipVac R hV hp pass full false vacL hzL T
    · exact d.fine_flipVac R hV hp pass full true vacR hzR T
  vacuumLeft p := by
    cases p
    · exact d.fine_vacuumLeft R hV hp pass full false vacL hzL
    · exact d.fine_vacuumLeft R hV hp pass full true vacR hzR
  vacuumRight p := by
    cases p
    · exact d.fine_vacuumRight R hV hp pass full false vacL hzL
    · exact d.fine_vacuumRight R hV hp pass full true vacR hzR
  scalar z hz := by
    simp only [d.fineCutDetectors_X] at hz
    exact d.fine_scalar R hV hp pass hk hmin z hz

end FineCodeData

end SymPlGH.Evaluation.Odd.Fine
