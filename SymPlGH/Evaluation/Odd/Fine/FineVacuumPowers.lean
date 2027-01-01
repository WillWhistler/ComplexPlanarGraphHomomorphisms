module

public import SymPlGH.Evaluation.Odd.Fine.CodedRepeat
public import SymPlGH.Evaluation.Odd.Fine.FineCodeStrandPass
public import SymPlGH.Evaluation.Odd.Fine.FineCodesPass
public import SymPlGH.Evaluation.Odd.Fine.FineExchangeMembers
public import SymPlGH.Evaluation.Odd.Fine.FineCopy
public import SymPlGH.Evaluation.Odd.Fine.FineReader
public import SymPlGH.Evaluation.Odd.Fine.FineCupClosures
public import SymPlGH.Evaluation.Odd.Fine.HostCable

@[expose] public section

attribute [local simp] Function.swap

/-!
# The powers of the diagram `G` of the vacuum at the fine cut (Lemma 15.17, Section 13, Lemmas 13.19 and 15.16)

Lemma 15.17, Section 13 (the powers rule), Lemma 13.19 (the actual maps at a fixed
boundary lie on finitely many rays), Lemma 15.16 (the passages of the copies).

The vacuum projection `Π_0 = Π_vac(D_R) ⊗ Π_vac(D_L)` of the host is read at the vacuum positions of the two opened
codes, so it is coded at one point of the two codes side by side (`codePair`, with the pair points of their positions,
`pairClass`: the point class of the opened bank with those points). The class contains:

* the COPY of the pair points, the two COPYs with the passage of the copies of `D_R`'s code through `D_L`'s code
  exchanging the middle factors (`pairClass_copy_mem`, `pairClass_copy_point`), and their counit
  (`pairClass_counit_mem`, `pairClass_counit_point`);
* the passages of the pair points through the strands and through the codes (`pairPassStrand`, `pairPassHost`,
  `pairPassCode`, `pairPassSelf`), from the passages of the copies of either code through either strand and either
  code;
* the product, the unit and the cable of the host (`pairClass_hostMul_mem`, `pairClass_hostUnit_mem`,
  `pairClass_hostCable_mem`), from the products, units and exchanges of the strands;
* and it is closed under adjoints, with finitely many rays at every boundary (`bankPointClass_finite_hom`).

The vacuum projection is coded at the pair point `(vac_R, vac_L)` through the two readers (`pairClass_vacE`), and is
self-adjoint. So the diagram `G` of the vacuum is coded at that point and its positive powers lie on finitely many
rays (`finitePowerRays_vacDiagram`). The diagram of the crossings of the fine cut is that diagram read among the opened
strands, so it has finitely many power rays (`fineCut_vacG_powers`), and the vacuum of the fine cut is a range vacuum
of the host and a vacuum centre of its crossings with no further hypothesis (`exists_fineVacuumRangeCentre_at`,
`exists_fineCutVacuumCentre_at`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Symmetric SymPlGH.CopyPartition
  SymPlGH.TwoSorted SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Even.Record
open SymPlGH.Evaluation.Odd.Selection (VacuumBlocksRead)

attribute [local instance] StrandComponent.positionGroup

universe u v

section Twist

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {K : C} {P : Type} {q : P → (𝟙_ C ⟶ K)}

/-- **The twist through a member is a member.** -/
theorem PointClass.twist_mem (L : PointClass K P q) {A B X Y X' Y' : C} {φ : X ⊗ Y ⟶ Y' ⊗ X'} (hφ : L.mem φ) :
    L.mem (twist A B φ) :=
  L.comp (L.associator_hom _ _ _) (L.comp (L.tensorHom (L.id_mem A) (L.comp (L.associator_inv _ _ _)
    (L.comp (L.tensorHom hφ (L.id_mem B)) (L.associator_hom _ _ _)))) (L.associator_inv _ _ _))

end Twist

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCodeData

variable (d : FineCodeData X CR CL) {n : ℕ} {sort : Fin (n + 2) → Bool} {k : ℕ}
  (R : d.codeFamily.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  (pass : ∀ p : Bool, PassesCarrier (d.codeFamily.compMulOf sort R.ι) R.unitCol
      (d.codeFamily.compPass (d.strandCarrier p) sort R.ι) (V * Vᴴ))

/-- **The point class of an opened bank has finitely many rays at every boundary** (Lemma 13.19). -/
theorem bankPointClass_finite_hom (B : OpenedBank R hV hp (d.codeCar sort) (d.code_word_pass R hV hp pass))
    (p : Bool) (Xw Yw : BalObj (openedLetters (d.codeLetters R hV hp pass))) :
    (projectiveRay ℂ '' {f : Xw ⟶ Yw | (d.bankPointClass R hV hp pass B p).mem f}).Finite := by
  have hfin := wordAct_finite R hV hp (d.codeCar sort) (d.code_word_pass R hV hp pass) B (wd Xw) (wd Yw)
  refine ((hfin.image (fun l => l.map (fromWordsLin Xw Yw))).insert ⊥).subset ?_
  rintro _ ⟨f, ⟨c, g, hg, rfl⟩, rfl⟩
  by_cases h0 : c = 0 ∨ g = 0
  · left
    rcases h0 with h0 | h0 <;> simp [projectiveRay, h0, fromWords_zero]
  · right
    rw [not_or] at h0
    refine ⟨ℂ ∙ g, ⟨g, hg, h0.2, rfl⟩, ?_⟩
    change Submodule.map (fromWordsLin Xw Yw) (ℂ ∙ g) = projectiveRay ℂ (c • fromWords g)
    rw [Submodule.map_span, Set.image_singleton, projectiveRay,
      Submodule.span_singleton_smul_eq (IsUnit.mk0 _ h0.1)]
    rfl

/-- The two opened codes side by side. -/
abbrev codePair : BalObj (openedLetters (d.codeLetters R hV hp pass)) :=
  d.codeLine R hV hp pass true ⊗ d.codeLine R hV hp pass false

/-- The pair points of the positions of the two opened codes. -/
abbrev codePairPos : Fin (d.codeFamily.slotCount sort true) × Fin (d.codeFamily.slotCount sort false) →
    (𝟙_ (BalObj (openedLetters (d.codeLetters R hV hp pass))) ⟶ d.codePair R hV hp pass) :=
  pairPoints (d.codePos R hV hp pass true) (d.codePos R hV hp pass false)

variable (full : ∀ s, d.codeFamily.slotCount sort s = Fintype.card (d.codeFamily.X s))

/-- **The pair class**: the point class of the opened bank of the fine strands, with the pair points of the two
opened codes. -/
def pairClass : PointClass (d.codePair R hV hp pass)
    (Fin (d.codeFamily.slotCount sort true) × Fin (d.codeFamily.slotCount sort false)) (d.codePairPos R hV hp pass) :=
  (d.bankPointClass R hV hp pass (d.fineOpenedBank R hV hp pass full) true).recode _ _ _

/-- The pair class is closed under adjoints. -/
theorem pairClass_adjoint {Xw Yw : BalObj (openedLetters (d.codeLetters R hV hp pass))} {f : Xw ⟶ Yw}
    (h : (d.pairClass R hV hp pass full).mem f) :
    (d.pairClass R hV hp pass full).mem ((d.codeDagger R hV hp pass).adjoint f) :=
  bankPointClass_adjoint (d.fineOpenedBank R hV hp pass full) true h

/-- **The pair points pass a strand**: the copies of either code pass it. -/
def pairPassStrand (p : Bool) : (d.pairClass R hV hp pass full).PointPass (d.strandLine R hV hp pass p) :=
  pairPointPass _ (copiesPass (d.codeDagger R hV hp pass) (d.codePos R hV hp pass true) (d.strandLine R hV hp pass p))
    (d.codePassStrand_act R hV hp pass full true p)
    (fun a => copiesPass_point (d.codePos_orth R hV hp pass true) _ a)
    (copiesPass (d.codeDagger R hV hp pass) (d.codePos R hV hp pass false) (d.strandLine R hV hp pass p))
    (d.codePassStrand_act R hV hp pass full false p)
    (fun b => copiesPass_point (d.codePos_orth R hV hp pass false) _ b)

/-- **The pair points pass the host.** -/
def pairPassHost : (d.pairClass R hV hp pass full).PointPass (d.hostWord R hV hp pass) :=
  (d.pairClass R hV hp pass full).passTensor (d.pairPassStrand R hV hp pass full true)
    (d.pairPassStrand R hV hp pass full false)

/-- **The pair points pass a code**: the copies of either code pass it. -/
def pairPassCode (p : Bool) : (d.pairClass R hV hp pass full).PointPass (d.codeLine R hV hp pass p) :=
  pairPointPass _ (copiesPass (d.codeDagger R hV hp pass) (d.codePos R hV hp pass true) (d.codeLine R hV hp pass p))
    (d.codePassCode_act R hV hp pass full true p)
    (fun a => copiesPass_point (d.codePos_orth R hV hp pass true) _ a)
    (copiesPass (d.codeDagger R hV hp pass) (d.codePos R hV hp pass false) (d.codeLine R hV hp pass p))
    (d.codePassCode_act R hV hp pass full false p)
    (fun b => copiesPass_point (d.codePos_orth R hV hp pass false) _ b)

/-- **The pair points pass the two codes side by side.** -/
def pairPassSelf : (d.pairClass R hV hp pass full).PointPass (d.codePair R hV hp pass) :=
  (d.pairClass R hV hp pass full).passTensor (d.pairPassCode R hV hp pass full true)
    (d.pairPassCode R hV hp pass full false)

/-- The COPY of the pair points: the two COPYs, the copies of the code of `D_R` passing the code of `D_L`. -/
abbrev pairCopyMap : d.codePair R hV hp pass ⟶ d.codePair R hV hp pass ⊗ d.codePair R hV hp pass :=
  pairCopy (copiesCopy (d.codeDagger R hV hp pass) (d.codePos R hV hp pass true))
    (copiesCopy (d.codeDagger R hV hp pass) (d.codePos R hV hp pass false))
    (copiesPass (d.codeDagger R hV hp pass) (d.codePos R hV hp pass true) (d.codeLine R hV hp pass false))

/-- The pair COPY is in the pair class. -/
theorem pairClass_copy_mem : (d.pairClass R hV hp pass full).mem (d.pairCopyMap R hV hp pass) :=
  (d.pairClass R hV hp pass full).comp
    ((d.pairClass R hV hp pass full).tensorHom (d.copy_act R hV hp pass full true) (d.copy_act R hV hp pass full false))
    ((d.pairClass R hV hp pass full).midExchange_mem (d.codePassCode_act R hV hp pass full true false))

/-- The pair COPY sends each pair position to its tensor square. -/
theorem pairClass_copy_point (w : Fin (d.codeFamily.slotCount sort true) × Fin (d.codeFamily.slotCount sort false)) :
    d.codePairPos R hV hp pass w ≫ d.pairCopyMap R hV hp pass =
      ptensor (d.codePairPos R hV hp pass w) (d.codePairPos R hV hp pass w) :=
  pairCopy_point (copiesCopy_point (d.codePos_orth R hV hp pass true))
    (copiesCopy_point (d.codePos_orth R hV hp pass false))
    (fun a _ => ptensor_pass_swap _ _ _ (copiesPass_point (d.codePos_orth R hV hp pass true) _ a)) w

/-- The counit of the pair points. -/
abbrev pairCounitMap : d.codePair R hV hp pass ⟶ 𝟙_ _ :=
  pairCounit (copiesCounit (d.codeDagger R hV hp pass) (d.codePos R hV hp pass true))
    (copiesCounit (d.codeDagger R hV hp pass) (d.codePos R hV hp pass false))

/-- The pair counit is in the pair class. -/
theorem pairClass_counit_mem : (d.pairClass R hV hp pass full).mem (d.pairCounitMap R hV hp pass) :=
  (d.pairClass R hV hp pass full).comp
    ((d.pairClass R hV hp pass full).tensorHom (d.counit_act R hV hp pass full true)
      (d.counit_act R hV hp pass full false))
    ((d.pairClass R hV hp pass full).leftUnitor_hom _)

/-- The pair counit sends each pair position to one. -/
theorem pairClass_counit_point (w : Fin (d.codeFamily.slotCount sort true) × Fin (d.codeFamily.slotCount sort false)) :
    d.codePairPos R hV hp pass w ≫ d.pairCounitMap R hV hp pass = 𝟙 _ :=
  pairCounit_point (copiesCounit_point (d.codePos_orth R hV hp pass true))
    (copiesCounit_point (d.codePos_orth R hV hp pass false)) w

/-- **The vacuum projection of the host is coded at the pair point of the vacuum positions**: the two readers
at the two positions. -/
theorem pairClass_vacE (vacR : Fin (d.codeFamily.slotCount sort true))
    (vacL : Fin (d.codeFamily.slotCount sort false)) :
    (d.pairClass R hV hp pass full).CodedRep (vacR, vacL)
      (d.codeProj R hV hp pass true vacR ⊗ₘ d.codeProj R hV hp pass false vacL) := by
  have hR : (d.pairClass R hV hp pass full).CodedRep (vacR, vacL) (d.codeProj R hV hp pass true vacR) := by
    rw [← copiesReader_point (d.codePos_orth R hV hp pass true) _ (d.codeProj R hV hp pass true) vacR]
    exact codedRep_fst (L := d.pairClass R hV hp pass full) (d.counit_act R hV hp pass full false)
      (copiesCounit_point (d.codePos_orth R hV hp pass false)) _ (d.reader_act R hV hp pass full true) vacR vacL
  have hL : (d.pairClass R hV hp pass full).CodedRep (vacR, vacL) (d.codeProj R hV hp pass false vacL) := by
    rw [← copiesReader_point (d.codePos_orth R hV hp pass false) _ (d.codeProj R hV hp pass false) vacL]
    exact codedRep_snd (L := d.pairClass R hV hp pass full) (d.counit_act R hV hp pass full true)
      (copiesCounit_point (d.codePos_orth R hV hp pass true)) _ (d.reader_act R hV hp pass full false) vacR vacL
  exact hR.tensorHom (d.pairPassStrand R hV hp pass full true) hL

/-- The vacuum projection of the host is self-adjoint. -/
theorem vacE_adjoint (vacR : Fin (d.codeFamily.slotCount sort true))
    (vacL : Fin (d.codeFamily.slotCount sort false)) :
    (d.codeDagger R hV hp pass).adjoint (d.codeProj R hV hp pass true vacR ⊗ₘ d.codeProj R hV hp pass false vacL) =
      d.codeProj R hV hp pass true vacR ⊗ₘ d.codeProj R hV hp pass false vacL := by
  rw [MonoidalCategory.tensorHom_def, (d.codeDagger R hV hp pass).adjoint_comp,
    (d.codeDagger R hV hp pass).adjoint_whiskerRight, (d.codeDagger R hV hp pass).adjoint_whiskerLeft,
    d.codeProj_adjoint, d.codeProj_adjoint]
  exact whisker_exchange _ _

/-- **The product of the host is a member**: the passage `τ` of `D_L` through `D_R` and the two products. -/
theorem pairClass_hostMul_mem : (d.pairClass R hV hp pass full).mem
    (SymPlGH.Evaluation.Odd.Fine.twist (d.strandLine R hV hp pass true) (d.strandLine R hV hp pass false)
        (d.openedExch R hV hp pass false true) ≫
      ((d.codeAlgebra R hV hp pass true).mul ⊗ₘ (d.codeAlgebra R hV hp pass false).mul)) :=
  (d.pairClass R hV hp pass full).comp
    ((d.pairClass R hV hp pass full).twist_mem (d.exch_act R hV hp pass full true false true))
    ((d.pairClass R hV hp pass full).tensorHom (d.mul_act R hV hp pass full true) (d.mul_act R hV hp pass full false))

/-- **The unit of the host is a member.** -/
theorem pairClass_hostUnit_mem : (d.pairClass R hV hp pass full).mem
    ((λ_ (𝟙_ (BalObj (openedLetters (d.codeLetters R hV hp pass))))).inv ≫
      ((d.codeAlgebra R hV hp pass true).unit ⊗ₘ (d.codeAlgebra R hV hp pass false).unit)) :=
  (d.pairClass R hV hp pass full).comp ((d.pairClass R hV hp pass full).leftUnitor_inv _)
    ((d.pairClass R hV hp pass full).tensorHom (d.unit_act R hV hp pass full true) (d.unit_act R hV hp pass full false))

/-- **The passage of a strand through the host is a member**: the cable of its exchanges with the two strands. -/
theorem pairClass_detector_mem (p : Bool) : (d.pairClass R hV hp pass full).mem
    (((d.codeExchange R hV hp pass).detector p).pass (d.hostWord R hV hp pass)) := by
  change (d.pairClass R hV hp pass full).mem
    (cablePass' (d.openedExch R hV hp pass p true) (d.openedExch R hV hp pass p false))
  unfold cablePass'
  exact (d.pairClass R hV hp pass full).comp ((d.pairClass R hV hp pass full).associator_inv _ _ _)
    ((d.pairClass R hV hp pass full).comp
      ((d.pairClass R hV hp pass full).whiskerRight (d.exch_act R hV hp pass full true p true) _)
      ((d.pairClass R hV hp pass full).comp ((d.pairClass R hV hp pass full).associator_hom _ _ _)
        ((d.pairClass R hV hp pass full).comp
          ((d.pairClass R hV hp pass full).whiskerLeft _ (d.exch_act R hV hp pass full true p false))
          ((d.pairClass R hV hp pass full).associator_inv _ _ _))))

/-- **The cable of the host is a member.** -/
theorem pairClass_hostCable_mem : (d.pairClass R hV hp pass full).mem (d.hostCableWord R hV hp pass) := by
  unfold hostCableWord
  exact (d.pairClass R hV hp pass full).comp ((d.pairClass R hV hp pass full).associator_hom _ _ _)
    ((d.pairClass R hV hp pass full).comp
      ((d.pairClass R hV hp pass full).whiskerLeft _ (d.pairClass_detector_mem R hV hp pass full false))
      ((d.pairClass R hV hp pass full).comp ((d.pairClass R hV hp pass full).associator_inv _ _ _)
        ((d.pairClass R hV hp pass full).comp
          ((d.pairClass R hV hp pass full).whiskerRight (d.pairClass_detector_mem R hV hp pass full true) _)
          ((d.pairClass R hV hp pass full).associator_hom _ _ _))))

include full in
/-- **The positive powers of the diagram `G` of the vacuum of the host lie on finitely many rays** (Lemma 15.17),
among the opened strands and codes. -/
theorem vacDiagram_powers (vacR : Fin (d.codeFamily.slotCount sort true))
    (vacL : Fin (d.codeFamily.slotCount sort false)) (κ : ℝ) :
    (projectiveRay ℂ '' Set.range fun n : ℕ => (End.of (vacDiagram (d.codeDagger R hV hp pass)
      (d.codeProj R hV hp pass true vacR ⊗ₘ d.codeProj R hV hp pass false vacL)
      (SymPlGH.Evaluation.Odd.Fine.twist (d.strandLine R hV hp pass true) (d.strandLine R hV hp pass false)
          (d.openedExch R hV hp pass false true) ≫
        ((d.codeAlgebra R hV hp pass true).mul ⊗ₘ (d.codeAlgebra R hV hp pass false).mul))
      ((λ_ (𝟙_ (BalObj (openedLetters (d.codeLetters R hV hp pass))))).inv ≫
        ((d.codeAlgebra R hV hp pass true).unit ⊗ₘ (d.codeAlgebra R hV hp pass false).unit))
      (d.hostCableWord R hV hp pass) κ) ^ (n + 1)).asHom).Finite :=
  finitePowerRays_vacDiagram (fun h => d.pairClass_adjoint R hV hp pass full h)
    (d.pairClass_vacE R hV hp pass full vacR vacL) (d.vacE_adjoint R hV hp pass vacR vacL)
    (d.pairClass_hostMul_mem R hV hp pass full) (d.pairClass_hostUnit_mem R hV hp pass full)
    (d.pairClass_hostCable_mem R hV hp pass full) (d.pairPassHost R hV hp pass full) κ
    (d.pairClass_counit_mem R hV hp pass full) (d.pairClass_counit_point R hV hp pass)
    (d.pairClass_copy_mem R hV hp pass full) (d.pairClass_copy_point R hV hp pass)
    (d.pairPassSelf R hV hp pass full)
    (d.bankPointClass_finite_hom R hV hp pass (d.fineOpenedBank R hV hp pass full) true _ _)

variable (hk : 0 < (cornerRefFrobenius hV).k)
  (vacR : Fin (d.codeFamily.slotCount sort true)) (vacL : Fin (d.codeFamily.slotCount sort false))
  (hzR : Vᴴ * rightMulM (d.codeFamily.compMulOf sort R.ι) (slotIdem R true vacR (d.root true)) = Vᴴ)
  (hzL : Vᴴ * rightMulM (d.codeFamily.compMulOf sort R.ι) (slotIdem R false vacL (d.root false)) = Vᴴ)
  (hmin : ∀ z, PassingProj (d.codeFamily.compMulOf sort R.ι) R.unitCol R.specialDaggerFrobenius
      (d.strandPassages R) z → z * (V * Vᴴ) = V * Vᴴ ∨ z * (V * Vᴴ) = 0)

/-- **The maps of the host among the opened strands are maps among the opened strands and codes**: the hom spaces
of the host word are the same bimodule maps. -/
def hostHomCode : ((d.cutStrands R hV hp pass hk full vacR vacL hzR hzL hmin).hostObj ⟶
      (d.cutStrands R hV hp pass hk full vacR vacL hzR hzL hmin).hostObj) →ₗ[ℂ]
    (d.hostWord R hV hp pass ⟶ d.hostWord R hV hp pass) where
  toFun f := f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **The diagram `G` of the crossings of the fine cut is the diagram of the vacuum read among the opened strands and
codes.** -/
theorem hostHomCode_vacG :
    d.hostHomCode R hV hp pass full hk vacR vacL hzR hzL hmin
        (d.fineCutCrossings R hV hp pass hk full vacR vacL hzR hzL hmin).vacG =
      vacDiagram (d.codeDagger R hV hp pass)
        (d.codeProj R hV hp pass true vacR ⊗ₘ d.codeProj R hV hp pass false vacL)
        (SymPlGH.Evaluation.Odd.Fine.twist (d.strandLine R hV hp pass true) (d.strandLine R hV hp pass false)
            (d.openedExch R hV hp pass false true) ≫
          ((d.codeAlgebra R hV hp pass true).mul ⊗ₘ (d.codeAlgebra R hV hp pass false).mul))
        ((λ_ (𝟙_ (BalObj (openedLetters (d.codeLetters R hV hp pass))))).inv ≫
          ((d.codeAlgebra R hV hp pass true).unit ⊗ₘ (d.codeAlgebra R hV hp pass false).unit))
        (d.hostCableWord R hV hp pass)
        (Real.sqrt (((d.cutStrands R hV hp pass hk full vacR vacL hzR hzL hmin).KR.s : ℝ) *
          (d.cutStrands R hV hp pass hk full vacR vacL hzR hzL hmin).KL.s)) :=
  rfl

/-- **The positive powers of the diagram `G` of the vacuum of the fine cut lie on finitely many rays** (Lemma 15.17:
its serial powers are actual at one boundary). -/
theorem fineCut_vacG_powers :
    (projectiveRay ℂ '' Set.range fun n : ℕ =>
      (End.of (d.fineCutCrossings R hV hp pass hk full vacR vacL hzR hzL hmin).vacG ^ (n + 1)).asHom).Finite := by
  refine finitePowerRays_of_linearMap (d.hostHomCode R hV hp pass full hk vacR vacL hzR hzL hmin)
    (fun _ _ h => h) (fun _ _ => rfl) _ ?_
  rw [d.hostHomCode_vacG R hV hp pass full hk vacR vacL hzR hzL hmin]
  exact d.vacDiagram_powers R hV hp pass full vacR vacL _

/-- **The vacuum of the fine cut on the range of its vacuum projection**, as a `CutVacuumCentre` of the crossings of
the fine cut. -/
theorem exists_fineCutVacuumCentre_at :
    ∃ (W : CutVacuumCentre (d.fineCutCrossings R hV hp pass hk full vacR vacL hzR hzL hmin).toCutCrossingsCore)
      (B : VacuumBlocksRead), W.V.dB = (B.dB : ℝ) :=
  d.exists_fineCutVacuumCentre_of_powers R hV hp pass hk full vacR vacL hzR hzL hmin
    (d.fineCut_vacG_powers R hV hp pass full hk vacR vacL hzR hzL hmin)

end FineCodeData

end SymPlGH.Evaluation.Odd.Fine
