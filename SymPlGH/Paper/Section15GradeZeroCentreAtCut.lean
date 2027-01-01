module

public import SymPlGH.Paper.Section15GradeZeroCentreLabels
public import SymPlGH.Paper.Section15CentreCutCopiesAt
public import SymPlGH.Paper.Section15CentreReaderReal
public import SymPlGH.Evaluation.Odd.Fine.FineCupClosures
public import SymPlGH.Evaluation.Odd.Fine.FineVacuumPowers
public import SymPlGH.Evaluation.Odd.Fine.FineCutCarried

/-!
# Lemma 15.63 at a fine cut: `Z` realisable and the centre an even equality structure whose labels are the summands

At a component `c` of the fine opening the grade-zero algebra is the vacuum of the cut: the host `F_R ⊗ F_L` cut by
`Π₀ = P₀ ⊗ P₀`, with the product `(s_R s_L)^{1/2} (Π₀ ⊗ Π₀) m Π₀`, the unit `(s_R s_L)^{-1/2} η` and the restricted
passage of the host through itself. Its centre projection is `Z = sepMorW m η s` (`vacZ`).

* `FineCut.vacZ_realizable`: **`Z` is realisable**: it is a map of the words of the fine strands carried by every
  realization under which the structure maps of the fine cut are realizable (`FineCut.Realizable`), among them the
  realization at the corner of the numbered centre-refined reference;
* `FineCut.centre_equalityStructure`: **the centre is an even equality structure whose labels are the summands**: in
  the unitary super fibre `ω` of the vacuum ranges of the cut (signed coordinates), the reading of the separability
  projection of the vacuum is `Z` on the host, and the vacuum read in `ω` satisfies `CentreEqualityStructure`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted
  SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Frames
  SymPlGH.Decision.Spaces.Sharp SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Fibres
  SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.IdempotentCompletion

attribute [local instance] StrandComponent.positionGroup

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear IdempotentCompletion.symmetric

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T} {d : FineCodeData X CR CL}

section Generic

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C}

/-- **The centre of the vacuum of a cut, read in its super fibre**: with equal closures of the strand cups and finite
power rays of the diagram `G` on the host, in the unitary super fibre `ω` of the vacuum ranges the separability
projection of the vacuum reads on the host as `Z = sepMorW m η s`, and the vacuum is an even equality structure whose
labels are its summands. -/
theorem _root_.SymPlGH.Evaluation.Odd.Fine.VacuumCrossings.centre_equalityStructure {K : CutVacua D}
    (Cr : VacuumCrossings K) (rows : ∀ X : C, D.toComplexDagger.RowState X)
    (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)) (hclos : Cr.CupClosures)
    (hG : (projectiveRay ℂ '' Set.range fun n : ℕ => (End.of Cr.vacG ^ (n + 1)).asHom).Finite) :
    ∃ ω : UnitarySuperFibre (CentralRanges Cr.detectorRanges.tcRangeCentralLetters) Cr.vacDagger,
      Cr.vacuumReading rows fin (sepMor Cr.vacDagger (Cr.vacuumPassage rows fin).mul (Cr.vacuumPassage rows fin).unit) =
        Cr.vacZ ∧
      CentreEqualityStructure ω (Cr.vacuumPassage rows fin).toFrobeniusAlgebra := by
  obtain ⟨ω⟩ := Cr.exists_vacuumFibre rows fin
  have hG' := finitePowerRays_of_reading ω (Cr.vacuumReading rows fin) (Cr.vacuumReading_injective rows fin)
    (Cr.vacuumReading_comp rows fin) (centreDiagram (Cr.vacuumPassage rows fin).toFrobeniusAlgebra)
    (by rw [Cr.reading_centreDiagram rows fin]; exact hG)
  exact ⟨ω, Cr.reading_sepMor rows fin, centre_equalityStructure_of_reading ω _
    (Cr.vacuum_unitNorm rows fin ω hclos) (Cr.vacuum_n_ne_zero rows fin ω) hG'⟩

end Generic

namespace FineCut

section Realizable

variable {Y : Type} [Fintype Y] [DecidableEq Y] {m : Matrix Y (Y × Y) ℂ} {η : Matrix Y Unit ℂ}
  {r' : ℕ} {V' : Matrix Y (Fin r') ℂ} {laws : SpecialDaggerFrobeniusMatrix m η 1}
  {std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace}
  {hV' : CornerData (regularAlg m laws) V'} {hp' : V' * V'ᴴ ∈ regularAlg m laws}
  {Dl : Bool → OpenedLetterData laws std hV' hp'} {hk' : 0 < (cornerRefFrobenius hV').k}

/-- **The centre projection `Z` of the vacuum of a fine cut is realisable**: every realization under which the
structure maps of the fine cut are realizable carries `Z`. -/
theorem vacZ_realizable (c : SymPlGH.Evaluation.Odd.Fine.FineCut d) {B : c.Bridge Dl hk'} (hB : c.Realizable B) :
    B.Nat c.crossings.toVacuum.vacZ := by
  have hlp : ∀ p l, B.Nat (d.fineLetterPass c.R c.hV c.hp c.pass p l) := fun p l => by
    cases p
    · exact hB.pass false l
    · exact hB.pass true l
  have hD : ∀ p T, B.Nat ((d.fineDetector c.R c.hV c.hp c.pass p).pass T) := fun p T =>
    B.nat_detPass _ _ (hlp p) _ _ T
  have hX : ∀ p T, B.Nat ((c.crossings.toVacuum.Xs p).pass T) := fun p T => by
    cases p
    · exact hD false T
    · exact hD true T
  have hE : B.Nat c.strands.toVacua.vacE := B.nat_tensorHom (hB.projR c.strands.KR.vac) (hB.projL c.strands.KL.vac)
  have hTw : B.Nat (SymPlGH.Evaluation.Odd.Fine.twist c.strands.toVacua.KR.A.obj c.strands.toVacua.KL.A.obj
      c.strands.toVacua.τ) :=
    B.nat_comp (B.nat_assoc _ _ _) (B.nat_comp (B.nat_tensorHom (B.nat_id _) (B.nat_comp
      (B.nat_assoc_inv _ _ _) (B.nat_comp (B.nat_tensorHom hB.tau (B.nat_id _)) (B.nat_assoc _ _ _))))
      (B.nat_assoc_inv _ _ _))
  have hHM : B.Nat c.strands.toVacua.hostMul := B.nat_comp hTw (B.nat_tensorHom hB.mulR hB.mulL)
  have hVM : B.Nat c.strands.toVacua.vacMul :=
    B.nat_smul _ (B.nat_comp (B.nat_tensorHom hE hE) (B.nat_comp hHM hE))
  have hVU : B.Nat c.strands.toVacua.vacUnit :=
    B.nat_smul _ (B.nat_comp (B.nat_leftUnitor_inv _) (B.nat_tensorHom hB.unitR hB.unitL))
  have hCab : B.Nat c.crossings.toVacuum.hostCable :=
    B.nat_comp (B.nat_assoc _ _ _) (B.nat_comp (B.nat_whiskerLeft _ (hX false _)) (B.nat_comp
      (B.nat_assoc_inv _ _ _) (B.nat_comp (B.nat_whiskerRight _ (hX true _)) (B.nat_assoc _ _ _))))
  have hS : B.Nat c.crossings.toVacuum.vacSelf :=
    B.nat_comp (B.nat_tensorHom hE hE) (B.nat_comp hCab (B.nat_tensorHom hE hE))
  exact B.nat_comp (B.nat_leftUnitor_inv _) (B.nat_comp (B.nat_whiskerRight _ (B.nat_comp hVU (B.nat_adjoint hVM)))
    (B.nat_comp (B.nat_assoc _ _ _) (B.nat_comp (B.nat_whiskerLeft _ (B.nat_comp hS hVM)) hVM)))

end Realizable

/-- **`Z` is realisable at the corner of the numbered centre-refined reference**: the realization of the words of the
fine strands at that corner realizes the structure maps of the fine cut, and it carries `Z`. -/
theorem vacZ_realizable_atCorner (c : SymPlGH.Evaluation.Odd.Fine.FineCut d) :
    c.Realizable (centreCornerAt c).bridge ∧ (centreCornerAt c).bridge.Nat c.crossings.toVacuum.vacZ :=
  ⟨(centreCornerAt c).realizable (readersRealizable _),
    vacZ_realizable c ((centreCornerAt c).realizable (readersRealizable _))⟩

/-- **The centre of the grade-zero algebra at a fine cut is an even equality structure whose labels are the
summands** (Lemma 15.63): in the unitary super fibre `ω` of the vacuum ranges of the cut, the separability projection
of the vacuum `A` (the grade-zero algebra `Π₀ (F_R ⊗ F_L)` with its product, unit and self-passage) reads on the host as
the centre projection `Z = sepMorW m η s`, and `A` read in `ω` is an even equality structure whose labels are its
summands (`CentreEqualityStructure`). -/
theorem centre_equalityStructure (c : SymPlGH.Evaluation.Odd.Fine.FineCut d) :
    ∃ ω : UnitarySuperFibre (CentralRanges c.crossings.toVacuum.detectorRanges.tcRangeCentralLetters)
        c.crossings.toVacuum.vacDagger,
      c.crossings.toVacuum.vacuumReading BalObj.traceRowState BalObj.hom_finiteDimensional
          (sepMor c.crossings.toVacuum.vacDagger
            (c.crossings.toVacuum.vacuumPassage BalObj.traceRowState BalObj.hom_finiteDimensional).mul
            (c.crossings.toVacuum.vacuumPassage BalObj.traceRowState BalObj.hom_finiteDimensional).unit) =
        c.crossings.toVacuum.vacZ ∧
      CentreEqualityStructure ω
        (c.crossings.toVacuum.vacuumPassage BalObj.traceRowState BalObj.hom_finiteDimensional).toFrobeniusAlgebra := by
  exact c.crossings.toVacuum.centre_equalityStructure BalObj.traceRowState BalObj.hom_finiteDimensional
    (d.cutStrands_cupClosures c.R c.hV c.hp c.pass c.hk c.full c.vacR c.vacL c.hzR c.hzL c.hmin c.crossings)
    (d.fineCut_vacG_powers c.R c.hV c.hp c.pass c.full c.hk c.vacR c.vacL c.hzR c.hzL c.hmin)

end FineCut

end SymPlGH.Paper.Section15
