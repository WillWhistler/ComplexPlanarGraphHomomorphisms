module

public import SymPlGH.Problem.Native.NativeOrientedBoundary
public import SymPlGH.Problem.TwoSorted.TwoSortedPhysicalBoundary
public import SymPlGH.Problem.Original.OriginalProportionalUniformity

/-!
# Physical class and phase coordinates of a square quotient

The quotient colours can be read on either intrinsic physical shore.
The original block factors into the corresponding class table and two
physical phases. Its public nonhardness gives a uniform fibre size
separately on each shore.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement SymPlGH.GHStatement
open PlanarHom.Complexity.MixedCode PlanarHom.FiniteLanguageAliases
open PlanarHom.HomogeneousSourceOrientation
open scoped Classical Matrix

variable {F : ExactFieldPresentation} {l r q : ℕ} (D : TwinPhaseCompletionData F l r q q)

local notation "Dom" => crossDomains l r

private def leftColour (i : Fin l) : Dom 0 :=
  ⟨finSumFinEquiv (.inl i), (nativeColourTag_eq_iff _ _).mp
    (nativeColourTag_finSumFinEquiv (.inl i : Fin l ⊕ Fin r))⟩

private def rightColour (i : Fin r) : Dom 1 :=
  ⟨finSumFinEquiv (.inr i), (nativeColourTag_eq_iff _ _).mp
    (nativeColourTag_finSumFinEquiv (.inr i : Fin l ⊕ Fin r))⟩

/-- The class of a physical colour in the common-sized square quotient. -/
def quotientClass (i : Fin (l+r)) : Fin q :=
  (phasedBlockClass D.leftClass D.rightClass i).elim id id

/-- The row or column phase associated to a physical colour. -/
def phaseAt (i : Fin (l+r)) : F.K :=
  D.physicalPhase (finSumFinEquiv.symm i)

/-- The quotient interaction ordered with the requested shore first. -/
def orientedCore (tag : Fin 2) : Matrix (Fin q) (Fin q) F.K :=
  fun i j => if tag = 0 then D.core i j else D.core j i

/-- Every native phase is a root of unity of the period. -/
theorem phaseAt_pow (i : Fin (l+r)) : D.phaseAt i ^ D.period = 1 :=
  D.physicalPhase_pow (finSumFinEquiv.symm i)

/-- For a reduced core, the quotient class map is surjective. -/
theorem quotientClass_surjective (reduced : D.HasReducedCore) (tag : Fin 2) :
    Function.Surjective (fun i : Dom tag => D.quotientClass i.val) := by
  intro i
  fin_cases tag
  · obtain ⟨a, ha⟩ := reduced.leftSurjective i
    exact ⟨leftColour a, by simpa only [leftColour, quotientClass, phasedBlockClass,
      Equiv.symm_apply_apply, Sum.map_inl, Sum.elim_inl, id_eq] using ha⟩
  · obtain ⟨a, ha⟩ := reduced.rightSurjective i
    exact ⟨rightColour a, by simpa only [rightColour, quotientClass, phasedBlockClass,
      Equiv.symm_apply_apply, Sum.map_inr, Sum.elim_inr, id_eq] using ha⟩

/-- Two colours are native twins exactly when they have the same quotient class. -/
theorem nativeTwins_iff_quotientClass (tag : Fin 2) (x y : Dom tag) :
    D.NativeTwins tag x y ↔ D.quotientClass x.val = D.quotientClass y.val := by
  obtain ⟨a, ha⟩ := finSumFinEquiv.surjective x.val
  obtain ⟨b, hb⟩ := finSumFinEquiv.surjective y.val
  have xTag := (nativeColourTag_eq_iff _ _).mpr x.property
  have yTag := (nativeColourTag_eq_iff _ _).mpr y.property
  rw [← ha, nativeColourTag_finSumFinEquiv] at xTag
  rw [← hb, nativeColourTag_finSumFinEquiv] at yTag
  have same := xTag.trans yTag.symm
  unfold NativeTwins quotientClass
  rw [← ha, ← hb]
  cases a <;> cases b
  · simp [phasedBlockClass]
  · exact False.elim ((by decide : (0 : Fin 2) ≠ 1) same)
  · exact False.elim ((by decide : (1 : Fin 2) ≠ 0) same)
  · simp [phasedBlockClass]

/-- The native table is the class table times the two phases. -/
theorem nativeTable_eq_class_mul_phases (tag : Fin 2) (x : Dom tag) (y : Dom (1-tag)) :
    D.nativeTable x.val y.val =
      D.phaseAt x.val * D.orientedCore tag (D.quotientClass x.val) (D.quotientClass y.val) *
        D.phaseAt y.val := by
  obtain ⟨a, ha⟩ := finSumFinEquiv.surjective x.val
  obtain ⟨b, hb⟩ := finSumFinEquiv.surjective y.val
  have xTag := (nativeColourTag_eq_iff _ _).mpr x.property
  have yTag := (nativeColourTag_eq_iff _ _).mpr y.property
  rw [← ha, nativeColourTag_finSumFinEquiv] at xTag
  rw [← hb, nativeColourTag_finSumFinEquiv] at yTag
  rw [← ha, ← hb]
  cases a with
  | inl a =>
    have tagZero : tag = 0 := xTag.symm
    subst tag
    cases b with
    | inl b => exact (otherShore_ne 0 (show (0 : Fin 2) = 1-0 from yTag)).elim
    | inr b =>
      change symmetricBlock D.originalPresentation.block (Fin.castAdd r a) (Fin.natAdd l b) = _
      rw [symmetricBlock_left_right, tagZero]
      simp only [phaseAt, physicalPhase, quotientClass, phasedBlockClass, orientedCore,
        Equiv.symm_apply_apply, Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr, id_eq]
      rfl
  | inr a =>
    have tagOne : tag = 1 := xTag.symm
    subst tag
    cases b with
    | inl b =>
      change symmetricBlock D.originalPresentation.block (Fin.natAdd l a) (Fin.castAdd r b) = _
      rw [symmetricBlock_right_left, tagOne]
      have notZero : (1 : Fin 2) ≠ 0 := by decide
      simp only [phaseAt, physicalPhase, quotientClass, phasedBlockClass, orientedCore,
        Equiv.symm_apply_apply, Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr, id_eq, ite_eq_right notZero]
      change D.leftPhase b * D.core (D.leftClass b) (D.rightClass a) * D.rightPhase a =
        D.rightPhase a * D.core (D.leftClass b) (D.rightClass a) * D.leftPhase b
      ring
    | inr b => exact (otherShore_ne 1 (show (1 : Fin 2) = 1-1 from yTag)).elim

private theorem class_fibre_width {I : Type} [Fintype I] (classOf : I → Fin q)
    (onto : Function.Surjective classOf) (base : Fin q) (related : I → I → Prop)
    (same : ∀ i j, related i j ↔ classOf i = classOf j)
    (uniform : ∀ i j, Fintype.card {a : I // related i a} = Fintype.card {a : I // related j a}) :
    ∃ width : ℕ, 0 < width ∧ ∀ a, Nat.card {i : I // classOf i = a} = width := by
  obtain ⟨u, hu⟩ := onto base
  let width := Fintype.card {i : I // classOf i = base}
  have live : 0 < width := Fintype.card_pos_iff.mpr ⟨⟨u, hu⟩⟩
  have card (a : Fin q) (x : I) (read : classOf x = a) :
      Fintype.card {i : I // classOf i = a} = Fintype.card {i : I // related x i} :=
    Fintype.card_congr (Equiv.subtypeEquivRight (fun i =>
      ⟨fun h => (same x i).mpr (read.trans h.symm), fun h => ((same x i).mp h).symm.trans read⟩))
  refine ⟨width, live, fun a => ?_⟩
  obtain ⟨i, hi⟩ := onto a
  rw [Nat.card_eq_fintype_card, card a i hi, uniform i u, ← card base u hu]

set_option maxHeartbeats 500000 in
/-- For a reduced zero-free block over its original nonhard oracle,
each shore has one positive uniform multiplicity over all its classes. -/
theorem exists_uniform_quotientClass_fibres (reduced : D.HasReducedCore)
    (zeroFree : ∀ i j, D.core i j ≠ 0) (positive : 0 < q)
    (nonhard : ¬ IsTuringHard D.originalPresentation.symmetricBlockPresentation) :
    ∀ tag : Fin 2, ∃ width : ℕ, 0 < width ∧
      ∀ a, Nat.card {i : Dom tag // D.quotientClass i.val = a} = width := by
  let first : Fin q := ⟨0, positive⟩
  let _ : Nonempty (Dom 0) := ⟨(D.quotientClass_surjective reduced 0 first).choose⟩
  let _ : Nonempty (Dom 1) := ⟨(D.quotientClass_surjective reduced 1 first).choose⟩
  let M : Fin 1 → Matrix (Fin (l+r)) (Fin (l+r)) F.K := fun _ => D.nativeTable
  let U : Fin 0 → Fin (l+r) → F.K := Fin.elim0
  have allowed : sidePolicies (0 : Fin 1) (0 : Fin 2) (1 : Fin 2) := by
    simp [sidePolicies, PlanarHom.TypedBipartiteContext.crossPolicy]
  obtain ⟨row, col⟩ := paidZeroFreeBlock_uniformProportionalClassSizes
    D.originalPresentation.symmetricBlockPresentation F M U Dom sidePolicies emptyPolicies 0 0 1 allowed
    (D.nativeTable_zeroFree zeroFree) (crossDomainProductQuery D.originalPresentation) nonhard
  let A : Matrix (Dom 0) (Dom 1) ℂ := fun x y => F.complexEmbedding (D.nativeTable x.val y.val)
  have rowClass (x y : Dom 0) :
      FlatRowsProportional A x y ↔ D.quotientClass x.val = D.quotientClass y.val := by
    rw [← D.nativeTwins_iff_quotientClass]
    refine ⟨D.nativeTwins_of_proportionalRows reduced zeroFree x y, fun twins => ?_⟩
    obtain ⟨ζ, ζorder, response, _⟩ := D.nativeTable_twinResponse 0 x y twins
    refine ⟨F.complexEmbedding ζ, (map_ne_zero _).2 ζorder.isUnit.ne_zero, fun z => ?_⟩
    change F.complexEmbedding (D.nativeTable x.val z.val) = _
    rw [response, map_mul]
  have colClass (x y : Dom 1) :
      FlatRowsProportional Aᵀ x y ↔ D.quotientClass x.val = D.quotientClass y.val := by
    rw [← D.nativeTwins_iff_quotientClass]
    refine ⟨D.nativeTwins_of_proportionalColumns reduced zeroFree x y, fun twins => ?_⟩
    obtain ⟨ζ, ζorder, _, response⟩ := D.nativeTable_twinResponse 1 x y twins
    refine ⟨F.complexEmbedding ζ, (map_ne_zero _).2 ζorder.isUnit.ne_zero, fun z => ?_⟩
    change F.complexEmbedding (D.nativeTable z.val x.val) = _
    rw [response, map_mul]
    rfl
  intro tag
  fin_cases tag
  · exact class_fibre_width (fun x => D.quotientClass x.val) (D.quotientClass_surjective reduced 0)
      first (FlatRowsProportional A) rowClass row
  · exact class_fibre_width (fun x => D.quotientClass x.val) (D.quotientClass_surjective reduced 1)
      first (FlatRowsProportional Aᵀ) colClass col

end SymPlGH.TwoSorted.TwinPhaseCompletionData
