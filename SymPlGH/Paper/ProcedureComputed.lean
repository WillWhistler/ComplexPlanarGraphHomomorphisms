module

public import SymPlGH.Paper.ProcedureCompute
public import SymPlGH.Paper.ProcedureAlign
public import SymPlGH.Paper.ProcedureFinite
public import SymPlGH.Paper.ProcedureOrdinary

@[expose] public section

attribute [local simp] Function.swap

/-!
# The steps as computed decide the normal form, and return one

The steps of the procedure, each as a construction on the block itself:

1. the classes of proportional rows and columns;
2. the magnitudes aligned across the classes (`alignedMag`, Step 2);
3. the table `K = A/(ρ ρ')` (`tableK`);
4. and 5. the words of the rows read from distances in the graph of adjacent
   classes (`readWord`), likewise on the columns of `K`;
6. the bits of the columns matched to those of the rows: the column bit read
   at the neighbour `o'_k` for which the pair of quotients of the rows `o, o_j`
   changes between the columns `o', o'_k` (`colWordC`);
7. the indices (`readIndex`);
8. the scalar, couplings, Hadamard factor and phases by quotients
   (`computedLabelling`), with a chosen square root of each cross ratio;
9. the two laws at the degrees below the common period of the phases
   (`Step9Finite`).

The tests of Steps 2, 5 and 7 that the constructions need to produce a
labelling are collected in `Tests`. **The steps succeed exactly when the
block has a bipartite normal form, and then they return one**
(`hasBipartiteNormalForm_iff_computed`). For a symmetric block the same holds
with one labelling of rows and columns (`hasNormalForm_iff_computed`).
-/

noncomputable section

namespace SymPlGH.Paper.Procedure

open SymPlGH.Structure SymPlGH.Paper.Choices BipartiteData
open scoped BigOperators
open Classical

/-! ### Relabelled words -/

section RelabelWords

variable {e e' : ℕ}

theorem relabelWord_injective (π : Fin e ≃ Fin e') (t : Fin e' → Bool) :
    Function.Injective (relabelWord π t) := by
  intro s s' h
  rw [relabelWord_eq_iff] at h
  rw [h]
  funext i
  simp [unrelabelWord, relabelWord]

theorem hammingDist_relabelWord (π : Fin e ≃ Fin e') (t : Fin e' → Bool) (s s' : Fin e → Bool) :
    hammingDist (relabelWord π t s) (relabelWord π t s') = hammingDist s s' := by
  unfold hammingDist
  have e1 : (Finset.univ.filter fun j => relabelWord π t s j ≠ relabelWord π t s' j) =
      (Finset.univ.filter fun i => s i ≠ s' i).map π.toEmbedding := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv, relabelWord]
    cases h1 : s (π.symm j) <;> cases h2 : s' (π.symm j) <;> cases t j <;> simp [h1, h2]
  rw [e1, Finset.card_map]

end RelabelWords

/-! ### The computed steps -/

variable {l r : ℕ} [NeZero l] [NeZero r] (A : Fin l → Fin r → ℂ)

/-- **Step 2** on the rows. -/
def magRow : Fin l → ℂ := alignedMag A 0 0

/-- **Step 2** on the columns. -/
def magCol : Fin r → ℂ := alignedMag (transposeTable A) 0 0

/-- **Step 3**: `K = A/(ρ ρ')`. -/
def tableK : Fin l → Fin r → ℂ := quotientTable A (magRow A) (magCol A)

/-- The transposed `K`, whose rows are the columns of the block. -/
abbrev tableKt : Fin r → Fin l → ℂ := transposeTable (tableK A)

/-- **Step 6**: the column neighbours whose pair of quotients against the row
neighbour `j` changes. -/
def matchSet (j : Fin (nbCount (tableK A))) : Finset (Fin (nbCount (tableKt A))) :=
  Finset.univ.filter fun k => ¬ SameRatioClass (tableK A) (root (tableK A)) (neighbour (tableK A) j)
    (root (tableKt A)) (neighbour (tableKt A) k)

/-- **Step 6**: the word of a column, its bits matched to those of the rows. -/
def colWordC (y : Fin r) (j : Fin (nbCount (tableK A))) : Bool :=
  if h : (matchSet A j).Nonempty then readWord (tableKt A) y ((matchSet A j).min' h) else false

/-- **Step 7** on the rows. -/
def rowIndexC (x : Fin l) : Fin (coreCount (tableK A) (root (tableKt A))) :=
  readIndex (tableK A) (root (tableKt A)) x

/-- **Step 7** on the columns. -/
def colIndexRaw (y : Fin r) : Fin (coreCount (tableKt A) (root (tableK A))) :=
  readIndex (tableKt A) (root (tableK A)) y

/-- **The tests the constructions need**: every class has an aligned colour
(Step 2), equally many indices on both sides, and every pair (word, index)
met on both sides (Steps 5 to 7). -/
structure Tests : Prop where
  alignRow : AlignTest A 0 0
  alignCol : AlignTest (transposeTable A) 0 0
  order_eq : coreCount (tableKt A) (root (tableK A)) = coreCount (tableK A) (root (tableKt A))
  rowReps : ∀ a s, ∃ x, rowIndexC A x = a ∧ readWord (tableK A) x = s
  colReps : ∀ a s, ∃ y, Fin.cast order_eq (colIndexRaw A y) = a ∧ colWordC A y = s

/-- The labelling computed by Steps 1 to 7, with the couplings still unset. -/
def labelling0 (T : Tests A) : Labelling A where
  bits := nbCount (tableK A)
  order := coreCount (tableK A) (root (tableKt A))
  rowWord := readWord (tableK A)
  rowIndex := rowIndexC A
  colWord := colWordC A
  colIndex y := Fin.cast T.order_eq (colIndexRaw A y)
  rowMag := magRow A
  colMag := magCol A
  rowRep a s := Classical.choose (T.rowReps a s)
  colRep a s := Classical.choose (T.colReps a s)
  rowRep_word a s := (Classical.choose_spec (T.rowReps a s)).2
  rowRep_index a s := (Classical.choose_spec (T.rowReps a s)).1
  colRep_word a s := (Classical.choose_spec (T.colReps a s)).2
  colRep_index a s := (Classical.choose_spec (T.colReps a s)).1
  rowBase := rowIndexC A (root (tableK A))
  colBase := Fin.cast T.order_eq (colIndexRaw A (root (tableKt A)))
  coupling _ := 0

/-- **The labelling computed by the steps**, the couplings chosen square roots
of the cross ratios of Step 8. -/
def computedLabelling (T : Tests A) : Labelling A :=
  { labelling0 A T with
    coupling := fun ν => Classical.choose
      (IsAlgClosed.exists_pow_nat_eq ((labelling0 A T).crossRatioAt ν) two_pos) }

theorem computed_coupling_sq (T : Tests A) (ν) :
    (computedLabelling A T).coupling ν ^ 2 = (computedLabelling A T).crossRatioAt ν :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq ((labelling0 A T).crossRatioAt ν) two_pos)

/-- **The tests of Step 9 at finitely many degrees.** -/
structure Step9Finite (L : Labelling A) : Prop where
  rowProfile : ColourProfileLawBelow L.rowWord L.rowIndex L.rowMag L.rowPhaseOf
    (commonPeriod L.rowPhaseOf)
  rowSign : ColourSignLawBelow L.rowWord L.rowIndex L.rowMag L.rowPhaseOf
    (commonPeriod L.rowPhaseOf)
  colProfile : ColourProfileLawBelow L.colWord L.colIndex L.colMag L.colPhaseOf
    (commonPeriod L.colPhaseOf)
  colSign : ColourSignLawBelow L.colWord L.colIndex L.colMag L.colPhaseOf
    (commonPeriod L.colPhaseOf)

variable {A}

omit [NeZero l] [NeZero r] in
theorem step9Pass_of_finite {L : Labelling A} (h8 : L.Step8Pass) (h9 : Step9Finite A L) :
    L.Step9Pass := by
  obtain ⟨r1, r2⟩ := (colourLaws_iff_below L.rowWord L.rowIndex L.rowMag L.rowPhaseOf
    (L.rowPhaseOf_torsion h8)).mpr ⟨h9.rowProfile, h9.rowSign⟩
  obtain ⟨c1, c2⟩ := (colourLaws_iff_below L.colWord L.colIndex L.colMag L.colPhaseOf
    (L.colPhaseOf_torsion h8)).mpr ⟨h9.colProfile, h9.colSign⟩
  exact ⟨r1, r2, c1, c2⟩

omit [NeZero l] [NeZero r] in
theorem step9Finite_of_pass {L : Labelling A} (h9 : L.Step9Pass) : Step9Finite A L :=
  ⟨fun d _ => h9.rowProfile d, fun d _ => h9.rowSign d, fun d _ => h9.colProfile d,
    fun d _ => h9.colSign d⟩

/-! ### Soundness -/

/-- **Soundness of the computed steps.** -/
theorem hasBipartiteNormalForm_of_computed (T : Tests A) (hC : (computedLabelling A T).ClassPass)
    (h8 : (computedLabelling A T).Step8Pass) (h9 : Step9Finite A (computedLabelling A T)) :
    HasBipartiteNormalForm A :=
  ⟨(computedLabelling A T).toBipartiteNormalForm hC h8 (step9Pass_of_finite h8 h9)⟩

/-! ### Completeness -/

section Complete

variable (F : BipartiteNormalForm A)
include F

omit [NeZero l] [NeZero r] in
theorem form_entry_ne_zero (x : Fin l) (y : Fin r) : A x y ≠ 0 := by
  rw [entry_colour F]
  have := F.scale_ne_zero
  have := wordFactor_ne_zero F.coupling_ne_zero (rw F x) (cw F y)
  have := (F.hadamard_isRootHadamard.1 (ri F x) (ci F y)).isUnit.ne_zero
  have := rm_ne_zero F x; have := cm_ne_zero F y
  have := (rp_torsion F x).isUnit.ne_zero; have := (cp_torsion F y).isUnit.ne_zero
  positivity

/-- The aligned magnitudes of the rows as a rescaling of those of the form. -/
def compScale : MagScale (magRow A) (rm F) :=
  (alignedMagnitudes_of_test (form_entry_ne_zero F) (alignTest_of_form F 0 0)).scale F

/-- The aligned magnitudes of the columns as a rescaling of those of the form. -/
def compScale' : MagScale (magCol A) (cm F) :=
  (alignedMagnitudes_of_test (fun y x => form_entry_ne_zero F x y)
    (alignTest_of_form F.transposeForm 0 0)).scale F.transposeForm

/-- The presentation of `K` given by the form. -/
def compPres : GridPresentation (tableK A) := quotientPresentation F (compScale F) (compScale' F)

theorem compPres_red : (compPres F).Reduced :=
  quotientPresentation_reduced F (compScale F) (compScale' F)
theorem compPres_uniform : UniformClasses (tableK A) :=
  uniformClasses_quotient F (compScale F) (compScale' F)
theorem compPresT_red : (compPres F).transpose.Reduced := fun j => compPres_red F j
theorem compPresT_uniform : UniformClasses (tableKt A) := (compPres_uniform F).transpose

/-- The bit of the form read by the `j`th row neighbour. -/
def rowBit (j : Fin (nbCount (tableK A))) : Fin F.bits :=
  nbBit (compPres F) (compPres_red F) (compPres_uniform F) j

/-- The bit of the form read by the `k`th column neighbour. -/
def colBit (k : Fin (nbCount (tableKt A))) : Fin F.bits :=
  nbBit (compPres F).transpose (compPresT_red F) (compPresT_uniform F) k

theorem rowBit_bijective : Function.Bijective (rowBit F) :=
  nbBit_bijective (compPres F) (compPres_red F) (compPres_uniform F)

theorem colBit_bijective : Function.Bijective (colBit F) :=
  nbBit_bijective (compPres F).transpose (compPresT_red F) (compPresT_uniform F)

theorem readWord_row (x : Fin l) (j) :
    readWord (tableK A) x j = xor (rw F x (rowBit F j)) (rw F (root (tableK A)) (rowBit F j)) :=
  readWord_eq (compPres F) (compPres_red F) (compPres_uniform F) x j

theorem readWord_col (y : Fin r) (k) :
    readWord (tableKt A) y k = xor (cw F y (colBit F k)) (cw F (root (tableKt A)) (colBit F k)) :=
  readWord_eq (compPres F).transpose (compPresT_red F) (compPresT_uniform F) y k

theorem mem_matchSet_iff (j k) : k ∈ matchSet A j ↔ rowBit F j = colBit F k := by
  simp only [matchSet, Finset.mem_filter, Finset.mem_univ, true_and]
  exact matching_of_presentation (G := compPres F) (compPres_red F) (compPres_uniform F)
    (neighbour_word (compPres F) (compPres_red F) (compPres_uniform F) j)
    (neighbour_word (compPres F).transpose (compPresT_red F) (compPresT_uniform F) k)

theorem colWordC_eq (y : Fin r) (j) :
    colWordC A y j = xor (cw F y (rowBit F j)) (cw F (root (tableKt A)) (rowBit F j)) := by
  set cb := Equiv.ofBijective (colBit F) (colBit_bijective F)
  have hmem : cb.symm (rowBit F j) ∈ matchSet A j := by
    rw [mem_matchSet_iff F]
    exact (cb.apply_symm_apply _).symm
  have hne : (matchSet A j).Nonempty := ⟨_, hmem⟩
  have hmin : (matchSet A j).min' hne = cb.symm (rowBit F j) := by
    have h1 := Finset.min'_mem _ hne
    rw [mem_matchSet_iff F] at h1
    apply cb.injective
    rw [cb.apply_symm_apply]
    exact h1.symm
  unfold colWordC
  rw [dite_eq_left hne, hmin, readWord_col F]
  have : colBit F (cb.symm (rowBit F j)) = rowBit F j := cb.apply_symm_apply _
  rw [this]

/-- The bijection of the bits. -/
def compPerm : Fin F.bits ≃ Fin (nbCount (tableK A)) :=
    (Equiv.ofBijective (rowBit F) (rowBit_bijective F)).symm

theorem compPerm_symm (j) : (compPerm F).symm j = rowBit F j := by
  simp [compPerm]

theorem readWord_relabel (x : Fin l) :
    readWord (tableK A) x =
      relabelWord (compPerm F) (fun j => rw F (root (tableK A)) (rowBit F j)) (rw F x) := by
  funext j
  rw [readWord_row F]
  simp [relabelWord, compPerm_symm]

theorem colWordC_relabel (y : Fin r) :
    colWordC A y = relabelWord (compPerm F) (fun j =>
      cw F (root (tableKt A)) (rowBit F j)) (cw F y) := by
  funext j
  rw [colWordC_eq F]
  simp [relabelWord, compPerm_symm]

theorem rowIndexC_eq_iff (x x' : Fin l) : rowIndexC A x = rowIndexC A x' ↔ ri F x = ri F x' :=
  readIndex_eq_iff (compPres F) (compPres_red F) (compPres_uniform F) _ x x'

theorem colIndexRaw_eq_iff (y y' : Fin r) : colIndexRaw A y = colIndexRaw A y' ↔ ci F y = ci F y' :=
  readIndex_eq_iff (compPres F).transpose (compPresT_red F) (compPresT_uniform F) _ y y'

/-- The bijection of the row indices. -/
def compRowIdx : Fin F.order ≃ Fin (coreCount (tableK A) (root (tableKt A))) :=
  equivOfSamePartition (ri F) (rowIndexC A) (ri_surjective F)
    (by exact readIndex_surjective (root (tableKt A)))
    (fun x x' => (rowIndexC_eq_iff F x x').symm)

theorem compRowIdx_apply (x : Fin l) : compRowIdx F (ri F x) = rowIndexC A x :=
  equivOfSamePartition_apply _ _ _ _ _ x

/-- The bijection of the column indices. -/
def compColIdx : Fin F.order ≃ Fin (coreCount (tableKt A) (root (tableK A))) :=
  equivOfSamePartition (ci F) (colIndexRaw A) (ci_surjective F)
    (by exact readIndex_surjective (root (tableK A)))
    (fun y y' => (colIndexRaw_eq_iff F y y').symm)

theorem compColIdx_apply (y : Fin r) : compColIdx F (ci F y) = colIndexRaw A y :=
  equivOfSamePartition_apply _ _ _ _ _ y

theorem order_eq_of_form :
    coreCount (tableKt A) (root (tableK A)) = coreCount (tableK A) (root (tableKt A)) := by
  have h1 := Fintype.card_congr (compRowIdx F)
  have h2 := Fintype.card_congr (compColIdx F)
  simp only [Fintype.card_fin] at h1 h2
  omega

/-- **The tests of the constructions pass on a block with a bipartite normal
form.** -/
theorem tests_of_form : Tests A where
  alignRow := alignTest_of_form F 0 0
  alignCol := alignTest_of_form F.transposeForm 0 0
  order_eq := order_eq_of_form F
  rowReps a s := by
    refine ⟨rowOf F (unrelabelWord (compPerm F) (fun j => rw F (root (tableK A)) (rowBit F j)) s)
      ((compRowIdx F).symm a) ⟨0, F.rowTwins_pos⟩, ?_, ?_⟩
    · rw [← compRowIdx_apply F, ri_rowOf, Equiv.apply_symm_apply]
    · rw [readWord_relabel F, rw_rowOf, relabelWord_eq_iff]
  colReps a s := by
    refine ⟨colOf F (unrelabelWord (compPerm F) (fun j => cw F (root (tableKt A)) (rowBit F j)) s)
      ((compColIdx F).symm (Fin.cast (order_eq_of_form F).symm a)) ⟨0, F.colTwins_pos⟩, ?_, ?_⟩
    · rw [← compColIdx_apply F, ci_colOf, Equiv.apply_symm_apply]
      simp
    · rw [colWordC_relabel F, cw_colOf, relabelWord_eq_iff]

theorem classPass_of_form (T : Tests A) : (computedLabelling A T).ClassPass where
  rows x x' := by
    rw [rowsProportional_iff_form F]
    change _ ↔ readWord (tableK A) x = readWord (tableK A) x' ∧ rowIndexC A x = rowIndexC A x'
    rw [readWord_relabel F, readWord_relabel F, (relabelWord_injective _ _).eq_iff,
      rowIndexC_eq_iff F]
    exact and_comm
  cols y y' := by
    rw [rowsProportional_iff_form F.transposeForm]
    change _ ↔ colWordC A y = colWordC A y' ∧
      Fin.cast T.order_eq (colIndexRaw A y) = Fin.cast T.order_eq (colIndexRaw A y')
    rw [colWordC_relabel F, colWordC_relabel F, (relabelWord_injective _ _).eq_iff,
      Fin.cast_inj, colIndexRaw_eq_iff F]
    exact and_comm
  rowAligned := alignedMagnitudes_of_test (form_entry_ne_zero F) T.alignRow
  colAligned := alignedMagnitudes_of_test (fun y x => form_entry_ne_zero F x y) T.alignCol

/-- The relabelling between the form and the computed labelling. -/
def relabelOfForm (T : Tests A) : Relabel F (computedLabelling A T) where
  perm := compPerm F
  rowShift j := rw F (root (tableK A)) (rowBit F j)
  colShift j := cw F (root (tableKt A)) (rowBit F j)
  rowIdx := compRowIdx F
  colIdx := (compColIdx F).trans (finCongr T.order_eq)
  rowWord x := readWord_relabel F x
  colWord y := colWordC_relabel F y
  rowIndex x := (compRowIdx_apply F x).symm
  colIndex y := by
    change Fin.cast T.order_eq (colIndexRaw A y) = _
    rw [Equiv.trans_apply, compColIdx_apply F]
    rfl

/-- **Completeness of the computed steps**: on a block with a bipartite normal
form all the tests pass. -/
theorem computed_pass_of_form :
    ∃ T : Tests A, (computedLabelling A T).ClassPass ∧ (computedLabelling A T).Step8Pass ∧
      Step9Finite A (computedLabelling A T) := by
  set T := tests_of_form F
  have hC := classPass_of_form F T
  set ρel := relabelOfForm F T
  set P := presentedByOfRelabel F (computedLabelling A T) hC ρel
  obtain ⟨⟨r1, r2⟩, ⟨c1, c2⟩⟩ := colourLaws_of_relabel F (computedLabelling A T) hC ρel
  have hsq := computed_coupling_sq A T
  exact ⟨T, hC, Labelling.step8Pass_of_presented P hsq,
    step9Finite_of_pass (Labelling.step9Pass_of_presented P hsq r1 r2 c1 c2)⟩

end Complete

/-- **The steps, as computed, decide the bipartite normal form, and return
one**: a block has a bipartite normal form exactly when the tests of the
computed steps pass; then `Labelling.toBipartiteNormalForm` of the computed
labelling is one. -/
theorem hasBipartiteNormalForm_iff_computed :
    HasBipartiteNormalForm A ↔ ∃ T : Tests A, (computedLabelling A T).ClassPass ∧
      (computedLabelling A T).Step8Pass ∧ Step9Finite A (computedLabelling A T) := by
  constructor
  · rintro ⟨F⟩; exact computed_pass_of_form F
  · rintro ⟨T, hC, h8, h9⟩; exact hasBipartiteNormalForm_of_computed T hC h8 h9

end SymPlGH.Paper.Procedure
