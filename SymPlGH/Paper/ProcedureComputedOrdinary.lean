module

public import SymPlGH.Paper.ProcedureComputed

@[expose] public section

attribute [local simp] Function.swap

/-!
# The computed steps on a nonbipartite block

For a symmetric block the steps are computed on the rows only, with one
choice of magnitudes, words, indices and fixed colours for rows and columns
(`computedSymLabelling`); Step 6 is not needed. **A symmetric block has a
normal form exactly when the tests of the computed steps pass**, and then
`Labelling.toNormalForm` of the computed labelling is one
(`hasNormalForm_iff_computed`).
-/

noncomputable section

namespace SymPlGH.Paper.Procedure

open SymPlGH.Structure SymPlGH.Paper.Choices BipartiteData
open scoped BigOperators
open Classical

variable {q : ℕ} [NeZero q] (A : Fin q → Fin q → ℂ)

/-- **Step 3** for a symmetric block: one family of magnitudes on both sides. -/
def tableKs : Fin q → Fin q → ℂ := quotientTable A (magRow A) (magRow A)

/-- **Step 7** for a symmetric block. -/
def symIndex (x : Fin q) : Fin (coreCount (tableKs A) (root (tableKs A))) :=
  readIndex (tableKs A) (root (tableKs A)) x

/-- **The tests the constructions need**, nonbipartite. -/
structure SymTests : Prop where
  align : AlignTest A 0 0
  reps : ∀ a s, ∃ x, symIndex A x = a ∧ readWord (tableKs A) x = s

/-- The symmetric labelling computed by Steps 1 to 7, couplings unset. -/
def symLabelling0 (T : SymTests A) : Labelling A where
  bits := nbCount (tableKs A)
  order := coreCount (tableKs A) (root (tableKs A))
  rowWord := readWord (tableKs A)
  rowIndex := symIndex A
  colWord := readWord (tableKs A)
  colIndex := symIndex A
  rowMag := magRow A
  colMag := magRow A
  rowRep a s := Classical.choose (T.reps a s)
  colRep a s := Classical.choose (T.reps a s)
  rowRep_word a s := (Classical.choose_spec (T.reps a s)).2
  rowRep_index a s := (Classical.choose_spec (T.reps a s)).1
  colRep_word a s := (Classical.choose_spec (T.reps a s)).2
  colRep_index a s := (Classical.choose_spec (T.reps a s)).1
  rowBase := symIndex A (root (tableKs A))
  colBase := symIndex A (root (tableKs A))
  coupling _ := 0

/-- **The symmetric labelling computed by the steps.** -/
def computedSymLabelling (T : SymTests A) : Labelling A :=
  { symLabelling0 A T with
    coupling := fun ν => Classical.choose
      (IsAlgClosed.exists_pow_nat_eq ((symLabelling0 A T).crossRatioAt ν) two_pos) }

theorem computedSym_coupling_sq (T : SymTests A) (ν) :
    (computedSymLabelling A T).coupling ν ^ 2 = (computedSymLabelling A T).crossRatioAt ν :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq ((symLabelling0 A T).crossRatioAt ν) two_pos)

theorem computedSym_symmetric (T : SymTests A) : (computedSymLabelling A T).Symmetric :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

variable {A}

/-- **Soundness, nonbipartite.** -/
theorem hasNormalForm_of_computed (hA : ∀ x y, A x y = A y x) (T : SymTests A)
    (hC : (computedSymLabelling A T).ClassPass) (h8 : (computedSymLabelling A T).Step8Pass)
    (h9 : Step9Finite A (computedSymLabelling A T)) : HasNormalForm A :=
  hasNormalForm_of_steps hA _ (computedSym_symmetric A T) hC h8 (step9Pass_of_finite h8 h9)

/-! ### Completeness -/

section Complete

variable (F : NormalForm A)
include F

/-- The aligned magnitudes as a rescaling of those of the form. -/
def symScale : MagScale (magRow A) (rm F.toBipartite) :=
  (alignedMagnitudes_of_test (form_entry_ne_zero F.toBipartite)
    (alignTest_of_form F.toBipartite 0 0)).scale F.toBipartite

/-- The presentation of `K` given by the form. -/
def symPres : GridPresentation (tableKs A) :=
  quotientPresentation F.toBipartite (symScale F) (symScale F)

theorem symPres_red : (symPres F).Reduced := quotientPresentation_reduced _
    (symScale F) (symScale F)
theorem symPres_uniform : UniformClasses (tableKs A) :=
    uniformClasses_quotient _ (symScale F) (symScale F)

/-- The bijection of the bits. -/
def symPerm : Fin F.toBipartite.bits ≃ Fin (nbCount (tableKs A)) :=
  (Equiv.ofBijective _ (nbBit_bijective (symPres F) (symPres_red F) (symPres_uniform F))).symm

theorem symReadWord_relabel (x : Fin q) :
    readWord (tableKs A) x = relabelWord (symPerm F)
      (fun j => rw F.toBipartite (root (tableKs A))
        (nbBit (symPres F) (symPres_red F) (symPres_uniform F) j))
      (rw F.toBipartite x) := by
  funext j
  rw [readWord_eq (symPres F) (symPres_red F) (symPres_uniform F) x j]
  simp [relabelWord, symPerm]
  rfl

theorem symIndex_eq_iff (x x' : Fin q) :
    symIndex A x = symIndex A x' ↔ ri F.toBipartite x = ri F.toBipartite x' :=
  readIndex_eq_iff (symPres F) (symPres_red F) (symPres_uniform F) _ x x'

/-- The bijection of the indices. -/
def symIdx : Fin F.toBipartite.order ≃ Fin (coreCount (tableKs A) (root (tableKs A))) :=
  equivOfSamePartition (ri F.toBipartite) (symIndex A) (ri_surjective _)
    (by exact readIndex_surjective (root (tableKs A)))
    (fun x x' => (symIndex_eq_iff F x x').symm)

theorem symIdx_apply (x : Fin q) : symIdx F (ri F.toBipartite x) = symIndex A x :=
  equivOfSamePartition_apply _ _ _ _ _ x

theorem symTests_of_form : SymTests A where
  align := alignTest_of_form F.toBipartite 0 0
  reps a s := by
    refine ⟨rowOf F.toBipartite (unrelabelWord (symPerm F)
      (fun j => rw F.toBipartite (root (tableKs A))
      (nbBit (symPres F) (symPres_red F) (symPres_uniform F) j)) s) ((symIdx F).symm a)
      ⟨0, F.twins_pos⟩, ?_, ?_⟩
    · rw [← symIdx_apply F, ri_rowOf, Equiv.apply_symm_apply]
    · rw [symReadWord_relabel F, rw_rowOf, relabelWord_eq_iff]

omit F [NeZero q] in
theorem transposeTable_eq_of_symm (hA : ∀ x y, A x y = A y x) : transposeTable A = A :=
  funext fun y => funext fun x => hA x y

theorem symClassPass_of_form (hA : ∀ x y, A x y = A y x) (T : SymTests A) :
    (computedSymLabelling A T).ClassPass := by
  have rows : ∀ x x', RowsProportional A x x' ↔ (computedSymLabelling A T).rowWord x =
      (computedSymLabelling A T).rowWord x' ∧ (computedSymLabelling A T).rowIndex x =
        (computedSymLabelling A T).rowIndex x' := by
    intro x x'
    rw [rowsProportional_iff_form F.toBipartite]
    change _ ↔ readWord (tableKs A) x = readWord (tableKs A) x' ∧ symIndex A x = symIndex A x'
    rw [symReadWord_relabel F, symReadWord_relabel F, (relabelWord_injective _ _).eq_iff,
      symIndex_eq_iff F]
    exact and_comm
  have al := alignedMagnitudes_of_test (form_entry_ne_zero F.toBipartite) T.align
  refine ⟨rows, ?_, al, ?_⟩
  · rw [transposeTable_eq_of_symm hA]; exact rows
  · rw [transposeTable_eq_of_symm hA]; exact al

theorem symRowSpec_of_form (T : SymTests A) : (computedSymLabelling A T).RowSpec where
  rowWord_iff x x' := by
    change readWord (tableKs A) x = readWord (tableKs A) x' ↔ _
    rw [symReadWord_relabel F, symReadWord_relabel F, (relabelWord_injective _ _).eq_iff]
    exact ((symPres F).sameWordRows_iff (symPres_red F) (symPres_uniform F) x x').symm
  rowAdj_iff x x' := by
    change hammingDist (readWord (tableKs A) x) (readWord (tableKs A) x') = 1 ↔ _
    rw [symReadWord_relabel F, symReadWord_relabel F, hammingDist_relabelWord]
    exact ((symPres F).adjacentRows_iff (symPres_red F) (symPres_uniform F) x x').symm
  rowIndex_iff x x' := by
    change symIndex A x = symIndex A x' ↔ _
    rw [symIndex_eq_iff F]
    exact ((symPres F).sameCoreRows_iff (symPres_red F) (symPres_uniform F) _ x x').symm

/-- **Completeness of the computed steps, nonbipartite.** -/
theorem computedSym_pass_of_form (hA : ∀ x y, A x y = A y x) :
    ∃ T : SymTests A, (computedSymLabelling A T).ClassPass ∧ (computedSymLabelling A T).Step8Pass ∧
      Step9Finite A (computedSymLabelling A T) := by
  set T := symTests_of_form F
  have hC := symClassPass_of_form F hA T
  obtain ⟨h8, h9⟩ := steps_pass_of_normalForm F (computedSymLabelling A T)
    (computedSym_symmetric A T)
    hC (symRowSpec_of_form F T) (computedSym_coupling_sq A T)
  exact ⟨T, hC, h8, step9Finite_of_pass h9⟩

end Complete

/-- **The steps, as computed, decide the normal form of a symmetric block, and
return one.** -/
theorem hasNormalForm_iff_computed (hA : ∀ x y, A x y = A y x) :
    HasNormalForm A ↔ ∃ T : SymTests A, (computedSymLabelling A T).ClassPass ∧
      (computedSymLabelling A T).Step8Pass ∧ Step9Finite A (computedSymLabelling A T) := by
  constructor
  · rintro ⟨F⟩; exact computedSym_pass_of_form F hA
  · rintro ⟨T, hC, h8, h9⟩; exact hasNormalForm_of_computed hA T hC h8 h9

end SymPlGH.Paper.Procedure
