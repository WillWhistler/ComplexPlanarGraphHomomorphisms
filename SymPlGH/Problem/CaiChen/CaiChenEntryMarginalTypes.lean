module

public import SymPlGH.Problem.CaiChen.CaiChenEntryMarginalFrame
public import SymPlGH.Problem.CaiChen.CaiChenRowRayTypePartition
public import SymPlGH.Problem.Nonplanar.NonplanarRowRayClassCount
public import SymPlGH.Core.ComplexBlockOrthogonalInner

/-!
# Row classes of one entry-defined marginal

Block orthogonality bounds the number of distinct nonzero row rays.
A Mal'tsev operation preserving the equal-ray relation preserves
each ray fibre and gives the equal-or-disjoint prefix type property.
These assertions concern a single weighted function over the fixed
field, with arbitrary arity and no fixed-language input.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Problem.CaiChen

open SymPlGH.Core SymPlGH.Statement SymPlGH.Complexity.Structured

variable {d t : ℕ} (P : Presentation d)
variable (f : (Fin (t + 1) → Fin d) → P.K)

local notation "row" => nonplanarRowVector f
local notation "ray" => fun pre => projectiveRay P.K (nonplanarRowVector f pre)
local notation "supported" => fun pre => nonplanarRowVector f pre ≠ 0

/-- Distinct nonzero rays give a family of nonzero Hermitian
orthogonal vectors in the space indexed by the final colour. -/
theorem nonzeroRowRaySet_card_le_of_blockOrthogonal
    (embedding : P.K →+* ℂ)
    (orthogonal : ∀ first second, row first ≠ 0 → row second ≠ 0 →
      (ray) first ≠ (ray) second →
      ComplexBlockOrthogonal (embedding ∘ row first) (embedding ∘ row second)) :
    (nonplanarNonzeroRowRaySet P f).card ≤ d := by
  classical
  let rays := nonplanarNonzeroRowRaySet P f
  let Index := {r : Submodule P.K (Fin d → P.K) // r ∈ rays}
  have attained (i : Index) : ∃ pre : Fin t → Fin d, (ray) pre = i.val := by
    have live := (Finset.mem_erase.mp i.property).2
    obtain ⟨pre, _, hpre⟩ := Finset.mem_image.mp live
    exact ⟨pre, hpre⟩
  let repr (i : Index) := Classical.choose (attained i)
  have rayOf (i : Index) : (ray) (repr i) = i.val := Classical.choose_spec (attained i)
  have nonzero (i : Index) : row (repr i) ≠ 0 := by
    intro zero
    exact (Finset.mem_erase.mp i.property).1
      ((rayOf i).symm.trans ((projectiveRay_eq_bot_iff P.K _).mpr zero))
  let embedded (i : Index) := embedding ∘ row (repr i)
  have embeddedNonzero (i : Index) : embedded i ≠ 0 := by
    intro zero
    apply nonzero i
    funext c
    apply embedding.injective
    simpa only [embedded, Function.comp_apply, Pi.zero_apply, map_zero] using congrFun zero c
  have bound := finiteBiorthogonalFamily_card_le embedded (fun i c => star (embedded i c))
    (fun i => complex_row_self_pairing_ne_zero _ (embeddedNonzero i))
    (fun i j distinct => (orthogonal (repr i) (repr j) (nonzero i) (nonzero j) (by
      intro same
      exact distinct (Subtype.ext ((rayOf i).symm.trans (same.trans (rayOf j)))))).inner_zero _ _)
  simpa [Index, rays] using bound

/-- Fixing the second prefix in the equal-ray relation gives the
preservation property required by the class witness splitter. -/
theorem preserves_nonzeroRowRayFiber
    (operation : Fin d → Fin d → Fin d → Fin d) (malTsev : IsMalTsev operation)
    (preserves : PreservesRelation operation (NonplanarNonzeroRowRayRelation P f))
    (representative : Fin t → Fin d) :
    PreservesRelation operation (fun tuple => row tuple ≠ 0 ∧ (ray) tuple = (ray) representative) := by
  have appendRelation (tuple : Fin t → Fin d) :
      NonplanarNonzeroRowRayRelation P f (Fin.append tuple representative) ↔
        row tuple ≠ 0 ∧ (ray) tuple = (ray) representative := by
    have left : Fin.append tuple representative ∘ Fin.castAdd t = tuple :=
      funext (Fin.append_left tuple representative)
    have right : Fin.append tuple representative ∘ Fin.natAdd t = representative :=
      funext (Fin.append_right tuple representative)
    simp only [NonplanarNonzeroRowRayRelation, left, right]
  intro first second third hfirst hsecond hthird
  have preserved := preserves _ _ _ ((appendRelation first).mpr hfirst)
    ((appendRelation second).mpr hsecond) ((appendRelation third).mpr hthird)
  apply (appendRelation _).mp
  convert preserved using 1
  funext index
  cases index using Fin.addCases with
  | left index => simp
  | right index =>
      simp only [Fin.append_right]
      exact (malTsev.1 (representative index) (representative index)).symm

/-- The equal-or-disjoint property is available at every prefix
length, without first printing or naming the complete ray table. -/
theorem nonzeroRowRay_prefixClasses_partition
    (operation : Fin d → Fin d → Fin d → Fin d) (malTsev : IsMalTsev operation)
    (preserves : PreservesRelation operation (NonplanarNonzeroRowRayRelation P f))
    (first second : List (Fin d)) (sameLength : first.length = second.length) :
    prefixStructuralClasses (supported) (ray) first = prefixStructuralClasses (supported) (ray) second ∨
      Disjoint (prefixStructuralClasses (supported) (ray) first)
        (prefixStructuralClasses (supported) (ray) second) := by
  classical
  by_cases short : first.length ≤ t
  · let front := first.length
    let tail := t - front
    have size : front + tail = t := Nat.add_sub_of_le short
    have relocated : ∀ (g : (Fin ((front + tail) + 1) → Fin d) → P.K),
        PreservesRelation operation (NonplanarNonzeroRowRayRelation P g) →
        ∀ (left right : Fin front → Fin d),
          prefixStructuralClasses
              (fun tuple => nonplanarRowVector g tuple ≠ 0)
              (fun tuple => projectiveRay P.K (nonplanarRowVector g tuple))
              (List.ofFn left) =
            prefixStructuralClasses
              (fun tuple => nonplanarRowVector g tuple ≠ 0)
              (fun tuple => projectiveRay P.K (nonplanarRowVector g tuple))
              (List.ofFn right) ∨
          Disjoint
            (prefixStructuralClasses
              (fun tuple => nonplanarRowVector g tuple ≠ 0)
              (fun tuple => projectiveRay P.K (nonplanarRowVector g tuple))
              (List.ofFn left))
            (prefixStructuralClasses
              (fun tuple => nonplanarRowVector g tuple ≠ 0)
              (fun tuple => projectiveRay P.K (nonplanarRowVector g tuple))
              (List.ofFn right)) := by
      intro g preservesG left right
      rw [prefixStructuralClasses_ofFn_eq_prefixRowClasses,
        prefixStructuralClasses_ofFn_eq_prefixRowClasses]
      exact rowRayTypes_equal_or_disjoint_of_malTsev P g operation malTsev preservesG left right
    have same := relocated
    rw [size] at same
    let left : Fin front → Fin d := Encoding.Table.entry first rfl
    let right : Fin front → Fin d := Encoding.Table.entry second sameLength.symm
    have leftList : List.ofFn left = first := Encoding.Table.ofFn_entry _ _
    have rightList : List.ofFn right = second := Encoding.Table.ofFn_entry _ _
    simpa only [leftList, rightList] using same f preserves left right
  · left
    have empty (pre : List (Fin d)) (tooLong : t < pre.length) :
        prefixStructuralClasses (supported) (ray) pre = ∅ := by
      ext r
      change (∃ tuple : Fin t → Fin d, row tuple ≠ 0 ∧
        (List.ofFn tuple).take pre.length = pre ∧ (ray) tuple = r) ↔ False
      constructor
      · rintro ⟨tuple, _, prefixEq, _⟩
        have size := congrArg List.length prefixEq
        rw [List.length_take, List.length_ofFn, min_eq_right (Nat.le_of_lt tooLong)] at size
        omega
      · exact False.elim
    have tooLong : t < first.length := by omega
    rw [empty first tooLong, empty second (sameLength ▸ tooLong)]

end SymPlGH.Problem.CaiChen
