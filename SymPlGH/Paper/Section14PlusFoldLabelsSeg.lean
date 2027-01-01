module

public import SymPlGH.Paper.Section14PlusFoldLabels
public import SymPlGH.Evaluation.Summation.FoldDenote
public import SymPlGH.Complexity.Structured.OptionSome
public import SymPlGH.Complexity.Structured.FramedListPrefixRange
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.FramedListCons
public import SymPlGH.Complexity.Structured.FramedListAttachRetained

/-!
# The first part of the list of the fold: `Inv` and the sets of the values of the maps on it (Lemma 14.36)

The first part of the list of the fold of Lemma 14.36 is the set `R₁ = Inv` followed by the sets on which the maps on
`Inv` take given values, the members of the second kind on `R₁`: for the label `ℓ` at the position `i` of a list of
labels and every value `v` among the `r` labels, the fibre `{z ∈ Inv : lab ℓ z = v}` at the index `1 + i r + v`.

* `labBlock`, `labTail`, `labDefs`: the members; `labDefs_getElem_zero`, `labTail_getElem`: the member at an index;
* `labFibreIdx`: **the index of the set of the value `v` of the label at a position**;
* `labDefsP`, `labDefsP_run`: the members as a program on an environment listing the labels;
* `labDefs_denotesAt`: **the members denote `Inv` and the fibres of the maps on it** (`DenotesAt` at the index `0`);
* `labDefs_closed`: the only union of the part, `Inv`, is preserved;
* `labDefs_congruent`: every fibre is taken of a label congruence on `Inv`, when every label of the list is one.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Summation

section Defs

variable (r : ℕ)

/-- **The sets of the values of the label `ℓ`**: the fibres `{lab ℓ = v}` on the member `0`, one for every value. -/
def labBlock (ℓ : ℕ) : FoldDefs r := (List.finRange r).map fun v => (([] : List FramePiece), some (0, ℓ, v))

/-- **The sets of the values of the labels of a list**, one block after the other. -/
def labTail (ls : List ℕ) : FoldDefs r := (ls.map (labBlock r)).flatten

/-- **The first part of the list of the fold**: `Inv` (the union of the one empty piece, on the domain), then the sets
of the values of the labels of the list `ls` on it. -/
def labDefs (ls : List ℕ) : FoldDefs r := ([(([] : List ℕ), ([] : List ℕ))], none) :: labTail r ls

/-- **The index of the set of the value `v` of the label at the position `i` of the list** in the first part. -/
def labFibreIdx (i : ℕ) (v : Fin r) : ℕ := 1 + (i * r + v)

theorem length_labBlock (ℓ : ℕ) : (labBlock r ℓ).length = r := by simp [labBlock]

theorem length_labTail (ls : List ℕ) : (labTail r ls).length = ls.length * r := by
  induction ls with
  | nil => simp [labTail]
  | cons ℓ ls ih =>
      simp only [labTail, List.map_cons, List.flatten_cons, List.length_append] at ih ⊢
      rw [ih, length_labBlock, List.length_cons, Nat.succ_mul]
      omega

theorem length_labDefs (ls : List ℕ) : (labDefs r ls).length = 1 + ls.length * r := by
  simp [labDefs, length_labTail, Nat.add_comm]

theorem labTail_pos {ls : List ℕ} {i : ℕ} (h : i < (labTail r ls).length) : 0 < r :=
  Nat.pos_of_ne_zero fun h0 => by simp [length_labTail, h0] at h

theorem labTail_div_lt {ls : List ℕ} {i : ℕ} (h : i < (labTail r ls).length) : i / r < ls.length := by
  rw [length_labTail] at h
  exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h)

/-- The member of the tail at an index: the fibre on `Inv` of the label at the position `i / r` of the list, at the
value `i % r`. -/
theorem labTail_getElem (ls : List ℕ) (i : ℕ) (h : i < (labTail r ls).length) :
    (labTail r ls)[i] = ([], some (0, ls[i / r]'(labTail_div_lt r h), ⟨i % r, Nat.mod_lt _ (labTail_pos r h)⟩)) := by
  induction ls generalizing i with
  | nil => simp [length_labTail] at h
  | cons ℓ ls ih =>
      have hr := labTail_pos r h
      have e : labTail r (ℓ :: ls) = labBlock r ℓ ++ labTail r ls := by
        simp only [labTail, List.map_cons, List.flatten_cons]
      simp only [e]
      by_cases hi : i < r
      · rw [List.getElem_append_left (by rw [length_labBlock]; exact hi)]
        simp only [labBlock, List.getElem_map, List.getElem_finRange]
        have hdiv : i / r = 0 := Nat.div_eq_of_lt hi
        have hmod : i % r = i := Nat.mod_eq_of_lt hi
        simp only [hdiv, List.getElem_cons_zero]
        refine Prod.ext rfl (congrArg some (Prod.ext rfl (Prod.ext rfl (Fin.ext ?_))))
        simp [hmod]
      · have hl : (labBlock r ℓ).length = r := length_labBlock r ℓ
        have hi' : i - r < (labTail r ls).length := by
          have := h
          rw [e, List.length_append, hl] at this
          omega
        rw [List.getElem_append_right (by rw [hl]; omega)]
        simp only [hl]
        rw [ih (i - r) hi']
        have hdiv : i / r = (i - r) / r + 1 := by
          rw [← Nat.sub_add_cancel (Nat.le_of_not_lt hi), Nat.add_div_right _ hr, Nat.add_sub_cancel]
        have hmod : (i - r) % r = i % r := by
          conv_rhs => rw [← Nat.sub_add_cancel (Nat.le_of_not_lt hi)]
          rw [Nat.add_mod_right]
        refine Prod.ext rfl (congrArg some (Prod.ext rfl (Prod.ext ?_ (Fin.ext hmod))))
        simp only [hdiv, List.getElem_cons_succ]

theorem labDefs_getElem_succ (ls : List ℕ) (i : ℕ) (h : i + 1 < (labDefs r ls).length) :
    (labDefs r ls)[i + 1] = (labTail r ls)[i]'(by simp [labDefs] at h; omega) := rfl

/-- **The member at the index of the set of the value `v` of the label at the position `i`** is the fibre of that
label at `v` on `Inv`. -/
theorem labDefs_getElem_fibre {ls : List ℕ} {i : ℕ} (hi : i < ls.length) (v : Fin r) :
    ∃ h : labFibreIdx r i v < (labDefs r ls).length,
      (labDefs r ls)[labFibreIdx r i v] = ([], some (0, ls[i], v)) := by
  have hlt : i * r + v < ls.length * r := by
    have := v.isLt
    have : (i + 1) * r ≤ ls.length * r := Nat.mul_le_mul_right _ hi
    rw [Nat.succ_mul] at this
    omega
  have hl : labFibreIdx r i v < (labDefs r ls).length := by
    rw [length_labDefs]; unfold labFibreIdx; omega
  refine ⟨hl, ?_⟩
  have e : labFibreIdx r i v = (i * r + v) + 1 := by unfold labFibreIdx; omega
  simp only [e]
  rw [labDefs_getElem_succ, labTail_getElem]
  have hr : 0 < r := lt_of_le_of_lt (Nat.zero_le _) v.isLt
  have hdiv : (i * r + v) / r = i := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hr, Nat.div_eq_of_lt v.isLt, Nat.zero_add]
  have hmod : (i * r + v) % r = v := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt v.isLt]
  refine Prod.ext rfl (congrArg some (Prod.ext rfl (Prod.ext ?_ (Fin.ext hmod))))
  simp only [hdiv]

end Defs

/-! ## The first part as a program -/

section Program

variable (r : ℕ) {E : Type} {eE : BitEncoding E}

/-- The fibre of the label `ℓ` at the value `v` on the member `0`, as a program. -/
def labEntryP : Program (Fin r × ℕ) (FoldDef r) (prodBitEncoding (finBitEncoding r) natBitEncoding) (foldDefBits r) :=
  (constant _ frameDefBits []).fanout ((optionSome (fibreRefBits r)).comp
    ((constant _ natBitEncoding 0).fanout ((projectSecond _ _).fanout (projectFirst _ _))))

/-- The block of the label `ℓ` as a program. -/
def labBlockP : Program ℕ (FoldDefs r) natBitEncoding (foldDefsBits r) :=
  (mapFramedList (labEntryP r)).comp ((attachRetainedToFramedList (finBitEncoding r) natBitEncoding).comp
    ((constant _ (listBitEncoding (finBitEncoding r)) (List.finRange r)).fanout (Program.identity _)))

theorem labBlockP_run (ℓ : ℕ) : (labBlockP r).run ℓ = labBlock r ℓ := by
  simp [labBlockP, labEntryP, labBlock, Function.comp_def, optionSome]

/-- **The first part of the list of the fold as a program**, on an environment listing the labels of the maps
(`idxP`): `Inv`, then the blocks of the labels in their order. -/
def labDefsP (idxP : Program E (List ℕ) eE (listBitEncoding natBitEncoding)) :
    Program E (FoldDefs r) eE (foldDefsBits r) :=
  (consFramedList (foldDefBits r)).comp ((constant _ (foldDefBits r) ([(([] : List ℕ), ([] : List ℕ))], none)).fanout
    ((flattenFramedList (foldDefBits r)).comp ((mapFramedList (labBlockP r)).comp idxP)))

theorem labDefsP_run (idxP : Program E (List ℕ) eE (listBitEncoding natBitEncoding)) (e : E) :
    (labDefsP r idxP).run e = labDefs r (idxP.run e) := by
  simp only [labDefsP, Program.comp_run, Program.fanout_run, consFramedList_run, constant_run,
    flattenFramedList_run, mapFramedList_run, labDefs, labTail]
  congr 2
  exact List.map_congr_left fun ℓ _ => labBlockP_run r ℓ

end Program

/-! ## The facts of the first part -/

section Facts

variable {r N d : ℕ} (ls : List ℕ) (op : Fin d → Fin d → Fin d → Fin d) (dom : (Fin N → Fin d) → Prop)
  (lab : ℕ → (Fin N → Fin d) → Fin r) (rel : ℕ → (Fin N → Fin d) → Prop)

/-- **The first part denotes `Inv` and the fibres of the maps on it** (Lemma 14.36, the members of the second kind
on `R₁ = Inv`): when the family is the domain at the index `0`, and at the index of the value `v` of the label at the
position `i` the fibre of that label at `v` on it. -/
theorem labDefs_denotesAt (h0 : ∀ z, rel 0 z ↔ dom z)
    (hf : ∀ i (hi : i < ls.length) (v : Fin r) z, rel (labFibreIdx r i v) z ↔ rel 0 z ∧ lab ls[i] z = v) :
    DenotesAt dom lab 0 (labDefs r ls) rel := by
  refine ⟨fun i h pc hpc => ?_, fun i h ref href => ?_, fun i h hn z => ?_, fun i h ref href z => ?_⟩
  · rcases i with _ | i
    · simp only [labDefs, List.getElem_cons_zero, List.mem_singleton] at hpc
      subst hpc
      exact ⟨rfl, fun j hj => absurd hj (List.not_mem_nil)⟩
    · rw [labDefs_getElem_succ, labTail_getElem] at hpc
      exact absurd hpc (List.not_mem_nil)
  · rcases i with _ | i
    · simp [labDefs] at href
    · rw [labDefs_getElem_succ, labTail_getElem] at href
      simp only [Option.mem_def, Option.some.injEq] at href
      subst href
      show 0 < 0 + (i + 1)
      omega
  · rcases i with _ | i
    · simp only [labDefs, List.getElem_cons_zero, List.mem_singleton, exists_eq_left, Nat.add_zero,
        List.not_mem_nil, false_imp_iff, implies_true, and_true]
      exact h0 z
    · rw [labDefs_getElem_succ, labTail_getElem] at hn
      exact absurd hn (by simp)
  · rcases i with _ | i
    · simp [labDefs] at href
    · have hi : i < (labTail r ls).length := by simp [labDefs] at h; omega
      rw [labDefs_getElem_succ, labTail_getElem] at href
      simp only [Option.mem_def, Option.some.injEq] at href
      subst href
      have hr := labTail_pos r hi
      have e : 0 + (i + 1) = labFibreIdx r (i / r) ⟨i % r, Nat.mod_lt _ hr⟩ := by
        unfold labFibreIdx
        have := Nat.div_add_mod' i r
        simp only
        omega
      rw [e]
      exact hf _ (labTail_div_lt r hi) _ z

/-- **The only union of the first part, `Inv`, is preserved.** -/
theorem labDefs_closed (h0 : ∀ z, rel 0 z ↔ dom z) (hdom : PreservesRelation op dom) :
    ∀ i (h : i < (labDefs r ls).length), (labDefs r ls)[i].2 = none → PreservesRelation op (rel (0 + i)) := by
  intro i h hn
  rcases i with _ | i
  · have e : rel (0 + 0) = dom := funext fun z => propext (h0 z)
    rw [e]
    exact hdom
  · rw [labDefs_getElem_succ, labTail_getElem] at hn
    exact absurd hn (by simp)

/-- **Every fibre of the first part is taken of a label congruence** on `Inv`, when every label of the list is one. -/
theorem labDefs_congruent (h0 : ∀ z, rel 0 z ↔ dom z) (hcong : ∀ ℓ ∈ ls, LabelCongruence op dom (lab ℓ)) :
    ∀ i (h : i < (labDefs r ls).length), ∀ ref ∈ (labDefs r ls)[i].2, LabelCongruence op (rel ref.1) (lab ref.2.1) := by
  intro i h ref href
  rcases i with _ | i
  · simp [labDefs] at href
  · have hi : i < (labTail r ls).length := by simp [labDefs] at h; omega
    rw [labDefs_getElem_succ, labTail_getElem] at href
    simp only [Option.mem_def, Option.some.injEq] at href
    subst href
    have e : rel 0 = dom := funext fun z => propext (h0 z)
    show LabelCongruence op (rel 0) (lab (ls[i / r]'(labTail_div_lt r hi)))
    rw [e]
    exact hcong _ (List.getElem_mem _)

end Facts

end SymPlGH.Paper.Section14Record
