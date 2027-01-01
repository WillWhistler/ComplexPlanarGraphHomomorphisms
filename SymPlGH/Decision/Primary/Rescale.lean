module

public import SymPlGH.Decision.Even.Sound
public import SymPlGH.Decision.Primary.Torsion

/-!
# Rescaled fields

Theorem 11.1 (for a nonzero row moment of index `j` one nonzero entry `b_j` is chosen): the
cyclic datum depends on the choice of the normalizing entries only through one nonzero constant per
field. Two palettes over the same block whose fields are nonzero multiples of each other at equal
grades have the same gadgets up to nonzero scalars.

* `presentationWithFields`: the same field and block with new field lists.
* `RescaledFields R R'`: every field of `R'` is a nonzero multiple of a field of `R` of the same
  grade, and the orders agree.
* `rescaleGadget`, `rescaleGadget_tensor`: a gadget of `R'` gives a gadget of `R` on the
  same graph and ports whose tensor is a nonzero multiple.
* `neutralTables_rescaled`, `neutralTables_flat_of_rescaled`: every neutral table of `R'` is a
  nonzero multiple of a neutral table of `R` at the same period, so flatness passes from `R` to `R'`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Primary

open SymPlGH.TwoSorted SymPlGH.TwoSorted.ResidueBoundaryGadget
open scoped Classical

variable {l r : ℕ}

/-- The same field and block with new field lists. -/
abbrev presentationWithFields (P : Presentation l r) (left : List (Fin l → P.field.K))
    (right : List (Fin r → P.field.K)) : Presentation l r :=
  ⟨P.field, P.block, left, right⟩

variable {P : Presentation l r} {left : List (Fin l → P.field.K)} {right : List (Fin r → P.field.K)}

/-- Every field of `R'` is a nonzero multiple of a field of `R` of the same grade; the orders
agree. -/
def RescaledFields (R : ResiduePalette P) (R' : ResiduePalette (presentationWithFields P left right)) :
    Prop :=
  R'.leftOrder = R.leftOrder ∧ R'.rightOrder = R.rightOrder ∧
  (∀ j' : Fin left.length, ∃ (j : Fin P.leftFields.length) (c : P.field.K), c ≠ 0 ∧
      left.get j' = c • P.leftFields.get j ∧ R'.left_grade j' = R.left_grade j) ∧
  (∀ j' : Fin right.length, ∃ (j : Fin P.rightFields.length) (c : P.field.K), c ≠ 0 ∧
      right.get j' = c • P.rightFields.get j ∧ R'.right_grade j' = R.right_grade j)

variable {R : ResiduePalette P} {R' : ResiduePalette (presentationWithFields P left right)}
  (h : RescaledFields R R')

/-- The label of `R` chosen for a left label of `R'`. -/
def RescaledFields.leftLabel (j' : Fin left.length) : Fin P.leftFields.length :=
  Classical.choose (h.2.2.1 j')

/-- The constant of a left label. -/
def RescaledFields.leftScale (j' : Fin left.length) : P.field.K :=
  Classical.choose (Classical.choose_spec (h.2.2.1 j'))

/-- The field label chosen for a right field of the rescaling. -/
def RescaledFields.rightLabel (j' : Fin right.length) : Fin P.rightFields.length :=
  Classical.choose (h.2.2.2 j')

/-- The scale factor chosen for a right field of the rescaling. -/
def RescaledFields.rightScale (j' : Fin right.length) : P.field.K :=
  Classical.choose (Classical.choose_spec (h.2.2.2 j'))

/-- Each rescaled left field is a nonzero multiple of its labelled field with the same grade. -/
theorem RescaledFields.left_spec (j' : Fin left.length) :
    h.leftScale j' ≠ 0 ∧ left.get j' = h.leftScale j' • P.leftFields.get (h.leftLabel j') ∧
      R'.left_grade j' = R.left_grade (h.leftLabel j') :=
  Classical.choose_spec (Classical.choose_spec (h.2.2.1 j'))

/-- Each rescaled right field is a nonzero multiple of its labelled field with the same grade. -/
theorem RescaledFields.right_spec (j' : Fin right.length) :
    h.rightScale j' ≠ 0 ∧ right.get j' = h.rightScale j' • P.rightFields.get (h.rightLabel j') ∧
      R'.right_grade j' = R.right_grade (h.rightLabel j') :=
  Classical.choose_spec (Classical.choose_spec (h.2.2.2 j'))

/-- Rescaling keeps the grade of every left word. -/
theorem RescaledFields.leftWord_grade (marks : List (Fin left.length)) :
    ((marks.map h.leftLabel).map R.left_grade).sum = (marks.map R'.left_grade).sum := by
  rw [List.map_map]
  congr 1
  exact List.map_congr_left fun j' _ => (h.left_spec j').2.2.symm

/-- Rescaling keeps the grade of every right word. -/
theorem RescaledFields.rightWord_grade (marks : List (Fin right.length)) :
    ((marks.map h.rightLabel).map R.right_grade).sum = (marks.map R'.right_grade).sum := by
  rw [List.map_map]
  congr 1
  exact List.map_congr_left fun j' _ => (h.right_spec j').2.2.symm

/-- The rescaled left product table of a word is the product of the scales times the original
    table. -/
theorem RescaledFields.leftWord_table (marks : List (Fin left.length)) (x : Fin l) :
    gradedProductTable left marks x =
      (marks.map h.leftScale).prod * gradedProductTable P.leftFields (marks.map h.leftLabel) x := by
  induction marks with
  | nil => simp [gradedProductTable]
  | cons j' tail ih =>
    rw [gradedProductTable_apply, gradedProductTable_apply] at ih ⊢
    simp only [List.map_cons, List.prod_cons] at ih ⊢
    rw [ih, (h.left_spec j').2.1]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

/-- The rescaled right product table of a word is the product of the scales times the original
    table. -/
theorem RescaledFields.rightWord_table (marks : List (Fin right.length)) (y : Fin r) :
    gradedProductTable right marks y =
      (marks.map h.rightScale).prod * gradedProductTable P.rightFields (marks.map h.rightLabel) y := by
  induction marks with
  | nil => simp [gradedProductTable]
  | cons j' tail ih =>
    rw [gradedProductTable_apply, gradedProductTable_apply] at ih ⊢
    simp only [List.map_cons, List.prod_cons] at ih ⊢
    rw [ih, (h.right_spec j').2.1]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

/-- A product of left scales is nonzero. -/
theorem RescaledFields.leftScale_prod_ne_zero (marks : List (Fin left.length)) :
    (marks.map h.leftScale).prod ≠ 0 :=
  List.prod_ne_zero (by simp only [List.mem_map, not_exists, not_and]; exact
    fun j' _ z => (h.left_spec j').1 z)

/-- A product of right scales is nonzero. -/
theorem RescaledFields.rightScale_prod_ne_zero (marks : List (Fin right.length)) :
    (marks.map h.rightScale).prod ≠ 0 :=
  List.prod_ne_zero (by simp only [List.mem_map, not_exists, not_and]; exact
    fun j' _ z => (h.right_spec j').1 z)

variable {n : ℕ} {word : Fin n → Bool}

/-- **A rescaled gadget**: the same graph and ports, every label replaced by its chosen label of
`R`. -/
def rescaleGadget (G' : ResidueBoundaryGadget R' word) : ResidueBoundaryGadget R word :=
  ⟨⟨G'.input.graph, fun v => (G'.input.leftMarks v).map h.leftLabel,
      fun w => (G'.input.rightMarks w).map h.rightLabel⟩, G'.ports, G'.typed, G'.ordered, by
    constructor
    · intro v away
      change ((((G'.input.leftMarks v).map h.leftLabel).map R.left_grade).sum) % R.leftOrder =
        G'.input.graph.val.leftDegree v % R.leftOrder
      exact (congrArg (· % R.leftOrder) (h.leftWord_grade (G'.input.leftMarks v))).trans
        (h.1 ▸ G'.legal.1 v away)
    · intro w away
      change ((((G'.input.rightMarks w).map h.rightLabel).map R.right_grade).sum) % R.rightOrder =
        G'.input.graph.val.rightDegree w % R.rightOrder
      exact (congrArg (· % R.rightOrder) (h.rightWord_grade (G'.input.rightMarks w))).trans
        (h.2.1 ▸ G'.legal.2 w away)⟩

/-- The scalar of a rescaled gadget: the product of the constants of all its labels. -/
def rescaleScalar (G' : ResidueBoundaryGadget R' word) : P.field.K :=
  (∏ v, ((G'.input.leftMarks v).map h.leftScale).prod) *
    ∏ w, ((G'.input.rightMarks w).map h.rightScale).prod

/-- The rescaling scalar of a gadget is nonzero. -/
theorem rescaleScalar_ne_zero (G' : ResidueBoundaryGadget R' word) :
    rescaleScalar h G' ≠ 0 :=
  mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ => h.leftScale_prod_ne_zero _)
    (Finset.prod_ne_zero_iff.mpr fun _ _ => h.rightScale_prod_ne_zero _)

set_option backward.isDefEq.respectTransparency false in
/-- **The tensor of a rescaled gadget** is the original tensor divided by a nonzero scalar. -/
theorem rescaleGadget_tensor (G' : ResidueBoundaryGadget R' word) :
    G'.tensor = rescaleScalar h G' • (rescaleGadget h G').tensor := by
  funext c
  change _ = rescaleScalar h G' * (rescaleGadget h G').tensor c
  rw [G'.tensor_eq_weightedRead, (rescaleGadget h G').tensor_eq_weightedRead]
  have hl : (fun v => gradedProductTable (presentationWithFields P left right).leftFields
      (G'.input.leftMarks v)) = fun v x => ((G'.input.leftMarks v).map h.leftScale).prod *
        gradedProductTable P.leftFields ((G'.input.leftMarks v).map h.leftLabel) x :=
    funext fun v => funext fun x => h.leftWord_table _ x
  have hr : (fun w => gradedProductTable (presentationWithFields P left right).rightFields
      (G'.input.rightMarks w)) = fun w y => ((G'.input.rightMarks w).map h.rightScale).prod *
        gradedProductTable P.rightFields ((G'.input.rightMarks w).map h.rightLabel) y :=
    funext fun w => funext fun y => h.rightWord_table _ y
  rw [hl, hr, weightedRead_mul_vertexScalars]
  rfl

section Cyclic

variable {period : ℕ}

/-- A rescaled cyclic gadget: the same graph, ports and tags, every label replaced by its chosen
label of `R`. -/
def rescaleCyclic (G' : CyclicBoundaryGadget R' period word) : CyclicBoundaryGadget R period word where
  graph := G'.graph
  ports := G'.ports
  typed := G'.typed
  ordered := G'.ordered
  left v := (G'.left v).map fun e => (h.leftLabel e.1, e.2)
  right w := (G'.right w).map fun e => (h.rightLabel e.1, e.2)
  leftLift v e mem := by
    obtain ⟨e', mem', rfl⟩ := List.mem_map.mp mem
    have := G'.leftLift v e' mem'
    rw [(h.left_spec e'.1).2.2, h.1] at this
    exact this
  rightLift w e mem := by
    obtain ⟨e', mem', rfl⟩ := List.mem_map.mp mem
    have := G'.rightLift w e' mem'
    rw [(h.right_spec e'.1).2.2, h.2.1] at this
    exact this
  leftClosed v off := by
    simpa only [List.map_map, Function.comp_def] using G'.leftClosed v off
  rightClosed w off := by
    simpa only [List.map_map, Function.comp_def] using G'.rightClosed w off

/-- Rescaling keeps the terminal tags. -/
theorem rescaleCyclic_terminalTag (positive : 0 < period) (G' : CyclicBoundaryGadget R' period word) :
    (rescaleCyclic h G').terminalTag positive = G'.terminalTag positive := by
  funext i
  unfold CyclicBoundaryGadget.terminalTag
  apply Fin.ext
  simp only [rescaleCyclic, List.map_map, Function.comp_def]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The local tensor of a gadget is its rescaling scalar times the local tensor of the rescaled
    gadget. -/
theorem rescaleCyclic_toLocal_tensor (G' : CyclicBoundaryGadget R' period word)
    (ld : R.leftOrder ∣ period) (rd : R.rightOrder ∣ period)
    (ld' : R'.leftOrder ∣ period) (rd' : R'.rightOrder ∣ period) :
    (G'.toLocal ld' rd').tensor =
      rescaleScalar h (G'.toLocal ld' rd') • ((rescaleCyclic h G').toLocal ld rd).tensor := by
  rw [rescaleGadget_tensor h (G'.toLocal ld' rd')]
  congr 1
  funext c
  rw [(rescaleGadget h (G'.toLocal ld' rd')).tensor_eq_weightedRead,
    ((rescaleCyclic h G').toLocal ld rd).tensor_eq_weightedRead]
  congr 1
  · funext v
    change gradedProductTable P.leftFields (((G'.left v).map Prod.fst).map h.leftLabel) =
      gradedProductTable P.leftFields (((G'.left v).map fun e => (h.leftLabel e.1, e.2)).map Prod.fst)
    simp only [List.map_map, Function.comp_def]
  · funext w
    change gradedProductTable P.rightFields (((G'.right w).map Prod.fst).map h.rightLabel) =
      gradedProductTable P.rightFields (((G'.right w).map fun e => (h.rightLabel e.1, e.2)).map Prod.fst)
    simp only [List.map_map, Function.comp_def]

include h in
/-- **Neutral tables under rescaling**: every neutral table of `R'` is a nonzero multiple of a
neutral table of `R` at the same period. -/
theorem neutralTables_rescaled (positive : 0 < period)
    (ld : R.leftOrder ∣ period) (rd : R.rightOrder ∣ period)
    (ld' : R'.leftOrder ∣ period) (rd' : R'.rightOrder ∣ period) :
    ∀ f' ∈ SymPlGH.Decision.Even.neutralTables R' period positive ld' rd',
      ∃ f ∈ SymPlGH.Decision.Even.neutralTables R period positive ld rd,
        ∃ s : P.field.K, s ≠ 0 ∧ f' = fun p => s * f p := by
  rintro _ ⟨G', conn, bare, tag, rfl⟩
  refine ⟨_, ⟨rescaleCyclic h G', conn, ?_, ?_, rfl⟩, rescaleScalar h (G'.toLocal ld' rd'),
    rescaleScalar_ne_zero h _, ?_⟩
  · intro i v hv
    change (G'.left v).map _ = []
    rw [bare i v hv, List.map_nil]
  · rw [rescaleCyclic_terminalTag h positive]
    exact tag
  · funext p
    exact congrFun (rescaleCyclic_toLocal_tensor h G' ld rd ld' rd') _

include h in
/-- **Flatness passes to the rescaled palette.** -/
theorem neutralTables_flat_of_rescaled (positive : 0 < period)
    (ld : R.leftOrder ∣ period) (rd : R.rightOrder ∣ period)
    (ld' : R'.leftOrder ∣ period) (rd' : R'.rightOrder ∣ period)
    (flat : ∀ f ∈ SymPlGH.Decision.Even.neutralTables R period positive ld rd,
      SymPlGH.HasTorsionRatios f) :
    ∀ f' ∈ SymPlGH.Decision.Even.neutralTables R' period positive ld' rd',
      SymPlGH.HasTorsionRatios f' := by
  intro f' mem
  obtain ⟨f, fmem, s, _, rfl⟩ := neutralTables_rescaled h positive ld rd ld' rd' f' mem
  exact HasTorsionRatios.const_mul (flat f fmem) s

end Cyclic

end SymPlGH.Decision.Primary
