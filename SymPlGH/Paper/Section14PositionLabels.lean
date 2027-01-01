module

public import SymPlGH.Paper.Section14RecordTableLedgerSum

/-!
# The labels named by a tuple of numbers at the positions (Lemmas 14.34, 14.54, 14.55)

A tuple `z` of numbers at the positions of the table (`PlusData.width`) names labels through the decoders of the data
of the expansion: at a leaf the list whose images are the numbers at the positions of the leaf, at the start of a run
the label whose number is the number at its position. The decoders are injective, so a tuple names at most one label
at every variable (`PlusData.Names.unique`), and the labels determine the tuple (`PlusData.Names.tuple_unique`).

* `PlusData.lab`: **the labels `lab z` named by a tuple `z`**, `none` when some block names no label;
* `PlusData.lab_eq_some_iff`, `PlusData.lab_isSome_iff`: its specification;
* `PlusData.positions`, `PlusData.lab_positions`: the tuple of the numbers of a family of decoded labels, whose labels
  are these;
* `PlusData.F_of_lab`, `PlusData.F_of_lab_none`: the table at a tuple is the marginal of the record at its labels, and
  zero where it names none;
* `PlusData.lab_of_F_ne_zero`: a tuple at which the table does not vanish names labels.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation
open scoped BigOperators

attribute [local instance] SymPlGH.Evaluation.Odd.Record.Expr.labelsFintype

namespace PlusData

variable (P : PlusData) (c : CExpr P.R.signature) {ps : List ℕ}

/-- A leaf has one position for each number of the family. -/
theorem width_leaf {j : ℕ} (hk : P.kindAt c j = none) : P.width c j = P.numbers := by
  simp [width, hk]

/-- A start has one position. -/
theorem width_start {j : ℕ} {a₀ : Fin P.R.letters} (hk : P.kindAt c j = some a₀) : P.width c j = 1 := by
  simp [width, hk]

/-- **The decoder of a leaf**: the images of the list decoded from the label. -/
theorem decode_leaf_iff {j : ℕ} (hk : P.kindAt c j = none) (a : Fin P.labels)
    (b₁ : Fin (P.width c j) → Fin P.numbers) :
    P.decode c j a = some b₁ ↔ ∃ t, P.decodeLeaf a = some t ∧ ∀ k, b₁ k = t (Fin.cast (P.width_leaf c hk) k) := by
  have hns : ¬ (P.kindAt c j).isSome := by rw [hk]; simp
  unfold decode
  rw [dif_neg hns]
  constructor
  · intro h
    obtain ⟨t, ht, e⟩ := Option.map_eq_some_iff.mp h
    exact ⟨t, ht, fun k => by rw [← e]⟩
  · rintro ⟨t, ht, hb⟩
    rw [ht, Option.map_some]
    exact congrArg some (funext fun k => (hb k).symm)

/-- **The decoder of a start**: the number decoded from the label. -/
theorem decode_start_iff {j : ℕ} {a₀ : Fin P.R.letters} (hk : P.kindAt c j = some a₀) (a : Fin P.labels)
    (b₁ : Fin (P.width c j) → Fin P.numbers) :
    P.decode c j a = some b₁ ↔ ∃ t, P.decodeStart a₀ a = some t ∧ ∀ k, b₁ k = t := by
  have hsm : (P.kindAt c j).isSome := by rw [hk]; simp
  have hget : (P.kindAt c j).get hsm = a₀ := by simp [hk]
  unfold decode
  rw [dif_pos hsm, hget]
  constructor
  · intro h
    obtain ⟨t, ht, e⟩ := Option.map_eq_some_iff.mp h
    exact ⟨t, ht, fun k => by rw [← e]⟩
  · rintro ⟨t, ht, hb⟩
    rw [ht, Option.map_some]
    exact congrArg some (funext fun k => (hb k).symm)

/-- **A tuple of numbers at the positions names a family of labels**: the decoder of every variable takes its label
to the block of the tuple at the variable. -/
def Names (t : Fin (∑ j : Fin ps.length, P.width c j) → Fin P.numbers) (z : Fin ps.length → Fin P.labels) : Prop :=
  Decodes (fun j : Fin ps.length => P.width c j) (fun j : Fin ps.length => P.decode c j) z t

open Classical in
/-- **The labels `lab z` named by a tuple `z` of numbers at the positions**, `none` when the block of some variable
is the image of no label. -/
def lab (t : Fin (∑ j : Fin ps.length, P.width c j) → Fin P.numbers) : Option (Fin ps.length → Fin P.labels) :=
  if hz : ∃ z, P.Names c t z then some (Classical.choose hz) else none

variable {P c}

/-- A tuple names at most one family of labels. -/
theorem Names.unique {t : Fin (∑ j : Fin ps.length, P.width c j) → Fin P.numbers}
    {z z' : Fin ps.length → Fin P.labels} (h : P.Names c t z) (h' : P.Names c t z') : z = z' :=
  Decodes.unique (fun j => decode_injective c j) h h'

/-- The labels named by a tuple determine the tuple. -/
theorem Names.tuple_unique {t t' : Fin (∑ j : Fin ps.length, P.width c j) → Fin P.numbers}
    {z : Fin ps.length → Fin P.labels} (h : P.Names c t z) (h' : P.Names c t' z) : t = t' :=
  eq_of_blocksOf fun j => Option.some.inj ((h j).symm.trans (h' j))

/-- **The specification of `lab`**: `lab z` is the family of labels that `z` names. -/
theorem lab_eq_some_iff (t : Fin (∑ j : Fin ps.length, P.width c j) → Fin P.numbers)
    (z : Fin ps.length → Fin P.labels) : P.lab c t = some z ↔ P.Names c t z := by
  classical
  unfold lab
  split_ifs with hz
  · refine ⟨fun e => ?_, fun h => ?_⟩
    · rw [← Option.some.inj e]
      exact Classical.choose_spec hz
    · rw [(Classical.choose_spec hz).unique h]
  · exact ⟨fun e => absurd e (by simp), fun h => absurd ⟨z, h⟩ hz⟩

/-- `lab z` is defined exactly where `z` names a family of labels. -/
theorem lab_isSome_iff (t : Fin (∑ j : Fin ps.length, P.width c j) → Fin P.numbers) :
    (P.lab c t).isSome ↔ ∃ z, P.Names c t z := by
  constructor
  · intro h
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp h
    exact ⟨z, (lab_eq_some_iff t z).mp hz⟩
  · rintro ⟨z, hz⟩
    rw [(lab_eq_some_iff t z).mpr hz]
    rfl

/-- `lab z` at the variable `j` is decoded to the block of `z` at `j`. -/
theorem decode_lab {t : Fin (∑ j : Fin ps.length, P.width c j) → Fin P.numbers} {z : Fin ps.length → Fin P.labels}
    (h : P.lab c t = some z) (j : Fin ps.length) :
    P.decode c j (z j) = some (blocksOf (fun j : Fin ps.length => P.width c j) t j) :=
  (lab_eq_some_iff t z).mp h j

variable (P c)

/-- **The tuple of the numbers of a family of decoded labels.** -/
def positions (z : Fin ps.length → Fin P.labels) (blocks : ∀ j : Fin ps.length, Fin (P.width c j) → Fin P.numbers)
    (h : ∀ j : Fin ps.length, P.decode c j (z j) = some (blocks j)) : Fin (∑ j : Fin ps.length, P.width c j) → Fin P.numbers :=
  expand (β := fun j : Fin ps.length => P.decode c j) z blocks h

variable {P c}

/-- **The labels of the tuple of the numbers of decoded labels are these labels.** -/
theorem lab_positions (z : Fin ps.length → Fin P.labels)
    (blocks : ∀ j : Fin ps.length, Fin (P.width c j) → Fin P.numbers) (h : ∀ j : Fin ps.length, P.decode c j (z j) = some (blocks j)) :
    P.lab c (P.positions c z blocks h) = some z :=
  (lab_eq_some_iff _ z).mpr fun j => by
    unfold positions
    rw [blocksOf_expand]
    exact h j

variable (ws : WordProgram) {E : Expr P.R.signature [] []} (hE : CExpr.expandVars P.X ws c = some (⟨[], [], E⟩, ps))

/-- **The table at a tuple naming labels is the marginal of the record at these labels** (Lemma 14.34). -/
theorem F_of_lab {t : Fin (∑ j : Fin ps.length, P.width c j) → Fin P.numbers} {z : Fin ps.length → Fin P.labels}
    (h : P.lab c t = some z) :
    P.F ws c hE t = P.ι (marginal (CExpr.selectOf P.X ws hE) (Expr.tupleRecord P.code (P.recOf E)) z) := by
  classical
  have hn := (lab_eq_some_iff t z).mp h
  unfold F blockRecord
  have hx : ∃ z', Decodes (fun j : Fin ps.length => P.width c j) (fun j => P.decode c j) z' t := ⟨z, hn⟩
  simp only [hx, ↓reduceDIte]
  rw [show Classical.choose hx = z from Names.unique (Classical.choose_spec hx) hn]

/-- **The table vanishes at a tuple naming no labels.** -/
theorem F_of_lab_none {t : Fin (∑ j : Fin ps.length, P.width c j) → Fin P.numbers} (h : P.lab c t = none) :
    P.F ws c hE t = 0 := by
  classical
  unfold F blockRecord
  have hx : ¬ ∃ z', Decodes (fun j : Fin ps.length => P.width c j) (fun j => P.decode c j) z' t := by
    intro hz
    have := (lab_isSome_iff t).mpr hz
    rw [h] at this
    exact absurd this (by simp)
  simp only [hx, ↓reduceDIte, map_zero]

/-- **A tuple at which the table does not vanish names labels.** -/
theorem lab_of_F_ne_zero {t : Fin (∑ j : Fin ps.length, P.width c j) → Fin P.numbers} (h : P.F ws c hE t ≠ 0) :
    ∃ z, P.lab c t = some z := by
  cases hl : P.lab c t with
  | none => exact absurd (F_of_lab_none ws hE hl) h
  | some z => exact ⟨z, rfl⟩

/-- **At a nonzero entry of the table the marginal of the record at the labels does not vanish.** -/
theorem marginal_ne_zero_of_F {t : Fin (∑ j : Fin ps.length, P.width c j) → Fin P.numbers}
    {z : Fin ps.length → Fin P.labels} (hl : P.lab c t = some z) (h : P.F ws c hE t ≠ 0) :
    marginal (CExpr.selectOf P.X ws hE) (Expr.tupleRecord P.code (P.recOf E)) z ≠ 0 := by
  intro h0
  rw [F_of_lab ws hE hl, h0, map_zero] at h
  exact h rfl

end PlusData

end SymPlGH.Paper.Section14Record
