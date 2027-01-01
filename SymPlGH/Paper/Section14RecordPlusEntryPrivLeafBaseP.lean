module

public import SymPlGH.Paper.Section14RecordPlusEntryValuesTurnValue
public import SymPlGH.Paper.Section14RecordPlusEntryValueProgramsBase
public import SymPlGH.Even.Direct.RecordTextDomain
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEntryInstance

/-!
# The base of leaves at a list of values as programs (Section 14.10, Lemma 14.47; Lemma 14.37)

Over the base of leaves (`leafBase`) as long as a list of values, at the leaves read off the list (`leafOfList`: the
unit at `0`, the entry `j` at `j`), the value of every group word is the entry of the list at its address, the unit at
`0` and off the list (`pairValue_leafBase_list`). The base of leaves, the permutation parts and the twists of these
values are programs (`leafBaseP`, `leftValsP`, `rightValsP`, with their lemmas).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
  SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB PB)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run natProgram natProgram_run dropP dropP_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (permsBits gwBits gwCode addP addP_run)

section Base

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {H : Type} [Group H]
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} {act : H → RT.Perms → RT.Perms}
  (hact : ∀ t g, τ t * RT.slotSigma g = RT.slotSigma (act t g) * τ t) (hmul : ∀ t u, τ (t * u) = τ t * τ u)

local notation "VV" => RT.Perms ⋊[actHom hact hmul] H

/-- **The leaves read off a list of values**: the unit at `0`, the entry `j` at `j`. -/
def leafOfList (Lv : List VV) (j : ℕ) : RT.Perms × H :=
  if j = 0 then (1, 1) else ((Lv.getD j 1).left, (Lv.getD j 1).right)

/-- **The values of the group words of the base of leaves at the leaves of a list**: the entry at the address, the
unit at `0` and off the list. -/
theorem pairValue_leafBase_list (Lv : List VV) (h : ℕ) :
    pairValue hact hmul (leafBase Lv.length) (leafOfList hact hmul Lv) h = (1 :: Lv.drop 1).getD h 1 := by
  set f : ℕ → VV := fun j => ⟨(leafOfList hact hmul Lv j).1, (leafOfList hact hmul Lv j).2⟩ with hf
  have hf0 : f 0 = 1 := by simp only [hf, leafOfList, ↓reduceIte]; rfl
  have hfj : ∀ j, f j = (1 :: Lv.drop 1).getD j 1 := by
    intro j
    cases j with
    | zero => rw [hf0]; rfl
    | succ j =>
        simp only [hf, leafOfList, Nat.succ_ne_zero, ↓reduceIte, List.getD_cons_succ]
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_comm]
  show groupWordValue (leafBase Lv.length) f h = _
  by_cases hh : h ≤ Lv.length
  · rw [groupWordValue_leafBase f hf0 _ hh, hfj]
  · unfold groupWordValue
    have hl : (groupWordValuesFrom f [] (leafBase Lv.length)).length = Lv.length + 1 := by
      rw [length_groupWordValuesFrom]; simp [leafBase]
    rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by simp; omega)]

theorem left_pairValue_leafBase_list (Lv : List VV) (h : ℕ) :
    (pairValue hact hmul (leafBase Lv.length) (leafOfList hact hmul Lv) h).left =
      ((1 :: Lv.drop 1).map fun v => v.left).getD h 1 := by
  rw [pairValue_leafBase_list, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases (1 :: Lv.drop 1)[h]? <;> rfl

theorem right_pairValue_leafBase_list (Lv : List VV) (h : ℕ) :
    (pairValue hact hmul (leafBase Lv.length) (leafOfList hact hmul Lv) h).right =
      ((1 :: Lv.drop 1).map fun v => v.right).getD h 1 := by
  rw [pairValue_leafBase_list, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases (1 :: Lv.drop 1)[h]? <;> rfl

end Base

/-! ## The programs -/

section Prog

variable {Z : Type} {eZ : BitEncoding Z}

/-- A leaf group word, as a program. -/
def gwLeafP (j : Program Z ℕ eZ NB) : Program Z GroupWordNode eZ gwBits :=
  Program.ofEncodedWord gwBits ((encodeAsBits (prodBitEncoding NB (prodBitEncoding NB NB))).comp
    ((natProgram 0).fanout (j.fanout (natProgram 0)))) (fun z => .leaf (j.run z)) fun z => by
      simp only [Program.comp_run, encodeAsBits_run, Program.fanout_run, natProgram_run]
      rfl

/-- **The base of leaves as long as a list**, as a program. -/
def leafBaseP {A : Type} {eA : BitEncoding A} (l : Program Z (List A) eZ (listBitEncoding eA)) :
    Program Z (List GroupWordNode) eZ (listBitEncoding gwBits) :=
  EvenProg.consP (constant _ gwBits .one) (mapWithProgram (positionsP l) (gwLeafP (addP (entProgram NB) (natProgram 1))))

theorem leafBaseP_run {A : Type} {eA : BitEncoding A} (l : Program Z (List A) eZ (listBitEncoding eA)) (z : Z) :
    (leafBaseP l).run z = leafBase (l.run z).length := by
  simp only [leafBaseP, EvenProg.consP_run, constant_run, mapWithProgram_run, positionsP_run, leafBase]
  simp [gwLeafP]

variable {V : Type} [Group V] [Fintype V] {P W : Type} [One P] [One W] [Fintype P] [Fintype W]

/-- **The values with the unit at `0`**, as a program. -/
def unitHeadP (l : Program Z (List V) eZ (listBitEncoding (valB V))) : Program Z (List V) eZ (listBitEncoding (valB V)) :=
  EvenProg.consP (constant _ (valB V) 1) (dropP (natProgram 1) l)

@[simp] theorem unitHeadP_run (l : Program Z (List V) eZ (listBitEncoding (valB V))) (z : Z) :
    (unitHeadP l).run z = 1 :: (l.run z).drop 1 := by
  simp [unitHeadP, EvenProg.consP_run]

end Prog

section ProgVals

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} {act : H → RT.Perms → RT.Perms}
  (hact : ∀ t g, τ t * RT.slotSigma g = RT.slotSigma (act t g) * τ t) (hmul : ∀ t u, τ (t * u) = τ t * τ u)
  {Z : Type} {eZ : BitEncoding Z}
  (LvP : Program Z (List (RT.Perms ⋊[actHom hact hmul] H)) eZ (listBitEncoding (valB (RT.Perms ⋊[actHom hact hmul] H))))

/-- **The permutation parts of the values of the base of leaves at a list**, as a program. -/
def leftValsP : Program Z (List RT.Perms) eZ (listBitEncoding (permsBits (R := RT))) :=
  mapWithProgram (unitHeadP LvP) ((ofFiniteDomain (valB (RT.Perms ⋊[actHom hact hmul] H)) (permsBits (R := RT))
    fun v => v.left).comp (entProgram _))

theorem leftValsP_getD (z : Z) (h : ℕ) :
    ((leftValsP hact hmul LvP).run z).getD h 1 =
      (pairValue hact hmul (leafBase (LvP.run z).length) (leafOfList hact hmul (LvP.run z)) h).left := by
  rw [left_pairValue_leafBase_list]
  simp [leftValsP]

/-- **The twists of the values of the base of leaves at a list**, as a program. -/
def rightValsP : Program Z (List H) eZ (listBitEncoding (liftBits H)) :=
  mapWithProgram (unitHeadP LvP) ((ofFiniteDomain (valB (RT.Perms ⋊[actHom hact hmul] H)) (liftBits H)
    fun v => v.right).comp (entProgram _))

theorem rightValsP_getD (z : Z) (h : ℕ) :
    ((rightValsP hact hmul LvP).run z).getD h 1 =
      (pairValue hact hmul (leafBase (LvP.run z).length) (leafOfList hact hmul (LvP.run z)) h).right := by
  rw [right_pairValue_leafBase_list]
  simp [rightValsP]

/-- **The permutation parts of the values after the first `M`**, as a program: the members at `off + M`. -/
def leftValsShiftP (MP : Program Z ℕ eZ NB) : Program Z (List RT.Perms) eZ (listBitEncoding (permsBits (R := RT))) :=
  dropP MP (leftValsP hact hmul LvP)

theorem leftValsShiftP_getD (MP : Program Z ℕ eZ NB) (z : Z) (off : ℕ) :
    ((leftValsShiftP hact hmul LvP MP).run z).getD off 1 =
      (pairValue hact hmul (leafBase (LvP.run z).length) (leafOfList hact hmul (LvP.run z)) (off + MP.run z)).left := by
  rw [leftValsShiftP, dropP_run, List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD,
    Nat.add_comm, leftValsP_getD]

end ProgVals

end SymPlGH.Paper.Section14Record
