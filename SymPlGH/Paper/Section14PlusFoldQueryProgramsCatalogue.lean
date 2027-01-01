module

public import SymPlGH.Paper.Section14PlusFoldQueryProgramsKeys
public import SymPlGH.Paper.Section14PlusFoldQueryProgramsNames

/-!
# The catalogue of the label keys of the fold of Lemma 14.36 (the names and the slots)

The label keys that the rules of the fold of Lemma 14.36 read are listed in one catalogue, block after block, so that
the place of a key is index arithmetic: first the key of the name of the letter of every node `Y` of the program of
`D⁺` (at the place `Y`), then the keys of the bijections `b` of the two slots of every node (at the places
`n + 2 Y + c`, `n` the number of nodes). The key of a name reads the variable at the start of the run of the leaf
(`Record.startVar`) through the unit word, a key of a slot reads the bijection `b` of the slot with its child at every
fixed slot.

* `plusNameKey`, `plusSlotKey`, `plusCatNS`: the keys and the two blocks at a record;
* `plusCatNS_name`, `plusCatNS_slot`: **the key at the place of a name and of a slot**;
* `plusCatNSP`, `plusCatNSP_run`: the two blocks as a program on the input;
* `plusPosNameP`, `plusPosBP`: the places, as programs.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute
  SymPlGH.Paper.Section14RecordKit
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run inProgram inProgram_run entProgram entProgram_run
  lengthProgram lengthProgram_run mapWithProgram mapWithProgram_run flatMapWithProgram flatMapWithProgram_run
  idxsProgram idxsProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run isNatProgram isNatProgram_run ltP ltP_run addP addP_run
  appP appP_run singleProgram singleProgram_run)

/-! ## On the code of the diagram -/

/-- The child at a slot of a node from the code of the diagram, `0` without one. -/
def slotChildD (c : DCode) (Y cc : ℕ) : ℕ := (slotChildC ((nodesL c).getD Y (0, 0, 0)) Y cc).getD 0

theorem slotChildD_code (D : RibbonDiagram) (Y c : ℕ) : slotChildD D.code Y c = (D.slotChild Y c).getD 0 := by
  rw [slotChildD, slotChildC_code]

/-- The child at a slot of a node, as a program on the code of the diagram. -/
def slotChildDP {Z : Type} {eZ : BitEncoding Z} (cP : Program Z DCode eZ DB) (Y c : Program Z ℕ eZ NB) :
    Program Z ℕ eZ NB :=
  let n : Program Z NodeC eZ NodeB := getDP Y (nodesLP cP) (0, 0, 0)
  let t : Program Z ℕ eZ NB := (projectFirst _ _).comp n
  let a : Program Z ℕ eZ NB := (projectFirst _ _).comp ((projectSecond _ _).comp n)
  let b : Program Z ℕ eZ NB := (projectSecond _ _).comp ((projectSecond _ _).comp n)
  ifProgram (isNatProgram t 2)
    (ifProgram (isNatProgram c 0) (ifProgram (ltP a Y) a (natProgram 0))
      (ifProgram (isNatProgram c 1) (ifProgram (ltP b Y) b (natProgram 0)) (natProgram 0)))
    (ifProgram (isNatProgram t 3) (ifProgram (isNatProgram c 0) (ifProgram (ltP a Y) a (natProgram 0)) (natProgram 0))
      (natProgram 0))

theorem slotChildDP_run {Z : Type} {eZ : BitEncoding Z} (cP : Program Z DCode eZ DB) (Y c : Program Z ℕ eZ NB)
    (z : Z) : (slotChildDP cP Y c).run z = slotChildD (cP.run z) (Y.run z) (c.run z) := by
  simp only [slotChildDP, slotChildD, slotChildC, ifProgram_run, isNatProgram_run, ltP_run, getDP_run, nodesLP_run,
    Program.comp_run, projectFirst_run, projectSecond_run, natProgram_run]
  generalize (nodesL (cP.run z)).getD (Y.run z) (0, 0, 0) = n
  obtain ⟨t, a, b⟩ := n
  dsimp only
  by_cases h2 : t = 2
  · by_cases hc0 : c.run z = 0
    · by_cases ha : a < Y.run z <;> simp [h2, hc0, ha]
    · by_cases hc1 : c.run z = 1
      · by_cases hb : b < Y.run z <;> simp [h2, hc1, hb]
      · simp [h2, hc0, hc1]
  · by_cases h3 : t = 3
    · by_cases hc0 : c.run z = 0
      · by_cases ha : a < Y.run z <;> simp [h3, hc0, ha]
      · simp [h3, hc0]
    · simp [h2, h3]

/-! ## The keys -/

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'} (S : Section14Concrete X Cp)

set_option quotPrecheck false
set_option hygiene false

/-- The fixed slots of the expansion. -/
local notation "𝐒𝐥" => ((plusTDatum X (routeTyping X) (concExtra X)).sortFrame (le_refl _) Finset.univ).Slot
/-- The catalogue of the expansion. -/
local notation "𝐂" => concreteCat X
/-- The kit of the records. -/
local notation "𝐊" => recordKit X Cp.tagPeriod

/-- A word key: the tag and the numbers of a value of the text tuple. -/
abbrev WKey := ℕ × ℕ × List (ℕ × ℕ) × ℕ × ℕ
/-- The encoding of a word key. -/
abbrev wKeyB : BitEncoding WKey :=
  prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding (listBitEncoding (prodBitEncoding NB NB))
    (prodBitEncoding NB NB)))

/-- A label key of the expansion: a list of pairs of a word key and a slot key. -/
abbrev LKey := List (WKey × (Bool × ℕ × 𝐒𝐥))
/-- The encoding of a label key. -/
abbrev lKeyB : BitEncoding (LKey X) :=
  listBitEncoding (prodBitEncoding wKeyB (prodBitEncoding BB (prodBitEncoding NB (finTypeBits 𝐒𝐥))))

/-- The fixed slots, listed. -/
def plusSlotsL : List 𝐒𝐥 := (Finset.univ : Finset 𝐒𝐥).toList

variable (x₀ : 𝐒𝐥)

/-- **The key of the name of the letter of the leaf `Y`**: the unit-word value read at the variable `j` of the text. -/
def plusNameKey (Y j : ℕ) : LKey X := [((3, Y, [], 0, 0), (true, j, x₀))]

/-- **The key of the bijection `b` of the slot `c` of `Y` with the child `ch`**, read at every fixed slot. -/
def plusSlotKey (Y c ch : ℕ) : LKey X := (plusSlotsL X).map fun x => ((2, Y, [], c, ch), (false, 0, x))

/-- **The blocks of the names and of the slots** of the catalogue at a record. -/
def plusCatNS (r : Record) : List (LKey X) :=
  (List.range (Record.ribbonDiagram 𝐂 𝐊 r).nNodes).map
      (fun Y => plusNameKey X x₀ Y (Record.startVar 𝐂 𝐊 r Y)) ++
    (List.range (Record.ribbonDiagram 𝐂 𝐊 r).nNodes).flatMap fun Y =>
      [plusSlotKey X Y 0 (((Record.ribbonDiagram 𝐂 𝐊 r).slotChild Y 0).getD 0),
        plusSlotKey X Y 1 (((Record.ribbonDiagram 𝐂 𝐊 r).slotChild Y 1).getD 0)]

theorem catLength_flatMap_pair {A : Type} (f g : ℕ → A) (N : ℕ) :
    ((List.range N).flatMap fun Y => [f Y, g Y]).length = 2 * N := by
  induction N with
  | zero => rfl
  | succ N ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih]; simp; omega

theorem catGetD_flatMap_pair {A : Type} (f g : ℕ → A) (d : A) {N Y : ℕ} (hY : Y < N) (c : ℕ) (hc : c < 2) :
    ((List.range N).flatMap fun Y => [f Y, g Y]).getD (2 * Y + c) d = if c = 0 then f Y else g Y := by
  induction N with
  | zero => omega
  | succ N ih =>
    rw [List.range_succ, List.flatMap_append]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hY with h | h
    · rw [List.getD_append _ _ _ _ (by rw [catLength_flatMap_pair]; omega), ih h]
    · subst h
      rw [List.getD_append_right _ _ _ _ (by rw [catLength_flatMap_pair]; omega), catLength_flatMap_pair]
      interval_cases c <;> simp

/-- The place of the key of the name of the letter of `Y`. -/
def plusPosName (Y : ℕ) : ℕ := Y

/-- The place of the key of the bijection of the slot `c` of `Y`, among `n` nodes. -/
def plusPosB (n Y c : ℕ) : ℕ := n + 2 * Y + c

theorem length_plusCatNS (r : Record) :
    (plusCatNS X (Cp := Cp) x₀ r).length = 3 * (Record.ribbonDiagram 𝐂 𝐊 r).nNodes := by
  rw [plusCatNS, List.length_append, List.length_map, List.length_range, catLength_flatMap_pair]
  omega

/-- **The key at the place of a name** is the key of the name, at the variable at the start of the run. -/
theorem plusCatNS_name (r : Record) (rest : List (LKey X)) {Y : ℕ} (hY : Y < (Record.ribbonDiagram 𝐂 𝐊 r).nNodes) :
    (plusCatNS X (Cp := Cp) x₀ r ++ rest).getD (plusPosName Y) [] = plusNameKey X x₀ Y (Record.startVar 𝐂 𝐊 r Y) := by
  rw [plusCatNS, List.append_assoc, List.getD_append _ _ _ _ (by simpa [plusPosName] using hY)]
  simp [plusPosName, List.getD_eq_getElem?_getD, hY]

/-- **The key at the place of a slot** is the key of the bijection of the slot with its child. -/
theorem plusCatNS_slot (r : Record) (rest : List (LKey X)) {Y c ch : ℕ}
    (hY : Y < (Record.ribbonDiagram 𝐂 𝐊 r).nNodes) (hc : c < 2)
    (hch : (Record.ribbonDiagram 𝐂 𝐊 r).slotChild Y c = some ch) :
    (plusCatNS X (Cp := Cp) x₀ r ++ rest).getD (plusPosB (Record.ribbonDiagram 𝐂 𝐊 r).nNodes Y c) [] =
      plusSlotKey X Y c ch := by
  rw [plusCatNS, List.append_assoc, plusPosB, List.getD_append_right _ _ _ _ (by simp; omega),
    List.length_map, List.length_range, show (Record.ribbonDiagram 𝐂 𝐊 r).nNodes + 2 * Y + c -
      (Record.ribbonDiagram 𝐂 𝐊 r).nNodes = 2 * Y + c by omega,
    List.getD_append _ _ _ _ (by rw [catLength_flatMap_pair]; omega), catGetD_flatMap_pair _ _ _ hY c hc]
  interval_cases c <;> simp_all

/-- The key of the bijection of the slot `c` of a node with its child, as a program on the node and the input. -/
def plusSlotKeyP (c : ℕ) : Program (ℕ × Input D) (LKey X) (prodBitEncoding NB (InputBits D)) (lKeyB X) :=
  mapWithProgram (constant _ (listBitEncoding (finTypeBits 𝐒𝐥)) (plusSlotsL X))
    ((((natProgram 2).fanout (((projectFirst _ _).comp (projectSecond _ _)).fanout ((constant _ _ []).fanout
        ((natProgram c).fanout (slotChildDP ((plusRibbonCodeP X S).comp ((projectSecond _ _).comp (projectSecond _ _)))
          ((projectFirst _ _).comp (projectSecond _ _)) (natProgram c))))))).fanout
      ((constant _ BB false).fanout ((natProgram 0).fanout (entProgram _))))

/-- **The blocks of the names and of the slots of the catalogue at the outcome**, as a program on the input. -/
def plusCatNSP : Program (Input D) (List (LKey X)) (InputBits D) (listBitEncoding (lKeyB X)) :=
  (appP (mapWithProgram ((idxsProgram NodeB).comp (nodesLP (plusRibbonCodeP X S)))
      (singleProgram (((natProgram 3).fanout ((entProgram NB).fanout ((constant _ _ []).fanout
          ((natProgram 0).fanout (natProgram 0))))).fanout ((constant _ BB true).fanout
        (((plusStartVarP X S).comp ((projectSecond _ _).fanout (entProgram NB))).fanout
          (constant _ (finTypeBits 𝐒𝐥) x₀))))))
    (flatMapWithProgram ((idxsProgram NodeB).comp (nodesLP (plusRibbonCodeP X S)))
      (EvenProg.consP (plusSlotKeyP X S 0) (singleProgram (plusSlotKeyP X S 1)))))

theorem plusCatNSP_run {x : Input D} {r : Record} {root : ℕ} (h : (S.pieces.run x).outcome = some (r, root)) :
    (plusCatNSP X S x₀).run x = plusCatNS X (Cp := Cp) x₀ r := by
  simp only [plusCatNSP, plusSlotKeyP, appP_run, mapWithProgram_run, flatMapWithProgram_run, Program.comp_run,
    idxsProgram_run, nodesLP_run, plusRibbonCodeP_run X S h, length_nodesL_code, singleProgram_run,
    EvenProg.consP_run, Program.fanout_run, natProgram_run, entProgram_run, constant_run, projectFirst_run,
    projectSecond_run, plusStartVarP_run X S h, slotChildDP_run, slotChildD_code, plusCatNS, plusNameKey,
    plusSlotKey]

/-- **The place of the key of the name of the letter of a node**, as a program. -/
def plusPosNameP : Program (Input D × ℕ) ℕ (prodBitEncoding (InputBits D) NB) NB := projectSecond _ _

omit [Nonempty (Fin q)] in
theorem plusPosNameP_run (x : Input D) (Y : ℕ) : (plusPosNameP (D := D)).run (x, Y) = plusPosName Y := rfl

/-- **The place of the key of the bijection of a slot of a node**, as a program. -/
def plusPosBP : Program (Input D × ((ℕ × ℕ) × ℕ)) ℕ
    (prodBitEncoding (InputBits D) (prodBitEncoding (prodBitEncoding NB NB) NB)) NB :=
  addP (addP (lengthProgram (nodesLP ((plusRibbonCodeP X S).comp (projectFirst _ _))))
      (addP ((projectFirst _ _).comp ((projectFirst _ _).comp (projectSecond _ _)))
        ((projectFirst _ _).comp ((projectFirst _ _).comp (projectSecond _ _)))))
    ((projectSecond _ _).comp ((projectFirst _ _).comp (projectSecond _ _)))

theorem plusPosBP_run {x : Input D} {r : Record} {root : ℕ} (h : (S.pieces.run x).outcome = some (r, root))
    (Y c ch : ℕ) :
    (plusPosBP X S).run (x, ((Y, c), ch)) = plusPosB (Record.ribbonDiagram 𝐂 𝐊 r).nNodes Y c := by
  simp only [plusPosBP, addP_run, lengthProgram_run, nodesLP_run, Program.comp_run, projectFirst_run,
    projectSecond_run, plusRibbonCodeP_run X S h, length_nodesL_code, plusPosB]
  omega

/-- **The catalogue at the outcome**, the blocks of the names and of the slots followed by the blocks of the discs
printed by a program. -/
def plusCatP (restP : Program (Input D) (List (LKey X)) (InputBits D) (listBitEncoding (lKeyB X))) :
    Program (Input D) (List (LKey X)) (InputBits D) (listBitEncoding (lKeyB X)) :=
  appP (plusCatNSP X S x₀) restP

theorem plusCatP_run (restP : Program (Input D) (List (LKey X)) (InputBits D) (listBitEncoding (lKeyB X)))
    {x : Input D} {r : Record} {root : ℕ} (h : (S.pieces.run x).outcome = some (r, root)) :
    (plusCatP X S x₀ restP).run x = plusCatNS X (Cp := Cp) x₀ r ++ restP.run x := by
  rw [plusCatP, appP_run, plusCatNSP_run X S x₀ h]

theorem length_plusCatP (restP : Program (Input D) (List (LKey X)) (InputBits D) (listBitEncoding (lKeyB X)))
    {x : Input D} {r : Record} {root : ℕ} (h : (S.pieces.run x).outcome = some (r, root)) :
    ((plusCatP X S x₀ restP).run x).length = 3 * (Record.ribbonDiagram 𝐂 𝐊 r).nNodes + (restP.run x).length := by
  rw [plusCatP_run X S x₀ restP h, List.length_append, length_plusCatNS]

end SymPlGH.Paper.Section14Record
