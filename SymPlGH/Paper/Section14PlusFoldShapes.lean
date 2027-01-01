module

public import SymPlGH.Paper.Section14PlusTableFinalC4
public import SymPlGH.Paper.Section14PlusC3Codes
public import SymPlGH.Paper.Section14PlusWrapFamilyCodes
public import SymPlGH.Paper.Section14PlusWrapChooseCode

/-!
# Lemma 14.36 at the table of `D⁺`: the shapes of the entries of the fold

The shapes of the entries of the fold (proof of Lemma 14.36): the shapes of the entries of Rule 1 (`PlusC1Code`), the
two shapes of the entries of Rule 3 (`PlusC3Code`), the shape of the wraps (Rule 2), the shape of the entry of the gate
and the shape of the zero entries (`PlusFoldShape`), numbered by an enumeration (`plusFoldShapes`). The table of the
codes (`plusFoldOut`) is, at a shape of Rule 1, the code of the line with its top label; at a shape of Rule 3, the
code of its one disc or its choice with the top label of the rule; at the wraps, the map of the codes of the directions
read off the choice (`plusWrapOutOf`); at the gate, the one code of the row. The top labels are cut to a fixed label
past the lengths of the rows (`plusFoldTopCut`, `plusFoldC3Top`), so that the table vanishes on the long lists
(`plusFoldOut_long`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames
  SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen
open SymPlGH.Paper.Section14Composite
open SymPlGH.Paper.StepsDiscs

attribute [local instance] Classical.propDecidable

/-! ## The shapes -/

/-- **The shapes of the entries of the fold**: a shape of Rule 1, a shape of Rule 3, the wraps, the gate and the zero
entries. -/
inductive PlusFoldShape (A : Type) : Type
  | c1 (s : A)
  | c3 (s : PlusC3Code)
  | wrap
  | gate
  | zero

namespace PlusFoldShape

variable {A : Type}

/-- The shapes of the fold as a sum. -/
def equivSum : PlusFoldShape A ≃ A ⊕ PlusC3Code ⊕ Fin 3 where
  toFun
    | .c1 s => .inl s
    | .c3 s => .inr (.inl s)
    | .wrap => .inr (.inr 0)
    | .gate => .inr (.inr 1)
    | .zero => .inr (.inr 2)
  invFun
    | .inl s => .c1 s
    | .inr (.inl s) => .c3 s
    | .inr (.inr i) => if i = 0 then .wrap else if i = 1 then .gate else .zero
  left_inv s := by cases s <;> simp
  right_inv s := by
    rcases s with s | s | i
    · rfl
    · rfl
    · fin_cases i <;> simp

instance [Fintype A] : Fintype (PlusFoldShape A) := Fintype.ofEquiv _ equivSum.symm

end PlusFoldShape

section Shapes

variable (K : Type) [Field K] (V : Type) [AddCommGroup V] [Module K V] (r : ℕ) (A : Type) [Fintype A]

/-- **The shapes of the discs of the fold**: the shapes `PlusFoldShape A`, numbered by an enumeration, with no discs
inside and the zero map (the entries of the fold are given by their pieces). -/
def plusFoldShapes : DiscShapes K V r where
  count := Fintype.card (PlusFoldShape A)
  holes := fun _ _ => 0
  map := fun _ _ => 0

/-- The enumeration of the shapes of the fold. -/
def plusFoldShapeIdx : PlusFoldShape A ≃ Fin (plusFoldShapes K V r A).count := Fintype.equivFin _

/-- The number of a shape of Rule 1. -/
def plusFoldShA (s : A) : Fin (plusFoldShapes K V r A).count := plusFoldShapeIdx K V r A (.c1 s)

/-- The number of a shape of Rule 3. -/
def plusFoldShC (s : PlusC3Code) : Fin (plusFoldShapes K V r A).count := plusFoldShapeIdx K V r A (.c3 s)

/-- The number of the shape of the wraps. -/
def plusFoldShW : Fin (plusFoldShapes K V r A).count := plusFoldShapeIdx K V r A .wrap

/-- The number of the shape of the gate. -/
def plusFoldSh₀ : Fin (plusFoldShapes K V r A).count := plusFoldShapeIdx K V r A .gate

/-- The number of the shape of the zero entries. -/
def plusFoldSh₀z : Fin (plusFoldShapes K V r A).count := plusFoldShapeIdx K V r A .zero

theorem plusFoldShA_injective : Function.Injective (plusFoldShA K V r A) := fun s s' h => by
  have := (plusFoldShapeIdx K V r A).injective h
  cases this
  rfl

theorem plusFoldShC_injective : Function.Injective (plusFoldShC K V r A) := fun s s' h => by
  have := (plusFoldShapeIdx K V r A).injective h
  cases this
  rfl

end Shapes

/-! ## The table of the codes -/

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (Cp₀ : FramedCyclicPresentation D period) (finite : Cp₀.HasFiniteRawType)
  [Nonempty (Fin (plusML X (routeTyping X) (concExtra X)).blocks)]

set_option quotPrecheck false
set_option hygiene false

/-- The top labels. -/
local notation "𝐏" => (plusTDatum X (routeTyping X) (concExtra X)).Perms
/-- The readers. -/
local notation "𝐫𝐝" => fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a

/-- **The fixed top label** of the codes past the lengths of the rows: the first in the enumeration. -/
def plusFoldTop0 : 𝐏 := (Fintype.equivFin 𝐏).symm ⟨0, plusPerms_card_pos X⟩

/-- **The code of the zero direction with the fixed top label is `0`.** -/
theorem plusFoldRepTop_zero_top0 {r' : ℕ} [NeZero r']
    (hD : (plusDirR X Cp₀ finite (plusPortBound X + 1) + 1) * Fintype.card 𝐏 ≤ r') :
    plusFoldRepTop X Cp₀ finite hD (0 : Fin r') (plusFoldTop0 X) = 0 := by
  ext
  unfold plusFoldRepTop plusFoldTop0
  rw [plusCodeRepTop_val]
  simp

/-- **The top labels cut past `Hb` codes**: the fixed label on the lists of more than `Hb` codes, `topF` elsewhere. -/
def plusFoldTopCut {A : Type} {r' : ℕ} (Hb : ℕ) (topF : A → Fin r' → List (Fin r') → 𝐏) :
    A → Fin r' → List (Fin r') → 𝐏 :=
  fun s v cs => if Hb < cs.length then plusFoldTop0 X else topF s v cs

theorem plusFoldTopCut_of_le {A : Type} {r' : ℕ} (Hb : ℕ) (topF : A → Fin r' → List (Fin r') → 𝐏) (s : A)
    (v : Fin r') (cs : List (Fin r')) (h : cs.length ≤ Hb) : plusFoldTopCut X Hb topF s v cs = topF s v cs := by
  simp [plusFoldTopCut, show ¬ Hb < cs.length by omega]

/-- **The top labels of the codes of Rule 3**: at a pairing with one disc the top part of its code, at a bend with no
disc `1`, the fixed label at the other lists. -/
def plusFoldC3Top {r' : ℕ} [NeZero r'] : PlusC3Code → List (Fin r') → 𝐏
  | .head, cs => if cs.length = 1 then plusFoldTop X (cs.getD 0 0) else plusFoldTop0 X
  | .bend, cs => if cs = [] then 1 else plusFoldTop0 X

theorem plusFoldC3Top_bend_nil {r' : ℕ} [NeZero r'] : plusFoldC3Top X (r' := r') .bend [] = 1 := by
  simp [plusFoldC3Top]

theorem plusFoldC3Top_head_single {r' : ℕ} [NeZero r'] (c : Fin r') : plusFoldC3Top X .head [c] = plusFoldTop X c := by
  simp [plusFoldC3Top]

/-- **The direction and the top part of a code of the fold are those of its projection** `plusCodeProj` (the fact
`hπ` of the table of the wraps). -/
theorem plusFold_hπ {r' : ℕ}
    (hD : (plusDirR X Cp₀ finite (plusPortBound X + 1) + 1) * Fintype.card 𝐏 ≤ r') (c : Fin r') :
    plusFoldDir X Cp₀ finite c =
        plusFoldDir X Cp₀ finite (Fin.castLE hD (plusCodeProj (plusPerms_card_pos X) (Nat.succ_pos _) c)) ∧
      plusFoldTop X c = plusFoldTop X (Fin.castLE hD (plusCodeProj (plusPerms_card_pos X) (Nat.succ_pos _) c)) :=
  plusCode_hπ hD _ _ _ _ c

variable {N Dn r' nb : ℕ} [NeZero r'] {Ex : Type} [Fintype Ex] [DecidableEq Ex]
  (hD : (plusDirR X Cp₀ finite (plusPortBound X + 1) + 1) * Fintype.card 𝐏 ≤ r')
  (dir : Fin r' → (plusML X (routeTyping X) (concExtra X)).PRow)
  (topC : Fin r' → 𝐏)
  (brep : Fin nb → (plusML X (routeTyping X) (concExtra X)).LMat)
  (itemsF : ArrCode (plusRD X (routeTyping X) (concExtra X)).letters → Ex → Equiv.Perm (ClassVariant D DL DR C) →
    Fin r' → List (C1RItem (plusRD X (routeTyping X) (concExtra X)).withMirrors.signature 𝐏 (𝐫𝐝)
      (Equiv.Perm (ClassVariant D DL DR C)) (plusML X (routeTyping X) (concExtra X)).blocks))
  (tailF : ArrCode (plusRD X (routeTyping X) (concExtra X)).letters → Ex → Equiv.Perm (ClassVariant D DL DR C) →
    Fin r' → C1RTail (plusRD X (routeTyping X) (concExtra X)).withMirrors.signature 𝐏 (𝐫𝐝))
  (HbA : ℕ)
  (topF : PlusC1Code X (routeTyping X) (concExtra X) (N := N) (Dn := Dn) (r := r') (nb := nb) (Ex := Ex) → Fin r' →
    List (Fin r') → 𝐏)

/-- The shapes of the entries of Rule 1. -/
local notation "𝐀" => PlusC1Code X (routeTyping X) (concExtra X) (N := N) (Dn := Dn) (r := r') (nb := nb) (Ex := Ex)
/-- The shapes of the discs of the fold. -/
local notation "𝐒𝐡" => plusFoldShapes (routeLetters X).K.K (plusML X (routeTyping X) (concExtra X)).PRow r' 𝐀

/-- **The table of the codes of the fold**: at a shape `s` of Rule 1 the code of the line (`c1Out`) with the top label
`topF` cut past `HbA` codes; at a shape of Rule 3 the code `plusC3Out` with the top label `plusFoldC3Top`; at the
wraps the map of the codes of the directions read off the choice at the one code of the row (`plusWrapOutOf`); at the
gate the one code of the row; `0` at the zero entries. -/
def plusFoldOut (s : Fin 𝐒𝐡.count) (v : Fin r') (cs : List (Fin r')) : Fin r' :=
  match ((plusFoldShapeIdx (routeLetters X).K.K (plusML X (routeTyping X) (concExtra X)).PRow r' 𝐀).symm s) with
  | .c1 a => plusFoldRepTop X Cp₀ finite hD
      (c1Out X (routeTyping X) (concExtra X) dir topC brep itemsF tailF HbA a v cs) (plusFoldTopCut X HbA topF a v cs)
  | .c3 c => plusFoldRepTop X Cp₀ finite hD (plusC3Out c v cs) (plusFoldC3Top X c cs)
  | .wrap => plusWrapOutOf hD (plusCodeProj (plusPerms_card_pos X) (Nat.succ_pos _))
      (plusWrapChoiceMap _ v) cs
  | .gate => if cs.length = 1 then cs.getD 0 0 else 0
  | .zero => 0

/-- **The table at a shape of Rule 1** (the fact `houtA`). -/
theorem plusFoldOut_shA (s : 𝐀) (v : Fin r') (cs : List (Fin r')) :
    plusFoldOut X Cp₀ finite hD dir topC brep itemsF tailF HbA topF
        (plusFoldShA (routeLetters X).K.K (plusML X (routeTyping X) (concExtra X)).PRow r' 𝐀 s) v cs =
      plusFoldRepTop X Cp₀ finite hD
        (c1Out X (routeTyping X) (concExtra X) dir topC brep itemsF tailF HbA s v cs)
        (plusFoldTopCut X HbA topF s v cs) := by
  simp [plusFoldOut, plusFoldShA]

/-- **The table at a shape of Rule 3** (the fact `houtC`). -/
theorem plusFoldOut_shC (s : PlusC3Code) (v : Fin r') (cs : List (Fin r')) :
    plusFoldOut X Cp₀ finite hD dir topC brep itemsF tailF HbA topF
        (plusFoldShC (routeLetters X).K.K (plusML X (routeTyping X) (concExtra X)).PRow r' 𝐀 s) v cs =
      plusFoldRepTop X Cp₀ finite hD (plusC3Out s v cs) (plusFoldC3Top X s cs) := by
  simp [plusFoldOut, plusFoldShC]

/-- **The table at the shape of the wraps**: the map of the codes of the directions read off the choice (the table
clause of `plusWrap_hWC_of_choice`, at the projection `plusCodeProj` of the layout). -/
theorem plusFoldOut_shW (v : Fin r') (cs : List (Fin r')) :
    plusFoldOut X Cp₀ finite hD dir topC brep itemsF tailF HbA topF
        (plusFoldShW (routeLetters X).K.K (plusML X (routeTyping X) (concExtra X)).PRow r' 𝐀) v cs =
      plusWrapOutOf hD (plusCodeProj (plusPerms_card_pos X) (Nat.succ_pos _))
        (plusWrapChoiceMap ((plusDirR X Cp₀ finite (plusPortBound X + 1) + 1) * Fintype.card 𝐏) v) cs := by
  simp [plusFoldOut, plusFoldShW]

/-- **The table at the gate is the one code of the row** (the fact `hout₀`). -/
theorem plusFoldOut_sh₀ (v c : Fin r') :
    plusFoldOut X Cp₀ finite hD dir topC brep itemsF tailF HbA topF
        (plusFoldSh₀ (routeLetters X).K.K (plusML X (routeTyping X) (concExtra X)).PRow r' 𝐀) v [c] = c := by
  simp [plusFoldOut, plusFoldSh₀]

/-- **The table vanishes on the lists of more than `max HbA 1` codes** (the fact `hout`). -/
theorem plusFoldOut_long (s : Fin 𝐒𝐡.count) (v : Fin r') (cs : List (Fin r')) (h : max HbA 1 < cs.length) :
    plusFoldOut X Cp₀ finite hD dir topC brep itemsF tailF HbA topF s v cs = 0 := by
  have hA : HbA < cs.length := lt_of_le_of_lt (le_max_left _ _) h
  have h1 : 1 < cs.length := lt_of_le_of_lt (le_max_right _ _) h
  unfold plusFoldOut
  split
  · rw [c1Out_long X (routeTyping X) (concExtra X) dir topC brep itemsF tailF HbA _ _ _ hA]
    simp only [plusFoldTopCut, hA, ite_true]
    exact plusFoldRepTop_zero_top0 X Cp₀ finite hD
  · rename_i c _
    rw [plusC3Out_long c v cs h1]
    have ht : plusFoldC3Top X c cs = plusFoldTop0 X := by
      cases c with
      | bend =>
        have hc : cs ≠ [] := by rintro rfl; simp at h1
        simp [plusFoldC3Top, hc]
      | head => simp [plusFoldC3Top, show cs.length ≠ 1 by omega]
    rw [ht]
    exact plusFoldRepTop_zero_top0 X Cp₀ finite hD
  · exact plusWrapOutOf_long _ _ _ cs h1
  · simp [show cs.length ≠ 1 by omega]
  · rfl

end SymPlGH.Paper.Section14Record
