module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelledPassCost
public import SymPlGH.Evaluation.Ordinary.Record.Strands.CompiledLayersProgram
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelledCells

/-!
# The labelled template of the compiled expression as a program

See Lemmas 17.26 and 17.27. From the group codes, `compiledLayersSLProgram` prints the labelled
template layers on strands of the compiled expression (`compiledLayersSL` with the rule `stdConfig`): the layer codes
of the groups, annotated with the numbers of readers before them, are folded by the labelled pass `stepSL`, a costed
fold with the nested envelope (`measureW_stepSL`, `measureL_stepSL`, `size_stepSL`, `nested_prefixBound`), and the
root layer is put in front (`compiledLayersSLProgram_run`). `compiledTemplateSLProgram` shifts the entries of every
layer to its slot (`compiledTemplateSLProgram_run`).

The labelled table of the compiled expression is a program (`tabLabcProgram`): the label of the left face by a fold
over the left wires, then the cell on its finite domain (`tabOfProgram_tabLabc`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold
open SymPlGH.Evaluation.Odd.Record PlanarCounting.Statement
open Strand

/-- The number of codes of fixed transitions is positive. -/
instance neZero_codes (N : ℕ) : NeZero (1 + 2 * N) := ⟨by omega⟩

/-! ## The labelled pass as a costed fold -/

section Fold

variable {N : ℕ} {W : Type} {L : ExactFieldPresentation} {T : TypedRecordTables L}
  (ρ : CompiledRoles T N W) [NeZero T.letters] {M : ℕ} [NeZero M] (roleCode : CompiledRole N W ≃ Fin M)
  {m R : ℕ} [NeZero R] [NeZero m] (s : Fin T.letters → ℕ)
  (couponL : Fin T.signature.coupons → List (LocalEntry m R))
  (readerL : Fin T.letters → List (LocalEntry m R))

/-- One step of the labelled pass, with a trivial context. -/
def passClientL :
    Program ((Unit × LStateL m R (withReaders T.signature).coupons (1 + 2 * N)) × (LayerCode T.letters M × ℕ))
      (Unit × LStateL m R (withReaders T.signature).coupons (1 + 2 * N))
      (prodBitEncoding (prodBitEncoding unitBitEncoding (stateBitsL m R (withReaders T.signature).coupons (1 + 2 * N)))
        (annotBits T M))
      (prodBitEncoding unitBitEncoding (stateBitsL m R (withReaders T.signature).coupons (1 + 2 * N))) :=
  (constant _ unitBitEncoding ()).fanout ((stepProgramL ρ roleCode s couponL readerL).comp
    (((projectSecond unitBitEncoding (stateBitsL m R (withReaders T.signature).coupons (1 + 2 * N))).comp
      (projectFirst _ _)).fanout (projectSecond _ _)))

/-- The labelled pass client performs one labelled pass step. -/
theorem passClientL_run (u : Unit) (x : LStateL m R (withReaders T.signature).coupons (1 + 2 * N))
    (e : LayerCode T.letters M × ℕ) :
    (passClientL ρ roleCode s couponL readerL).run ((u, x), e) = ((), stepSL ρ roleCode s couponL readerL x e) := by
  simp only [passClientL, Program.fanout_run, Program.comp_run, constant_run, projectFirst_run, projectSecond_run]
  rw [stepProgramL_run]

/-- Iterating the pass client folds the step over the consumed codes. -/
theorem passClientL_iterate (initial : Unit × LStateL m R (withReaders T.signature).coupons (1 + 2 * N))
    (consumed : List (LayerCode T.letters M × ℕ)) :
    stateAfter (passClientL ρ roleCode s couponL readerL).run initial consumed =
      ((), consumed.foldl (stepSL ρ roleCode s couponL readerL) initial.2) := by
  induction consumed generalizing initial with
  | nil => rfl
  | cons e rest ih =>
    simp only [stateAfter, List.foldl_cons] at ih ⊢
    rw [passClientL_run]; exact ih _

/-- A labelled pass step grows the width measure boundedly. -/
theorem measureW_stepSL_le (x : LStateL m R (withReaders T.signature).coupons (1 + 2 * N))
    (e : LayerCode T.letters M × ℕ) :
    measureW (stepSL ρ roleCode s couponL readerL x e) ≤
      measureW x + 1024 * (passConstL ρ roleCode s couponL readerL) ^ 3 * ((annotBits T M).size e + 1) := by
  have h := measureW_stepSL ρ roleCode s couponL readerL x e
  have hK1 := one_le_passConstL ρ roleCode s couponL readerL
  set K := passConstL ρ roleCode s couponL readerL
  have hK3 : K ≤ K ^ 3 := Nat.le_self_pow (by norm_num) K
  have : 16 * K + 8 ≤ 1024 * K ^ 3 := by omega
  have := Nat.mul_le_mul_right ((annotBits T M).size e + 1) this
  omega

/-- **The labelled pass as a costed fold.** -/
def passFoldL :
    Program ((Unit × LStateL m R (withReaders T.signature).coupons (1 + 2 * N)) × List (LayerCode T.letters M × ℕ))
      (Unit × LStateL m R (withReaders T.signature).coupons (1 + 2 * N))
      (inputEncoding (prodBitEncoding unitBitEncoding (stateBitsL m R (withReaders T.signature).coupons (1 + 2 * N)))
        (annotBits T M))
      (prodBitEncoding unitBitEncoding (stateBitsL m R (withReaders T.signature).coupons (1 + 2 * N))) :=
  threadedListFold (prodBitEncoding unitBitEncoding (stateBitsL m R (withReaders T.signature).coupons (1 + 2 * N)))
    (annotBits T M) (passClientL ρ roleCode s couponL readerL) _ 5
    (nested_prefixBound unitBitEncoding (stateBitsL m R (withReaders T.signature).coupons (1 + 2 * N)) (annotBits T M)
      (passClientL ρ roleCode s couponL readerL).run (16384 * (passConstL ρ roleCode s couponL readerL) ^ 3)
      measureW measureL (1024 * (passConstL ρ roleCode s couponL readerL) ^ 3)
      (fun c x e => by rw [passClientL_run])
      (fun x => (measureW_le_measureL x).trans (measureL_le_size x))
      (fun x => measureL_le_size x)
      (fun c x e => by rw [passClientL_run]; exact measureW_stepSL_le ρ roleCode s couponL readerL x e)
      (fun c x e => by rw [passClientL_run]; exact measureL_stepSL ρ roleCode s couponL readerL x e)
      (fun c x e => by
        rw [passClientL_run, unitBitEncoding_size, add_zero]
        exact size_stepSL ρ roleCode s couponL readerL x e))

/-- **The labelled template layers of the compiled expression on strands**, from the group codes. -/
def compiledLayersSLProgram :
    Program (List (GroupCode M)) (List (LayerTL m R (withReaders T.signature).coupons (1 + 2 * N)))
      (listBitEncoding (groupCodeBits M))
      (listBitEncoding (layerBitsTL m R (withReaders T.signature).coupons (1 + 2 * N))) := by
  let I := listBitEncoding (groupCodeBits M)
  let SB := stateBitsL m R (withReaders T.signature).coupons (1 + 2 * N)
  let ann := (annotProgram (T := T) (M := M)).comp (layerCodesProgram ρ roleCode)
  let init := constant I (prodBitEncoding unitBitEncoding SB)
    (((), (strandsOf ρ s [.even], [(false, 0)], [codeLab unitTrCode], [])) :
      Unit × LStateL m R (withReaders T.signature).coupons (1 + 2 * N))
  let st := (passFoldL ρ roleCode s couponL readerL).comp (init.fanout ann)
  let LL := listBitEncoding (labRefBits (1 + 2 * N))
  let LA := listBitEncoding (layerBitsTL m R (withReaders T.signature).coupons (1 + 2 * N))
  let acc := (projectSecond LL LA).comp ((projectSecond (listBitEncoding tagRefBits) (prodBitEncoding LL LA)).comp
    ((projectSecond (listBitEncoding natBitEncoding) (prodBitEncoding (listBitEncoding tagRefBits)
      (prodBitEncoding LL LA))).comp ((projectSecond unitBitEncoding SB).comp st)))
  let root := constant I (layerBitsTL m R (withReaders T.signature).coupons (1 + 2 * N))
    ((0, 0, (couponL (ρ.coupon .root)).map
      (placeEntryL (Fin.castAdd T.letters (ρ.coupon .root), rootRefsL (stdConfig ρ.words)))) :
      LayerTL m R (withReaders T.signature).coupons (1 + 2 * N))
  exact (consFramedList (layerBitsTL m R (withReaders T.signature).coupons (1 + 2 * N))).comp (root.fanout acc)

/-- The labelled layers program computes the labelled compiled layers. -/
theorem compiledLayersSLProgram_run (groups : List (Group N W)) :
    (compiledLayersSLProgram ρ roleCode s couponL readerL).run (groups.map (encodeGroup roleCode)) =
      compiledLayersSL ρ (stdConfig ρ.words) s couponL readerL groups := by
  rw [compiledLayersSL_fold ρ roleCode s couponL readerL groups]
  simp only [compiledLayersSLProgram, passFoldL, Program.comp_run, Program.fanout_run, constant_run,
    consFramedList_run, projectSecond_run, threadedListFold_run, foldWords_eq_stateAfter,
    layerCodesProgram_run, annotProgram_run]
  rw [passClientL_iterate]

end Fold

/-! ## The labelled template -/

section Template

variable {m R nA nC : ℕ}

/-- `shiftRefL` as a program. -/
def shiftProgL : Program (ℕ × RefEntryL m R nA nC) (RefEntryL m R nA nC)
    (prodBitEncoding natBitEncoding (refEntryLBits m R nA nC)) (refEntryLBits m R nA nC) := by
  let k := projectFirst natBitEncoding (refEntryLBits m R nA nC)
  let e := projectSecond natBitEncoding (refEntryLBits m R nA nC)
  let FB := prodBitEncoding boolBitEncoding (prodBitEncoding (atomRefsLBits nA nC) (finBitEncoding R))
  let code := (projectFirst (moveCodeBits m) FB).comp e
  let rest := (projectSecond (moveCodeBits m) FB).comp e
  let RB := prodBitEncoding natBitEncoding (prodBitEncoding (finBitEncoding m) zBits)
  let kind := (projectFirst (finBitEncoding 4) RB).comp code
  let tl := (projectSecond (finBitEncoding 4) RB).comp code
  let slot := (projectFirst natBitEncoding (prodBitEncoding (finBitEncoding m) zBits)).comp tl
  let tail := (projectSecond natBitEncoding (prodBitEncoding (finBitEncoding m) zBits)).comp tl
  exact (kind.fanout ((add.comp (k.fanout slot)).fanout tail)).fanout rest

/-- The shift program shifts the references of an entry. -/
theorem shiftProgL_run (k : ℕ) (e : RefEntryL m R nA nC) :
    (shiftProgL (m := m) (R := R) (nA := nA) (nC := nC)).run (k, e) = shiftRefL k e := by
  obtain ⟨⟨a, b, c, f⟩, g⟩ := e
  rfl

/-- The entries of a labelled layer shifted to its slot. -/
def layerShiftProgL : Program (LayerTL m R nA nC) (List (RefEntryL m R nA nC)) (layerBitsTL m R nA nC)
    (listBitEncoding (refEntryLBits m R nA nC)) := by
  let EB := listBitEncoding (refEntryLBits m R nA nC)
  let slot := projectFirst natBitEncoding (prodBitEncoding natBitEncoding EB)
  let entries :=
    (projectSecond natBitEncoding EB).comp (projectSecond natBitEncoding (prodBitEncoding natBitEncoding EB))
  exact (retainedWordRow (shiftProgL (m := m) (R := R) (nA := nA) (nC := nC))).comp (slot.fanout entries)

variable {N : ℕ} {W : Type} {L : ExactFieldPresentation} {T : TypedRecordTables L}
  (ρ : CompiledRoles T N W) [NeZero T.letters] {M : ℕ} [NeZero M] (roleCode : CompiledRole N W ≃ Fin M)
  [NeZero R] [NeZero m] (s : Fin T.letters → ℕ)
  (couponL : Fin T.signature.coupons → List (LocalEntry m R))
  (readerL : Fin T.letters → List (LocalEntry m R))

/-- **The labelled template of the compiled expression on strands**, from the group codes. -/
def compiledTemplateSLProgram :
    Program (List (GroupCode M)) (List (RefEntryL m R (withReaders T.signature).coupons (1 + 2 * N)))
      (listBitEncoding (groupCodeBits M))
      (listBitEncoding (refEntryLBits m R (withReaders T.signature).coupons (1 + 2 * N))) :=
  (flattenFramedList (refEntryLBits m R (withReaders T.signature).coupons (1 + 2 * N))).comp
    ((mapFramedList (layerShiftProgL (m := m) (R := R) (nA := (withReaders T.signature).coupons)
      (nC := 1 + 2 * N))).comp (compiledLayersSLProgram ρ roleCode s couponL readerL))

/-- The labelled template program computes the labelled compiled template. -/
theorem compiledTemplateSLProgram_run (groups : List (Group N W)) :
    (compiledTemplateSLProgram ρ roleCode s couponL readerL).run (groups.map (encodeGroup roleCode)) =
      compiledTemplateSL ρ (stdConfig ρ.words) s couponL readerL groups := by
  simp only [compiledTemplateSLProgram, Program.comp_run, mapFramedList_run, flattenFramedList_run,
    compiledLayersSLProgram_run, compiledTemplateSL, List.flatMap]
  congr 1

end Template

/-! ## The labelled table -/

section Table

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {n : ℕ} {d : ℕ} [NeZero d] (tagTr : Fin d → G)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀] (lineR : LineLetter N → Equiv.Perm J₀)
    (trXL : Bool → J₀ → J₀ → G)
  {nJ : ℕ} (eJ : J₀ ≃ Fin nJ) (x₀ : J₀)
  {sd : ℕ} [NeZero sd] (crd : G × Fin n ↪ Fin sd)
  (frL : Slot N T.letters T.signature.coupons → Fin d → Fin d → Fin d → J₀ →
      Matrix (Fin n) (Fin n) Lp.K)
  (frRL : Slot N T.letters T.signature.coupons → Fin d → G → J₀ → Matrix (Fin n) (Fin n) Lp.K)
  (frSh : Slot N T.letters T.signature.coupons → Config d → J₀ → ZMod 2)
  (plainML : Slot N T.letters T.signature.coupons → J₀ → Matrix (Fin sd) (Fin sd) Lp.K) (σc : Lp.K →+* Lp.K)

end Table

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
