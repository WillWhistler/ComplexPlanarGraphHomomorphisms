module

public import SymPlGH.Evaluation.Odd.Record.Tree.TreeSelectionProgram
public import SymPlGH.Evaluation.Odd.Record.Cap.CapTwistProgram

/-!
# The twisted blocks of a tree state as a program

See Section 15.

The block index of a vertex of a tree state is read from a finite table at its coupon, its labels
and, at each output, the piece at its position with the accumulated twist (`treeOutputKeys`). On
coded vertices the twist of an output is the product of the codes of its twisting labels in the
multiplication table of the twist codes (`twistCode`, the product taken with the latest label on the
left, `twistCode_codes`); the key of a coded vertex (`blockKeyX`) lists the coupon, the six label
codes and the key of every output of the coupon (`outKey_codeX`). A finite table of keys gives the
block list (`blockListX_treeVertices`), and `blockListProgram` computes it.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

namespace TreeFold

open SymPlGH.Complexity SymPlGH.Complexity.Structured

variable (F : FoldTables) (T : CapFold.TwTables)

/-- The twist code of a list of label codes: their product, the latest on the left. -/
def twistCode (tw : List ℕ) : ℕ := tw.foldl (fun acc c => T.mulNat c acc) T.one

/-- The key of the output `j` of a coded vertex on a word of piece codes: the piece at its position
with its twist code, `none` at an internal output. -/
def outKey (U : List ℕ) (x : XCode) (j : ℕ) : Option (ℕ × ℕ) :=
  ((x.1.2.2.getD j none).bind fun y => U[y.1]?).map fun a => (a, twistCode T (x.2.2.getD j []))

/-- **The key of a coded vertex**: its coupon, its first six label codes (`c₁` past the end) and the
keys of the outputs of its coupon. -/
def blockKeyX (c₁ : ℕ) (U : List ℕ) (x : XCode) : ℕ × (List ℕ × List (Option (ℕ × ℕ))) :=
  (x.1.1, ((List.range 6).map fun i =>
    x.1.2.1.getD (if x.1.2.1.length < 2 then [0, 0, 0, 6, 6, 0].getD i 0 else i) c₁,
    (List.range (F.outLetters x.1.1).length).map (outKey T U x)))

/-- A lookup in a finite table (`0` off the keys). -/
def lookupX (keys : List (ℕ × (List ℕ × List (Option (ℕ × ℕ)))))
    (val : ℕ × (List ℕ × List (Option (ℕ × ℕ))) → ℕ) (key : ℕ × (List ℕ × List (Option (ℕ × ℕ)))) : ℕ :=
  if key ∈ keys then val key else 0

/-- The positions of the external outputs of a coded vertex. -/
def positionsX (x : XCode) : List ℕ := x.1.2.2.filterMap fun o => o.map Prod.fst

/-- **The block list of a tree state** from its coded vertices on a word of piece codes. -/
def blockListX (keys : List (ℕ × (List ℕ × List (Option (ℕ × ℕ)))))
    (val : ℕ × (List ℕ × List (Option (ℕ × ℕ))) → ℕ) (c₁ : ℕ) (U : List ℕ) (vs : List XCode) :
    List (ℕ × List ℕ) :=
  vs.map fun x => (lookupX keys val (blockKeyX F T c₁ U x), positionsX x)

section Spec

variable {n p : ℕ} {S : CouponSignature n} {G : Type} [Monoid G] {d : ℕ} (code : G ↪ Fin d)
  (hmul : ∀ x y : G, T.mulNat (code x).val (code y).val = (code (x * y)).val)
  (hone : T.one = (code 1).val)

include hmul in
/-- The code of a folded twist is the folded multiplication of the codes. -/
theorem foldl_twist_codes (tw : List G) (a : G) :
    (tw.map fun g => (code g).val).foldl (fun acc c => T.mulNat c acc) (code a).val =
      (code (tw.foldl (fun acc g => g * acc) a)).val := by
  induction tw generalizing a with
  | nil => rfl
  | cons g tw ih => simp only [List.map_cons, List.foldl_cons, hmul, ih]

include hmul hone in
/-- **The twist code of coded labels is the code of their twist product.** -/
theorem twistCode_codes (tw : List G) :
    twistCode T (tw.map fun g => (code g).val) = (code (twistProd tw)).val := by
  rw [twistCode, hone, foldl_twist_codes T code hmul]
  rfl

omit [Monoid G] in
/-- The coded twists at an output are the codes of the twists. -/
theorem getD_twists_codeX (x : TreeVertex S G) (j : ℕ) :
    (codeX code x).2.2.getD j [] = (x.twists.getD j []).map fun g => (code g).val := by
  simp only [codeX, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases x.twists[j]? <;> rfl

include hmul hone in
/-- **The key of an output of a coded vertex** is the code of `treeOutputKeys`. -/
theorem outKey_codeX (U : List (Fin p)) (x : TreeVertex S G) (j : ℕ) :
    outKey T (U.map Fin.val) (codeX code x) j =
      (treeOutputKeys U x j).map fun ag => (ag.1.val, (code ag.2).val) := by
  unfold outKey treeOutputKeys TreeVertex.outputTwist
  rw [getD_twists_codeX, twistCode_codes T code hmul hone]
  simp only [codeX, codeV, List.getD_eq_getElem?_getD]
  cases x.outputs[j]? with
  | none => rfl
  | some o =>
    cases o with
    | none => rfl
    | some y => simp [List.getElem?_map]; cases U[y.1]? <;> rfl

/-- **A table of the block indices of the vertices** on a word of pieces. -/
def BlockTableX {m : ℕ} (blockIndex : TreeVertex S G → Fin m)
    (keys : List (ℕ × (List ℕ × List (Option (ℕ × ℕ))))) (val : ℕ × (List ℕ × List (Option (ℕ × ℕ))) → ℕ)
    (c₁ : ℕ) (U : List (Fin p)) : Prop :=
  ∀ x : TreeVertex S G, lookupX keys val (blockKeyX F T c₁ (U.map Fin.val) (codeX code x)) = (blockIndex x).val

omit [Monoid G] in
/-- Coding a vertex keeps its positions. -/
theorem positionsX_codeX (x : TreeVertex S G) : positionsX (codeX code x) = x.positions := rfl

omit [Monoid G] in
/-- **The table reads the block list.** -/
theorem blockListX_treeVertices {readers : Fin n → ℕ} {m : ℕ} (act : G → Fin n → ℕ → ℕ)
    (blockIndex : TreeVertex S G → Fin m) (keys : List (ℕ × (List ℕ × List (Option (ℕ × ℕ)))))
    (val : ℕ × (List ℕ × List (Option (ℕ × ℕ))) → ℕ) (c₁ : ℕ) (U : List (Fin p))
    (hb : BlockTableX F T code blockIndex keys val c₁ U) {w : List (Fin n)} (t : Expr S [] w)
    (ℓ : Expr.Labels G readers t) :
    blockListX F T keys val c₁ (U.map Fin.val) ((treeVertices act t ℓ).map (codeX code)) =
      (treeBlockList act blockIndex t ℓ).map fun b => (b.1.val, b.2) := by
  unfold blockListX treeBlockList
  simp only [List.map_map]
  refine List.map_congr_left fun x _ => ?_
  simp only [Function.comp_apply]
  rw [hb x, positionsX_codeX]

end Spec

local notation "NB" => natBitEncoding
local notation "NL" => listBitEncoding natBitEncoding
local notation "NN" => prodBitEncoding natBitEncoding natBitEncoding
local notation "PB" => prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)
local notation "OB" => optionBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))
local notation "OL" => listBitEncoding (optionBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)))
local notation "VB" => prodBitEncoding natBitEncoding (prodBitEncoding (listBitEncoding natBitEncoding)
  (listBitEncoding (optionBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)))))
local notation "GB" => prodBitEncoding (optionBitEncoding natBitEncoding)
  (listBitEncoding (listBitEncoding natBitEncoding))
local notation "XB" => prodBitEncoding (prodBitEncoding natBitEncoding (prodBitEncoding
  (listBitEncoding natBitEncoding)
  (listBitEncoding (optionBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))))))
  (prodBitEncoding (optionBitEncoding natBitEncoding) (listBitEncoding (listBitEncoding natBitEncoding)))
local notation "XL" => listBitEncoding (prodBitEncoding (prodBitEncoding natBitEncoding (prodBitEncoding
  (listBitEncoding natBitEncoding)
  (listBitEncoding (optionBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))))))
  (prodBitEncoding (optionBitEncoding natBitEncoding) (listBitEncoding (listBitEncoding natBitEncoding))))
local notation "ONN" => optionBitEncoding (prodBitEncoding natBitEncoding natBitEncoding)
local notation "KX" => prodBitEncoding natBitEncoding (prodBitEncoding (listBitEncoding natBitEncoding)
  (listBitEncoding (optionBitEncoding (prodBitEncoding natBitEncoding natBitEncoding))))

/-- The table value of a twist code: below `2 ^ V` for every key. -/
def twistStep : Program (ℕ × ℕ) ℕ (SymPlGH.Complexity.TM2ThreadedListFold.stepInputEncoding NB NB) NB :=
  (CapFold.mulProgram T).comp ((projectSecond NB NB).fanout (projectFirst NB NB))

/-- Running the twist step multiplies the codes. -/
theorem twistStep_run (acc c : ℕ) : (twistStep T).run (acc, c) = T.mulNat c acc := by
  simp [twistStep, CapFold.mulProgram_run]

/-- The size of a coded product is bounded by the sizes of the multiplication table. -/
theorem mulNat_size_le (a b : ℕ) :
    BitEncoding.size NB (T.mulNat a b) ≤ (T.mulKeys.map fun k => BitEncoding.size NB (T.mulVal k)).sum := by
  unfold CapFold.TwTables.mulNat
  split_ifs with h
  · exact List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.mpr ⟨_, h, rfl⟩)
  · rw [natBitEncoding_size_eq_natSize]; simp

/-- The twist step has a linear prefix bound. -/
theorem twistStep_prefixBound :
    SymPlGH.Complexity.TM2ThreadedListFold.IntermediateStateSizeBound NB NB (twistStep T).run
      (monomialMajorant ((T.mulKeys.map fun k => BitEncoding.size NB (T.mulVal k)).sum + 1) 1) := by
  intro st entries consumed remaining _
  rw [monomialMajorant_eval]
  have hX : BitEncoding.size NB st ≤
      (SymPlGH.Complexity.TM2ThreadedListFold.inputEncoding NB NB).size (st, entries) := by
    change BitEncoding.size NB st ≤ (prodBitEncoding NB (listBitEncoding NB)).size (st, entries)
    rw [prodBitEncoding_size]; dsimp only; omega
  generalize (SymPlGH.Complexity.TM2ThreadedListFold.inputEncoding NB NB).size (st, entries) = X at *
  change BitEncoding.size NB (consumed.foldl (fun s e => (twistStep T).run (s, e)) st) ≤ _
  have hle : ∀ V, V + 1 ≤ (V + 1) * (X + 1) ^ 1 := fun V => by
    rw [pow_one]; exact Nat.le_mul_of_pos_right (V + 1) (by omega)
  have hle' : X + 1 ≤ ((T.mulKeys.map fun k => BitEncoding.size NB (T.mulVal k)).sum + 1) * (X + 1) ^ 1 := by
    rw [pow_one]; exact Nat.le_mul_of_pos_left (X + 1) (by omega)
  rcases List.eq_nil_or_concat consumed with rfl | ⟨l, b, rfl⟩
  · simp only [List.foldl_nil]; omega
  · rw [List.concat_eq_append, List.foldl_append, List.foldl_cons, List.foldl_nil, twistStep_run]
    have := mulNat_size_le T b (l.foldl (fun s e => (twistStep T).run (s, e)) st)
    have := hle (T.mulKeys.map fun k => BitEncoding.size NB (T.mulVal k)).sum
    omega

/-- **The twist code of a list of label codes** as a program. -/
def twistCodeProgram : Program (List ℕ) ℕ NL NB :=
  (threadedListFold NB NB (twistStep T) _ 1 (twistStep_prefixBound T)).comp
    ((constant NL NB T.one).fanout (Program.identity NL))

/-- Running the twist code program computes the twist code. -/
theorem twistCodeProgram_run (tw : List ℕ) : (twistCodeProgram T).run tw = twistCode T tw := by
  simp only [twistCodeProgram, Program.comp_run, Program.fanout_run, constant_run, Program.identity_run,
    threadedListFold_run, SymPlGH.Complexity.TM2ThreadedListFold.foldWords, twistStep_run, twistCode]

/-- `(q, U) ↦ U[q]?`. -/
def getOptProgram : Program (ℕ × List ℕ) (Option ℕ) (prodBitEncoding NB NL) (optionBitEncoding NB) :=
  (selectByBool (optionBitEncoding NB)).comp ((lessThan.comp ((projectFirst NB NL).fanout
    ((lengthFramedList NB).comp (projectSecond NB NL)))).fanout
    (((optionSome NB).comp (selectFramedListGetD NB 0)).fanout (constant _ (optionBitEncoding NB) none)))

/-- Running `getOptProgram` reads the optional entry at `q`. -/
@[simp] theorem getOptProgram_run (q : ℕ) (U : List ℕ) : getOptProgram.run (q, U) = U[q]? := by
  simp only [getOptProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    lessThan_run, lengthFramedList_run, optionSome_run, selectFramedListGetD_run, constant_run,
    selectByBool_run]
  by_cases h : q < U.length
  · simp [h]
  · simp [h]

/-- `((j, x), U)` ↦ the key of the output `j` of `x`. -/
def outKeyProgram : Program ((ℕ × XCode) × List ℕ) (Option (ℕ × ℕ))
    (prodBitEncoding (prodBitEncoding NB XB) NL) ONN := by
  let I := prodBitEncoding (prodBitEncoding NB XB) NL
  let j : Program ((ℕ × XCode) × List ℕ) ℕ I NB := (projectFirst NB XB).comp (projectFirst _ NL)
  let x : Program ((ℕ × XCode) × List ℕ) XCode I XB := (projectSecond NB XB).comp (projectFirst _ NL)
  let U : Program ((ℕ × XCode) × List ℕ) (List ℕ) I NL := projectSecond _ NL
  let outs := (projectSecond NL OL).comp ((projectSecond NB (prodBitEncoding NL OL)).comp
    ((projectFirst VB GB).comp x))
  let tws := (projectSecond (optionBitEncoding NB) (listBitEncoding NL)).comp ((projectSecond VB GB).comp x)
  let o := (selectFramedListGetD OB none).comp (j.fanout outs)
  let tw := (twistCodeProgram T).comp ((selectFramedListGetD NL []).comp (j.fanout tws))
  let piece : Program ((ℕ × List ℕ) × List ℕ) (Option ℕ) (prodBitEncoding PB NL) (optionBitEncoding NB) :=
    getOptProgram.comp (((projectFirst NB NL).comp (projectFirst PB NL)).fanout (projectSecond PB NL))
  let pc := (bindOptionWithRetained piece (0, [])).comp (o.fanout U)
  let pair : Program (ℕ × ℕ) (Option (ℕ × ℕ)) NN ONN := optionSome NN
  exact (bindOptionWithRetained pair 0).comp (pc.fanout tw)

/-- Running the output key program computes the output key. -/
theorem outKeyProgram_run (j : ℕ) (x : XCode) (U : List ℕ) :
    (outKeyProgram T).run ((j, x), U) = outKey T U x j := by
  simp (config := { zetaDelta := true }) only [outKeyProgram, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, selectFramedListGetD_run, twistCodeProgram_run,
    bindOptionWithRetained_run, getOptProgram_run, optionSome_run, outKey,
    List.getD_eq_getElem?_getD]
  cases (x.1.2.2[j]?.getD none) with
  | none => rfl
  | some y => simp only [Option.bind_some]; cases U[y.1]? <;> rfl

/-- The key of a coded vertex as a program. -/
def blockKeyXProgram (c₁ : ℕ) : Program (XCode × List ℕ) (ℕ × (List ℕ × List (Option (ℕ × ℕ))))
    (prodBitEncoding XB NL) KX := by
  let I := prodBitEncoding XB NL
  let x : Program (XCode × List ℕ) XCode I XB := projectFirst XB NL
  let U : Program (XCode × List ℕ) (List ℕ) I NL := projectSecond XB NL
  let k := (projectFirst NB (prodBitEncoding NL OL)).comp ((projectFirst VB GB).comp x)
  let labs := (projectFirst NL OL).comp ((projectSecond NB (prodBitEncoding NL OL)).comp
    ((projectFirst VB GB).comp x))
  let place : ℕ → Program _ ℕ I NB := fun i => (selectByBool NB).comp
    ((lessThan.comp (((lengthFramedList NB).comp labs).fanout (constant I NB 2))).fanout
      ((constant I NB ([0, 0, 0, 6, 6, 0].getD i 0)).fanout (constant I NB i)))
  let six := listFixedPrograms I NB ((List.range 6).map fun i =>
    (selectFramedListGetD NB c₁).comp ((place i).fanout labs))
  let letters := (lettersProgram F).comp k
  let idx := (framedPrefixRange NB).comp (((lengthFramedList NB).comp letters).fanout letters)
  let withX := (attachRetainedToFramedList NB XB).comp (idx.fanout x)
  let keys := (mapFramedList (outKeyProgram T)).comp
    ((attachRetainedToFramedList (prodBitEncoding NB XB) NL).comp (withX.fanout U))
  exact k.fanout (six.fanout keys)

/-- Running the block key program computes the block key of a coded vertex. -/
theorem blockKeyXProgram_run (c₁ : ℕ) (x : XCode) (U : List ℕ) :
    (blockKeyXProgram F T c₁).run (x, U) = blockKeyX F T c₁ U x := by
  simp (config := { zetaDelta := true }) only [blockKeyXProgram, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, listFixedPrograms_run, List.map_map, lettersProgram_run,
    lengthFramedList_run, framedPrefixRange_run, min_self, attachRetainedToFramedList_run, mapFramedList_run,
    blockKeyX]
  congr 2
  · refine List.map_congr_left fun i _ => ?_
    simp (config := { zetaDelta := true }) only [Function.comp_apply, Program.comp_run, Program.fanout_run,
        projectFirst_run, projectSecond_run, selectByBool_run, lessThan_run, constant_run,
        selectFramedListGetD_run, lengthFramedList_run, decide_eq_true_eq, List.getD_eq_getElem?_getD]
  · refine List.map_congr_left fun j _ => ?_
    exact outKeyProgram_run T j x U

/-- **The block list of a tree state** as a program. -/
def blockListProgram (keys : List (ℕ × (List ℕ × List (Option (ℕ × ℕ)))))
    (val : ℕ × (List ℕ × List (Option (ℕ × ℕ))) → ℕ) (c₁ : ℕ) :
    Program (List ℕ × List XCode) (List (ℕ × List ℕ)) (prodBitEncoding NL XL) (listBitEncoding PB) := by
  let entry : Program (XCode × List ℕ) (ℕ × List ℕ) (prodBitEncoding XB NL) PB :=
    (((selectByBool NB).comp
      ((lessThan.comp (((firstIndexFramedList KX).comp ((blockKeyXProgram F T c₁).fanout
        (constant _ (listBitEncoding KX) keys))).fanout (constant _ NB keys.length))).fanout
        (((fixedFiniteValueTableProgram KX NB keys val 0).comp (blockKeyXProgram F T c₁)).fanout
          (constant _ NB 0)))).fanout
      ((mapFramedList (projectFirst NB NL)).comp (presentOutputs.comp (projectFirst XB NL))))
  exact (mapFramedList entry).comp ((attachRetainedToFramedList XB NL).comp
    ((projectSecond NL XL).fanout (projectFirst NL XL)))

/-- Running the block list program computes the block list of the coded vertices. -/
theorem blockListProgram_run (keys : List (ℕ × (List ℕ × List (Option (ℕ × ℕ)))))
    (val : ℕ × (List ℕ × List (Option (ℕ × ℕ))) → ℕ) (c₁ : ℕ) (U : List ℕ) (vs : List XCode) :
    (blockListProgram F T keys val c₁).run (U, vs) = blockListX F T keys val c₁ U vs := by
  simp (config := { zetaDelta := true }) only [blockListProgram, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, attachRetainedToFramedList_run, mapFramedList_run, List.map_map,
    blockListX]
  refine List.map_congr_left fun x _ => ?_
  simp only [Function.comp_apply, Program.comp_run, Program.fanout_run, projectFirst_run,
    blockKeyXProgram_run, constant_run, firstIndexFramedList_run, lessThan_run,
    fixedFiniteValueTableProgram_run, lookup_table, selectByBool_run, presentOutputs_run,
    mapFramedList_run, lookupX, positionsX]
  congr 1
  · by_cases h : blockKeyX F T c₁ U x ∈ keys
    · simp [h, List.idxOf_lt_length_of_mem h]
    · simp [h]
  · rw [List.map_filterMap]
    rfl

end TreeFold

end SymPlGH.Evaluation.Odd.Record
