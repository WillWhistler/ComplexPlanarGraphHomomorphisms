module

public import SymPlGH.Evaluation.Odd.Record.Tree.TreeBlockKeysProgram

/-!
# The twisted blocks of a cap system as a program

See Section 15.

The block index of a cap of a cap system is read from a finite table at its coupon, its labels and,
at each input, the piece at its position with the accumulated twist (`capInputKeys`). The twisted
cap reading (`capVerticesTwProgram`) codes a cap as a vertex whose outputs carry its positions with
the twist codes (`CapFold.codeTw`); the key of a coded cap (`capKey`) lists the coupon, the six label
codes and the key of every input of the coupon (`capOutKey_codeTw`). A finite table of keys gives
the block list (`capBlockListC_capVerticesTw`), and `capBlockListProgram` computes it.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

namespace CapFold

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open TreeFold (VCode lookupX)

variable (T : TwTables)

/-- The key of the input `j` of a coded cap on a word of piece codes: the piece at its position with
its twist code. -/
def capOutKey (U : List ℕ) (x : VCode) (j : ℕ) : Option (ℕ × ℕ) :=
  (x.2.2.getD j none).bind fun y => U[y.1]?.map fun a => (a, y.2.getD 0 0)

/-- **The key of a coded cap**: its coupon, its first six label codes (`c₁` past the end) and the
keys of the inputs of its coupon. -/
def capKey (c₁ : ℕ) (U : List ℕ) (x : VCode) : ℕ × (List ℕ × List (Option (ℕ × ℕ))) :=
  (x.1, ((List.range 6).map fun i =>
    x.2.1.getD (if x.2.1.length < 2 then [0, 0, 0, 6, 6, 0].getD i 0 else i) c₁,
    (List.range (T.inLetters x.1).length).map (capOutKey U x)))

/-- **The block list of a cap system** from its coded caps on a word of piece codes. -/
def capBlockListC (keys : List (ℕ × (List ℕ × List (Option (ℕ × ℕ)))))
    (val : ℕ × (List ℕ × List (Option (ℕ × ℕ))) → ℕ) (c₁ : ℕ) (U : List ℕ) (caps : List VCode) :
    List (ℕ × List ℕ) :=
  caps.map fun x => (lookupX keys val (capKey T c₁ U x), x.2.2.filterMap fun o => o.map Prod.fst)

section Spec

variable {n p : ℕ} {S : CouponSignature n} {G : Type} [Monoid G] {readers : Fin n → ℕ} {d : ℕ}
  (code : G ↪ Fin d)

omit [Monoid G] in
/-- **The key of an input of a coded cap** is the code of `capInputKeys`. -/
theorem capOutKey_codeTw (U : List (Fin p)) (x : CapVertex S G × List G) (j : ℕ) :
    capOutKey (U.map Fin.val) (codeTw code x) j =
      (capInputKeys U x j).map fun ag => (ag.1.val, (code ag.2).val) := by
  unfold capOutKey capInputKeys capInputPieces codeTw
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  rw [show x.1.positions.zip x.2 = List.zipWith Prod.mk x.1.positions x.2 from rfl, List.getElem?_zipWith]
  cases x.1.positions[j]? with
  | none => simp
  | some q =>
    cases x.2[j]? with
    | none => cases h : U[q]? <;> simp [h]
    | some t => cases h : U[q]? <;> simp [h]

omit [Monoid G] in
/-- Pairing positions with coded group elements and keeping all of them. -/
theorem filterMap_zip_positions (l : List ℕ) :
    ∀ t : List G, l.length ≤ t.length →
      ((l.zip t).map fun q => some (q.1, [(code q.2).val])).filterMap (fun o => o.map Prod.fst) = l := by
  induction l with
  | nil => intro _ _; rfl
  | cons a l ih =>
    intro t ht
    cases t with
    | nil => simp at ht
    | cons b t =>
      simp only [List.zip_cons_cons, List.map_cons, List.filterMap_cons, Option.map_some]
      rw [ih t (by simpa using ht)]

/-- The positions and the twists of every cap have the same length. -/
theorem capVerticesTw_length {w : List (Fin n)} {c : Expr S w []} (hc : IsCapSystem c) :
    ∀ (ℓ : Expr.Labels G readers c) (orig : List ℕ) (tw : List G), orig.length = tw.length →
      ∀ x ∈ capVerticesTw c ℓ orig tw, x.1.positions.length = x.2.length := by
  induction hc with
  | done => intro _ _ _ _ x hx; nomatch (hx : x ∈ ([] : List (CapVertex S G × List G)))
  | @cap l r k hk rest _ ih =>
    intro ℓ orig tw hlen x hx
    rw [capVerticesTw_step k hk rest ℓ] at hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · simp [hlen]
    · exact ih _ _ _ (by simp [hlen]) x hx

/-- **A table of the block indices of the caps** on a word of pieces. -/
def CapBlockTable {m : ℕ} (blockIndex : CapVertex S G × List G → Fin m)
    (keys : List (ℕ × (List ℕ × List (Option (ℕ × ℕ))))) (val : ℕ × (List ℕ × List (Option (ℕ × ℕ))) → ℕ)
    (c₁ : ℕ) (U : List (Fin p)) : Prop :=
  ∀ x : CapVertex S G × List G,
    lookupX keys val (capKey T c₁ (U.map Fin.val) (codeTw code x)) = (blockIndex x).val

/-- **The table reads the block list of a cap system.** -/
theorem capBlockListC_capVerticesTw {m : ℕ} (blockIndex : CapVertex S G × List G → Fin m)
    (keys : List (ℕ × (List ℕ × List (Option (ℕ × ℕ))))) (val : ℕ × (List ℕ × List (Option (ℕ × ℕ))) → ℕ)
    (c₁ : ℕ) (U : List (Fin p)) (hb : CapBlockTable T code blockIndex keys val c₁ U)
    {w : List (Fin n)} {c : Expr S w []} (hc : IsCapSystem c) (ℓ : Expr.Labels G readers c) :
    capBlockListC T keys val c₁ (U.map Fin.val)
        ((capVerticesTw c ℓ (List.range w.length) (List.replicate w.length 1)).map (codeTw code)) =
      (capBlockListTw blockIndex c ℓ).map fun b => (b.1.val, b.2) := by
  unfold capBlockListC capBlockListTw
  simp only [List.map_map]
  refine List.map_congr_left fun x hx => ?_
  have hl := capVerticesTw_length hc ℓ _ _ (by simp) x hx
  simp only [Function.comp_apply]
  rw [hb x]
  congr 1
  simp only [codeTw]
  exact filterMap_zip_positions code x.1.positions x.2 (by omega)

end Spec

local notation "NB" => natBitEncoding
local notation "NL" => listBitEncoding natBitEncoding
local notation "PB" => prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)
local notation "OB" => optionBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))
local notation "OL" => listBitEncoding (optionBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)))
local notation "VB" => prodBitEncoding natBitEncoding (prodBitEncoding (listBitEncoding natBitEncoding)
  (listBitEncoding (optionBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)))))
local notation "VL" => listBitEncoding (prodBitEncoding natBitEncoding (prodBitEncoding (listBitEncoding natBitEncoding)
  (listBitEncoding (optionBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))))))
local notation "NN" => prodBitEncoding natBitEncoding natBitEncoding
local notation "ONN" => optionBitEncoding (prodBitEncoding natBitEncoding natBitEncoding)
local notation "KX" => prodBitEncoding natBitEncoding (prodBitEncoding (listBitEncoding natBitEncoding)
  (listBitEncoding (optionBitEncoding (prodBitEncoding natBitEncoding natBitEncoding))))

/-- `((j, x), U)` ↦ the key of the input `j` of the coded cap `x`. -/
def capOutKeyProgram : Program ((ℕ × VCode) × List ℕ) (Option (ℕ × ℕ))
    (prodBitEncoding (prodBitEncoding NB VB) NL) ONN := by
  let I := prodBitEncoding (prodBitEncoding NB VB) NL
  let j : Program ((ℕ × VCode) × List ℕ) ℕ I NB := (projectFirst NB VB).comp (projectFirst _ NL)
  let x : Program ((ℕ × VCode) × List ℕ) VCode I VB := (projectSecond NB VB).comp (projectFirst _ NL)
  let U : Program ((ℕ × VCode) × List ℕ) (List ℕ) I NL := projectSecond _ NL
  let outs := (projectSecond NL OL).comp ((projectSecond NB (prodBitEncoding NL OL)).comp x)
  let o := (selectFramedListGetD OB none).comp (j.fanout outs)
  let piece : Program ((ℕ × List ℕ) × List ℕ) (Option (ℕ × ℕ)) (prodBitEncoding PB NL) ONN := by
    let y : Program ((ℕ × List ℕ) × List ℕ) (ℕ × List ℕ) (prodBitEncoding PB NL) PB := projectFirst PB NL
    let a := TreeFold.getOptProgram.comp (((projectFirst NB NL).comp y).fanout (projectSecond PB NL))
    let t := (selectFramedListGetD NB 0).comp ((constant _ NB 0).fanout ((projectSecond NB NL).comp y))
    let pair : Program (ℕ × ℕ) (Option (ℕ × ℕ)) NN ONN := optionSome NN
    exact (bindOptionWithRetained pair 0).comp (a.fanout t)
  exact (bindOptionWithRetained piece (0, [])).comp (o.fanout U)

/-- The program of the output key of a cap computes it. -/
theorem capOutKeyProgram_run (j : ℕ) (x : VCode) (U : List ℕ) :
    capOutKeyProgram.run ((j, x), U) = capOutKey U x j := by
  simp (config := { zetaDelta := true }) only [capOutKeyProgram, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, selectFramedListGetD_run, bindOptionWithRetained_run,
    TreeFold.getOptProgram_run, optionSome_run, constant_run, capOutKey, List.getD_eq_getElem?_getD]
  cases (x.2.2[j]?.getD none) with
  | none => rfl
  | some y => cases h : U[y.1]? <;> simp [h]

/-- The key of a coded cap as a program. -/
def capKeyProgram (c₁ : ℕ) : Program (VCode × List ℕ) (ℕ × (List ℕ × List (Option (ℕ × ℕ))))
    (prodBitEncoding VB NL) KX := by
  let I := prodBitEncoding VB NL
  let x : Program (VCode × List ℕ) VCode I VB := projectFirst VB NL
  let U : Program (VCode × List ℕ) (List ℕ) I NL := projectSecond VB NL
  let k := (projectFirst NB (prodBitEncoding NL OL)).comp x
  let labs := (projectFirst NL OL).comp ((projectSecond NB (prodBitEncoding NL OL)).comp x)
  let place : ℕ → Program _ ℕ I NB := fun i => (selectByBool NB).comp
    ((lessThan.comp (((lengthFramedList NB).comp labs).fanout (constant I NB 2))).fanout
      ((constant I NB ([0, 0, 0, 6, 6, 0].getD i 0)).fanout (constant I NB i)))
  let six := listFixedPrograms I NB ((List.range 6).map fun i =>
    (selectFramedListGetD NB c₁).comp ((place i).fanout labs))
  let letters := (TreeFold.lettersProgram (asFold T.toCapTables)).comp k
  let idx := (framedPrefixRange NB).comp (((lengthFramedList NB).comp letters).fanout letters)
  let withX := (attachRetainedToFramedList NB VB).comp (idx.fanout x)
  let keys := (mapFramedList capOutKeyProgram).comp
    ((attachRetainedToFramedList (prodBitEncoding NB VB) NL).comp (withX.fanout U))
  exact k.fanout (six.fanout keys)

/-- The program of the key of a cap computes it. -/
theorem capKeyProgram_run (c₁ : ℕ) (x : VCode) (U : List ℕ) :
    (capKeyProgram T c₁).run (x, U) = capKey T c₁ U x := by
  simp (config := { zetaDelta := true }) only [capKeyProgram, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, listFixedPrograms_run, List.map_map, TreeFold.lettersProgram_run,
    lengthFramedList_run, framedPrefixRange_run, min_self, attachRetainedToFramedList_run, mapFramedList_run,
    capKey]
  congr 2
  · refine List.map_congr_left fun i _ => ?_
    simp (config := { zetaDelta := true }) only [Function.comp_apply, Program.comp_run, Program.fanout_run,
        projectFirst_run, projectSecond_run, selectByBool_run, lessThan_run, constant_run,
        selectFramedListGetD_run, lengthFramedList_run, decide_eq_true_eq, List.getD_eq_getElem?_getD]
  · refine List.map_congr_left fun j _ => ?_
    exact capOutKeyProgram_run j x U

/-- **The block list of a cap system** as a program. -/
def capBlockListProgram (keys : List (ℕ × (List ℕ × List (Option (ℕ × ℕ)))))
    (val : ℕ × (List ℕ × List (Option (ℕ × ℕ))) → ℕ) (c₁ : ℕ) :
    Program (List ℕ × List VCode) (List (ℕ × List ℕ)) (prodBitEncoding NL VL) (listBitEncoding PB) := by
  let pos : Program (Option (ℕ × List ℕ)) (Option ℕ) OB (optionBitEncoding NB) :=
    (bindOptionWithRetained ((optionSome NB).comp ((projectFirst NB NL).comp (projectFirst PB NB))) (0, [])).comp
      ((Program.identity OB).fanout (constant OB NB 0))
  let entry : Program (VCode × List ℕ) (ℕ × List ℕ) (prodBitEncoding VB NL) PB :=
    (((selectByBool NB).comp
      ((lessThan.comp (((firstIndexFramedList KX).comp ((capKeyProgram T c₁).fanout
        (constant _ (listBitEncoding KX) keys))).fanout (constant _ NB keys.length))).fanout
        (((fixedFiniteValueTableProgram KX NB keys val 0).comp (capKeyProgram T c₁)).fanout
          (constant _ NB 0)))).fanout
      ((compactOptionFramedList NB 0).comp ((mapFramedList pos).comp
        ((projectSecond NL OL).comp ((projectSecond NB (prodBitEncoding NL OL)).comp (projectFirst VB NL))))))
  exact (mapFramedList entry).comp ((attachRetainedToFramedList VB NL).comp
    ((projectSecond NL VL).fanout (projectFirst NL VL)))

/-- The program of the block list of a cap system computes it. -/
theorem capBlockListProgram_run (keys : List (ℕ × (List ℕ × List (Option (ℕ × ℕ)))))
    (val : ℕ × (List ℕ × List (Option (ℕ × ℕ))) → ℕ) (c₁ : ℕ) (U : List ℕ) (caps : List VCode) :
    (capBlockListProgram T keys val c₁).run (U, caps) = capBlockListC T keys val c₁ U caps := by
  simp (config := { zetaDelta := true }) only [capBlockListProgram, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, attachRetainedToFramedList_run, mapFramedList_run, List.map_map,
    capBlockListC]
  refine List.map_congr_left fun x _ => ?_
  simp only [Function.comp_apply, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    capKeyProgram_run, constant_run, firstIndexFramedList_run, lessThan_run,
    fixedFiniteValueTableProgram_run, TreeFold.lookup_table, selectByBool_run, compactOptionFramedList_run,
    mapFramedList_run, lookupX]
  congr 1
  · by_cases h : capKey T c₁ U x ∈ keys
    · simp [h, List.idxOf_lt_length_of_mem h]
    · simp [h]
  · rw [List.filterMap_map]
    congr 1
    funext o
    cases o <;> simp [bindOptionWithRetained_run]

end CapFold

end SymPlGH.Evaluation.Odd.Record
