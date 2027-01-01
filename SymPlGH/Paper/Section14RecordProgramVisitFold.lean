module

public import SymPlGH.Paper.Section14RecordProgramVisitCups
public import SymPlGH.Paper.Section14RecordProgramRotItems
public import SymPlGH.Paper.Section14RecordProgramShadedFaceFolds
public import SymPlGH.Paper.Section14RecordProgramShadedFaceSteps
public import SymPlGH.Paper.Section14RecordMoveWBTermVisitRec

/-!
# The contents after the visit as one fold of steps (proof of Theorem 14.10, `The diagram`)

The contents of the faces after the visit (`WBVisitKeys.visitRecord`) are one fold of elementary steps over the
record the contents start from (`visitRecord_eq_foldl`): each step rotates a content by an item
(`Record.rotItemFace`) or places a cup (`Record.cupFace`). The fold is computed by a machine on every record and list
of steps (`vStepsFoldP_run`): each step adds at most seven to the width and writes numbers below the bounds of the
kit, those of the step and `2` to the power of the width.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run)

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **An elementary step of the contents**: a rotation of the content of a face by an item, or a cup placed. -/
abbrev VStep := Bool × (ℕ × Item) × (ℕ × ℕ × ℕ)
abbrev vStepBits : BitEncoding VStep := prodBitEncoding BB (prodBitEncoding faceItemBits (prodBitEncoding NB (prodBitEncoding NB NB)))

/-- The rotation of the content of the face `fi` by the item `it`. -/
def vRotS (fi : ℕ) (it : Item) : VStep := (false, (fi, it), (0, 0, 0))
/-- The cup of `P` placed in the content of the face `fi` at the letter `pos`. -/
def vCupS (P fi pos : ℕ) : VStep := (true, (0, .node 0 false), (P, fi, pos))

/-- An elementary step on a record. -/
def vElem (ops : KitFormOps K Kt letters bank Gen) (s : Record) (x : VStep) : Record :=
  if x.1 then s.cupFace x.2.2.1 x.2.2.2.1 x.2.2.2.2 else s.rotItemFace ops x.2.1.1 x.2.1.2

theorem cupsAt_eq_foldl (ops : KitFormOps K Kt letters bank Gen) (P fi : ℕ) : ∀ (ps : List ℕ) (s : Record),
    Record.cupsAt P fi ps s = (ps.map (vCupS P fi)).foldl (vElem ops) s
  | [], _ => rfl
  | pos :: ps, s => by rw [Record.cupsAt, cupsAt_eq_foldl ops P fi ps]; rfl

theorem rotItems_eq_vfoldl (ops : KitFormOps K Kt letters bank Gen) (fi : ℕ) : ∀ (its : List Item) (s : Record),
    Record.rotItems ops fi its s = (its.map (vRotS fi)).foldl (vElem ops) s
  | [], _ => rfl
  | it :: its, s => by rw [Record.rotItems, rotItems_eq_vfoldl ops fi its]; rfl

namespace WBVisitKeys

variable (r : Record) (V : WBVisitKeys)

/-- **The elementary steps of the content of the face `fi`** after the visit. -/
def contentSteps (fi : ℕ) : List VStep :=
  let f := r.faces.getD fi ([], [], 0)
  let C := V.faceCups r f
  let O := Record.faceReading f
  let N := Record.faceReading (V.faceAfter r f)
  ((O.take (V.shift r C O N)).map r.itemOf).map (vRotS fi) ++
    (cupPositions r C (startReading C N)).map (vCupS V.PQ fi) ++
    (if wraps C N then [vRotS fi (.node V.PQ false)] else [])

theorem contentStep_vfoldl (ops : KitFormOps K Kt letters bank Gen) (fi : ℕ) (s : Record) :
    V.contentStep (K := K) r ops fi s = (V.contentSteps r fi).foldl (vElem ops) s := by
  unfold contentStep contentSteps
  dsimp only
  rw [rotItems_eq_vfoldl, cupsAt_eq_foldl ops, List.foldl_append, List.foldl_append]
  split
  · simp only [List.foldl_cons, List.foldl_nil, vElem, vRotS, Bool.false_eq_true, ite_false]
  · rfl

theorem foldl_flatMap' {α β : Type} (f : β → α → β) (g : ℕ → List α) : ∀ (l : List ℕ) (b : β),
    (l.flatMap g).foldl f b = l.foldl (fun b n => (g n).foldl f b) b
  | [], _ => rfl
  | n :: l, b => by rw [List.flatMap_cons, List.foldl_append, foldl_flatMap' f g l]; rfl

/-- The record the contents start from. -/
def visitStart : Record :=
  { r with
    vertexTrees := r.vertexTrees.map (V.vertexTree r)
    stretches := r.stretches.map (V.stretchAfter r)
    faces := r.faces.map (V.faceAfter r) }

/-- **The record after the visit is one fold of elementary steps.** -/
theorem visitRecord_eq_foldl (ops : KitFormOps K Kt letters bank Gen) :
    V.visitRecord r ops = ((List.range r.faces.length).flatMap (V.contentSteps r)).foldl (vElem ops) (V.visitStart r) := by
  unfold visitRecord visitStart
  rw [foldl_flatMap']
  congr 1
  funext s fi
  exact V.contentStep_vfoldl r ops fi s

end WBVisitKeys

/-! ## The machine of the fold -/

namespace RotMachines

variable {ops : KitFormOps K Kt letters bank Gen} (M : RotMachines ops)

/-- An elementary step, by a machine. -/
def vElemP : Program (Record × VStep) Record (prodBitEncoding recordData vStepBits) recordData :=
  let r : Program (Record × VStep) Record _ recordData := projectFirst recordData vStepBits
  let x : Program (Record × VStep) VStep _ vStepBits := projectSecond recordData vStepBits
  ifProgram ((projectFirst BB _).comp x)
    (cupStepProgram.comp (r.fanout ((projectSecond faceItemBits _).comp ((projectSecond BB _).comp x))))
    (M.rotItemStepP.comp (r.fanout ((projectFirst faceItemBits _).comp ((projectSecond BB _).comp x))))

theorem vElemP_run (s : Record) (x : VStep) : M.vElemP.run (s, x) = vElem ops s x := by
  obtain ⟨b, ⟨fi, it⟩, ⟨P, fi', pos⟩⟩ := x
  unfold vElem
  cases b
  · simp only [vElemP, ifProgram_run, Program.comp_run, projectFirst_run, projectSecond_run, Program.fanout_run]
    exact rotItemStepP_run M s fi it
  · simp only [vElemP, ifProgram_run, Program.comp_run, projectFirst_run, projectSecond_run, Program.fanout_run]
    exact cupStepProgram_run s P fi' pos

/-- The cap of the fold of elementary steps. -/
def vStepsCap (Wb : ℕ) : ℕ := recordBitsK * 200 * (Nat.size (Wb + 100) + 30)

/-- **The fold of elementary steps**, by a machine. -/
def vStepsFoldP (Wb : ℕ) : Program (Record × List VStep) Record (recListBits vStepBits) recordData :=
  recordFoldP M.vElemP emptyRecord (vStepsCap Wb) 2

theorem vStepsFoldP_run {Wb : ℕ} (hW : ∀ s Q b, ops.rotWire s Q b ≤ Wb) (hR : ∀ R L Q, ops.rotConst R L Q ≤ Wb)
    (r : Record) (xs : List VStep) :
    (M.vStepsFoldP Wb).run (r, xs) = xs.foldl (vElem ops) r := by
  set N := (recListBits vStepBits).size (r, xs) with hN
  have hW₀ : r.width ≤ N + 1 := by
    have := width_le_size r
    have : recordData.size r ≤ N := by simp only [hN, recListBits, prodBitEncoding_size]; omega
    omega
  have hlen : xs.length ≤ N := by
    have := length_le_listBitEncodingSize vStepBits xs
    simp only [hN, recListBits, prodBitEncoding_size]; omega
  have htok₀ : AllLe (2 ^ N) r.tokens := fun y hy => by
    have := token_lt_two_pow_size r y hy
    have : recordData.size r ≤ N := by simp only [hN, recListBits, prodBitEncoding_size]; omega
    have : 2 ^ recordData.size r ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) this
    omega
  have hxs : ∀ x ∈ xs, vStepBits.size x ≤ N := by
    intro x hx
    have h1 := elementSize_le_listBitEncodingSize vStepBits hx
    have h2 : (listBitEncoding vStepBits).size xs ≤ N := by
      simp only [hN, recListBits, prodBitEncoding_size]; omega
    omega
  have hnum : ∀ x ∈ xs, x.2.1.2.toFields.2.1 ≤ 2 ^ N ∧ x.2.2.1 ≤ 2 ^ N ∧ x.2.2.2.2 ≤ 2 ^ N := by
    intro x hx
    have hs := hxs x hx
    have e : vStepBits.size x = 2 * BB.size x.1 + 1 + (2 * (2 * NB.size x.2.1.1 + 1 + itemBits.size x.2.1.2) + 1 +
        (2 * NB.size x.2.2.1 + 1 + (2 * NB.size x.2.2.2.1 + 1 + NB.size x.2.2.2.2))) := by
      simp only [vStepBits, faceItemBits, prodBitEncoding_size]
    have h3 : NB.size x.2.1.2.toFields.2.1 ≤ itemBits.size x.2.1.2 := by
      simp only [itemBits, injBits_size, itemFieldsBits, prodBitEncoding_size]
      omega
    have k1 : NB.size x.2.1.2.toFields.2.1 ≤ N := by omega
    have k2 : NB.size x.2.2.1 ≤ N := by omega
    have k3 : NB.size x.2.2.2.2 ≤ N := by omega
    rw [natBitEncoding_size_eq_natSize] at k1 k2 k3
    refine ⟨?_, ?_, ?_⟩
    · have := Nat.lt_size_self x.2.1.2.toFields.2.1
      have : 2 ^ Nat.size x.2.1.2.toFields.2.1 ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) k1
      omega
    · have := Nat.lt_size_self x.2.2.1
      have : 2 ^ Nat.size x.2.2.1 ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) k2
      omega
    · have := Nat.lt_size_self x.2.2.2.2
      have : 2 ^ Nat.size x.2.2.2.2 ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) k3
      omega
  set Yb : ℕ → ℕ := fun n => (Wb + 100) * 2 ^ (2 * N + 8 * n + 8) with hYb
  have hfold : xs.foldl (fun s x => M.vElemP.run (s, x)) r = xs.foldl (vElem ops) r := by
    congr 1; funext s x; exact M.vElemP_run s x
  rw [vStepsFoldP, ← hfold]
  refine recordFoldP_run_of_inv M.vElemP emptyRecord (vStepsCap Wb) 2 r xs
    (fun n s => s.width ≤ r.width + 7 * n ∧ AllLe (Yb n) s.tokens) ⟨by omega, htok₀.mono ?_⟩ ?_ ?_
  · have : 2 ^ N ≤ 2 ^ (2 * N + 8 * 0 + 8) := Nat.pow_le_pow_right (by norm_num) (by omega)
    show 2 ^ N ≤ (Wb + 100) * 2 ^ (2 * N + 8 * 0 + 8)
    exact this.trans (Nat.le_mul_of_pos_left _ (by omega))
  · rintro n s x hn hx ⟨hw, ht⟩
    rw [M.vElemP_run]
    have hP : 16 ≤ 2 ^ (2 * N + 8 * n + 8) := by
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ (2 * N + 8 * n + 8) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hY4 : 4 ≤ Yb n := by simp only [hYb]; nlinarith
    have e1 : 2 ^ N ≤ 2 ^ (2 * N + 8 * n + 8) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have e2 : 2 * 2 ^ (s.width + 1) ≤ 2 ^ (2 * N + 8 * n + 8) := by
      rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have e3 : s.width < 2 ^ (2 * N + 8 * n + 8) := lt_of_lt_of_le (Nat.lt_two_pow_self) (by
      exact Nat.pow_le_pow_right (by norm_num) (by omega))
    have e4 : 2 ^ (2 * N + 8 * (n + 1) + 8) = 256 * 2 ^ (2 * N + 8 * n + 8) := by
      rw [show 2 * N + 8 * (n + 1) + 8 = 8 + (2 * N + 8 * n + 8) by ring, pow_add]; norm_num
    obtain ⟨hz1, hz2, hz3⟩ := hnum x hx
    unfold vElem
    split_ifs
    · obtain ⟨hw', ht'⟩ := cupFace_bounds hY4 s x.2.2.1 x.2.2.2.1 x.2.2.2.2 ht
      refine ⟨by omega, ht'.mono ?_⟩
      simp only [hYb, e4]
      nlinarith
    · obtain ⟨hw', ht'⟩ := rotItemFace_bounds ops hW hR hY4 s x.2.1.1 x.2.1.2 (Z := 2 ^ N)
        (fun y hy => by simp at hy; subst hy; exact hz1) ht
      refine ⟨by omega, ht'.mono ?_⟩
      simp only [hYb, e4]
      nlinarith
  · rintro n hn s ⟨hw, ht⟩
    have hY4 : 4 ≤ Yb n := by
      have : 16 ≤ 2 ^ (2 * N + 8 * n + 8) := by
        calc 16 = 2 ^ 4 := by norm_num
          _ ≤ 2 ^ (2 * N + 8 * n + 8) := Nat.pow_le_pow_right (by norm_num) (by omega)
      simp only [hYb]; nlinarith
    have hs := recordData_size_le_width s (Yb n) hY4 ht
    have hsz : Nat.size (Yb n) ≤ Nat.size (Wb + 100) + (2 * N + 8 * n + 8) := natSize_mul_pow_le _ _
    have hw2 : 8 * s.width + 16 ≤ 100 * (N + 1) := by omega
    have hs2 : Nat.size (Yb n) + 1 ≤ (Nat.size (Wb + 100) + 30) * (N + 1) := by
      have : Nat.size (Wb + 100) + (2 * N + 8 * n + 8) + 1 ≤ (Nat.size (Wb + 100) + 30) * (N + 1) := by nlinarith
      omega
    calc recordData.size s ≤ recordBitsK * (8 * s.width + 16) * (Nat.size (Yb n) + 1) := hs
      _ ≤ recordBitsK * (100 * (N + 1)) * ((Nat.size (Wb + 100) + 30) * (N + 1)) := by gcongr
      _ = recordBitsK * 100 * (Nat.size (Wb + 100) + 30) * (N + 1) ^ 2 := by ring
      _ ≤ vStepsCap Wb * (N + 1) ^ 2 := by unfold vStepsCap; gcongr; norm_num

end RotMachines

end SymPlGH.Paper.Section14Record
