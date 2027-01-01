module

public import SymPlGH.Paper.Section14RecordProgramRecordFold
public import SymPlGH.Paper.Section14RecordProgramOpsNormGood

/-!
# The rotation of a content by a list of items by a machine (proof of Lemma 14.23)

One rotation by an item (`Record.rotItemFace`) is a machine on the record and the item (`rotItemStepP`); the
rotation by a list of items (`Record.rotItems`) is its fold (`rotItemsP`). Each step adds at most seven to the width
and writes numbers below the bounds of the kit and the length of a string of the program, at most `2` to the power
of the width; so the records along the way have polynomially many bits, and the machine is the rotation on every
record and list of items (`rotItemsP_run`), when the wires and scalars of the rotations of the kit are bounded.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run lengthProgram lengthProgram_run mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run
  wordLens word_length)
open SymPlGH.Evaluation.Odd.Record.EvenProg (appP appP_run singleProgram singleProgram_run notP notP_run)

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- An item with the index of a face. -/
abbrev faceItemBits : BitEncoding (ℕ × Item) := prodBitEncoding NB itemBits

/-- A letter node of the program. -/
def wireNodeP {J : Type} {eJ : BitEncoding J} (a : Program J ℕ eJ NB) (o : Program J Bool eJ BB) :
    Program J (WordNode ℕ ℕ) eJ wordNodeBits :=
  castP wordNodeBits ((ifProgram o (natProgram 2) (natProgram 1)).fanout (a.fanout (natProgram 0))) (fun j => .letter (a.run j) (o.run j))
    fun j => by
      simp only [Program.fanout_run, ifProgram_run, natProgram_run]
      cases o.run j <;> rfl

@[simp] theorem wireNodeP_run {J : Type} {eJ : BitEncoding J} (a : Program J ℕ eJ NB) (o : Program J Bool eJ BB)
    (j : J) : (wireNodeP a o).run j = .letter (a.run j) (o.run j) := rfl

namespace RotMachines

variable {ops : KitFormOps K Kt letters bank Gen} (M : RotMachines ops)

/-- **One rotation of the content of a face by an item**, by a machine. -/
def rotItemStepP : Program (Record × (ℕ × Item)) Record (prodBitEncoding recordData faceItemBits) recordData :=
  let r : Program (Record × (ℕ × Item)) Record _ recordData := projectFirst recordData _
  let fi : Program (Record × (ℕ × Item)) ℕ _ NB := (projectFirst NB itemBits).comp (projectSecond recordData _)
  let f := itemFieldsP ((projectSecond NB itemBits).comp (projectSecond recordData faceItemBits))
  let tag : Program (Record × (ℕ × Item)) Bool _ BB := (projectFirst BB _).comp f
  let n : Program (Record × (ℕ × Item)) ℕ _ NB := (projectFirst NB BB).comp ((projectSecond BB _).comp f)
  let o : Program (Record × (ℕ × Item)) Bool _ BB := (projectSecond NB BB).comp ((projectSecond BB _).comp f)
  ifProgram tag
    (M.rotFaceP (recordP (graphP r) (vertexTreesP r) (stretchesP r) (facesP r)
      (appP (programP r) (singleProgram (wireNodeP n (notP o)))) (exprsP r) (formsP r) (qP r)) fi (lengthProgram (programP r))
      (natProgram 1))
    (M.rotNodeFaceP r fi n o)

theorem rotItemStepP_run (r : Record) (fi : ℕ) (it : Item) :
    (M.rotItemStepP).run (r, (fi, it)) = r.rotItemFace ops fi it := by
  cases it with
  | node p o =>
      simp only [rotItemStepP, ifProgram_run, Program.comp_run, Function.comp_apply, itemFieldsP_run, projectFirst_run,
        projectSecond_run, Item.toFields, Bool.false_eq_true, if_false, rotNodeFaceP_run]
  | wire a =>
      simp only [rotItemStepP, ifProgram_run, Program.comp_run, Function.comp_apply, itemFieldsP_run, projectFirst_run,
        projectSecond_run, Item.toFields, if_true, rotFaceP_run, recordP_run, graphP_run, vertexTreesP_run,
        stretchesP_run, facesP_run, appP_run, programP_run, singleProgram_run, wireNodeP_run, notP_run, exprsP_run,
        formsP_run, qProgram_run, lengthProgram_run, natProgram_run, Record.rotItemFace, Record.pushWord]

end RotMachines

/-! ## The bounds along the rotations -/

theorem word_length_le_pow (ws : WordProgram) (p : ℕ) : (ws.word p).length ≤ 2 ^ ws.length := by
  rw [word_length]; exact wordLens_le ws p

theorem program_length_le_width (r : Record) : r.program.length ≤ r.width := by
  unfold Record.width Record.programNodes; omega

/-- **One rotation by an item**: at most seven more of width, and numbers below the bounds of the kit, the numbers of
the item and `2` to the power of the width. -/
theorem rotItemFace_bounds (ops : KitFormOps K Kt letters bank Gen) {Wb : ℕ} (hW : ∀ s Q b, ops.rotWire s Q b ≤ Wb)
    (hR : ∀ R L Q, ops.rotConst R L Q ≤ Wb) {Y Z : ℕ} (hY : 4 ≤ Y) (r : Record) (fi : ℕ) (it : Item)
    (hit : ∀ y ∈ [it.toFields.2.1], y ≤ Z) (h : AllLe Y r.tokens) :
    (r.rotItemFace ops fi it).width ≤ r.width + 7 ∧
      AllLe (Y + 2 * Z + 2 * 2 ^ (r.width + 1) + r.width + Wb + 50) (r.rotItemFace ops fi it).tokens := by
  have hZ : it.toFields.2.1 ≤ Z := hit _ (by simp)
  have hpw := program_length_le_width r
  have hpow : 2 ^ r.width ≤ 2 ^ (r.width + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpp : 2 ^ r.program.length ≤ 2 ^ r.width := Nat.pow_le_pow_right (by norm_num) hpw
  cases it with
  | node p o =>
      simp only [Item.toFields] at hZ
      cases o
      · simp only [Record.rotItemFace]
        have hw1 := pushWord_width r (.dual p)
        have hpw' := program_length_le_width (r.pushWord (.dual p))
        have hw2 := rotFace_width ops (r.pushWord (.dual p)) fi r.program.length (r.program.word p).length
        refine ⟨by omega, ?_⟩
        have h1 := pushWord_allLe (Z := Z + 3) hY r (.dual p) (by intro y hy; simp [wordNodeCode, wordNodeFields, pairCode, natCode] at hy; omega) h
        have h2 := rotFace_allLe ops hW hR (by omega) _ fi r.program.length (r.program.word p).length h1
        have hk := word_length_le_pow r.program p
        exact h2.mono (by omega)
      · simp only [Record.rotItemFace]
        have hw2 := rotFace_width ops r fi p (r.program.word p).length
        refine ⟨by omega, ?_⟩
        have h2 := rotFace_allLe ops hW hR hY r fi p (r.program.word p).length h
        have hk := word_length_le_pow r.program p
        exact h2.mono (by omega)
  | wire a =>
      simp only [Item.toFields] at hZ
      simp only [Record.rotItemFace]
      have hw1 := pushWord_width r (.letter a.1 (!a.2))
      have hw2 := rotFace_width ops (r.pushWord (.letter a.1 (!a.2))) fi r.program.length 1
      refine ⟨by omega, ?_⟩
      have h1 := pushWord_allLe (Z := Z + 2) hY r (.letter a.1 (!a.2))
        (by intro y hy; simp [wordNodeCode, wordNodeFields, pairCode, natCode] at hy
            have : (!a.2).toNat ≤ 1 := Bool.toNat_le _
            omega) h
      have h2 := rotFace_allLe ops hW hR (by omega) _ fi r.program.length 1 h1
      exact h2.mono (by omega)

/-! ## The machine -/

/-- A record with nothing (written on overflow). -/
def emptyRecord : Record := ⟨⟨0, [], [], [], [], []⟩, [], [], [], [], [], [], 0⟩

/-- The cap of the rotations by items, for wires and scalars of the kit at most `Wb`. -/
def rotItemsCap (Wb : ℕ) : ℕ := recordBitsK * 200 * (Nat.size (Wb + 100) + 30)

theorem rotItems_eq_foldl (ops : KitFormOps K Kt letters bank Gen) (fi : ℕ) :
    ∀ (its : List Item) (r : Record),
      Record.rotItems ops fi its r = (its.map fun it => (fi, it)).foldl (fun s x => s.rotItemFace ops x.1 x.2) r
  | [], _ => rfl
  | it :: its, r => by rw [Record.rotItems, rotItems_eq_foldl ops fi its]; rfl

namespace RotMachines

variable {ops : KitFormOps K Kt letters bank Gen} (M : RotMachines ops)

/-- **The rotation of the content of a face by a list of items**, by a machine. -/
def rotItemsP (Wb : ℕ) : Program (Record × (ℕ × List Item)) Record
    (prodBitEncoding recordData (prodBitEncoding NB (listBitEncoding itemBits))) recordData :=
  (recordFoldP M.rotItemStepP emptyRecord (rotItemsCap Wb) 2).comp
    ((projectFirst recordData _).fanout (mapWithProgram ((projectSecond NB _).comp (projectSecond recordData _))
      ((inProgram ((projectFirst NB _).comp (projectSecond recordData _))).fanout (entProgram itemBits))))

theorem natSize_mul_pow_le (a m : ℕ) : Nat.size (a * 2 ^ m) ≤ Nat.size a + m := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self a) (by positivity)

/-- **The machine computes the rotation by a list of items** on every record and list, when the wires and scalars of
the rotations of the kit are at most `Wb`. -/
theorem rotItemsP_run {Wb : ℕ} (hW : ∀ s Q b, ops.rotWire s Q b ≤ Wb) (hR : ∀ R L Q, ops.rotConst R L Q ≤ Wb)
    (r : Record) (fi : ℕ) (its : List Item) :
    (M.rotItemsP Wb).run (r, (fi, its)) = Record.rotItems ops fi its r := by
  rw [rotItems_eq_foldl]
  simp only [rotItemsP, Program.comp_run, Function.comp_apply, Program.fanout_run, projectFirst_run, mapWithProgram_run,
    projectSecond_run, inProgram_run, entProgram_run]
  set xs := its.map fun it => (fi, it) with hxs
  set N := (recListBits faceItemBits).size (r, xs) with hN
  have hW₀ : r.width ≤ N + 1 := by
    have := width_le_size r
    have : recordData.size r ≤ N := by simp only [hN, recListBits, prodBitEncoding_size]; omega
    omega
  have hlen : xs.length ≤ N := by
    have := length_le_listBitEncodingSize faceItemBits xs
    simp only [hN, recListBits, prodBitEncoding_size]; omega
  have htok₀ : AllLe (2 ^ N) r.tokens := fun y hy => by
    have := token_lt_two_pow_size r y hy
    have : recordData.size r ≤ N := by simp only [hN, recListBits, prodBitEncoding_size]; omega
    have : 2 ^ recordData.size r ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) this
    omega
  have hitem : ∀ x ∈ xs, x.2.toFields.2.1 ≤ 2 ^ N := by
    intro x hx
    have h1 := elementSize_le_listBitEncodingSize faceItemBits hx
    have h2 : (listBitEncoding faceItemBits).size xs ≤ N := by
      simp only [hN, recListBits, prodBitEncoding_size]; omega
    have h3 : NB.size x.2.toFields.2.1 ≤ faceItemBits.size x := by
      simp only [faceItemBits, prodBitEncoding_size, itemBits, injBits_size, itemFieldsBits]
      omega
    rw [natBitEncoding_size_eq_natSize] at h3
    have := Nat.lt_size_self x.2.toFields.2.1
    have : 2 ^ Nat.size x.2.toFields.2.1 ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  set Yb : ℕ → ℕ := fun n => (Wb + 100) * 2 ^ (2 * N + 8 * n + 8) with hYb
  have hfold : xs.foldl (fun s x => M.rotItemStepP.run (s, x)) r = xs.foldl (fun s x => s.rotItemFace ops x.1 x.2) r := by
    congr 1; funext s x; exact rotItemStepP_run M s x.1 x.2
  rw [← hfold]
  refine recordFoldP_run_of_inv M.rotItemStepP emptyRecord (rotItemsCap Wb) 2 r xs
    (fun n s => s.width ≤ r.width + 7 * n ∧ AllLe (Yb n) s.tokens) ⟨by omega, htok₀.mono ?_⟩ ?_ ?_
  · have : 2 ^ N ≤ 2 ^ (2 * N + 8 * 0 + 8) := Nat.pow_le_pow_right (by norm_num) (by omega)
    show 2 ^ N ≤ (Wb + 100) * 2 ^ (2 * N + 8 * 0 + 8)
    exact this.trans (Nat.le_mul_of_pos_left _ (by omega))
  · rintro n s ⟨fi', it⟩ hn hx ⟨hw, ht⟩
    rw [rotItemStepP_run]
    have hP : 16 ≤ 2 ^ (2 * N + 8 * n + 8) := by
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ (2 * N + 8 * n + 8) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hY4 : 4 ≤ Yb n := by simp only [hYb]; nlinarith
    obtain ⟨hw', ht'⟩ := rotItemFace_bounds ops hW hR hY4 s fi' it (Z := 2 ^ N)
      (fun y hy => by simp at hy; subst hy; exact hitem _ hx) ht
    refine ⟨by omega, ht'.mono ?_⟩
    have e1 : 2 ^ N ≤ 2 ^ (2 * N + 8 * n + 8) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have e2 : 2 * 2 ^ (s.width + 1) ≤ 2 ^ (2 * N + 8 * n + 8) := by
      rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have e3 : s.width < 2 ^ (2 * N + 8 * n + 8) := lt_of_lt_of_le (Nat.lt_two_pow_self) (by
      exact Nat.pow_le_pow_right (by norm_num) (by omega))
    have e4 : 2 ^ (2 * N + 8 * (n + 1) + 8) = 256 * 2 ^ (2 * N + 8 * n + 8) := by
      rw [show 2 * N + 8 * (n + 1) + 8 = 8 + (2 * N + 8 * n + 8) by ring, pow_add]; norm_num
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
      _ ≤ rotItemsCap Wb * (N + 1) ^ 2 := by unfold rotItemsCap; gcongr; norm_num

end RotMachines

end SymPlGH.Paper.Section14Record
