module

public import SymPlGH.Even.Direct.IdWordProgram
public import SymPlGH.Complexity.Structured.FramedListZipDefault

/-!
# First occurrences by summaries as a program

Lemmas 14.36 and 14.37: the first occurrence of an identifier in an ordered collection of blocks is found from
its presence and its first and last indices stored at each word node, in time polynomial in the number of identifiers
and the size of the program. On the decorated program the word on every block is written by two cuts (`blockSlicesD`,
one threaded fold of `idSliceProgram`, `blockSlicesProgram`), and the summary of a node for an identifier is read off
the pass of labels at the label `(v, 0)` (`labsOf_toDeco`); the first block with a hit gives the first
occurrence (`firstOccD`, `firstOccProgram`). On the image of a word program over identifiers this is the first
occurrence (`firstOccD_toDeco`, with `firstOccSum_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Algorithm.Bands

open SymPlGH.Record.Direct SymPlGH.Record.Direct.CompileProg

/-! ## The blocks on the decorated program -/

/-- One block on the decorated program: its word written by two cuts, its address appended. -/
def sliceStepD (root : ℕ) (st : DecoProgram × List ℕ) (b : ℕ × ℕ × Bool) : DecoProgram × List ℕ :=
  ((idSliceD st.1 root b.1 b.2.1).1, st.2 ++ [(idSliceD st.1 root b.1 b.2.1).2])

/-- **The words on the blocks on the decorated program**, with their addresses. -/
def blockSlicesD (ps : DecoProgram) (root : ℕ) (blocks : List (ℕ × ℕ × Bool)) : DecoProgram × List ℕ :=
  blocks.foldl (sliceStepD root) (ps, [])

/-- Folding the decoded slice step agrees with decoding the folded slice step. -/
theorem foldl_sliceStepD (root : ℕ) : ∀ (blocks : List (ℕ × ℕ × Bool)) (st : WProg × List ℕ),
    blocks.foldl (sliceStepD root) (WProg.toDeco st.1, st.2) =
      (WProg.toDeco (blocks.foldl (sliceStep root) st).1, (blocks.foldl (sliceStep root) st).2)
  | [], _ => rfl
  | b :: bs, st => by
      rw [List.foldl_cons, List.foldl_cons, ← foldl_sliceStepD root bs]
      congr 1
      unfold sliceStepD sliceStep idSliceD
      rw [WProg.slice_toDeco]

/-- The decoded block slices are the decoded slices of the blocks. -/
theorem blockSlicesD_toDeco (wp : WProg) (root : ℕ) (blocks : List (ℕ × ℕ × Bool)) :
    blockSlicesD (WProg.toDeco wp) root blocks =
      (WProg.toDeco (blockSlices wp root blocks).1, (blockSlices wp root blocks).2) :=
  foldl_sliceStepD root blocks (wp, [])

/-- Folding the slice step adds one slice per block. -/
theorem length_foldl_sliceStepD (root : ℕ) : ∀ (blocks : List (ℕ × ℕ × Bool)) (st : DecoProgram × List ℕ),
    (blocks.foldl (sliceStepD root) st).2.length = st.2.length + blocks.length
  | [], _ => rfl
  | b :: bs, st => by
      rw [List.foldl_cons, length_foldl_sliceStepD root bs]
      simp [sliceStepD]
      omega

/-- There is one block slice per block. -/
theorem length_blockSlicesD (ps : DecoProgram) (root : ℕ) (blocks : List (ℕ × ℕ × Bool)) :
    (blockSlicesD ps root blocks).2.length = blocks.length := by
  unfold blockSlicesD
  rw [length_foldl_sliceStepD]
  simp

/-- **The pass of labels at `(v, 0)` reads the summary of an identifier** on a word program over identifiers. -/
theorem labsOf_toDeco (wp : WProg) (v a : ℕ) :
    (labsOf (v, 0) (WProg.toDeco wp)).getD a (0, 0, 0) = occSumm v (WProg.ids wp a) := by
  rw [labsOf_getD]
  have hw := WProg.word_toDeco wp a
  generalize DecoProgram.word (WProg.toDeco wp) a = w at hw
  generalize WProg.ids wp a = u at hw
  have hp : (fun t : DecoLetter => t.2.1 == ((v, 0) : ℕ × ℕ)) = (fun x : ℕ × ℕ => x == (v, 0)) ∘ fun t => t.2.1 := rfl
  have hq : ((fun x : ℕ × ℕ => x == (v, 0)) ∘ fun c : ℕ => (c, 0)) = fun c => c == v := by
    funext c
    simp
  have h2 : w.findIdx (fun t => t.2.1 == ((v, 0) : ℕ × ℕ)) = u.findIdx (fun c => c == v) := by
    rw [hp, ← List.findIdx_map, hw, List.findIdx_map, hq]
  have h3 : w.reverse.findIdx (fun t => t.2.1 == ((v, 0) : ℕ × ℕ)) = u.reverse.findIdx (fun c => c == v) := by
    rw [hp, ← List.findIdx_map, List.map_reverse, hw, ← List.map_reverse, List.findIdx_map, hq]
  have hl : w.length = u.length := by rw [← List.length_map (f := fun t : DecoLetter => t.2.1), hw, List.length_map]
  unfold labSumm occSumm
  rw [hl, h2, h3]

/-! ## The first occurrences -/

/-- **The first occurrences on the decorated program**: the words on the blocks written by cuts, and for every
identifier the pass of labels read at their nodes. -/
def firstOccD (ps : DecoProgram) (root d : ℕ) (blocks : List (ℕ × ℕ × Bool)) : List (Option ℕ) :=
  (List.range d).map fun i =>
    (blocks.zip (blockSlicesD ps root blocks).2).findSome? fun ba =>
      blockHit ba.1 ((labsOf (i + 1, 0) (blockSlicesD ps root blocks).1).getD ba.2 (0, 0, 0))

/-- **On a word program over identifiers they are the first occurrences by summaries.** -/
theorem firstOccD_toDeco (wp : WProg) (root d : ℕ) (blocks : List (ℕ × ℕ × Bool)) :
    firstOccD (WProg.toDeco wp) root d blocks = firstOccSum wp root d blocks := by
  unfold firstOccD firstOccSum
  rw [blockSlicesD_toDeco]
  simp only [labsOf_toDeco]

end SymPlGH.Algorithm.Bands

namespace SymPlGH.Record.Direct.CompileProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.Record.Direct.DecoProgram
open SymPlGH.Algorithm.Bands

/-! ## The blocks as a program -/

/-- **One block on the decorated program keeps the bounds** and writes at most `2 H + 2` nodes. -/
theorem foldl_sliceStepD_props (root : ℕ) {m : ℕ} (hr : natBitEncoding.size root ≤ m) :
    ∀ (blocks : List (ℕ × ℕ × Bool)) (st : DecoProgram × List ℕ) (H : ℕ), DepthLE st.1 H → FOK m st.1 →
      (∀ a ∈ st.2, natBitEncoding.size a ≤ m) →
      (∀ b ∈ blocks, natBitEncoding.size b.1 ≤ m ∧ natBitEncoding.size b.2.1 ≤ m) →
      st.1.length + blocks.length * (2 * H + 2) + 2 * H + 3 ≤ m →
      (blocks.foldl (sliceStepD root) st).1.length ≤ st.1.length + blocks.length * (2 * H + 2) ∧
        DepthLE (blocks.foldl (sliceStepD root) st).1 H ∧ FOK m (blocks.foldl (sliceStepD root) st).1 ∧
        (∀ a ∈ (blocks.foldl (sliceStepD root) st).2, natBitEncoding.size a ≤ m)
  | [], st, H, hH, hF, ha, _, _ => ⟨by simp, hH, hF, ha⟩
  | b :: bs, st, H, hH, hF, ha, hb, hm => by
      obtain ⟨hs, hl⟩ := hb b List.mem_cons_self
      simp only [List.length_cons] at hm
      have hY : (bs.length + 1) * (2 * H + 2) = bs.length * (2 * H + 2) + (2 * H + 2) := by ring
      obtain ⟨-, l1, d1, -, f1, s1⟩ := idSliceD_props st.1 root b.1 b.2.1 hH hF (by omega) hr hs hl
      have ha' : ∀ a ∈ (sliceStepD root st b).2, natBitEncoding.size a ≤ m := by
        intro a h
        simp only [sliceStepD, List.mem_append, List.mem_singleton] at h
        rcases h with h | rfl
        · exact ha a h
        · exact s1
      obtain ⟨g1, g2, g3, g4⟩ := foldl_sliceStepD_props root hr bs (sliceStepD root st b) H d1 f1 ha'
        (fun x hx => hb x (List.mem_cons_of_mem b hx)) (by simp only [sliceStepD]; omega)
      rw [List.foldl_cons]
      refine ⟨?_, g2, g3, g4⟩
      simp only [List.length_cons, sliceStepD] at g1 ⊢
      omega

/-- The bit encoding of the block slice state. -/
abbrev bSB : BitEncoding ((DecoProgram × List ℕ) × ℕ) := prodBitEncoding (prodBitEncoding decoProgramBits LNB) NB

/-- The step of the blocks, the root carried. -/
def sliceStepS (x : ((DecoProgram × List ℕ) × ℕ) × (ℕ × ℕ × Bool)) : (DecoProgram × List ℕ) × ℕ :=
  (sliceStepD x.1.2 x.1.1 x.2, x.1.2)

/-- One block, as a program. -/
def blockClient0 : Program (((DecoProgram × List ℕ) × ℕ) × (ℕ × ℕ × Bool)) ((DecoProgram × List ℕ) × ℕ)
    (prodBitEncoding bSB SlB) bSB :=
  let I := prodBitEncoding bSB SlB
  let ps : Program _ DecoProgram I decoProgramBits :=
    (projectFirst _ LNB).comp ((projectFirst _ NB).comp (projectFirst _ _))
  let addrs : Program _ (List ℕ) I LNB :=
    (projectSecond decoProgramBits LNB).comp ((projectFirst _ NB).comp (projectFirst _ _))
  let root : Program _ ℕ I NB := (projectSecond _ NB).comp (projectFirst _ _)
  let b : Program _ (ℕ × ℕ × Bool) I SlB := projectSecond _ _
  let s : Program _ ℕ I NB := (projectFirst NB _).comp b
  let l : Program _ ℕ I NB := (projectFirst NB BB).comp ((projectSecond NB _).comp b)
  let q : Program _ (DecoProgram × ℕ) I pNB := idSliceProgram.comp (ps.fanout (root.fanout (s.fanout l)))
  (((projectFirst _ NB).comp q).fanout ((appendFramedList NB).comp (addrs.fanout
    ((singletonFramedList NB).comp ((projectSecond _ NB).comp q))))).fanout root

/-- Running the program `blockClient0` on `x` returns `sliceStepS x`. -/
theorem blockClient0_run (x : ((DecoProgram × List ℕ) × ℕ) × (ℕ × ℕ × Bool)) : blockClient0.run x = sliceStepS x := by
  obtain ⟨⟨⟨ps, addrs⟩, root⟩, b⟩ := x
  simp only [blockClient0, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    idSliceProgram_run, appendFramedList_run, singletonFramedList_run]
  rfl

/-- **One block**, its run the step. -/
def blockClient : Program (((DecoProgram × List ℕ) × ℕ) × (ℕ × ℕ × Bool)) ((DecoProgram × List ℕ) × ℕ)
    (prodBitEncoding bSB SlB) bSB :=
  blockClient0.transport sliceStepS blockClient0_run

/-- Folding the slice step program is folding the slice step. -/
theorem foldl_sliceStepS (root : ℕ) : ∀ (blocks : List (ℕ × ℕ × Bool)) (st : DecoProgram × List ℕ),
    blocks.foldl (fun s e => sliceStepS (s, e)) (st, root) = (blocks.foldl (sliceStepD root) st, root)
  | [], _ => rfl
  | b :: bs, st => by
      rw [List.foldl_cons, List.foldl_cons, ← foldl_sliceStepS root bs]
      rfl

/-- The bit size of the block slice state is the sum of the sizes of its components with framing
bits. -/
theorem bSB_size (st : (DecoProgram × List ℕ) × ℕ) :
    bSB.size st = 2 * (2 * decoProgramBits.size st.1.1 + 1 + LNB.size st.1.2) + 1 + natBitEncoding.size st.2 := by
  simp only [prodBitEncoding_size]

/-- A quadratic bound used for the block slices. -/
theorem blocks_poly1 (n : ℕ) : n + n * (2 * n + 2) + 2 * n + 3 ≤ 20 * (n + 1) ^ 2 := by nlinarith

/-- A quadratic bound used for the block slices. -/
theorem blocks_poly2 (m : ℕ) :
    2 * (2 * (2 * (m * (6 * m + 13) + 1)) + 1 + 2 * (m * (m + 1) + 1)) + 1 + m ≤ 60 * (m + 1) ^ 2 := by nlinarith

/-- The intermediate states of the block slice fold are bounded by a monomial in the input size. -/
theorem blocks_prefixBound :
    TM2ThreadedListFold.IntermediateStateSizeBound bSB SlB sliceStepS (monomialMajorant 110000 4) := by
  intro st entries consumed remaining hsplit
  have hin : (TM2ThreadedListFold.inputEncoding bSB SlB).size (st, entries) =
      2 * bSB.size st + 1 + (listBitEncoding SlB).size entries := prodBitEncoding_size _ _ _
  generalize (TM2ThreadedListFold.inputEncoding bSB SlB).size (st, entries) = n at hin ⊢
  obtain ⟨⟨ps, addrs⟩, root⟩ := st
  have run : TM2ThreadedListFold.stateAfter sliceStepS ((ps, addrs), root) consumed =
      (consumed.foldl (sliceStepD root) (ps, addrs), root) := foldl_sliceStepS root consumed (ps, addrs)
  rw [run]
  have hst := bSB_size ((ps, addrs), root)
  simp only at hst
  obtain ⟨m, hmdef⟩ : ∃ m, m = 20 * (n + 1) ^ 2 := ⟨_, rfl⟩
  have hsq : n + 1 ≤ (n + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
  have hnm : n ≤ m := by omega
  have hL0 : ps.length ≤ n := by have := decoLength_le_size ps; omega
  have hA0 : addrs.length ≤ n := by
    have : addrs.length ≤ LNB.size addrs := length_le_listBitEncodingSize NB addrs
    omega
  have hc : consumed.length ≤ n := by
    have := length_le_listBitEncodingSize SlB entries
    have : consumed.length ≤ entries.length := by rw [hsplit]; simp
    omega
  have hF : FOK m ps := fOK_mono (fOK_of_size ps) (by omega)
  have ha : ∀ a ∈ addrs, natBitEncoding.size a ≤ m := by
    intro a h
    have : natBitEncoding.size a ≤ LNB.size addrs := elementSize_le_listBitEncodingSize NB h
    omega
  have hE : ∀ b ∈ consumed, natBitEncoding.size b.1 ≤ m ∧ natBitEncoding.size b.2.1 ≤ m := by
    intro b hb
    have hb' : b ∈ entries := by rw [hsplit]; exact List.mem_append_left _ hb
    have h1 : SlB.size b ≤ (listBitEncoding SlB).size entries := elementSize_le_listBitEncodingSize SlB hb'
    have e3 : SlB.size b = 2 * natBitEncoding.size b.1 + 1 + (2 * natBitEncoding.size b.2.1 + 1 +
        boolBitEncoding.size b.2.2) := by simp only [prodBitEncoding_size, NB]
    omega
  have hmul : consumed.length * (2 * ps.length + 2) ≤ n * (2 * n + 2) := Nat.mul_le_mul hc (by omega)
  have hp1 := blocks_poly1 n
  obtain ⟨g1, -, g3, g4⟩ := foldl_sliceStepD_props root (m := m) (by omega) consumed (ps, addrs) ps.length
    (depthLE_length _) hF ha hE (by simp only; omega)
  have hlen := length_foldl_sliceStepD root consumed (ps, addrs)
  simp only at g1 hlen
  generalize consumed.foldl (sliceStepD root) (ps, addrs) = fin at g1 g3 g4 hlen ⊢
  have hLf : fin.1.length ≤ m := by omega
  have hAf : fin.2.length ≤ m := by omega
  have p1 := decoProgram_size_le g3
  have p2 : LNB.size fin.2 ≤ 2 * (fin.2.length * (m + 1) + 1) := listBitEncoding_size_le _ _ _ g4
  have hfin := bSB_size (fin, root)
  simp only at hfin
  have q1 : fin.1.length * (6 * m + 13) ≤ m * (6 * m + 13) := Nat.mul_le_mul hLf (le_refl _)
  have q2 : fin.2.length * (m + 1) ≤ m * (m + 1) := Nat.mul_le_mul hAf (le_refl _)
  have q4 : m + 1 ≤ 41 * (n + 1) ^ 2 := by
    have : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    omega
  have q5 : 60 * (m + 1) ^ 2 ≤ 110000 * (n + 1) ^ 4 := by
    have := Nat.pow_le_pow_left q4 2
    have e : (41 * (n + 1) ^ 2) ^ 2 = 1681 * (n + 1) ^ 4 := by ring
    omega
  have q6 := blocks_poly2 m
  rw [monomialMajorant_eval]
  omega

/-- **The words on the blocks**, input `(((ps, addresses), root), blocks)`. -/
def blockSlicesProgram : Program (((DecoProgram × List ℕ) × ℕ) × List (ℕ × ℕ × Bool)) (DecoProgram × List ℕ)
    (prodBitEncoding bSB (listBitEncoding SlB)) (prodBitEncoding decoProgramBits LNB) :=
  (projectFirst _ NB).comp (threadedListFold bSB SlB blockClient 110000 4 blocks_prefixBound)

/-- Running the program `blockSlicesProgram` on `(((ps, []), root), blocks)` returns `blockSlicesD
ps root blocks`. -/
theorem blockSlicesProgram_run (ps : DecoProgram) (root : ℕ) (blocks : List (ℕ × ℕ × Bool)) :
    blockSlicesProgram.run (((ps, []), root), blocks) = blockSlicesD ps root blocks := by
  simp only [blockSlicesProgram, Program.comp_run, projectFirst_run]
  exact congrArg Prod.fst (foldl_sliceStepS root blocks (ps, []))

/-! ## The search of one identifier -/

/-- `(b, t) ↦ blockHit b t`. -/
def blockHitProgram : Program ((ℕ × ℕ × Bool) × (ℕ × ℕ × ℕ)) (Option ℕ) (prodBitEncoding SlB CodeB)
    (optionBitEncoding NB) :=
  let I := prodBitEncoding SlB CodeB
  let s : Program _ ℕ I NB := (projectFirst NB _).comp (projectFirst _ _)
  let fwd : Program _ Bool I BB := (projectSecond NB BB).comp ((projectSecond NB _).comp (projectFirst _ _))
  let len : Program _ ℕ I NB := (projectFirst NB _).comp (projectSecond _ _)
  let f : Program _ ℕ I NB := (projectFirst NB NB).comp ((projectSecond NB _).comp (projectSecond _ _))
  let r : Program _ ℕ I NB := (projectSecond NB NB).comp ((projectSecond NB _).comp (projectSecond _ _))
  let none' : Program _ (Option ℕ) I (optionBitEncoding NB) := constant I _ none
  let hitF : Program _ (Option ℕ) I (optionBitEncoding NB) :=
    ifProgram (ltP f len) ((optionSome NB).comp (add.comp (s.fanout f))) none'
  let back : Program _ ℕ I NB := subtract.comp ((subtract.comp (len.fanout (constant I NB 1))).fanout r)
  let hitB : Program _ (Option ℕ) I (optionBitEncoding NB) :=
    ifProgram (ltP r len) ((optionSome NB).comp (add.comp (s.fanout back))) none'
  ifProgram fwd hitF hitB

/-- Running the program `blockHitProgram` on `(b, t)` returns `blockHit b t`. -/
theorem blockHitProgram_run (b : ℕ × ℕ × Bool) (t : ℕ × ℕ × ℕ) : blockHitProgram.run (b, t) = blockHit b t := by
  obtain ⟨s, l, fwd⟩ := b
  obtain ⟨len, f, r⟩ := t
  simp only [blockHitProgram, ifProgram_run, ltP, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, lessThan_run, optionSome_run, add_run, subtract_run, constant_run]
  unfold blockHit
  cases fwd <;> simp

/-- `l ↦ l.head?`. -/
def headProgram {α : Type} (enc : BitEncoding α) (default : α) :
    Program (List α) (Option α) (listBitEncoding enc) (optionBitEncoding enc) :=
  let I := listBitEncoding enc
  ifProgram (eqP (lengthFramedList enc) (constant I NB 0)) (constant I (optionBitEncoding enc) none)
    ((optionSome enc).comp ((selectFramedListGetD enc default).comp ((constant I NB 0).fanout (Program.identity I))))

/-- Running the program `headProgram enc default` on `l` returns `l.head?`. -/
theorem headProgram_run {α : Type} (enc : BitEncoding α) (default : α) (l : List α) :
    (headProgram enc default).run l = l.head? := by
  simp only [headProgram, ifProgram_run, eqP, Program.comp_run, Program.fanout_run, lengthFramedList_run, constant_run,
    Program.identity_run, selectFramedListGetD_run, optionSome_run, equal_run]
  cases l <;> simp

/-- The input of the search of one identifier: the identifier, the program with the addresses of the words on the
blocks, and the blocks. -/
abbrev searchInB : BitEncoding (ℕ × ((DecoProgram × List ℕ) × List (ℕ × ℕ × Bool))) :=
  prodBitEncoding NB (prodBitEncoding (prodBitEncoding decoProgramBits LNB) (listBitEncoding SlB))

/-- `(((b, a), labs)) ↦ blockHit b (labs.getD a (0, 0, 0))`. -/
def hitOneProgram : Program (((ℕ × ℕ × Bool) × ℕ) × List (ℕ × ℕ × ℕ)) (Option ℕ)
    (prodBitEncoding (prodBitEncoding SlB NB) labsB) (optionBitEncoding NB) :=
  let I := prodBitEncoding (prodBitEncoding SlB NB) labsB
  let b : Program _ (ℕ × ℕ × Bool) I SlB := (projectFirst SlB NB).comp (projectFirst _ _)
  let a : Program _ ℕ I NB := (projectSecond SlB NB).comp (projectFirst _ _)
  let labs : Program _ (List (ℕ × ℕ × ℕ)) I labsB := projectSecond _ _
  blockHitProgram.comp (b.fanout ((selectFramedListGetD CodeB (0, 0, 0)).comp (a.fanout labs)))

/-- Running the program `hitOneProgram` on `((b, a), labs)` returns `blockHit b (labs.getD a (0, 0,
0))`. -/
theorem hitOneProgram_run (b : ℕ × ℕ × Bool) (a : ℕ) (labs : List (ℕ × ℕ × ℕ)) :
    hitOneProgram.run ((b, a), labs) = blockHit b (labs.getD a (0, 0, 0)) := by
  simp only [hitOneProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    selectFramedListGetD_run, blockHitProgram_run, List.getD_eq_getElem?_getD]

/-- **The first occurrence of one identifier**, input `(v, ((ps, addresses), blocks))`. -/
def searchOneProgram : Program (ℕ × ((DecoProgram × List ℕ) × List (ℕ × ℕ × Bool))) (Option ℕ) searchInB
    (optionBitEncoding NB) :=
  let I := searchInB
  let v : Program _ ℕ I NB := projectFirst _ _
  let ps : Program _ DecoProgram I decoProgramBits :=
    (projectFirst _ LNB).comp ((projectFirst _ _).comp (projectSecond _ _))
  let addrs : Program _ (List ℕ) I LNB := (projectSecond decoProgramBits LNB).comp ((projectFirst _ _).comp
    (projectSecond _ _))
  let blocks : Program _ (List (ℕ × ℕ × Bool)) I (listBitEncoding SlB) := (projectSecond _ _).comp (projectSecond _ _)
  let labs : Program _ (List (ℕ × ℕ × ℕ)) I labsB := labsProgram.comp ((v.fanout (constant I NB 0)).fanout ps)
  let pairs : Program _ (List ((ℕ × ℕ × Bool) × ℕ)) I (listBitEncoding (prodBitEncoding SlB NB)) :=
    (zipFramedListsWithDefault SlB NB 0).comp (blocks.fanout addrs)
  let hits : Program _ (List (Option ℕ)) I (listBitEncoding (optionBitEncoding NB)) :=
    (mapFramedList hitOneProgram).comp ((attachRetainedToFramedList (prodBitEncoding SlB NB) labsB).comp
      (pairs.fanout labs))
  (headProgram NB 0).comp ((compactOptionFramedList NB 0).comp hits)

/-- Running the search program returns the first hit among the blocks. -/
theorem searchOneProgram_run (v : ℕ) (q : DecoProgram × List ℕ) (blocks : List (ℕ × ℕ × Bool))
    (h : blocks.length = q.2.length) :
    searchOneProgram.run (v, (q, blocks)) =
      (blocks.zip q.2).findSome? fun ba => blockHit ba.1 ((labsOf (v, 0) q.1).getD ba.2 (0, 0, 0)) := by
  obtain ⟨ps, addrs⟩ := q
  simp only [searchOneProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    constant_run, labsProgram_run, attachRetainedToFramedList_run, mapFramedList_run, compactOptionFramedList_run,
    headProgram_run]
  rw [zipFramedListsWithDefault_eq_zip_of_length_eq _ _ _ _ _ h, List.map_map, ← List.head?_filterMap,
    List.filterMap_map]
  congr 2
  funext ba
  obtain ⟨b, a⟩ := ba
  exact hitOneProgram_run b a _

/-! ## The first occurrences -/

/-- The input of the first occurrences: the program and the root, the blocks and the unary count of identifiers. -/
abbrev firstOccInB : BitEncoding ((DecoProgram × ℕ) × (List (ℕ × ℕ × Bool) × List Unit)) :=
  prodBitEncoding pNB (prodBitEncoding (listBitEncoding SlB) UnitsB)

/-- **The first occurrences of the identifiers `1, …, d`**, input `((ps, root), (blocks, D))` with `d = |D|`. -/
def firstOccProgram : Program ((DecoProgram × ℕ) × (List (ℕ × ℕ × Bool) × List Unit)) (List (Option ℕ))
    firstOccInB (listBitEncoding (optionBitEncoding NB)) :=
  let I := firstOccInB
  let ps : Program _ DecoProgram I decoProgramBits := (projectFirst _ NB).comp (projectFirst _ _)
  let root : Program _ ℕ I NB := (projectSecond decoProgramBits NB).comp (projectFirst _ _)
  let blocks : Program _ (List (ℕ × ℕ × Bool)) I (listBitEncoding SlB) := (projectFirst _ _).comp (projectSecond _ _)
  let D : Program _ (List Unit) I UnitsB := (projectSecond _ _).comp (projectSecond _ _)
  let e : Program _ (DecoProgram × List ℕ) I (prodBitEncoding decoProgramBits LNB) :=
    blockSlicesProgram.comp (((ps.fanout (constant I LNB [])).fanout root).fanout blocks)
  let vs : Program _ (List ℕ) I LNB :=
    (mapFramedList (add.comp ((projectFirst NB unitBitEncoding).fanout
      (constant (prodBitEncoding NB unitBitEncoding) NB 1)))).comp ((enumerateFramedList unitBitEncoding).comp D)
  (mapFramedList searchOneProgram).comp ((attachRetainedToFramedList NB _).comp (vs.fanout (e.fanout blocks)))

/-- Running the program `firstOccProgram` on `((ps, root), (blocks, D))` returns `firstOccD ps root
D.length blocks`. -/
theorem firstOccProgram_run (ps : DecoProgram) (root : ℕ) (blocks : List (ℕ × ℕ × Bool)) (D : List Unit) :
    firstOccProgram.run ((ps, root), (blocks, D)) = firstOccD ps root D.length blocks := by
  simp only [firstOccProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    constant_run, blockSlicesProgram_run, enumerateFramedList_run, mapFramedList_run,
    attachRetainedToFramedList_run]
  have hl := length_blockSlicesD ps root blocks
  have hvs : (D.mapIdx fun i e => (i, e)).map (add.comp ((projectFirst NB unitBitEncoding).fanout
      (constant (prodBitEncoding NB unitBitEncoding) NB 1))).run = (List.range D.length).map (· + 1) := by
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp [add_run, projectFirst_run, constant_run]
  rw [hvs, List.map_map, List.map_map]
  unfold firstOccD
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply]
  exact searchOneProgram_run (i + 1) _ blocks hl.symm

/-- **On a word program over identifiers the program computes the first occurrences.** -/
theorem firstOccProgram_run_toDeco (wp : WProg) {root : ℕ} (hroot : root < wp.length) (blocks : List (ℕ × ℕ × Bool))
    (D : List Unit) :
    firstOccProgram.run ((WProg.toDeco wp, root), (blocks, D)) = firstOcc wp root D.length blocks := by
  rw [firstOccProgram_run, firstOccD_toDeco, firstOccSum_eq wp hroot]

end SymPlGH.Record.Direct.CompileProg
