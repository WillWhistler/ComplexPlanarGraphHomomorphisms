module

public import SymPlGH.Paper.Section14RecordPlusDecoRunChainBounds

@[expose] public section

attribute [local simp] Function.swap

/-!
# The descending table of the ribbons as a program (Section 14.10, 'Runs and ribbons')

The chains of the flattened nodes are computed from the later nodes to the earlier ones by one fold that stores the
chain of every node already read; no parent call is inlined. The entry of a node `X` holds
its direct roots, its child slots with their places and lengths, and the context of the step test; the step splices
the pieces of `X` (`bodyC`): the roots, and the slots in parents whose chain is stored, with the ends of the parent
seen through the slot. The numbers of these ends are kept below a bound of the entry (`clampC`), which never cuts an
actual end (`chainOfF_bound`), so the stored chains grow by at most a multiple of the entry and the fold is a program.

* `bodyC_spec`: with the chains of the later nodes stored, the step gives the chain of `X` (`Record.chainOfF`).
* `chainTableP`, `chainTableP_run`: the table of the chains of all flattened nodes.
* `chainOfFP`, `chainEndsP`, `chainPiecesP`, `pieceEndsP` with their runs (`Record.chainOfF`, `Record.chainEnds`,
  `Record.chainPieces`, `Record.pieceEnds`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity
  SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct.CompileProg (TB PB ifProgram ifProgram_run andP andP_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run natProgram natProgram_run lengthProgram
  lengthProgram_run takeP takeP_run dropP dropP_run revProgram revProgram_run idxsProgram idxsProgram_run natMulProgram natMulProgram_run wordLens word_length)
open SymPlGH.Evaluation.Odd.Record.EvenProg (appP appP_run singleProgram singleProgram_run getDP getDP_run isNatProgram isNatProgram_run
  ltP ltP_run leP leP_run notP notP_run addP addP_run subP subP_run optCaseE optCaseE_run)

/-! ## The step on tuples -/

/-- The data of a child slot: the parent and the place, the offset and reversal, the lengths of the parent and the
child, and the bound of the numbers of the ends. -/
abbrev SDat := (ℕ × ℕ) × ((ℕ × Bool) × ((ℕ × ℕ) × ℕ))
/-- The encoding of the data of a child slot. -/
abbrev SDatB : BitEncoding SDat :=
  prodBitEncoding (prodBitEncoding NB NB) (prodBitEncoding PB (prodBitEncoding (prodBitEncoding NB NB) NB))

/-- An entry of the table: the roots and the slots of the node, the node, and the context of the step test. -/
abbrev TEnt := (List OB × List SDat) × (ℕ × SCtx)
/-- The encoding of an entry of the table. -/
abbrev tEntB : BitEncoding TEnt :=
  prodBitEncoding (prodBitEncoding (listBitEncoding OBB) (listBitEncoding SDatB)) (prodBitEncoding NB sCtxB)

/-- The table: the chains of the nodes read so far, the latest first. -/
abbrev tabB : BitEncoding (List (Option CC)) := listBitEncoding (optionBitEncoding CCB)

/-- The child block of an occurrence tuple (as `subBlock`). -/
def subBlockC (n d m : ℕ) (b : Bool) (B : OB) : OB :=
  (B.1, B.2.1, if B.2.2.2 then B.2.2.1 + n - d - m else B.2.2.1 + d, B.2.2.2 != b)

theorem subBlock_code (n d m : ℕ) (b : Bool) (B : OccBlock) :
    (subBlock n d m b B).code = subBlockC n d m b B.code := rfl

/-- The numbers of an occurrence tuple kept below a bound. -/
def clampC (V : ℕ) (B : OB) : OB := (min B.1 V, min B.2.1 V, min B.2.2.1 V, B.2.2.2)

theorem clampC_of_le (V : ℕ) (B : OccBlock) (h1 : B.leaf ≤ V) (h2 : B.port ≤ V) (h3 : B.off ≤ V) :
    clampC V B.code = B.code := by
  simp [clampC, OccBlock.code, Nat.min_eq_left h1, Nat.min_eq_left h2, Nat.min_eq_left h3]

/-- The chain of a root. -/
def rootChainC (B : OB) : CC := ([((false, B, (0, 0)), false)], [B, B])

/-- The chain of a child slot, from the chain of the parent stored in the table. -/
def slotChainC (st : List (Option CC)) (X : ℕ) (sd : SDat) : Option CC :=
  (st.getD (sd.1.1 - X - 1) none).map fun Ci =>
    ([((true, ob0, sd.1), false)],
      [clampC sd.2.2.2 (subBlockC sd.2.2.1.1 sd.2.1.1 sd.2.2.1.2 sd.2.1.2 (endA Ci)),
        clampC sd.2.2.2 (subBlockC sd.2.2.1.1 sd.2.1.1 sd.2.2.1.2 sd.2.1.2 (endB Ci))])

/-- The pieces of the node of an entry. -/
def piecesC (st : List (Option CC)) (x : TEnt) : List CC :=
  x.1.1.map rootChainC ++ x.1.2.filterMap (slotChainC st x.2.1)

/-- The only chain of a list, if it has one. -/
def onlyC {α : Type} : List α → Option α
  | [C] => some C
  | _ => none

/-- **The step of the table**: the pieces of the node, spliced. -/
def bodyC (st : List (Option CC)) (x : TEnt) : Option CC :=
  onlyC (spliceChainsG (spliceTwoC (adjAt occAdjP x.2)) (piecesC st x).length (piecesC st x))

/-- One step of the table. -/
def tabStep (st : List (Option CC)) (x : TEnt) : List (Option CC) := bodyC st x :: st

theorem onlyC_map {α β : Type} (f : α → β) (l : List α) : onlyC (l.map f) = (onlyC l).map f := by
  rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> rfl

/-! ## The step gives the chain of a node -/

section Spec

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)

/-- The context of the step test of a record. -/
def Record.tSctx : SCtx := sctxOf (Record.tws Cat K r) (Record.plusTagged Cat K r).2

/-- The data of the child slots of `X`. -/
def Record.sdsOf (X : ℕ) : List SDat :=
  (Record.flatSlots Cat K r X).filterMap fun ic => (Record.slotOf Cat K r ic.1 ic.2).map fun s =>
    (ic, ((s.2.1, s.2.2), ((Record.flen Cat K r ic.1, Record.flen Cat K r X), Record.ribbonBound Cat K r)))

/-- **The entry of the table at `X`.** -/
def Record.entryOf (X : ℕ) : TEnt :=
  (((Record.directRoots Cat K r X).map OccBlock.code, Record.sdsOf Cat K r X), (X, Record.tSctx Cat K r))

theorem adj_code (X : ℕ) (C D : Chain) :
    spliceTwoC (adjAt occAdjP (X, Record.tSctx Cat K r)) C.code D.code =
      (spliceTwo (Record.occAdj Cat K r X) C D).map Chain.code := by
  rw [← spliceTwoC_code]
  congr 1
  funext x y
  simp only [adjAt]
  rw [← occAdjP_record Cat K r X, OccBlock.code_ofCode, OccBlock.code_ofCode]
  rfl

/-- **The step of the table gives the chain of `X`**, when the chains of the later flattened nodes are stored. -/
theorem bodyC_spec (X : ℕ) (st : List (Option CC))
    (hst : ∀ i, X < i → i < Cat.n0 r.program → st.getD (i - X - 1) none = (Record.chainOfF Cat K r i).map Chain.code) :
    bodyC st (Record.entryOf Cat K r X) = (Record.chainOfF Cat K r X).map Chain.code := by
  rw [chainOfF_eq, slotChains_eq]
  have hp : piecesC st (Record.entryOf Cat K r X) = List.map Chain.code
      (Record.rootChains Cat K r X ++ (Record.flatSlots Cat K r X).filterMap fun (ic : ℕ × ℕ) =>
        (Record.chainOfF Cat K r ic.1).bind fun (Ci : Chain) => (Record.slotOf Cat K r ic.1 ic.2).map
          fun (s : ℕ × ℕ × Bool) => (([⟨.slot ic.1 ic.2, false⟩],
            subBlock (Record.flen Cat K r ic.1) s.2.1 (Record.flen Cat K r X) s.2.2 Ci.2.1,
            subBlock (Record.flen Cat K r ic.1) s.2.1 (Record.flen Cat K r X) s.2.2 Ci.2.2) : Chain)) := by
    unfold piecesC Record.entryOf Record.sdsOf Record.rootChains
    rw [List.map_append, List.map_map, List.map_map, List.filterMap_filterMap, List.map_filterMap]
    congr 1
    apply List.filterMap_congr rfl
    intro ic hic
    obtain ⟨h1, h2, -⟩ := mem_flatSlots Cat K r hic
    cases hs : Record.slotOf Cat K r ic.1 ic.2 with
    | none => cases Record.chainOfF Cat K r ic.1 <;> simp
    | some s =>
        simp only [Option.map_some, Option.bind_some, slotChainC]
        rw [hst ic.1 h1 h2]
        cases hC : Record.chainOfF Cat K r ic.1 with
        | none => simp
        | some Ci =>
            simp only [Option.map_some, Option.bind_some, Chain.code, List.map_cons, List.map_nil, Piece.code,
              PieceSrc.code, endA, endB, List.getD_cons_zero, List.getD_cons_succ, Option.some.injEq,
              Prod.mk.injEq, List.cons.injEq, and_true, true_and]
            have hsm := chainOfF_small Cat K r _ ic.1 Ci le_rfl hC
            have hd : s.2.1 ≤ lensSum (Record.tws Cat K r) := slotOfW_off_le _ _ _ _ hs
            have hn : Record.flen Cat K r ic.1 ≤ lensSum (Record.tws Cat K r) := len_le_lensSum _ ic.1
            have key : ∀ B : OccBlock, Record.SmallEnd Cat K r ic.1 B →
                clampC (Record.ribbonBound Cat K r)
                  (subBlockC (Record.flen Cat K r ic.1) s.2.1 (Record.flen Cat K r X) s.2.2 B.code) =
                (subBlock (Record.flen Cat K r ic.1) s.2.1 (Record.flen Cat K r X) s.2.2 B).code := by
              intro B hB
              rw [← subBlock_code]
              obtain ⟨a1, a2, a3⟩ := subBlock_off_le (Record.flen Cat K r ic.1) s.2.1 (Record.flen Cat K r X) s.2.2 B
              obtain ⟨b1, b2, b3⟩ := hB
              have hL : 3 * lensSum (Record.tws Cat K r) + 2 * (Cat.n0 r.program - ic.1) * lensSum (Record.tws Cat K r)
                  + 2 * lensSum (Record.tws Cat K r) ≤ Record.ribbonBound Cat K r := by
                unfold Record.ribbonBound
                have : 2 * (Cat.n0 r.program - ic.1) * lensSum (Record.tws Cat K r) + 2 * lensSum (Record.tws Cat K r)
                    ≤ 2 * Cat.n0 r.program * lensSum (Record.tws Cat K r) := by
                  have : Cat.n0 r.program - ic.1 + 1 ≤ Cat.n0 r.program := by omega
                  nlinarith
                nlinarith
              apply clampC_of_le
              · rw [a2]; unfold Record.ribbonBound; omega
              · rw [a3]; unfold Record.ribbonBound at hL ⊢; nlinarith
              · omega
            exact ⟨key _ hsm.1, key _ hsm.2⟩
  unfold bodyC
  rw [hp, List.length_map, show (Record.entryOf Cat K r X).2 = (X, Record.tSctx Cat K r) from rfl,
    spliceChainsG_map _ _ _ (adj_code Cat K r X), ← spliceChains_eq, onlyC_map]
  congr 1
  split
  · next C h => rw [h]; rfl
  · next hl =>
    revert hl
    generalize spliceChains _ _ _ = l
    intro hl
    rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩
    · rfl
    · exact absurd rfl (hl a)
    · rfl

end Spec

/-! ## The table gives all the chains -/

section Fold

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)

theorem reverse_range_getElem (n k : ℕ) (hk : k < n) : (List.range n).reverse[k]'(by simpa using hk) = n - 1 - k := by
  simp [List.getElem_reverse]

/-- **The table after `k` steps** holds the chains of the last `k` flattened nodes. -/
theorem table_fold : ∀ k ≤ Cat.n0 r.program,
    (((List.range (Cat.n0 r.program)).reverse.take k).map (Record.entryOf Cat K r)).foldl tabStep [] =
      (List.range k).map fun t => (Record.chainOfF Cat K r (Cat.n0 r.program - k + t)).map Chain.code
  | 0, _ => rfl
  | k + 1, hk => by
      have ih := table_fold k (by omega)
      have hlen : k < (List.range (Cat.n0 r.program)).reverse.length := by
        rw [List.length_reverse, List.length_range]; omega
      rw [List.take_add_one, List.getElem?_eq_getElem hlen, reverse_range_getElem _ _ (by omega)]
      simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil, List.foldl_append,
        List.foldl_cons, List.foldl_nil, ih]
      unfold tabStep
      rw [bodyC_spec]
      · rw [List.range_succ_eq_map, List.map_cons, List.map_map,
          show Cat.n0 r.program - 1 - k = Cat.n0 r.program - (k + 1) + 0 by omega]
        congr 1
        apply List.map_congr_left
        intro t _
        simp only [Function.comp_apply]
        congr 2
        omega
      · intro i h1 h2
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range]
        congr 2
        omega

end Fold

/-! ## Sizes -/

theorem loopStep_size (adj : OB → OB → Bool) (s : List CC × List CC) :
    LSB.size (loopStep (spliceTwoC adj) s) ≤ LSB.size s + 16 * (ob0Size + 1) := by
  obtain ⟨cs, acc⟩ := s
  unfold loopStep
  cases cs with
  | nil => simp
  | cons C rest =>
      simp only
      cases h : spliceFirstG (spliceTwoC adj) C rest with
      | some cs' =>
          have := size_spliceFirstG adj C rest cs' h
          simp only [LSB, prodBitEncoding_size, CCsB, listBitEncoding_size_cons'] at this ⊢
          omega
      | none =>
          simp only [LSB, prodBitEncoding_size, CCsB, listBitEncoding_size_cons']
          omega

theorem foldl_loopStep_size (adj : OB → OB → Bool) : ∀ (xs : List ℕ) (s : List CC × List CC),
    LSB.size (xs.foldl (fun s _ => loopStep (spliceTwoC adj) s) s) ≤ LSB.size s + xs.length * (16 * (ob0Size + 1))
  | [], s => by simp
  | x :: xs, s => by
      rw [List.foldl_cons]
      have := foldl_loopStep_size adj xs (loopStep (spliceTwoC adj) s)
      have := loopStep_size adj s
      rw [List.length_cons, Nat.succ_mul]
      omega

theorem lsize_reverse {α : Type} (e : BitEncoding α) (l : List α) :
    (listBitEncoding e).size l.reverse = (listBitEncoding e).size l := by
  rw [lsize_eq_sum, lsize_eq_sum, List.map_reverse, List.sum_reverse]

/-- **Greedy splicing grows the chains by at most a constant per chain.** -/
theorem size_spliceChainsG (adj : OB → OB → Bool) (cs : List CC) :
    CCsB.size (spliceChainsG (spliceTwoC adj) cs.length cs) ≤
      2 * CCsB.size cs + 5 + cs.length * (16 * (ob0Size + 1)) := by
  have key := loopStep_iter (spliceTwoC adj) (List.range cs.length) cs []
  simp only [List.length_range, List.reverse_nil, List.nil_append] at key
  rw [← key]
  have hf := foldl_loopStep_size adj (List.range cs.length) (cs, [])
  simp only [List.length_range] at hf
  generalize (List.range cs.length).foldl (fun s _ => loopStep (spliceTwoC adj) s) (cs, []) = st at hf ⊢
  have ha := lsize_append_le CCB st.2.reverse st.1
  rw [lsize_reverse] at ha
  simp only [LSB, prodBitEncoding_size, CCsB, lsize_nil] at hf ha ⊢
  omega

theorem size_onlyC (l : List CC) : (optionBitEncoding CCB).size (onlyC l) ≤ CCsB.size l + 1 := by
  rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩
  · simp [onlyC, optionBitEncoding_size_none]
  · simp only [onlyC, optionBitEncoding_size_some, CCsB, listBitEncoding_size_cons', lsize_nil]; omega
  · simp [onlyC, optionBitEncoding_size_none]

theorem size_rootChainC (B : OB) : CCB.size (rootChainC B) + 1 ≤ 64 * (OBB.size B + 1) := by
  have h0 : NB.size 0 = 0 := by simp [natBitEncoding_size_eq_natSize]
  simp only [rootChainC, CCB, PCB, PSCB, prodBitEncoding_size, listBitEncoding_size_cons', lsize_nil,
    boolBitEncoding_size, h0]
  omega

theorem size_clampC (V : ℕ) (B : OB) : OBB.size (clampC V B) ≤ 6 * NB.size V + 4 := by
  have h1 := natBitEncoding_size_mono (Nat.min_le_right B.1 V)
  have h2 := natBitEncoding_size_mono (Nat.min_le_right B.2.1 V)
  have h3 := natBitEncoding_size_mono (Nat.min_le_right B.2.2.1 V)
  simp only [clampC, OBB, prodBitEncoding_size, boolBitEncoding_size]
  simp only [NB] at *
  omega

theorem size_slotChainC (st : List (Option CC)) (X : ℕ) (sd : SDat) :
    ∀ C ∈ slotChainC st X sd, 2 * (CCB.size C + 1) ≤ 128 * (SDatB.size sd + 1) + 32 * ob0Size := by
  intro C hC
  unfold slotChainC at hC
  obtain ⟨Ci, -, rfl⟩ := Option.mem_map.mp hC
  have c1 := size_clampC sd.2.2.2 (subBlockC sd.2.2.1.1 sd.2.1.1 sd.2.2.1.2 sd.2.1.2 (endA Ci))
  have c2 := size_clampC sd.2.2.2 (subBlockC sd.2.2.1.1 sd.2.1.1 sd.2.2.1.2 sd.2.1.2 (endB Ci))
  obtain ⟨⟨i, c⟩, ⟨d, b⟩, ⟨n, m⟩, V⟩ := sd
  have h0 : NB.size 0 = 0 := by simp [natBitEncoding_size_eq_natSize]
  unfold ob0Size
  simp only [CCB, PCB, PSCB, SDatB, PB, OBB, ob0, prodBitEncoding_size, listBitEncoding_size_cons', lsize_nil,
    boolBitEncoding_size, h0] at c1 c2 ⊢
  omega

theorem ob0Size_eq : ob0Size = 4 := by
  have h0 : NB.size 0 = 0 := by simp [natBitEncoding_size_eq_natSize]
  simp [ob0Size, OBB, ob0, prodBitEncoding_size, boolBitEncoding_size, h0]

theorem wsum_filterMap_le {α β : Type} (e : BitEncoding α) (e' : BitEncoding β) (f : α → Option β) (c : ℕ) :
    ∀ l : List α, (∀ x ∈ l, ∀ y ∈ f x, 2 * (e'.size y + 1) ≤ c * (2 * (e.size x + 1))) →
      wsum e' (l.filterMap f) ≤ c * wsum e l
  | [], _ => by simp [wsum]
  | x :: l, h => by
      have ih := wsum_filterMap_le e e' f c l (fun y hy => h y (by simp [hy]))
      rw [List.filterMap_cons]
      cases hf : f x with
      | none => simp only [wsum_cons]; nlinarith
      | some y =>
          have := h x (by simp) y (by simp [hf])
          simp only [wsum_cons]; nlinarith

theorem length_le_wsum {α : Type} (e : BitEncoding α) : ∀ l : List α, l.length ≤ wsum e l
  | [] => by simp [wsum]
  | x :: l => by have := length_le_wsum e l; simp only [List.length_cons, wsum_cons]; omega

/-- **One step of the table grows it by at most a multiple of its entry.** -/
theorem tabStep_size (st : List (Option CC)) (x : TEnt) :
    tabB.size (tabStep st x) ≤ tabB.size st + 600 * tEntB.size x + 40 := by
  have ho := ob0Size_eq
  have hsp := size_spliceChainsG (adjAt occAdjP x.2) (piecesC st x)
  have hon := size_onlyC (spliceChainsG (spliceTwoC (adjAt occAdjP x.2)) (piecesC st x).length (piecesC st x))
  have hr : wsum CCB (x.1.1.map rootChainC) ≤ 64 * wsum OBB x.1.1 := by
    have := wsum_filterMap_le OBB CCB (fun B => some (rootChainC B)) 64 x.1.1 (by
      intro B _ y hy
      simp only [Option.mem_def, Option.some.injEq] at hy
      subst hy
      have := size_rootChainC B
      omega)
    simpa [List.filterMap_eq_map] using this
  have hs : wsum CCB (x.1.2.filterMap (slotChainC st x.2.1)) ≤ 128 * wsum SDatB x.1.2 :=
    wsum_filterMap_le SDatB CCB _ 128 x.1.2 (by
      intro sd _ y hy
      have := size_slotChainC st x.2.1 sd y hy
      omega)
  have hl1 := length_le_wsum OBB x.1.1
  have hl2 := length_le_wsum SDatB x.1.2
  have hlen : (piecesC st x).length ≤ x.1.1.length + x.1.2.length := by
    unfold piecesC
    rw [List.length_append, List.length_map]
    have := List.length_filterMap_le (slotChainC st x.2.1) x.1.2
    omega
  have hpc : CCsB.size (piecesC st x) = 2 + wsum CCB (x.1.1.map rootChainC) +
      wsum CCB (x.1.2.filterMap (slotChainC st x.2.1)) := by
    unfold piecesC; rw [CCsB, lsize_wsum, wsum_append]; omega
  have hx : tEntB.size x = 2 * (2 * (2 + wsum OBB x.1.1) + 1 + (2 + wsum SDatB x.1.2)) + 1 +
      (prodBitEncoding NB sCtxB).size x.2 := by
    simp only [tEntB, prodBitEncoding_size, lsize_wsum]
  unfold tabStep bodyC
  simp only [tabB, listBitEncoding_size_cons']
  rw [ho] at hsp
  omega

end SymPlGH.Paper.Section14Record
