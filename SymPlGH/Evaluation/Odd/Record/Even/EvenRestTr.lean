module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenRestCap

/-!
# The transports of the memo table as programs

See Section 14. The step of the memo table at the transport of the last letter
of a port (`trTStepL`) and at the transport of a current through a port (`trHStepL`), by the transport coupons: at a
concatenation whose children come before it, the transport step (`trStep`) of the identities along a prefix and a
suffix of the selected word and of the transports through the children, with the running current between them read
in the tables of the data of the nodes (`splitTrE`); at a concatenation with one child before it, a dual or a
decoration, the transport of the child; at a node read through its expansion, the transport through the expansion,
read in a table (`trFbP`). The programs of the cells (`trTCellProgram`, `trHCellProgram`) compute these (`trTCellProgram_run`,
`trHCellProgram_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion WordProgram Forced OExpr Letter Word dualLetter DecoProgram
  DecoNode DecoLetter eraseDecorated trW decoNodeBits decoNodeCode)
open SymPlGH.Record.Direct.CompileProg (NB BB LNB ifProgram ifProgram_run decoCodeProgram decoCodeProgram_run)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

/-! ## The columns of the transports of currents -/

section Cols

variable (T : EvenTables M hsize Λ val) (Gl : List ℕ)

/-- **The column of the transport of the current `N` through a node in the tables** (none off the listed
currents). -/
def trHCol (rtabs : List (RestTab T Gl)) (i : ℕ) (b : Bool) (N : ℕ) (g : R.Perms) (cs : Slot R) (h : R.Perms) :
    Fin M.blocks → T.Entry := fun col =>
  if hN : Gl.idxOf N < Gl.length then restAt T Gl rtabs i (.inr (b, ⟨Gl.idxOf N, hN⟩, g, cs, h)) col else none

/-- The tokens of the input of the transport of a current through a port. -/
def trInToks (j : ℕ) (b : Bool) (g : R.Perms) (cs : Slot R) : List (Tok R) :=
  [refTok j g (!b), litTok [cs], catTok]

/-- The tokens of the input of a transport through a port are `trInToks`. -/
theorem trIn_tokens (j : ℕ) (b : Bool) (g : R.Perms) (cs : Slot R) :
    (trIn j b g cs : DecoSel R R.Perms).tokens = trInToks j b g cs := rfl

/-- **The transport step through a concatenation**, from the columns of the transports through the children and
the identities along a prefix and a suffix of the selected word, with the letter `c` of the running current between
them. -/
def splitTrE (C : DCtx R) (sl : List (NodeSlots R)) (leafCol : R.Perms → SelWord R → Fin M.blocks → T.Entry)
    (idTabs : List (IdTab T)) (nx ny : ℕ) (c : Fin R.letters) (ts : List (Tok R)) (h : R.Perms)
    (rowX rowY : Fin M.blocks → T.Entry) (col : Fin M.blocks) : T.Entry :=
  let tm := ts.map (moveTok h)
  let tD := (termDropProgram R).run (C, (tm, nx))
  let tOut := [litTok (((denToks sl ((termDropProgram R).run (C, (tD, ny)))).take 1).map (curSel c))] ++
    (termTakeProgram R).run (C, (tD, ny)) ++ [catTok]
  let tS := (termTakeProgram R).run (C, (tm, nx)) ++ tOut ++ [catTok]
  T.compE (T.tensE (idFold T leafCol idTabs h ((termTakeProgram R).run (C, (ts, nx)))) (rowY col))
    (tensCol T rowX (idFold T leafCol idTabs 1 ((termDropProgram R).run (C, (tS, nx + 1)))))

/-- The data of a node from its table of data (an empty node off the tables). -/
def ntAt (nt : List (NodeTab R)) (i : ℕ) : NodeTab R := nt.getD i (none, none, [], [], [], [])

/-- The last current of the port word of a node read dual (`true`) or forward (`false`). -/
def lastCurOfTab (t : NodeTab R) (b : Bool) : ℕ := ((if b then t.2.1 else t.1).map fun x => x.1.1).getD 0

/-- The last current of the port word of a node read through its expansion. -/
def lastCurOfNode : DecoNode → ℕ
  | .letter p => p.1.1
  | _ => 0

end Cols

/-! ## The cells -/

section Cell

variable (T : EvenTables M hsize Λ val) (LB : LedgerOps Λ) (Gl : List ℕ)
  (leafP : Program (R.Perms × SelWord R) (Fin M.blocks → T.Entry) (prodBitEncoding permsBits swBits) (colBits T LB))
  (LK : ℕ)
  (clP : Program ℕ (Fin R.letters) NB (finBitEncoding R.letters))
  (trFbP : Program (Word × ℕ × R.Perms × SelWord R × Fin M.blocks) T.Entry
    (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding NB (prodBitEncoding permsBits (prodBitEncoding swBits
      (finBitEncoding M.blocks))))) (eBits T LB))

/-- The model of the cell of a transport of the last letter at the key `(b, g, h)` and the block `col`. -/
def trTRaw (leafCol : R.Perms → SelWord R → Fin M.blocks → T.Entry) (x : RIn T Gl) (b : Bool) (g h : R.Perms)
    (col : Fin M.blocks) : T.Entry :=
  let C := x.1.1.1
  let sl := x.1.1.2.1
  let nt := x.1.1.2.2.1
  let idTabs := x.1.1.2.2.2
  let rtabs := x.1.2
  let j := rtabs.length
  let lenOf := fun i => C.2.1.getD i 0
  let fb := trFbP.run ([], lastCurOfNode x.2, h, denToks sl [refTok j g (!b)], col)
  match x.2 with
  | .cat l r =>
      if l < j then
        if r < j then
          if b then
            if lenOf l = 0 then restAt T Gl rtabs r (.inl (2, (true, g, h))) col
            else
              match ((sl.getD l emptySlots).2.2).map (DecoSel.moveSlot g) with
              | some cs =>
                  let cur := tabApply Gl (ntAt nt l).2.2.2.2.2 (lastCurOfTab (ntAt nt l) true)
                  splitTrE T C sl leafCol idTabs (lenOf r) (lenOf l - 1) (clP.run cur) [refTok j g false] h
                    (trHCol T Gl rtabs r true cur (h * g) (nextCur (clP.run cur) h cs) 1)
                    (restAt T Gl rtabs l (.inl (2, (true, g, h)))) col
              | none => none
          else
            if lenOf r = 0 then restAt T Gl rtabs l (.inl (2, (false, g, h))) col
            else
              match ((sl.getD r emptySlots).2.1).map (DecoSel.moveSlot g) with
              | some cs =>
                  let cur := tabApply Gl (ntAt nt r).2.2.2.2.1 (lastCurOfTab (ntAt nt r) false)
                  splitTrE T C sl leafCol idTabs (lenOf l) (lenOf r - 1) (clP.run cur) [refTok j g true] h
                    (trHCol T Gl rtabs l false cur (h * g) (nextCur (clP.run cur) h cs) 1)
                    (restAt T Gl rtabs r (.inl (2, (false, g, h)))) col
              | none => none
        else restAt T Gl rtabs l (.inl (2, (b, g, h))) col
      else if r < j then restAt T Gl rtabs r (.inl (2, (b, g, h))) col else fb
  | .dual i => if i < j then restAt T Gl rtabs i (.inl (2, (!b, g, h))) col else fb
  | .deco k i => if i < j then restAt T Gl rtabs i (.inl (2, (b, g * C.2.2.getD k 1, h))) col else fb
  | _ => fb

/-- The model of the cell of a transport of the current `N` at the key `(b, N, g, cs, h)` and the block `col`. -/
def trHRaw (leafCol : R.Perms → SelWord R → Fin M.blocks → T.Entry) (x : RIn T Gl) (b : Bool) (N : ℕ) (g : R.Perms)
    (cs : Slot R) (h : R.Perms) (col : Fin M.blocks) : T.Entry :=
  let C := x.1.1.1
  let sl := x.1.1.2.1
  let nt := x.1.1.2.2.1
  let idTabs := x.1.1.2.2.2
  let rtabs := x.1.2
  let j := rtabs.length
  let lenOf := fun i => C.2.1.getD i 0
  let fb := trFbP.run (pwOf x.2 b, N, h, denToks sl (trInToks j b g cs), col)
  match x.2 with
  | .cat l r =>
      if l < j then
        if r < j then
          if b then
            let cur := tabApply Gl (ntAt nt l).2.2.2.1 N
            splitTrE T C sl leafCol idTabs (lenOf r) (lenOf l) (clP.run cur) (trInToks j true g cs) h
              (trHCol T Gl rtabs r true cur (h * g) (nextCur (clP.run cur) h cs) 1) (trHCol T Gl rtabs l true N g cs h) col
          else
            let cur := tabApply Gl (ntAt nt r).2.2.1 N
            splitTrE T C sl leafCol idTabs (lenOf l) (lenOf r) (clP.run cur) (trInToks j false g cs) h
              (trHCol T Gl rtabs l false cur (h * g) (nextCur (clP.run cur) h cs) 1) (trHCol T Gl rtabs r false N g cs h) col
        else trHCol T Gl rtabs l b N g cs h col
      else if r < j then trHCol T Gl rtabs r b N g cs h col else fb
  | .dual i => if i < j then trHCol T Gl rtabs i (!b) N g cs h col else fb
  | .deco k i => if i < j then trHCol T Gl rtabs i b N (g * C.2.2.getD k 1) cs h col else fb
  | _ => fb

/-! ### Programs -/

/-- The keys of the columns of the transports of currents in the tables: the listed currents, members and selected
letters. -/
def trHKeys : List (ℕ × R.Perms × Slot R) :=
  Gl.flatMap fun N => (MemoKey.permsList (R := R)).flatMap fun g => (MemoKey.slotsList (R := R)).map fun cs => (N, g, cs)

/-- A line value of `Gl` with a label and a slot is a key of the transports through a port. -/
theorem mem_trHKeys {N : ℕ} (hN : N ∈ Gl) (g : R.Perms) (cs : Slot R) : (N, g, cs) ∈ trHKeys Gl := by
  simp only [trHKeys, List.mem_flatMap, List.mem_map]
  exact ⟨N, hN, g, Finset.mem_toList.mpr (Finset.mem_univ g), cs, Finset.mem_toList.mpr (Finset.mem_univ cs), rfl⟩

/-- **The column of a transport of a current in the tables, as a program**, on any input carrying the input of a
cell. -/
def trHColProgram {I : Type} {eI : BitEncoding I} (x : Program I (RIn T Gl) eI (rinBits T LB Gl)) (i : Program I ℕ eI NB)
    (b : Bool) (N : Program I ℕ eI NB) (g : Program I R.Perms eI permsBits) (cs : Program I (Slot R) eI slotBits)
    (h : R.Perms) : Program I (Fin M.blocks → T.Entry) eI (colBits T LB) :=
  let K2 := restKeyCard R Gl.length
  let idx : Program I (Option (Fin K2)) eI (optionBitEncoding (finBitEncoding K2)) :=
    (fixedFiniteValueTableProgram (prodBitEncoding NB (prodBitEncoding permsBits slotBits))
      (optionBitEncoding (finBitEncoding K2)) (trHKeys Gl)
      (fun k => if hN : Gl.idxOf k.1 < Gl.length then
        some (restKeyEquiv Gl.length (.inr (b, ⟨Gl.idxOf k.1, hN⟩, k.2.1, k.2.2, h))) else none) none).comp
      (N.fanout (g.fanout cs))
  let tab : Program I (RestTab T Gl) eI (tabBits T LB K2) := getDP i ((xRt T LB Gl).comp x) fun _ => noneCol T
  let sel : Program (Fin K2 × I) (Fin M.blocks → T.Entry) (prodBitEncoding (finBitEncoding K2) eI) (colBits T LB) :=
    (selectFiniteProgram (finBitEncoding K2) (tabBits T LB K2) (colBits T LB)
      (fun k => finitePiGet (fun _ => colBits T LB) k) (noneCol T)).comp
      ((projectFirst _ _).fanout (tab.comp (projectSecond _ _)))
  optCaseE idx sel (constant _ _ (noneCol T))

/-- The program of the column of a transport through a port returns that column in the tables of the input. -/
theorem trHColProgram_run {I : Type} {eI : BitEncoding I} (x : Program I (RIn T Gl) eI (rinBits T LB Gl))
    (i : Program I ℕ eI NB) (b : Bool) (N : Program I ℕ eI NB) (g : Program I R.Perms eI permsBits)
    (cs : Program I (Slot R) eI slotBits) (h : R.Perms) (y : I) :
    (trHColProgram T LB Gl x i b N g cs h).run y = trHCol T Gl (x.run y).1.2 (i.run y) b (N.run y) (g.run y) (cs.run y) h := by
  funext col
  simp only [trHColProgram, optCaseE_run, Program.comp_run, Program.fanout_run, fixedFiniteValueTableProgram_run]
  by_cases hN : N.run y ∈ Gl
  · have hmem := mem_trHKeys Gl hN (g.run y) (cs.run y)
    have hidx : Gl.idxOf (N.run y) < Gl.length := List.idxOf_lt_length_of_mem hN
    have hk : (trHKeys Gl).idxOf (N.run y, g.run y, cs.run y) < (trHKeys Gl).length :=
      List.idxOf_lt_length_of_mem hmem
    rw [List.getElem?_map, List.getElem?_eq_getElem hk, List.getElem_idxOf hk]
    simp [trHCol, hidx, restAt]
  · have hidx : ¬ Gl.idxOf (N.run y) < Gl.length := fun h' => hN (List.idxOf_lt_length_iff.mp h')
    have hnot : (N.run y, g.run y, cs.run y) ∉ trHKeys Gl := by
      simp only [trHKeys, List.mem_flatMap, List.mem_map, not_exists, not_and]
      intro N' hN' _ _ _ _ heq
      exact hN (by simp only [Prod.mk.injEq] at heq; rw [← heq.1]; exact hN')
    rw [List.getElem?_map, List.idxOf_eq_length hnot, List.getElem?_eq_none le_rfl]
    simp [trHCol, hidx, noneCol]

/-- The letters of a selected word carried to the letter of a current, as a program. -/
def curSelMapProgram : Program (Fin R.letters × SelWord R) (SelWord R) (prodBitEncoding (finBitEncoding R.letters) swBits)
    swBits :=
  (mapFramedList (ofFiniteDomain (prodBitEncoding slotBits (finBitEncoding R.letters)) slotBits
    (fun p => curSel p.2 p.1))).comp
    ((attachRetainedToFramedList slotBits (finBitEncoding R.letters)).comp (swapProduct (finBitEncoding R.letters) swBits))

/-- The program of the currents of a selected word maps each entry to its current. -/
@[simp] theorem curSelMapProgram_run (c : Fin R.letters) (w : SelWord R) :
    (curSelMapProgram (R := R)).run (c, w) = w.map (curSel c) := by
  simp [curSelMapProgram]

/-- The selected letter of the running current after a transport, as a program. -/
def nextCurOfProgram : Program (Fin R.letters × R.Perms × Slot R) (Slot R)
    (prodBitEncoding (finBitEncoding R.letters) (prodBitEncoding permsBits slotBits)) slotBits :=
  ofFiniteDomain _ _ fun p => nextCur p.1 p.2.1 p.2.2

/-- The program of the next current returns `nextCur`. -/
@[simp] theorem nextCurOfProgram_run (c : Fin R.letters) (h : R.Perms) (cs : Slot R) :
    (nextCurOfProgram (R := R)).run (c, h, cs) = nextCur c h cs := rfl

variable {I : Type} {eI : BitEncoding I}

/-- **The transport step through a concatenation, as a program**, on any input carrying the input of a cell. -/
def splitTrProgram (x : Program I (RIn T Gl) eI (rinBits T LB Gl)) (nx ny : Program I ℕ eI NB)
    (cP : Program I (Fin R.letters) eI (finBitEncoding R.letters)) (ts : Program I (List (Tok R)) eI (termBits R))
    (h : R.Perms) (rowX rowY : Program I (Fin M.blocks → T.Entry) eI (colBits T LB)) (col : Fin M.blocks) :
    Program I T.Entry eI (eBits T LB) :=
  let C : Program I (DCtx R) eI (dctxBits R) := (xC T LB Gl).comp x
  let sl : Program I (List (NodeSlots R)) eI (listBitEncoding nodeSlotsBits) := (xSl T LB Gl).comp x
  let ids : Program I (List (IdTab T)) eI (listBitEncoding (tabBits T LB (idKeyCard R))) := (xId T LB Gl).comp x
  let tk (a : Program I (List (Tok R)) eI (termBits R)) (c : Program I ℕ eI NB) :
      Program I (List (Tok R)) eI (termBits R) := (termTakeProgram R).comp (C.fanout (a.fanout c))
  let dr (a : Program I (List (Tok R)) eI (termBits R)) (c : Program I ℕ eI NB) :
      Program I (List (Tok R)) eI (termBits R) := (termDropProgram R).comp (C.fanout (a.fanout c))
  let idc (a : Program I (List (Tok R)) eI (termBits R)) (hh : Program I R.Perms eI permsBits) :
      Program I (Fin M.blocks → T.Entry) eI (colBits T LB) := (idFoldProgram T LB leafP LK).comp ((ids.fanout hh).fanout a)
  let hC : Program I R.Perms eI permsBits := constant _ _ h
  let one : Program I R.Perms eI permsBits := constant _ _ 1
  let tm : Program I (List (Tok R)) eI (termBits R) := termMoveProgram.comp (hC.fanout ts)
  let tD := dr tm nx
  let lit : Program I (Tok R) eI (tokBits R) :=
    mkTok (constant _ NB 0) (curSelMapProgram.comp (cP.fanout ((takeFramedList slotBits).comp ((constant _ NB 1).fanout
      (denToksProgram.comp ((dr tD ny).fanout sl)))))) (constant _ NB 0) (constant _ permsBits default) (constant _ BB false)
  let tOut := appP (appP (singleProgram lit) (tk tD ny)) (singleProgram (constant _ _ catTok))
  let tS := appP (appP (tk tm nx) tOut) (singleProgram (constant _ _ catTok))
  (compEP T LB).comp (((tensEP T LB).comp ((idc (tk ts nx) hC).fanout
    ((finitePiGet (fun _ => eBits T LB) col).comp rowY))).fanout
    ((tensColProgram T LB).comp (rowX.fanout (idc (dr tS (addP nx (constant _ NB 1))) one))))

variable {leafCol : R.Perms → SelWord R → Fin M.blocks → T.Entry}

/-- The program of the split of a transport computes the split of the transport at the context of the input. -/
theorem splitTrProgram_run (hleafP : ∀ h s, leafP.run (h, s) = leafCol h s)
    (hleafW : ∀ h s, cw T LB (leafCol h s) ≤ LK * ((swBits (R := R)).size s + 1))
    (x : Program I (RIn T Gl) eI (rinBits T LB Gl)) (nx ny : Program I ℕ eI NB)
    (cP : Program I (Fin R.letters) eI (finBitEncoding R.letters)) (ts : Program I (List (Tok R)) eI (termBits R))
    (h : R.Perms) (rowX rowY : Program I (Fin M.blocks → T.Entry) eI (colBits T LB)) (col : Fin M.blocks) (i : I) :
    (splitTrProgram T LB Gl leafP LK x nx ny cP ts h rowX rowY col).run i =
      splitTrE T (x.run i).1.1.1 (x.run i).1.1.2.1 leafCol (x.run i).1.1.2.2.2 (nx.run i) (ny.run i) (cP.run i)
        (ts.run i) h (rowX.run i) (rowY.run i) col := by
  simp only [splitTrProgram, splitTrE, Program.comp_run, Program.fanout_run, compEP_run, tensEP_run, tensColProgram_run,
    finitePiGet_run, constant_run, termMoveProgram_run, appP_run, singleProgram_run, mkTok_run, curSelMapProgram_run, denToksProgram_run,
    addP_run, xC_run, xSl_run, xId_run, idFoldProgram_run T LB leafP hleafP hleafW, takeFramedList_run]
  rfl

/-! ### The data of the nodes as programs -/

section NodeData

variable {I : Type} {eI : BitEncoding I} (x : Program I (RIn T Gl) eI (rinBits T LB Gl))

/-- The table of the data of a node. -/
def ntAtProgram (i : Program I ℕ eI NB) : Program I (NodeTab R) eI (nodeTabBits R) :=
  getDP i ((xNt T LB Gl).comp x) (none, none, [], [], [], [])

/-- The node table program returns the node table at the given index. -/
@[simp] theorem ntAtProgram_run (i : Program I ℕ eI NB) (y : I) :
    (ntAtProgram T LB Gl x i).run y = ntAt (x.run y).1.1.2.2.1 (i.run y) := by
  simp [ntAtProgram, ntAt]

/-- The tables of the transports of a node: through the forward and the dual port word, and through all but the
last letter of them. -/
def trTabProgram (t : Program I (NodeTab R) eI (nodeTabBits R)) (k : Fin 4) : Program I (List ℕ) eI LNB :=
  let u : Program I _ eI _ := (projectSecond _ _).comp ((projectSecond _ _).comp t)
  match k with
  | 0 => (projectFirst LNB _).comp u
  | 1 => (projectFirst LNB _).comp ((projectSecond LNB _).comp u)
  | 2 => (projectFirst LNB LNB).comp ((projectSecond LNB _).comp ((projectSecond LNB _).comp u))
  | 3 => (projectSecond LNB LNB).comp ((projectSecond LNB _).comp ((projectSecond LNB _).comp u))

/-- The four transport programs of a node table return its four transport tables. -/
@[simp] theorem trTabProgram_run (t : Program I (NodeTab R) eI (nodeTabBits R)) (y : I) :
    (trTabProgram t 0).run y = (t.run y).2.2.1 ∧ (trTabProgram t 1).run y = (t.run y).2.2.2.1 ∧
      (trTabProgram t 2).run y = (t.run y).2.2.2.2.1 ∧ (trTabProgram t 3).run y = (t.run y).2.2.2.2.2 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The last current of the port word of a node from its table. -/
def lastCurProgram (t : Program I (NodeTab R) eI (nodeTabBits R)) (b : Bool) : Program I ℕ eI NB :=
  let o : Program I (Option (Letter × (ℕ × ℕ) × R.Perms)) eI (optionBitEncoding (lastBits R)) :=
    if b then (projectFirst _ _).comp ((projectSecond _ _).comp t) else (projectFirst _ _).comp t
  optCaseE o ((projectFirst NB BB).comp ((projectFirst letterBits _).comp (projectFirst (lastBits R) eI)))
    (constant _ NB 0)

/-- The program of the last current of a node table returns its last current on the given side. -/
@[simp] theorem lastCurProgram_run (t : Program I (NodeTab R) eI (nodeTabBits R)) (b : Bool) (y : I) :
    (lastCurProgram t b).run y = lastCurOfTab (t.run y) b := by
  unfold lastCurProgram lastCurOfTab
  rw [optCaseE_run]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Program.comp_run, projectFirst_run]
    rcases (t.run y).1 with _ | ⟨⟨u, o⟩, z⟩ <;> rfl
  · simp only [↓reduceIte, Program.comp_run, projectFirst_run, projectSecond_run]
    rcases (t.run y).2.1 with _ | ⟨⟨u, o⟩, z⟩ <;> rfl

/-- The value of a table of currents at a current. -/
def tabApplyProgram (tab : Program I (List ℕ) eI LNB) (N : Program I ℕ eI NB) : Program I ℕ eI NB :=
  getDP (getDP ((firstIndexFramedList NB).comp (N.fanout (constant _ (listBitEncoding NB) Gl))) tab 0)
    (constant _ (listBitEncoding NB) Gl) 0

/-- The table application program applies the table to the line value. -/
@[simp] theorem tabApplyProgram_run (tab : Program I (List ℕ) eI LNB) (N : Program I ℕ eI NB) (y : I) :
    (tabApplyProgram Gl tab N).run y = tabApply Gl (tab.run y) (N.run y) := by
  simp [tabApplyProgram, tabApply, firstIndexFramedList_run]

/-- The last selected letter of a node under a member, forward or dual. -/
def lastSlotProgram (i : Program I ℕ eI NB) (dual : Bool) (g : Program I R.Perms eI permsBits) :
    Program I (Option (Slot R)) eI (optionBitEncoding slotBits) :=
  let ns : Program I (NodeSlots R) eI nodeSlotsBits := getDP i ((xSl T LB Gl).comp x) emptySlots
  let o : Program I (Option (Slot R)) eI (optionBitEncoding slotBits) :=
    if dual then (projectSecond _ _).comp ((projectSecond _ _).comp ns)
    else (projectFirst _ _).comp ((projectSecond _ _).comp ns)
  optMapE o (moveSlotProgram.comp ((g.comp (projectSecond _ _)).fanout (projectFirst _ _)))

/-- The program of the last slot of a node returns the last slot of its slots, on the dual side when `dual` holds. -/
@[simp] theorem lastSlotProgram_run (i : Program I ℕ eI NB) (dual : Bool) (g : Program I R.Perms eI permsBits) (y : I) :
    (lastSlotProgram T LB Gl x i dual g).run y =
      (if dual then ((x.run y).1.1.2.1.getD (i.run y) emptySlots).2.2
        else ((x.run y).1.1.2.1.getD (i.run y) emptySlots).2.1).map (DecoSel.moveSlot (g.run y)) := by
  cases dual <;> simp [lastSlotProgram, moveSlotProgram]

end NodeData

/-! ### The cells -/

/-- The tokens of a reference at the node of the cell. -/
def refJP {I : Type} {eI : BitEncoding I} (x : Program I (RIn T Gl) eI (rinBits T LB Gl)) (g : R.Perms) (b : Bool) :
    Program I (List (Tok R)) eI (termBits R) :=
  singleProgram (mkTok (constant _ NB 1) (constant _ _ []) ((xJ T LB Gl).comp x) (constant _ _ g) (constant _ BB b))

/-- The reference program at the current node returns the one-token term of the reference to it. -/
@[simp] theorem refJP_run {I : Type} {eI : BitEncoding I} (x : Program I (RIn T Gl) eI (rinBits T LB Gl)) (g : R.Perms)
    (b : Bool) (y : I) : (refJP T LB Gl x g b).run y = [refTok (x.run y).1.2.length g b] := by
  simp [refJP, refTok]

/-- The tokens of the input of a transport of a current at the node of the cell. -/
def trInProgram {I : Type} {eI : BitEncoding I} (x : Program I (RIn T Gl) eI (rinBits T LB Gl)) (b : Bool) (g : R.Perms)
    (cs : Slot R) : Program I (List (Tok R)) eI (termBits R) :=
  appP (appP (refJP T LB Gl x g (!b)) (singleProgram (constant _ _ (litTok [cs])))) (singleProgram (constant _ _ catTok))

/-- The program of the input of a transport returns its input tokens at the current node. -/
@[simp] theorem trInProgram_run {I : Type} {eI : BitEncoding I} (x : Program I (RIn T Gl) eI (rinBits T LB Gl)) (b : Bool)
    (g : R.Perms) (cs : Slot R) (y : I) : (trInProgram T LB Gl x b g cs).run y = trInToks (x.run y).1.2.length b g cs := by
  simp [trInProgram, trInToks]

/-- **The cell of a transport of the last letter** at the key `(b, g, h)` and the block `col`, as a program. -/
def trTCellProgram (b : Bool) (g h : R.Perms) (col : Fin M.blocks) : Program (RIn T Gl) T.Entry (rinBits T LB Gl) (eBits T LB) :=
  let X := rinBits T LB Gl
  let idX : Program (RIn T Gl) (RIn T Gl) X X := Program.identity X
  let jj := xJ T LB Gl
  let a1 := xA1 T LB Gl
  let a2 := xA2 T LB Gl
  let gC : Program (RIn T Gl) R.Perms X permsBits := constant _ _ g
  let key (bb : Bool) (gg : Program (RIn T Gl) R.Perms X permsBits) (hh : R.Perms) :
      Program (RIn T Gl) (Fin 3 × (Bool × R.Perms × R.Perms)) X keyLBits :=
    (constant _ (finBitEncoding 3) 2).fanout ((constant _ BB bb).fanout (gg.fanout (constant _ permsBits hh)))
  let at_ (i : Program (RIn T Gl) ℕ X NB) (bb : Bool) (gg : Program (RIn T Gl) R.Perms X permsBits) :
      Program (RIn T Gl) T.Entry X (eBits T LB) :=
    (finitePiGet (fun _ => eBits T LB) col).comp (restColL T LB Gl i (key bb gg h))
  let fb : Program (RIn T Gl) T.Entry X (eBits T LB) :=
    trFbP.comp ((constant _ (listBitEncoding letterBits) []).fanout
      ((ifProgram (isNatProgram (xTag T LB Gl) 1) a1 (constant _ NB 0)).fanout ((constant _ permsBits h).fanout
        ((denProgram T LB Gl (refJP T LB Gl idX g (!b))).fanout (constant _ (finBitEncoding M.blocks) col)))))
  let branch (lc rc : Program (RIn T Gl) ℕ X NB) (bb : Bool) :
      Program (Slot R × RIn T Gl) T.Entry (prodBitEncoding slotBits X) (eBits T LB) :=
    let y : Program (Slot R × RIn T Gl) (RIn T Gl) (prodBitEncoding slotBits X) X := projectSecond _ _
    let ntl := ntAtProgram T LB Gl y (lc.comp y)
    let cur : Program _ ℕ _ NB := tabApplyProgram Gl (trTabProgram ntl (if bb then 3 else 2)) (lastCurProgram ntl bb)
    let csNext : Program _ (Slot R) _ slotBits :=
      nextCurOfProgram.comp ((clP.comp cur).fanout ((constant _ permsBits h).fanout (projectFirst _ _)))
    splitTrProgram T LB Gl leafP LK y ((xLen T LB Gl rc).comp y) (subP ((xLen T LB Gl lc).comp y) (constant _ NB 1))
      (clP.comp cur) (refJP T LB Gl y g (!bb)) h
      (trHColProgram T LB Gl y (rc.comp y) bb cur (constant _ _ (h * g)) csNext 1)
      ((restColL T LB Gl lc (key bb gC h)).comp y) col
  let catBoth : Program (RIn T Gl) T.Entry X (eBits T LB) :=
    if b then
      ifProgram (isNatProgram (xLen T LB Gl a1) 0) (at_ a2 true gC)
        (optCaseE (lastSlotProgram T LB Gl idX a1 true gC) (branch a1 a2 true) (constant _ _ none))
    else
      ifProgram (isNatProgram (xLen T LB Gl a2) 0) (at_ a1 false gC)
        (optCaseE (lastSlotProgram T LB Gl idX a2 false gC) (branch a2 a1 false) (constant _ _ none))
  ifProgram (isNatProgram (xTag T LB Gl) 2)
    (ifProgram (ltP a1 jj) (ifProgram (ltP a2 jj) catBoth (at_ a1 b gC)) (ifProgram (ltP a2 jj) (at_ a2 b gC) fb))
    (ifProgram (isNatProgram (xTag T LB Gl) 3) (ifProgram (ltP a1 jj) (at_ a1 (!b) gC) fb)
      (ifProgram (isNatProgram (xTag T LB Gl) 4) (ifProgram (ltP a2 jj) (at_ a2 b (permMulProgram.comp (gC.fanout (xVal T LB Gl a1)))) fb) fb))

/-- **The cell of a transport of the current `N`** at the key `(b, N, g, cs, h)` and the block `col`, as a program. -/
def trHCellProgram (b : Bool) (N : ℕ) (g : R.Perms) (cs : Slot R) (h : R.Perms) (col : Fin M.blocks) :
    Program (RIn T Gl) T.Entry (rinBits T LB Gl) (eBits T LB) :=
  let X := rinBits T LB Gl
  let idX : Program (RIn T Gl) (RIn T Gl) X X := Program.identity X
  let jj := xJ T LB Gl
  let a1 := xA1 T LB Gl
  let a2 := xA2 T LB Gl
  let NC : Program (RIn T Gl) ℕ X NB := constant _ _ N
  let csC : Program (RIn T Gl) (Slot R) X slotBits := constant _ _ cs
  let at_ (i : Program (RIn T Gl) ℕ X NB) (bb : Bool) (gg : Program (RIn T Gl) R.Perms X permsBits) :
      Program (RIn T Gl) T.Entry X (eBits T LB) :=
    (finitePiGet (fun _ => eBits T LB) col).comp (trHColProgram T LB Gl idX i bb NC gg csC h)
  let gC : Program (RIn T Gl) R.Perms X permsBits := constant _ _ g
  let fb : Program (RIn T Gl) T.Entry X (eBits T LB) :=
    trFbP.comp ((pwProgram T LB Gl b).fanout (NC.fanout ((constant _ permsBits h).fanout
      ((denProgram T LB Gl (trInProgram T LB Gl idX b g cs)).fanout (constant _ (finBitEncoding M.blocks) col)))))
  let branch (lc rc : Program (RIn T Gl) ℕ X NB) (bb : Bool) : Program (RIn T Gl) T.Entry X (eBits T LB) :=
    let ntl := ntAtProgram T LB Gl idX lc
    let cur : Program _ ℕ X NB := tabApplyProgram Gl (trTabProgram ntl (if bb then 1 else 0)) NC
    let csNext : Program _ (Slot R) X slotBits :=
      nextCurOfProgram.comp ((clP.comp cur).fanout ((constant _ permsBits h).fanout csC))
    splitTrProgram T LB Gl leafP LK idX (xLen T LB Gl rc) (xLen T LB Gl lc) (clP.comp cur) (trInProgram T LB Gl idX bb g cs) h
      (trHColProgram T LB Gl idX rc bb cur (constant _ _ (h * g)) csNext 1) (trHColProgram T LB Gl idX lc bb NC gC csC h) col
  let catBoth : Program (RIn T Gl) T.Entry X (eBits T LB) := if b then branch a1 a2 true else branch a2 a1 false
  ifProgram (isNatProgram (xTag T LB Gl) 2)
    (ifProgram (ltP a1 jj) (ifProgram (ltP a2 jj) catBoth (at_ a1 b gC)) (ifProgram (ltP a2 jj) (at_ a2 b gC) fb))
    (ifProgram (isNatProgram (xTag T LB Gl) 3) (ifProgram (ltP a1 jj) (at_ a1 (!b) gC) fb)
      (ifProgram (isNatProgram (xTag T LB Gl) 4) (ifProgram (ltP a2 jj) (at_ a2 b (permMulProgram.comp (gC.fanout (xVal T LB Gl a1)))) fb) fb))

variable {leafCol : R.Perms → SelWord R → Fin M.blocks → T.Entry}

/-- The cell program of a transport at a turn computes its raw cell. -/
theorem trTCellProgram_run (hleafP : ∀ h s, leafP.run (h, s) = leafCol h s)
    (hleafW : ∀ h s, cw T LB (leafCol h s) ≤ LK * ((swBits (R := R)).size s + 1)) (b : Bool) (g h : R.Perms)
    (col : Fin M.blocks) (x : RIn T Gl) :
    (trTCellProgram T LB Gl leafP LK clP trFbP b g h col).run x = trTRaw T LB Gl clP trFbP leafCol x b g h col := by
  rcases x with ⟨⟨ctx, rtabs⟩, n⟩
  cases n with
  | cat l r =>
      simp only [trTCellProgram, trTRaw, ifProgram_run, isNatProgram_run, xTag_run, xA1_run, xA2_run, xJ_run, ltP_run, decoNodeCode,
        decide_true, ↓reduceIte]
      by_cases h1 : l < rtabs.length <;> by_cases h2 : r < rtabs.length <;> cases b
      all_goals simp only [h1, h2, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true]
      all_goals try (simp [restColL_run, decoNodeCode, lastCurOfNode]; done)
      · by_cases hz : ctx.1.2.1[r]?.getD 0 = 0
        · simp [hz, decoNodeCode]
        · rcases hm : Option.map (DecoSel.moveSlot g) (ctx.2.1[r]?.getD emptySlots).2.1 with _ | cs
          · simp [hz, hm, optCaseE_run, decoNodeCode]
          · simp [hz, hm, optCaseE_run, splitTrProgram_run T LB Gl leafP LK hleafP hleafW, trHColProgram_run, restColL_run,
              decoNodeCode]
      · by_cases hz : ctx.1.2.1[l]?.getD 0 = 0
        · simp [hz, decoNodeCode]
        · rcases hm : Option.map (DecoSel.moveSlot g) (ctx.2.1[l]?.getD emptySlots).2.2 with _ | cs
          · simp [hz, hm, optCaseE_run, decoNodeCode]
          · simp [hz, hm, optCaseE_run, splitTrProgram_run T LB Gl leafP LK hleafP hleafW, trHColProgram_run, restColL_run,
              decoNodeCode]
  | dual i =>
      simp only [trTCellProgram, trTRaw, ifProgram_run, isNatProgram_run, xTag_run, xA1_run, xJ_run, ltP_run, decoNodeCode]
      by_cases h1 : i < rtabs.length <;> simp [h1, decoNodeCode, lastCurOfNode]
  | deco k i =>
      simp only [trTCellProgram, trTRaw, ifProgram_run, isNatProgram_run, xTag_run, xA1_run, xA2_run, xJ_run, ltP_run, decoNodeCode]
      by_cases h1 : i < rtabs.length <;> simp [h1, decoNodeCode, lastCurOfNode]
  | empty => simp [trTCellProgram, trTRaw, decoNodeCode, lastCurOfNode]
  | letter p => simp [trTCellProgram, trTRaw, decoNodeCode, lastCurOfNode]

/-- The cell program of a transport through a port computes its raw cell. -/
theorem trHCellProgram_run (hleafP : ∀ h s, leafP.run (h, s) = leafCol h s)
    (hleafW : ∀ h s, cw T LB (leafCol h s) ≤ LK * ((swBits (R := R)).size s + 1)) (b : Bool) (N : ℕ) (g : R.Perms)
    (cs : Slot R) (h : R.Perms) (col : Fin M.blocks) (x : RIn T Gl) :
    (trHCellProgram T LB Gl leafP LK clP trFbP b N g cs h col).run x = trHRaw T LB Gl clP trFbP leafCol x b N g cs h col := by
  rcases x with ⟨⟨ctx, rtabs⟩, n⟩
  cases n with
  | cat l r =>
      simp only [trHCellProgram, trHRaw, ifProgram_run, isNatProgram_run, xTag_run, xA1_run, xA2_run, xJ_run, ltP_run, decoNodeCode,
        decide_true, ↓reduceIte]
      by_cases h1 : l < rtabs.length <;> by_cases h2 : r < rtabs.length <;> cases b <;>
        simp [h1, h2, splitTrProgram_run T LB Gl leafP LK hleafP hleafW, trHColProgram_run, decoNodeCode]
  | dual i =>
      simp only [trHCellProgram, trHRaw, ifProgram_run, isNatProgram_run, xTag_run, xA1_run, xJ_run, ltP_run, decoNodeCode]
      by_cases h1 : i < rtabs.length <;> simp [h1, trHColProgram_run, decoNodeCode]
  | deco k i =>
      simp only [trHCellProgram, trHRaw, ifProgram_run, isNatProgram_run, xTag_run, xA1_run, xA2_run, xJ_run, ltP_run, decoNodeCode]
      by_cases h1 : i < rtabs.length <;> simp [h1, trHColProgram_run, decoNodeCode]
  | empty => simp [trHCellProgram, trHRaw, decoNodeCode]
  | letter p => simp [trHCellProgram, trHRaw, decoNodeCode]

end Cell

end SymPlGH.Evaluation.Odd.Record.EvenProg
