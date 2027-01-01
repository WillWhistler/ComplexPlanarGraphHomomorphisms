module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenStripPass
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeSize
public import SymPlGH.Evaluation.Odd.Record.Even.EvenIslandWeight
public import SymPlGH.Evaluation.Odd.Record.Even.EvenIdPass
public import SymPlGH.Evaluation.Odd.Record.Even.EvenTermOpsProgram
public import SymPlGH.Complexity.Structured.FramedListFirstIndex
public import SymPlGH.Complexity.Structured.FixedProgramTable

/-!
# The pass of the stored values of the word subdivisions as a program

See Section 14. The pass of
`EvenStripPass` (`stripTabs`), over any letters `α` and ports `π` with their encodings and a finite list of ports, is a
program over the nodes of the decorated program (`stripPassProgram`). The tables of a node list its inner ports and stored
values at the keys of the list (`pKeys`, `sKeys`), each computed from the tables of the nodes before it, read by the
first index of its key (`ptLookProgram`, `svLookProgram`); a concatenation composes the stored values of its parts (`compValProgram`), a
letter reads the gates and the identities (`letterValProgram`), its letter and selected letters read off the node and the slot
data of the nodes (`nodeLetter`, `nodeSelAt`). One step of the program appends the tables of a node (`nodeTabProgram`,
`nodeTabRaw_eq`); the fold of the steps is the pass (`stripStep_foldl`). On a list of ports closed under the next ports,
the tables of the pass hold ports of the list and stored values of the memo, whose weights grow by at most one per node
(`storedW_stripMemo_le_index`), so the capped fold never reaches its cap and the program runs the pass
(`stripPassProgram_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (DecoProgram DecoNode DecoLetter DecoWord Letter decoNodeBits decoNodeCode)
open SymPlGH.Record.Direct.CompileProg (NB BB LNB ifProgram ifProgram_run decoCodeProgram decoCodeProgram_run lensOf
  lensOf_getD)
open SymPlGH.Complexity.TM2ThreadedListFold

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

/-! ## Encodings -/

section Bits

variable (PT : ProbeTables M hsize Λ val) (LB : LedgerOps Λ) {π : Type} (eπ : BitEncoding π)

/-- The encoding of the tables of a node: its inner ports and its stored values. -/
abbrev ntabBits : BitEncoding (NTab PT π) := prodBitEncoding (listBitEncoding eπ) (listBitEncoding (svBits PT LB))

/-- The encoding of a key of an inner port. -/
abbrev pkeyBits : BitEncoding (Bool × π) := prodBitEncoding BB eπ

variable (R M) in
/-- The encoding of a key of a stored value. -/
abbrev skeyBits : BitEncoding (SKey R M π) :=
  prodBitEncoding BB (prodBitEncoding permsBits (prodBitEncoding permsBits (prodBitEncoding eπ
    (prodBitEncoding permsBits (finBitEncoding M.blocks)))))

end Bits

/-! ## The stored values as programs -/

/-- The table of a family of fixed programs as a function. -/
theorem tableFixedPrograms_run_fun {Input Output : Type} {n : ℕ} (inputEncoding : BitEncoding Input)
    (cell : BitEncoding Output) (programs : Fin n → Program Input Output inputEncoding cell) (input : Input) :
    (tableFixedPrograms inputEncoding cell programs).run input = fun i => (programs i).run input := rfl

section Vals

variable (PT : ProbeTables M hsize Λ val) (LB : LedgerOps Λ)

/-- **The composite of two stored values as a program** (`compVal`). -/
def compValProgram : Program (StripVal PT × StripVal PT) (StripVal PT) (prodBitEncoding (svBits PT LB) (svBits PT LB))
    (svBits PT LB) :=
  let X := prodBitEncoding (svBits PT LB) (svBits PT LB)
  let rest := prodBitEncoding (peBits PT LB) (prodBitEncoding (peBits PT LB) (stabBits PT LB))
  let v₁ : Program (StripVal PT × StripVal PT) (StripVal PT) X (svBits PT LB) := projectFirst _ _
  let v₂ : Program (StripVal PT × StripVal PT) (StripVal PT) X (svBits PT LB) := projectSecond _ _
  let r₂ : Program (StripVal PT × StripVal PT) _ X rest := (projectSecond _ rest).comp v₂
  let at₁ (x : Program (StripVal PT × StripVal PT) PT.Entry X (peBits PT LB)) :
      Program (StripVal PT × StripVal PT) PT.Entry X (peBits PT LB) := (applyEP PT LB).comp (v₁.fanout x)
  ((projectFirst _ rest).comp v₂).fanout
    ((at₁ ((projectFirst _ _).comp r₂)).fanout
      ((at₁ ((projectFirst _ _).comp ((projectSecond _ _).comp r₂))).fanout
        (tableFixedPrograms _ (peBits PT LB) fun r =>
          at₁ ((sTabGetProgram PT LB).comp ((constant _ (finBitEncoding PT.n) r).fanout
            ((projectSecond _ _).comp ((projectSecond _ _).comp r₂)))))))

/-- The program of the composite of strip values returns the composite. -/
@[simp] theorem compValProgram_run (v₁ v₂ : StripVal PT) : (compValProgram PT LB).run (v₁, v₂) = compVal PT v₁ v₂ := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · simp [compValProgram, compVal]
  · simp [compValProgram, compVal]
  · simp [compValProgram, compVal]
  · funext r
    simp [compValProgram, compVal]

/-- **The stored value of the identity at a column, as a program.** -/
def idValProgram {I : Type} {eI : BitEncoding I} (c : Program I (Fin M.blocks) eI (finBitEncoding M.blocks)) :
    Program I (StripVal PT) eI (svBits PT LB) :=
  c.fanout ((constant _ (peBits PT LB) none).fanout ((constant _ (peBits PT LB) (some none)).fanout
    (constant _ (stabBits PT LB) fun r => some (some (1, r)))))

/-- The program of the identity strip value returns it at the column. -/
@[simp] theorem idValProgram_run {I : Type} {eI : BitEncoding I} (c : Program I (Fin M.blocks) eI (finBitEncoding M.blocks))
    (x : I) : (idValProgram PT LB c).run x = idVal PT (c.run x) := rfl

end Vals

/-! ## Reading the tables -/

section Look

variable (PT : ProbeTables M hsize Λ val) (LB : LedgerOps Λ) {π : Type} [DecidableEq π]
  (eπ : BitEncoding π) (ports : List π) {I : Type} {eI : BitEncoding I}

/-- **The inner port after a node, read off the tables, as a program** (`ptLook`). -/
def ptLookProgram (tabs : Program I (List (NTab PT π)) eI (listBitEncoding (ntabBits PT LB eπ))) (i : Program I ℕ eI NB)
    (b : Program I Bool eI BB) (Q : Program I π eI eπ) : Program I π eI eπ :=
  let l : Program I (List π) eI (listBitEncoding eπ) := (projectFirst _ _).comp (getDP i tabs ([], []))
  let idx : Program I ℕ eI NB := (firstIndexFramedList (pkeyBits eπ)).comp
    ((b.fanout Q).fanout (constant _ (listBitEncoding (pkeyBits eπ)) (pKeys ports)))
  optCaseE ((selectOptionalFramedList eπ).comp (idx.fanout l)) (projectFirst _ _) Q

/-- The lookup program of stored ports returns the stored port of the node at the side and the port. -/
theorem ptLookProgram_run (tabs : Program I (List (NTab PT π)) eI (listBitEncoding (ntabBits PT LB eπ)))
    (i : Program I ℕ eI NB) (b : Program I Bool eI BB) (Q : Program I π eI eπ) (x : I) :
    (ptLookProgram PT LB eπ ports tabs i b Q).run x = ptLook PT ports (tabs.run x) (i.run x) (b.run x) (Q.run x) := by
  unfold ptLookProgram ptLook
  rw [optCaseE_run]
  simp only [Program.comp_run, Program.fanout_run, firstIndexFramedList_run, constant_run, getDP_run,
    projectFirst_run, selectOptionalFramedList_run, List.getD_eq_getElem?_getD]
  cases ((tabs.run x).getD (i.run x) ([], [])).1[(pKeys ports).idxOf (b.run x, Q.run x)]? <;> rfl

/-- **The stored value of a node at a key, read off the tables, as a program** (`svLook`). -/
def svLookProgram (tabs : Program I (List (NTab PT π)) eI (listBitEncoding (ntabBits PT LB eπ))) (i : Program I ℕ eI NB)
    (k : Program I (SKey R M π) eI (skeyBits R M eπ)) : Program I (StripVal PT) eI (svBits PT LB) :=
  let l : Program I (List (StripVal PT)) eI (listBitEncoding (svBits PT LB)) :=
    (projectSecond _ _).comp (getDP i tabs ([], []))
  let idx : Program I ℕ eI NB := (firstIndexFramedList (skeyBits R M eπ)).comp
    (k.fanout (constant _ (listBitEncoding (skeyBits R M eπ)) (sKeys R M ports)))
  let col : Program I (Fin M.blocks) eI (finBitEncoding M.blocks) :=
    (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp
      ((projectSecond _ _).comp k))))
  optCaseE ((selectOptionalFramedList (svBits PT LB)).comp (idx.fanout l)) (projectFirst _ _) (idValProgram PT LB col)

/-- The lookup program of stored values returns the stored value of the node at the key. -/
theorem svLookProgram_run (tabs : Program I (List (NTab PT π)) eI (listBitEncoding (ntabBits PT LB eπ)))
    (i : Program I ℕ eI NB) (k : Program I (SKey R M π) eI (skeyBits R M eπ)) (x : I) :
    (svLookProgram PT LB eπ ports tabs i k).run x = svLook PT ports (tabs.run x) (i.run x) (k.run x) := by
  unfold svLookProgram svLook
  rw [optCaseE_run]
  simp only [Program.comp_run, Program.fanout_run, firstIndexFramedList_run, constant_run, getDP_run,
    projectSecond_run, selectOptionalFramedList_run, idValProgram_run, List.getD_eq_getElem?_getD]
  cases ((tabs.run x).getD (i.run x) ([], [])).2[(sKeys R M ports).idxOf (k.run x)]? <;> rfl

end Look

/-! ## The steps of the pass -/

section Step

variable (R) in
/-- **The context of the pass**: the program with the lengths of its nodes and the values of the decorations, and the
slot data of the nodes. -/
abbrev PassCtx := DCtx R × List (NodeSlots R)

variable (R) in
/-- The encoding of the context of the pass. -/
abbrev passCtxBits : BitEncoding (PassCtx R) := prodBitEncoding (dctxBits R) (listBitEncoding nodeSlotsBits)

variable (PT : ProbeTables M hsize Λ val) (LB : LedgerOps Λ) {α π : Type} [DecidableEq π]
  (eα : BitEncoding α) (eπ : BitEncoding π) (ports : List π)
  (nextPort : α → π → π) (wl : Letter → α)
  (sF sD : (Σ a : Fin R.letters, Fin (R.readerCount a)) → (Σ a : Fin R.letters, Fin (R.readerCount a)))
  (gateE : α → π → R.Perms → PT.LEntry)
  (idE : (Σ a : Fin R.letters, Fin (R.readerCount a)) → R.Perms → Fin M.blocks → PT.Entry) (tC : R.Perms)

/-! ### The model of a step -/

/-- The letter of a letter node in an orientation. -/
def nodeLetter : DecoNode → Bool → Letter
  | .letter p, b => (p.1.1, p.1.2 == b)
  | _, _ => (0, false)

/-- The selected letter of the letter of node `j` under a member, in an orientation, read off the slot data. -/
def nodeSelAt (sl : List (NodeSlots R)) (j : ℕ) (g : R.Perms) (b : Bool) :
    Option (Σ a : Fin R.letters, Fin (R.readerCount a)) :=
  (denToks sl [refTok j g b])[0]?

/-- **The inner port after a node at a key**, from the tables of the nodes before it and the node (the model of the
step). -/
def portStepRaw (tabs : List (NTab PT π)) (n : DecoNode) (b : Bool) (Q : π) : π :=
  match n with
  | .cat l r =>
      if l < tabs.length then
        if r < tabs.length then
          (if b then ptLook PT ports tabs r b (ptLook PT ports tabs l b Q)
          else ptLook PT ports tabs l b (ptLook PT ports tabs r b Q))
        else ptLook PT ports tabs l b Q
      else if r < tabs.length then ptLook PT ports tabs r b Q else Q
  | .dual i => if i < tabs.length then ptLook PT ports tabs i (!b) Q else Q
  | .deco _ i => if i < tabs.length then ptLook PT ports tabs i b Q else Q
  | .letter p => nextPort (wl (nodeLetter (.letter p) b)) Q
  | .empty => Q

/-- **The stored value of a node at a key**, from the context, the tables of the nodes before it and the node (the
model of the step). -/
def valStepRaw (C : PassCtx R) (tabs : List (NTab PT π)) (n : DecoNode) (k : SKey R M π) : StripVal PT :=
  match k with
  | (b, g, g', Q, h, c) =>
    match n with
    | .cat l r =>
        if l < tabs.length then
          if r < tabs.length then
            (if b then
              (if C.1.2.1.getD l 0 = 0 then svLook PT ports tabs r (b, g, g', Q, h, c)
              else compVal PT (svLook PT ports tabs l (b, g, g', Q, h, c))
                (svLook PT ports tabs r (b, g, g', ptLook PT ports tabs l b Q, 1,
                  (svLook PT ports tabs l (b, g, g', Q, h, c)).1)))
            else
              (if C.1.2.1.getD r 0 = 0 then svLook PT ports tabs l (b, g, g', Q, h, c)
              else compVal PT (svLook PT ports tabs r (b, g, g', Q, h, c))
                (svLook PT ports tabs l (b, g, g', ptLook PT ports tabs r b Q, 1,
                  (svLook PT ports tabs r (b, g, g', Q, h, c)).1))))
          else svLook PT ports tabs l (b, g, g', Q, h, c)
        else if r < tabs.length then svLook PT ports tabs r (b, g, g', Q, h, c) else idVal PT c
    | .dual i => if i < tabs.length then svLook PT ports tabs i (!b, g, g', Q, h, c) else idVal PT c
    | .deco hd i =>
        if i < tabs.length then
          svLook PT ports tabs i (b, g * C.1.2.2.getD hd 1, g' * C.1.2.2.getD hd 1, Q, h, c)
        else idVal PT c
    | .letter p =>
        match nodeSelAt C.2 tabs.length g b, nodeSelAt C.2 tabs.length g' (!b) with
        | some f, some e => letterVal PT gateE idE tC (wl (nodeLetter (.letter p) b)) Q (sF f) (sD e) h c
        | _, _ => idVal PT c
    | .empty => idVal PT c

/-- **The tables of a node** from the context, the tables of the nodes before it and the node (the model of the
step). -/
def nodeTabRaw (C : PassCtx R) (tabs : List (NTab PT π)) (n : DecoNode) : NTab PT π :=
  ((pKeys ports).map fun q => portStepRaw PT ports nextPort wl tabs n q.1 q.2,
    (sKeys R M ports).map fun k => valStepRaw PT ports wl sF sD gateE idE tC C tabs n k)

/-! ### The programs of a step -/

variable (π) in
/-- The input of a step: the context, the tables of the nodes before it and the node. -/
abbrev StIn := (PassCtx R × List (NTab PT π)) × DecoNode

/-- The encoding of the input of a step. -/
abbrev stinBits : BitEncoding (StIn PT π) :=
  prodBitEncoding (prodBitEncoding (passCtxBits R) (listBitEncoding (ntabBits PT LB eπ))) decoNodeBits

local notation "SX" => stinBits PT LB eπ
local notation "SI" => StIn PT π

/-- The tables of the nodes before the node of a step. -/
def stTabs : Program SI (List (NTab PT π)) SX (listBitEncoding (ntabBits PT LB eπ)) :=
  (projectSecond _ _).comp (projectFirst _ _)

/-- The index of the node of a step: the number of tables before it. -/
def stJ : Program SI ℕ SX NB := (lengthFramedList _).comp (stTabs PT LB eπ)

/-- The lengths of the nodes. -/
def stLens : Program SI (List ℕ) SX LNB :=
  (projectFirst _ _).comp ((projectSecond _ _).comp ((projectFirst _ _).comp ((projectFirst _ _).comp
    (projectFirst _ _))))

/-- The values of the decorations. -/
def stVals : Program SI (List R.Perms) SX (listBitEncoding permsBits) :=
  (projectSecond _ _).comp ((projectSecond _ _).comp ((projectFirst _ _).comp ((projectFirst _ _).comp
    (projectFirst _ _))))

/-- The slot data of the nodes. -/
def stSl : Program SI (List (NodeSlots R)) SX (listBitEncoding nodeSlotsBits) :=
  (projectSecond _ _).comp ((projectFirst _ _).comp (projectFirst _ _))

/-- The code of the node of a step. -/
def stCode : Program SI (ℕ × ℕ × ℕ × ℕ × Bool) SX SymPlGH.Record.Direct.CompileProg.dCB :=
  decoCodeProgram.comp (projectSecond _ _)

/-- The tag of the node. -/
def stTag : Program SI ℕ SX NB := (projectFirst _ _).comp (stCode PT LB eπ)
/-- The first field of the node. -/
def stA1 : Program SI ℕ SX NB := (projectFirst _ _).comp ((projectSecond _ _).comp (stCode PT LB eπ))
/-- The second field of the node. -/
def stA2 : Program SI ℕ SX NB :=
  (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp (stCode PT LB eπ)))
/-- The orientation field of the node. -/
def stO : Program SI Bool SX BB :=
  (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp
    (stCode PT LB eπ))))

omit [DecidableEq π] in
/-- The program reading the tables of a pass input returns them. -/
@[simp] theorem stTabs_run (x : SI) : (stTabs PT LB eπ).run x = x.1.2 := rfl
omit [DecidableEq π] in
/-- The program of the current node index returns the number of tables computed so far. -/
@[simp] theorem stJ_run (x : SI) : (stJ PT LB eπ).run x = x.1.2.length := by simp [stJ]
omit [DecidableEq π] in
/-- The program reading the node lengths of the context returns them. -/
@[simp] theorem stLens_run (x : SI) : (stLens PT LB eπ).run x = x.1.1.1.2.1 := rfl
omit [DecidableEq π] in
/-- The program reading the decoration values of the context returns them. -/
@[simp] theorem stVals_run (x : SI) : (stVals PT LB eπ).run x = x.1.1.1.2.2 := rfl
omit [DecidableEq π] in
/-- The program reading the node slots returns them. -/
@[simp] theorem stSl_run (x : SI) : (stSl PT LB eπ).run x = x.1.1.2 := rfl
omit [DecidableEq π] in
/-- The program of the tag of the current node returns the tag of its code. -/
@[simp] theorem stTag_run (x : SI) : (stTag PT LB eπ).run x = (decoNodeCode x.2).1 := by
  simp [stTag, stCode]
omit [DecidableEq π] in
/-- The program of the first argument of the current node returns it. -/
@[simp] theorem stA1_run (x : SI) : (stA1 PT LB eπ).run x = (decoNodeCode x.2).2.1 := by
  simp [stA1, stCode]
omit [DecidableEq π] in
/-- The program of the second argument of the current node returns it. -/
@[simp] theorem stA2_run (x : SI) : (stA2 PT LB eπ).run x = (decoNodeCode x.2).2.2.1 := by
  simp [stA2, stCode]
omit [DecidableEq π] in
/-- The program of the side flag of the current node returns it. -/
@[simp] theorem stO_run (x : SI) : (stO PT LB eπ).run x = (decoNodeCode x.2).2.2.2.2 := by
  simp [stO, stCode]

/-- **The letter of a letter node in an orientation**, as a program: the letter of the node, its orientation compared
with `b`. -/
def stLetter (b : Bool) : Program SI Letter SX letterBits :=
  (stA1 PT LB eπ).fanout ((ofFiniteDomain BB BB fun o => o == b).comp (stO PT LB eπ))

omit [DecidableEq π] in
/-- The program of the letter of the current node returns its letter and whether its side flag equals `b`. -/
@[simp] theorem stLetter_run (b : Bool) (x : SI) :
    (stLetter PT LB eπ b).run x = ((decoNodeCode x.2).2.1, (decoNodeCode x.2).2.2.2.2 == b) := by
  simp [stLetter]

/-- The selected letter of the letter of the node of a step under a member, in an orientation, as a program. -/
def stSel (g : R.Perms) (b : Bool) :
    Program SI (Option (Σ a : Fin R.letters, Fin (R.readerCount a))) SX (optionBitEncoding slotBits) :=
  (selectOptionalFramedList slotBits).comp ((constant _ NB 0).fanout (denToksProgram.comp
    ((singleProgram (mkTok (constant _ NB 1) (constant _ swBits []) (stJ PT LB eπ) (constant _ permsBits g)
      (constant _ BB b))).fanout (stSl PT LB eπ))))

omit [DecidableEq π] in
/-- The program of the selection of the current node returns its selection at the label and the side. -/
@[simp] theorem stSel_run (g : R.Perms) (b : Bool) (x : SI) :
    (stSel PT LB eπ g b).run x = nodeSelAt x.1.1.2 x.1.2.length g b := by
  simp [stSel, nodeSelAt, refTok, selectOptionalFramedList_run]

variable (nextPortP : Program (α × π) π (prodBitEncoding eα eπ) eπ) (wlP : Program Letter α letterBits eα)
  (sFP sDP : Program (Σ a : Fin R.letters, Fin (R.readerCount a)) (Σ a : Fin R.letters, Fin (R.readerCount a))
    slotBits slotBits)
  (gateEP : Program (α × π × R.Perms) PT.LEntry (prodBitEncoding eα (prodBitEncoding eπ permsBits)) (plBits PT LB))
  (idEP : Program ((Σ a : Fin R.letters, Fin (R.readerCount a)) × R.Perms × Fin M.blocks) PT.Entry
    (prodBitEncoding slotBits (prodBitEncoding permsBits (finBitEncoding M.blocks))) (peBits PT LB))

/-- **The inner port after the node of a step at a key** (`portStep`), as a program. -/
def portStepProgram (q : Bool × π) : Program SI π SX eπ :=
  let j := stJ PT LB eπ
  let Q : Program SI π SX eπ := constant _ eπ q.2
  let pt (i : Program SI ℕ SX NB) (bb : Bool) (Q' : Program SI π SX eπ) : Program SI π SX eπ :=
    ptLookProgram PT LB eπ ports (stTabs PT LB eπ) i (constant _ BB bb) Q'
  let a1 := stA1 PT LB eπ
  let a2 := stA2 PT LB eπ
  let tag := stTag PT LB eπ
  let catP : Program SI π SX eπ :=
    if q.1 then pt a2 q.1 (pt a1 q.1 Q) else pt a1 q.1 (pt a2 q.1 Q)
  ifProgram (isNatProgram tag 2) (ifProgram (ltP a1 j) (ifProgram (ltP a2 j) catP (pt a1 q.1 Q)) (ifProgram (ltP a2 j) (pt a2 q.1 Q) Q))
    (ifProgram (isNatProgram tag 3) (ifProgram (ltP a1 j) (pt a1 (!q.1) Q) Q)
      (ifProgram (isNatProgram tag 4) (ifProgram (ltP a2 j) (pt a2 q.1 Q) Q)
        (ifProgram (isNatProgram tag 1) (nextPortP.comp ((wlP.comp (stLetter PT LB eπ q.1)).fanout Q)) Q)))

/-- **The stored value of one letter as a program** (`letterVal`), from programs for the letter, the port, the far and
dual selected letters, the twist and the column. -/
def letterValProgram {I : Type} {eI : BitEncoding I} (a : Program I α eI eα) (Q : Program I π eI eπ)
    (f d : Program I (Σ a : Fin R.letters, Fin (R.readerCount a)) eI slotBits) (h : Program I R.Perms eI permsBits)
    (c : Program I (Fin M.blocks) eI (finBitEncoding M.blocks)) : Program I (StripVal PT) eI (svBits PT LB) :=
  let G : Program I PT.LEntry eI (plBits PT LB) := gateEP.comp (a.fanout (Q.fanout h))
  let F : Program I (Fin M.blocks → PT.Entry) eI (pcolBits PT LB) :=
    pColTableProgram PT LB fun c₂ => idEP.comp (f.fanout ((constant _ permsBits tC).fanout
      (constant _ (finBitEncoding M.blocks) c₂)))
  let e : Program I PT.Entry eI (peBits PT LB) :=
    idEP.comp (d.fanout ((constant _ permsBits 1).fanout c))
  let at₁ (y : Program I PT.Entry eI (peBits PT LB)) : Program I PT.Entry eI (peBits PT LB) :=
    (pCompEP PT LB).comp (G.fanout ((pTensEP PT LB).comp (F.fanout y)))
  let lr := prodBitEncoding LB.bits (finBitEncoding PT.n)
  let J := prodBitEncoding lr (prodBitEncoding (optionBitEncoding lr) eI)
  let gr : Program ((Λ × Fin PT.n) × (Option (Λ × Fin PT.n) × I)) (Λ × Fin PT.n) J lr := projectFirst _ _
  let inp : Program ((Λ × Fin PT.n) × (Option (Λ × Fin PT.n) × I)) I J eI :=
    (projectSecond _ _).comp (projectSecond _ _)
  let yP : Program ((Λ × Fin PT.n) × (Option (Λ × Fin PT.n) × I)) PT.Entry J (peBits PT LB) :=
    (optionSome _).comp ((optionSome _).comp gr)
  let atI (x : Program ((Λ × Fin PT.n) × (Option (Λ × Fin PT.n) × I)) PT.Entry J (peBits PT LB)) :
      Program ((Λ × Fin PT.n) × (Option (Λ × Fin PT.n) × I)) PT.Entry J (peBits PT LB) :=
    (pCompEP PT LB).comp ((G.comp inp).fanout ((pTensEP PT LB).comp ((F.comp inp).fanout
      ((pTensEP PT LB).comp ((pColTableProgram PT LB fun _ => x).fanout yP)))))
  let some₂ : Program ((Λ × Fin PT.n) × (Option (Λ × Fin PT.n) × I)) (StripVal PT) J (svBits PT LB) :=
    ((ofFiniteDomain (finBitEncoding PT.n) (finBitEncoding M.blocks) PT.outLeft).comp
        ((projectSecond _ _).comp gr)).fanout
      ((atI (constant _ (peBits PT LB) none)).fanout ((atI (constant _ (peBits PT LB) (some none))).fanout
        (tableFixedPrograms _ (peBits PT LB) fun r => atI (constant _ (peBits PT LB) (some (some (1, r)))))))
  let other : Program I (StripVal PT) eI (svBits PT LB) :=
    c.fanout ((at₁ e).fanout ((at₁ e).fanout (tableFixedPrograms _ (peBits PT LB) fun _ => at₁ e)))
  optCaseE e (optCaseE (projectFirst _ _) some₂ (other.comp (projectSecond _ _))) other

omit [DecidableEq π] in
/-- The program of the strip value of one letter computes that strip value, given programs of the gates and the
identity entries. -/
theorem letterValProgram_run (hgate : ∀ a Q h, gateEP.run (a, Q, h) = gateE a Q h)
    (hid : ∀ s t c, idEP.run (s, t, c) = idE s t c) {I : Type} {eI : BitEncoding I} (a : Program I α eI eα)
    (Q : Program I π eI eπ) (f d : Program I (Σ a : Fin R.letters, Fin (R.readerCount a)) eI slotBits)
    (h : Program I R.Perms eI permsBits) (c : Program I (Fin M.blocks) eI (finBitEncoding M.blocks)) (x : I) :
    (letterValProgram PT LB eα eπ tC gateEP idEP a Q f d h c).run x =
      letterVal PT gateE idE tC (a.run x) (Q.run x) (f.run x) (d.run x) (h.run x) (c.run x) := by
  unfold letterValProgram letterVal
  rw [optCaseE_run]
  simp only [Program.comp_run, Program.fanout_run, constant_run, hid]
  rcases hd : idE (d.run x) 1 (c.run x) with _ | _ | ⟨g₂, r'⟩
  · simp [pCompEP_run, pTensEP_run, hgate, hid, pColTableProgram_run, hd, tableFixedPrograms_run_fun]
  · simp only
    rw [optCaseE_run]
    simp [pCompEP_run, pTensEP_run, hgate, hid, pColTableProgram_run, hd, tableFixedPrograms_run_fun]
  · simp only
    rw [optCaseE_run]
    simp [pCompEP_run, pTensEP_run, hgate, hid, pColTableProgram_run, tableFixedPrograms_run_fun]

/-- **The stored value of the node of a step at a key** (`valStep`), as a program. -/
def valStepProgram (k : SKey R M π) : Program SI (StripVal PT) SX (svBits PT LB) :=
  let j := stJ PT LB eπ
  let a1 := stA1 PT LB eπ
  let a2 := stA2 PT LB eπ
  let tag := stTag PT LB eπ
  let kC : Program SI (SKey R M π) SX (skeyBits R M eπ) := constant _ _ k
  let sv (i : Program SI ℕ SX NB) (kk : Program SI (SKey R M π) SX (skeyBits R M eπ)) :
      Program SI (StripVal PT) SX (svBits PT LB) := svLookProgram PT LB eπ ports (stTabs PT LB eπ) i kk
  let idV : Program SI (StripVal PT) SX (svBits PT LB) := constant _ _ (idVal PT k.2.2.2.2.2)
  let inner (first second : Program SI ℕ SX NB) : Program SI (StripVal PT) SX (svBits PT LB) :=
    let v₁ := sv first kC
    let k₂ : Program SI (SKey R M π) SX (skeyBits R M eπ) :=
      (constant _ BB k.1).fanout ((constant _ permsBits k.2.1).fanout ((constant _ permsBits k.2.2.1).fanout
        ((ptLookProgram PT LB eπ ports (stTabs PT LB eπ) first (constant _ BB k.1) (constant _ eπ k.2.2.2.1)).fanout
          ((constant _ permsBits 1).fanout ((projectFirst _ _).comp v₁)))))
    ifProgram (isNatProgram (getDP first (stLens PT LB eπ) 0) 0) (sv second kC)
      ((compValProgram PT LB).comp (v₁.fanout (sv second k₂)))
  let catP : Program SI (StripVal PT) SX (svBits PT LB) := if k.1 then inner a1 a2 else inner a2 a1
  let kDual : Program SI (SKey R M π) SX (skeyBits R M eπ) := constant _ _ (!k.1, k.2)
  let dv : Program SI R.Perms SX permsBits := getDP a1 (stVals PT LB eπ) 1
  let kDeco : Program SI (SKey R M π) SX (skeyBits R M eπ) :=
    (constant _ BB k.1).fanout ((permMulProgram.comp ((constant _ permsBits k.2.1).fanout dv)).fanout
      ((permMulProgram.comp ((constant _ permsBits k.2.2.1).fanout dv)).fanout
        (constant _ (prodBitEncoding eπ (prodBitEncoding permsBits (finBitEncoding M.blocks))) k.2.2.2)))
  let SL := Σ a : Fin R.letters, Fin (R.readerCount a)
  let inp : Program (SL × (SL × SI)) SI (prodBitEncoding slotBits (prodBitEncoding slotBits SX)) SX :=
    (projectSecond _ _).comp (projectSecond _ _)
  let both : Program (SL × (SL × SI)) (StripVal PT) (prodBitEncoding slotBits (prodBitEncoding slotBits SX))
      (svBits PT LB) :=
    letterValProgram PT LB eα eπ tC gateEP idEP (wlP.comp ((stLetter PT LB eπ k.1).comp inp)) (constant _ eπ k.2.2.2.1)
      (sFP.comp ((projectFirst _ _).comp (projectSecond _ _))) (sDP.comp (projectFirst _ _))
      (constant _ permsBits k.2.2.2.2.1) (constant _ (finBitEncoding M.blocks) k.2.2.2.2.2)
  let letterP : Program SI (StripVal PT) SX (svBits PT LB) :=
    optCaseE (stSel PT LB eπ k.2.1 k.1) (optCaseE ((stSel PT LB eπ k.2.2.1 (!k.1)).comp (projectSecond _ _)) both
      (idV.comp (projectSecond _ _))) idV
  ifProgram (isNatProgram tag 2) (ifProgram (ltP a1 j) (ifProgram (ltP a2 j) catP (sv a1 kC)) (ifProgram (ltP a2 j) (sv a2 kC) idV))
    (ifProgram (isNatProgram tag 3) (ifProgram (ltP a1 j) (sv a1 kDual) idV)
      (ifProgram (isNatProgram tag 4) (ifProgram (ltP a2 j) (sv a2 kDeco) idV)
        (ifProgram (isNatProgram tag 1) letterP idV)))

/-- **The tables of the node of a step** (`nodeTab`), as a program. -/
def nodeTabProgram : Program SI (NTab PT π) SX (ntabBits PT LB eπ) :=
  (listFixedPrograms _ eπ ((pKeys ports).map fun q => portStepProgram PT LB eα eπ ports nextPortP wlP q)).fanout
    (listFixedPrograms _ (svBits PT LB) ((sKeys R M ports).map fun k =>
      valStepProgram PT LB eα eπ ports tC wlP sFP sDP gateEP idEP k))

/-- **One step of the pass**: the context kept and the tables of the node appended. -/
def stripPassStepProgram : Program SI (PassCtx R × List (NTab PT π)) SX
    (prodBitEncoding (passCtxBits R) (listBitEncoding (ntabBits PT LB eπ))) :=
  let st : Program SI (PassCtx R × List (NTab PT π)) SX
      (prodBitEncoding (passCtxBits R) (listBitEncoding (ntabBits PT LB eπ))) := projectFirst _ decoNodeBits
  ((projectFirst (passCtxBits R) _).comp st).fanout (appP ((projectSecond (passCtxBits R) _).comp st)
    (singleProgram (nodeTabProgram PT LB eα eπ ports tC nextPortP wlP sFP sDP gateEP idEP)))

variable {nextPort wl sF sD gateE idE nextPortP wlP sFP sDP gateEP idEP}

/-- The program of a stored port of a node computes the raw stored port. -/
theorem portStepProgram_run (hnext : ∀ a Q, nextPortP.run (a, Q) = nextPort a Q) (hwl : ∀ x, wlP.run x = wl x)
    (q : Bool × π) (C : PassCtx R) (tabs : List (NTab PT π)) (n : DecoNode) :
    (portStepProgram PT LB eα eπ ports nextPortP wlP q).run ((C, tabs), n) =
      portStepRaw PT ports nextPort wl tabs n q.1 q.2 := by
  obtain ⟨b, Q⟩ := q
  cases n with
  | empty => simp [portStepProgram, portStepRaw, decoNodeCode]
  | letter p =>
      obtain ⟨⟨x, o⟩, ⟨y, z⟩⟩ := p
      simp [portStepProgram, portStepRaw, decoNodeCode, nodeLetter, hnext, hwl]
  | cat l r =>
      simp only [portStepProgram, portStepRaw, ifProgram_run, isNatProgram_run, stTag_run, stA1_run, stA2_run, stJ_run, ltP_run,
        decoNodeCode, decide_true, ↓reduceIte]
      by_cases h1 : l < tabs.length <;> by_cases h2 : r < tabs.length <;> cases b <;>
        simp [h1, h2, ptLookProgram_run, decoNodeCode]
  | dual i =>
      simp only [portStepProgram, portStepRaw, ifProgram_run, isNatProgram_run, stTag_run, stA1_run, stJ_run, ltP_run, decoNodeCode]
      by_cases h1 : i < tabs.length <;> simp [h1, ptLookProgram_run, decoNodeCode]
  | deco hd i =>
      simp only [portStepProgram, portStepRaw, ifProgram_run, isNatProgram_run, stTag_run, stA2_run, stJ_run, ltP_run, decoNodeCode]
      by_cases h1 : i < tabs.length <;> simp [h1, ptLookProgram_run, decoNodeCode]

/-- The program of a stored value of a node computes the raw stored value. -/
theorem valStepProgram_run (hgate : ∀ a Q h, gateEP.run (a, Q, h) = gateE a Q h)
    (hid : ∀ s t c, idEP.run (s, t, c) = idE s t c) (hwl : ∀ x, wlP.run x = wl x) (hsF : ∀ s, sFP.run s = sF s)
    (hsD : ∀ s, sDP.run s = sD s) (k : SKey R M π) (C : PassCtx R) (tabs : List (NTab PT π)) (n : DecoNode) :
    (valStepProgram PT LB eα eπ ports tC wlP sFP sDP gateEP idEP k).run ((C, tabs), n) =
      valStepRaw PT ports wl sF sD gateE idE tC C tabs n k := by
  obtain ⟨b, g, g', Q, h, c⟩ := k
  cases n with
  | empty => simp [valStepProgram, valStepRaw, decoNodeCode]
  | letter p =>
      obtain ⟨⟨x, o⟩, ⟨y, z⟩⟩ := p
      simp only [valStepProgram, valStepRaw, ifProgram_run, isNatProgram_run, stTag_run, decoNodeCode, Nat.reduceEqDiff, decide_false,
        decide_true, Bool.false_eq_true, ↓reduceIte, optCaseE_run, stSel_run, Program.comp_run, projectSecond_run]
      rcases nodeSelAt C.2 tabs.length g b with _ | f <;> rcases nodeSelAt C.2 tabs.length g' (!b) with _ | e <;>
        simp [letterValProgram_run PT LB eα eπ gateE idE tC gateEP idEP hgate hid, hwl, hsF, hsD, nodeLetter, decoNodeCode]
  | cat l r =>
      simp only [valStepProgram, valStepRaw, ifProgram_run, isNatProgram_run, stTag_run, stA1_run, stA2_run, stJ_run, ltP_run,
        decoNodeCode, decide_true, ↓reduceIte]
      by_cases h1 : l < tabs.length <;> by_cases h2 : r < tabs.length <;> cases b <;>
        simp [h1, h2, svLookProgram_run, ptLookProgram_run, getDP_run, decoNodeCode]
  | dual i =>
      simp only [valStepProgram, valStepRaw, ifProgram_run, isNatProgram_run, stTag_run, stA1_run, stJ_run, ltP_run, decoNodeCode]
      by_cases h1 : i < tabs.length <;> simp [h1, svLookProgram_run, decoNodeCode]
  | deco hd i =>
      simp only [valStepProgram, valStepRaw, ifProgram_run, isNatProgram_run, stTag_run, stA1_run, stA2_run, stJ_run, ltP_run,
        decoNodeCode]
      by_cases h1 : i < tabs.length <;> simp [h1, svLookProgram_run, getDP_run, decoNodeCode]

/-- The program of the table of a node computes the node table. -/
theorem nodeTabProgram_run (hnext : ∀ a Q, nextPortP.run (a, Q) = nextPort a Q)
    (hgate : ∀ a Q h, gateEP.run (a, Q, h) = gateE a Q h) (hid : ∀ s t c, idEP.run (s, t, c) = idE s t c)
    (hwl : ∀ x, wlP.run x = wl x) (hsF : ∀ s, sFP.run s = sF s) (hsD : ∀ s, sDP.run s = sD s) (C : PassCtx R)
    (tabs : List (NTab PT π)) (n : DecoNode) :
    (nodeTabProgram PT LB eα eπ ports tC nextPortP wlP sFP sDP gateEP idEP).run ((C, tabs), n) =
      nodeTabRaw PT ports nextPort wl sF sD gateE idE tC C tabs n := by
  simp only [nodeTabProgram, nodeTabRaw, Program.fanout_run, listFixedPrograms_run, List.map_map, Function.comp_def]
  congr 1
  · exact List.map_congr_left fun q _ => portStepProgram_run PT LB eα eπ ports hnext hwl q C tabs n
  · exact List.map_congr_left fun k _ =>
      valStepProgram_run PT LB eα eπ ports tC hgate hid hwl hsF hsD k C tabs n

/-- One step of the pass program appends the table of the next node. -/
theorem stripPassStepProgram_run (hnext : ∀ a Q, nextPortP.run (a, Q) = nextPort a Q)
    (hgate : ∀ a Q h, gateEP.run (a, Q, h) = gateE a Q h) (hid : ∀ s t c, idEP.run (s, t, c) = idE s t c)
    (hwl : ∀ x, wlP.run x = wl x) (hsF : ∀ s, sFP.run s = sF s) (hsD : ∀ s, sDP.run s = sD s) (C : PassCtx R)
    (tabs : List (NTab PT π)) (n : DecoNode) :
    (stripPassStepProgram PT LB eα eπ ports tC nextPortP wlP sFP sDP gateEP idEP).run ((C, tabs), n) =
      (C, tabs ++ [nodeTabRaw PT ports nextPort wl sF sD gateE idE tC C tabs n]) := by
  simp only [stripPassStepProgram, Program.fanout_run, Program.comp_run, projectFirst_run, projectSecond_run, appP_run,
    singleProgram_run]
  rw [nodeTabProgram_run PT LB eα eπ ports tC hnext hgate hid hwl hsF hsD]

end Step

/-! ## The model of a step is the step of the pass -/

section Model

variable {PT : ProbeTables M hsize Λ val} {α π : Type} [DecidableEq π] {ports : List π}
  {nextPort : α → π → π} {wl : Letter → α}
  {sF sD : (Σ a : Fin R.letters, Fin (R.readerCount a)) → (Σ a : Fin R.letters, Fin (R.readerCount a))}
  {gateE : α → π → R.Perms → PT.LEntry}
  {idE : (Σ a : Fin R.letters, Fin (R.readerCount a)) → R.Perms → Fin M.blocks → PT.Entry} {tC : R.Perms}

/-- The letters of a letter node in an orientation. -/
theorem decoWordAt_letter {P : DecoProgram} {j : ℕ} {p : Letter × (ℕ × ℕ)} (hn : P.node j = .letter p) (b : Bool) :
    decoWordAt P j b = [if b then (p.1, p.2, []) else DecoLetter.dual (p.1, p.2, [])] := by
  rw [decoWordAt_of_read hn]
  cases b <;> simp [DecoNode.read]

/-- The letter of a letter node read off its code is the letter of its word. -/
theorem nodeLetter_eq (p : Letter × (ℕ × ℕ)) (b : Bool) :
    nodeLetter (.letter p) b = (if b then ((p.1, p.2, []) : DecoLetter) else DecoLetter.dual (p.1, p.2, [])).1 := by
  obtain ⟨⟨x, o⟩, yz⟩ := p
  cases b <;> cases o <;> rfl

/-- **The model of a step at the next node is the step of the pass**, at a context fitting the program and the
reading with the slot data of the program. -/
theorem nodeTabRaw_eq (D : DecoReading R) {K : ℕ} (hK : 1 ≤ K) (C : PassCtx R) (hC : C.1.Fits D)
    (hsl : ∀ j, C.2.getD j emptySlots = wordSlots K D (C.1.1.word j)) (tabs : List (NTab PT π)) :
    nodeTabRaw PT ports nextPort wl sF sD gateE idE tC C tabs (C.1.1.node tabs.length) =
      nodeTab PT C.1.1 D nextPort wl sF sD gateE idE tC ports tabs tabs.length := by
  obtain ⟨⟨P, lens, vals⟩, sl⟩ := C
  obtain ⟨hlens, hvals⟩ := hC
  simp only at hlens hvals hsl ⊢
  subst hlens
  unfold nodeTabRaw nodeTab
  have hL : ∀ j, (lensOf P).getD j 0 = P.len j := fun j => lensOf_getD P j
  have hsel : ∀ (p : Letter × (ℕ × ℕ)), P.node tabs.length = .letter p → ∀ (g : R.Perms) (b : Bool),
      nodeSelAt sl tabs.length g b =
        some (D.selOf g (if b then (p.1, p.2, []) else DecoLetter.dual (p.1, p.2, []))) := by
    intro p hn g b
    have hlen : P.len tabs.length ≤ K := by rw [len_letter hn]; exact hK
    have e := denToks_tokens K P D sl hsl (.ref tabs.length g b) hlen
    unfold nodeSelAt
    rw [show [refTok tabs.length g b] = (DecoSel.ref (R := R) tabs.length g b).tokens from (tokens_ref _ _ _).symm, e,
      DecoSel.den_ref, decoWordAt_letter hn]
    rfl
  congr 1
  · refine List.map_congr_left fun q _ => ?_
    obtain ⟨b, Q⟩ := q
    unfold portStepRaw portStep
    generalize hn : P.node tabs.length = nd
    cases nd with
    | empty =>
        simp only [stripWord, decoWordAt_empty hn]
        rfl
    | letter p =>
        simp only [stripWord, decoWordAt_letter hn, List.map_cons, List.map_nil, nodeLetter_eq]
        rfl
    | cat l r => rfl
    | dual i => rfl
    | deco hd i => rfl
  · refine List.map_congr_left fun k _ => ?_
    obtain ⟨b, g, g', Q, h, c⟩ := k
    unfold valStepRaw valStep
    generalize hn : P.node tabs.length = nd
    cases nd with
    | empty =>
        simp only [decoWordAt_empty hn]
    | letter p =>
        simp only [decoWordAt_letter hn]
        rw [hsel p hn g b, hsel p hn g' (!b), nodeLetter_eq]
        cases b <;> simp [DecoLetter.dual]
    | cat l r =>
        simp only [hL]
    | dual i => rfl
    | deco hd i =>
        simp only [hvals]

end Model

/-! ## The fold of the steps is the pass -/

section Fold

variable (PT : ProbeTables M hsize Λ val) (LB : LedgerOps Λ) {α π : Type} [DecidableEq π]
  (eα : BitEncoding α) (eπ : BitEncoding π) (ports : List π) (tC : R.Perms)
  {nextPort : α → π → π} {wl : Letter → α}
  {sF sD : (Σ a : Fin R.letters, Fin (R.readerCount a)) → (Σ a : Fin R.letters, Fin (R.readerCount a))}
  {gateE : α → π → R.Perms → PT.LEntry}
  {idE : (Σ a : Fin R.letters, Fin (R.readerCount a)) → R.Perms → Fin M.blocks → PT.Entry}
  {nextPortP : Program (α × π) π (prodBitEncoding eα eπ) eπ} {wlP : Program Letter α letterBits eα}
  {sFP sDP : Program (Σ a : Fin R.letters, Fin (R.readerCount a)) (Σ a : Fin R.letters, Fin (R.readerCount a))
    slotBits slotBits}
  {gateEP : Program (α × π × R.Perms) PT.LEntry (prodBitEncoding eα (prodBitEncoding eπ permsBits)) (plBits PT LB)}
  {idEP : Program ((Σ a : Fin R.letters, Fin (R.readerCount a)) × R.Perms × Fin M.blocks) PT.Entry
    (prodBitEncoding slotBits (prodBitEncoding permsBits (finBitEncoding M.blocks))) (peBits PT LB)}
  (hnext : ∀ a Q, nextPortP.run (a, Q) = nextPort a Q) (hgate : ∀ a Q h, gateEP.run (a, Q, h) = gateE a Q h)
  (hid : ∀ s t c, idEP.run (s, t, c) = idE s t c) (hwl : ∀ x, wlP.run x = wl x) (hsF : ∀ s, sFP.run s = sF s)
  (hsD : ∀ s, sDP.run s = sD s)

include hnext hgate hid hwl hsF hsD in
/-- **The fold of the steps over the first `m` nodes is the pass over them.** -/
theorem stripStep_foldl (D : DecoReading R) {K : ℕ} (hK : 1 ≤ K) (C : PassCtx R) (hC : C.1.Fits D)
    (hsl : ∀ j, C.2.getD j emptySlots = wordSlots K D (C.1.1.word j)) :
    ∀ m, m ≤ C.1.1.length →
      (List.take m C.1.1).foldl
          (fun s n => (stripPassStepProgram PT LB eα eπ ports tC nextPortP wlP sFP sDP gateEP idEP).run (s, n)) (C, []) =
        (C, stripTabs PT C.1.1 D nextPort wl sF sD gateE idE tC ports m)
  | 0, _ => rfl
  | m + 1, hm => by
      rw [List.take_add_one, List.foldl_append, stripStep_foldl D hK C hC hsl m (by omega),
        List.getElem?_eq_getElem (by omega)]
      simp only [Option.toList_some, List.foldl_cons, List.foldl_nil]
      rw [stripPassStepProgram_run PT LB eα eπ ports tC hnext hgate hid hwl hsF hsD]
      have hlen := length_stripTabs PT C.1.1 D nextPort wl sF sD gateE idE tC ports m
      have hnode : C.1.1[m]'(by omega) =
          C.1.1.node (stripTabs PT C.1.1 D nextPort wl sF sD gateE idE tC ports m).length := by
        rw [hlen]
        simp [DecoProgram.node, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show m < C.1.1.length by omega)]
      rw [hnode, nodeTabRaw_eq D hK C hC hsl, hlen]
      rfl

end Fold

/-! ## The cap of the fold -/

section Cap

variable (PT : ProbeTables M hsize Λ val) (LB : LedgerOps Λ) {π : Type} (eπ : BitEncoding π) (ports : List π)

/-- The largest size of a port of the list. -/
def portK : ℕ := (ports.map eπ.size).foldr max 0

/-- Every port of `ports` has encoding size at most `portK`. -/
theorem size_le_portK {Q : π} (hQ : Q ∈ ports) : eπ.size Q ≤ portK eπ ports := by
  unfold portK
  induction ports with
  | nil => simp at hQ
  | cons Q' ps ih =>
      simp only [List.map_cons, List.foldr_cons]
      rcases List.mem_cons.mp hQ with rfl | h
      · exact le_max_left _ _
      · exact le_trans (ih h) (le_max_right _ _)

/-- **A bound of the size of the tables of a node** whose ports lie in the list and whose stored values weigh at most
`w`. -/
def ntabBnd (w : ℕ) : ℕ :=
  2 * (2 * ((pKeys ports).length * (portK eπ ports + 1) + 1)) + 1 +
    2 * ((sKeys R M ports).length * (svBnd PT LB w + 1) + 1)

/-- The weight of a strip value is its stored weight. -/
theorem svWt_eq_storedW (v : StripVal PT) : svWt PT LB v = storedW PT LB v := by
  have e : ∀ x : PT.Entry, peWt PT LB x = PT.pew LB.wt x := fun x => by
    rcases x with _ | _ | a <;> rfl
  simp only [svWt, storedW, stabWt, e]

/-- A table with its ports in `ports`, values of weight at most `w` and full lengths has encoding size at most
`ntabBnd w`. -/
theorem ntab_size_le (t : NTab PT π) {w : ℕ} (hp : ∀ Q ∈ t.1, Q ∈ ports) (hpl : t.1.length = (pKeys ports).length)
    (hv : ∀ v ∈ t.2, storedW PT LB v ≤ w) (hvl : t.2.length = (sKeys R M ports).length) :
    (ntabBits PT LB eπ).size t ≤ ntabBnd PT LB eπ ports w := by
  obtain ⟨ps, vs⟩ := t
  simp only at hp hpl hv hvl
  have h1 := listBitEncoding_size_le eπ ps (portK eπ ports) fun Q hQ => size_le_portK eπ ports (hp Q hQ)
  have h2 := listBitEncoding_size_le (svBits PT LB) vs (svBnd PT LB w) fun v hv' =>
    svBits_size_le v (by rw [svWt_eq_storedW]; exact hv v hv')
  simp only [ntabBits, prodBitEncoding_size, ntabBnd]
  rw [hpl] at h1
  rw [hvl] at h2
  omega

/-- The growth of the bound of a stored value per unit of weight. -/
def svSlope : ℕ := (4 + 2 * PT.n) * (2 * LB.sizeK)

/-- The strip value bound grows linearly in the weight. -/
theorem svBnd_add (w n : ℕ) : svBnd PT LB (w + n) = svBnd PT LB w + svSlope PT LB * n := by
  simp only [svBnd, peBnd, svSlope]
  ring

/-- The table bound grows linearly in the weight. -/
theorem ntabBnd_add (w n : ℕ) :
    ntabBnd PT LB eπ ports (w + n) = ntabBnd PT LB eπ ports w + 2 * (sKeys R M ports).length * svSlope PT LB * n := by
  simp only [ntabBnd, svBnd_add]
  ring

/-- **The constant of the cap of the pass**, for gates of weight at most `WG` and identities of weight at most `WI`. -/
def stripCapC (WG WI : ℕ) : ℕ :=
  2 * ntabBnd PT LB eπ ports (letterW PT LB WG WI) + 4 * (sKeys R M ports).length * svSlope PT LB + 8

/-- The arithmetic of the cap of the pass. -/
theorem stripCap_arith {S j n N A B : ℕ} (hS : S ≤ N) (hj : j ≤ N) (hn : n ≤ N) :
    2 * S + 1 + 2 * (j * (A + 2 * B * n + 1) + 1) ≤ (2 * A + 4 * B + 8) * (N + 1) ^ 2 := by
  have h1 : j * (A + 2 * B * n + 1) ≤ N * (A + 2 * B * N + 1) :=
    Nat.mul_le_mul hj (by have := Nat.mul_le_mul_left (2 * B) hn; omega)
  have e : (2 * A + 4 * B + 8) * (N + 1) ^ 2 = 2 * (N * (A + 2 * B * N + 1)) +
      (2 * (A * (N * N)) + 2 * (A * N) + 2 * A + 8 * (B * N) + 4 * B + 8 * (N * N) + 14 * N + 8) := by ring
  rw [e]
  omega

end Cap

/-! ## The pass as a program -/

section Pass

variable (PT : ProbeTables M hsize Λ val) (LB : LedgerOps Λ) {α π : Type} [DecidableEq π]
  (eα : BitEncoding α) (eπ : BitEncoding π) (ports : List π) (tC : R.Perms)
  (nextPortP : Program (α × π) π (prodBitEncoding eα eπ) eπ) (wlP : Program Letter α letterBits eα)
  (sFP sDP : Program (Σ a : Fin R.letters, Fin (R.readerCount a)) (Σ a : Fin R.letters, Fin (R.readerCount a))
    slotBits slotBits)
  (gateEP : Program (α × π × R.Perms) PT.LEntry (prodBitEncoding eα (prodBitEncoding eπ permsBits)) (plBits PT LB))
  (idEP : Program ((Σ a : Fin R.letters, Fin (R.readerCount a)) × R.Perms × Fin M.blocks) PT.Entry
    (prodBitEncoding slotBits (prodBitEncoding permsBits (finBitEncoding M.blocks))) (peBits PT LB)) (WG WI : ℕ)

/-- **The pass of the stored values as a program** (`stripTabs`): a capped fold of the step over the nodes of the
program, from the context and no tables. -/
def stripPassProgram : Program (PassCtx R × DecoProgram) (List (NTab PT π))
    (prodBitEncoding (passCtxBits R) (listBitEncoding decoNodeBits)) (listBitEncoding (ntabBits PT LB eπ)) :=
  (projectSecond _ _).comp ((boundedFold (prodBitEncoding (passCtxBits R) (listBitEncoding (ntabBits PT LB eπ)))
    decoNodeBits (stripPassStepProgram PT LB eα eπ ports tC nextPortP wlP sFP sDP gateEP idEP)
      (((([], [], []), []), []) : PassCtx R × List (NTab PT π)) (stripCapC PT LB eπ ports WG WI) 2).comp
      (((projectFirst _ _).fanout (constant _ _ [])).fanout (projectSecond _ _)))

variable {PT LB eα eπ ports tC WG WI}
variable {nextPort : α → π → π} {wl : Letter → α}
  {sF sD : (Σ a : Fin R.letters, Fin (R.readerCount a)) → (Σ a : Fin R.letters, Fin (R.readerCount a))}
  {gateE : α → π → R.Perms → PT.LEntry}
  {idE : (Σ a : Fin R.letters, Fin (R.readerCount a)) → R.Perms → Fin M.blocks → PT.Entry}
  {nextPortP wlP sFP sDP gateEP idEP}

/-- The inner ports of the tables of a node are those of the memo, at the ports of a list closed under the next
ports. -/
theorem portStep_eq_portMemo {PD : DecoProgram} {D : DecoReading R} (hport : ∀ a Q, Q ∈ ports → nextPort a Q ∈ ports)
    (i : ℕ) (b : Bool) {Q : π} (hQ : Q ∈ ports) :
    portStep PT PD nextPort wl ports (stripTabs PT PD D nextPort wl sF sD gateE idE tC ports i) i b Q =
      portMemo PD nextPort wl i b Q := by
  have h := (stripPass_correct (PT := PT) (PD := PD) (D := D) (wl := wl) (sF := sF) (sD := sD) (gateE := gateE)
    (idE := idE) (tC := tC) hport (i + 1) i (by omega)).1 b Q hQ
  unfold ptLook at h
  rw [stripTabs_getD_self] at h
  unfold nodeTab at h
  rw [getD_map_idxOf _ (fun q => portStep PT PD nextPort wl ports _ i q.1 q.2) (mem_pKeys hQ b)] at h
  exact h

/-- The stored values of the tables of a node are those of the memo, at the ports of a list closed under the next
ports. -/
theorem valStep_eq_stripMemo {PD : DecoProgram} {D : DecoReading R}
    (hport : ∀ a Q, Q ∈ ports → nextPort a Q ∈ ports) (i : ℕ) (b : Bool) (g g' : R.Perms) {Q : π} (hQ : Q ∈ ports)
    (h : R.Perms) (c : Fin M.blocks) :
    valStep PT PD D wl sF sD gateE idE tC ports (stripTabs PT PD D nextPort wl sF sD gateE idE tC ports i) i
        (b, g, g', Q, h, c) =
      stripMemo PT PD D nextPort wl sF sD gateE idE tC i b g g' Q h c := by
  have e := (stripPass_correct (PT := PT) (PD := PD) (D := D) (wl := wl) (sF := sF) (sD := sD) (gateE := gateE)
    (idE := idE) (tC := tC) hport (i + 1) i (by omega)).2 b g g' Q h c hQ
  unfold svLook at e
  rw [stripTabs_getD_self] at e
  unfold nodeTab at e
  rw [getD_map_idxOf _ (fun k => valStep PT PD D wl sF sD gateE idE tC ports _ i k) (mem_sKeys hQ b g g' h c)] at e
  exact e

/-- **The tables of the pass hold ports of the list and stored values of bounded weight**, at a list of ports closed
under the next ports. -/
theorem stripTabs_ok {PD : DecoProgram} {D : DecoReading R} (hport : ∀ a Q, Q ∈ ports → nextPort a Q ∈ ports)
    (hG : ∀ a Q h, PT.plw LB.wt (gateE a Q h) ≤ WG) (hI : ∀ s t c, PT.pew LB.wt (idE s t c) ≤ WI) :
    ∀ n, ∀ t ∈ stripTabs PT PD D nextPort wl sF sD gateE idE tC ports n,
      (∀ Q ∈ t.1, Q ∈ ports) ∧ t.1.length = (pKeys ports).length ∧
        (∀ v ∈ t.2, storedW PT LB v ≤ letterW PT LB WG WI + n) ∧ t.2.length = (sKeys R M ports).length
  | 0, t, ht => by simp [stripTabs] at ht
  | n + 1, t, ht => by
      simp only [stripTabs, List.mem_append, List.mem_singleton] at ht
      rcases ht with ht | rfl
      · obtain ⟨h1, h2, h3, h4⟩ := stripTabs_ok hport hG hI n t ht
        exact ⟨h1, h2, fun v hv => le_trans (h3 v hv) (by omega), h4⟩
      · refine ⟨fun Q hQ => ?_, by simp [nodeTab], fun v hv => ?_, by simp [nodeTab]⟩
        · simp only [nodeTab, List.mem_map] at hQ
          obtain ⟨⟨b, Q'⟩, hq, rfl⟩ := hQ
          have hQ' : Q' ∈ ports := by
            simp only [pKeys, List.mem_flatMap, List.mem_map] at hq
            obtain ⟨_, _, _, hm, he⟩ := hq
            cases he
            exact hm
          rw [portStep_eq_portMemo hport n b hQ', portMemo_spec]
          exact innerPort_mem hport _ Q' hQ'
        · simp only [nodeTab, List.mem_map] at hv
          obtain ⟨⟨b, g, g', Q', h, c⟩, hk, rfl⟩ := hv
          have hQ' : Q' ∈ ports := by
            simp only [sKeys, List.mem_flatMap, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and] at hk
            obtain ⟨_, _, _, _, _, hm, _, _, he⟩ := hk
            cases he
            exact hm
          rw [valStep_eq_stripMemo hport n b g g' hQ' h c]
          exact le_trans (storedW_stripMemo_le_index hG hI n b g g' Q' h c) (by omega)

/-- **The program of the pass runs the pass** at a context fitting the program and the reading with the slot data of
the program, on a list of ports closed under the next ports, for gates of weight at most `WG` and identities of weight
at most `WI`. -/
theorem stripPassProgram_run (hnext : ∀ a Q, nextPortP.run (a, Q) = nextPort a Q)
    (hgate : ∀ a Q h, gateEP.run (a, Q, h) = gateE a Q h) (hid : ∀ s t c, idEP.run (s, t, c) = idE s t c)
    (hwl : ∀ x, wlP.run x = wl x) (hsF : ∀ s, sFP.run s = sF s) (hsD : ∀ s, sDP.run s = sD s)
    (hport : ∀ a Q, Q ∈ ports → nextPort a Q ∈ ports) (hG : ∀ a Q h, PT.plw LB.wt (gateE a Q h) ≤ WG)
    (hI : ∀ s t c, PT.pew LB.wt (idE s t c) ≤ WI) (D : DecoReading R) {K : ℕ} (hK : 1 ≤ K) (C : PassCtx R)
    (hC : C.1.Fits D) (hsl : ∀ j, C.2.getD j emptySlots = wordSlots K D (C.1.1.word j)) :
    (stripPassProgram PT LB eα eπ ports tC nextPortP wlP sFP sDP gateEP idEP WG WI).run (C, C.1.1) =
      stripTabs PT C.1.1 D nextPort wl sF sD gateE idE tC ports C.1.1.length := by
  have hfold := stripStep_foldl PT LB eα eπ ports tC hnext hgate hid hwl hsF hsD D hK C hC hsl
  have e1 : (stripPassProgram PT LB eα eπ ports tC nextPortP wlP sFP sDP gateEP idEP WG WI).run (C, C.1.1) =
      ((boundedFold (prodBitEncoding (passCtxBits R) (listBitEncoding (ntabBits PT LB eπ))) decoNodeBits
        (stripPassStepProgram PT LB eα eπ ports tC nextPortP wlP sFP sDP gateEP idEP)
        (((([], [], []), []), []) : PassCtx R × List (NTab PT π)) (stripCapC PT LB eπ ports WG WI) 2).run
          ((C, []), C.1.1)).2 := rfl
  rw [e1, boundedFold_run]
  · have := hfold C.1.1.length le_rfl
    rw [List.take_length] at this
    rw [this]
  · intro consumed remaining hsplit
    have hm : consumed.length ≤ C.1.1.length := by
      have := congrArg List.length hsplit
      simp only [List.length_append] at this
      omega
    have htake : consumed = List.take consumed.length C.1.1 := by
      rw [hsplit, List.take_left' rfl]
    have hst : stateAfter (stripPassStepProgram PT LB eα eπ ports tC nextPortP wlP sFP sDP gateEP idEP).run (C, [])
        consumed = (C, stripTabs PT C.1.1 D nextPort wl sF sD gateE idE tC ports consumed.length) := by
      unfold stateAfter
      conv_lhs => rw [htake]
      exact hfold consumed.length hm
    rw [hst]
    set N := (prodBitEncoding (prodBitEncoding (passCtxBits R) (listBitEncoding (ntabBits PT LB eπ)))
      (listBitEncoding decoNodeBits)).size ((C, []), C.1.1) with hN
    have eN : N = 2 * (2 * (passCtxBits R).size C + 1 + (listBitEncoding (ntabBits PT LB eπ)).size []) + 1 +
        (listBitEncoding decoNodeBits).size C.1.1 := by
      rw [hN, prodBitEncoding_size, prodBitEncoding_size]
    have hlenP : C.1.1.length ≤ (listBitEncoding decoNodeBits).size C.1.1 :=
      length_le_listBitEncodingSize decoNodeBits C.1.1
    have hS : (passCtxBits R).size C ≤ N := by omega
    have hn : C.1.1.length ≤ N := by omega
    have hj : (stripTabs PT C.1.1 D nextPort wl sF sD gateE idE tC ports consumed.length).length ≤ N := by
      rw [length_stripTabs]; omega
    have hT : ∀ t ∈ stripTabs PT C.1.1 D nextPort wl sF sD gateE idE tC ports consumed.length,
        (ntabBits PT LB eπ).size t ≤
          ntabBnd PT LB eπ ports (letterW PT LB WG WI) + 2 * (sKeys R M ports).length * svSlope PT LB *
            C.1.1.length := by
      intro t ht
      obtain ⟨h1, h2, h3, h4⟩ := stripTabs_ok hport hG hI consumed.length t ht
      rw [← ntabBnd_add]
      exact ntab_size_le PT LB eπ ports t h1 h2 (fun v hv => le_trans (h3 v hv) (by omega)) h4
    have hL := listBitEncoding_size_le (ntabBits PT LB eπ) _ _ hT
    have esz : (prodBitEncoding (passCtxBits R) (listBitEncoding (ntabBits PT LB eπ))).size
        (C, stripTabs PT C.1.1 D nextPort wl sF sD gateE idE tC ports consumed.length) =
        2 * (passCtxBits R).size C + 1 + (listBitEncoding (ntabBits PT LB eπ)).size
          (stripTabs PT C.1.1 D nextPort wl sF sD gateE idE tC ports consumed.length) := prodBitEncoding_size _ _ _
    rw [esz]
    have hcap := stripCap_arith (A := ntabBnd PT LB eπ ports (letterW PT LB WG WI))
      (B := (sKeys R M ports).length * svSlope PT LB) hS hj hn
    have e2 : 2 * ((sKeys R M ports).length * svSlope PT LB) * C.1.1.length =
        2 * (sKeys R M ports).length * svSlope PT LB * C.1.1.length := by ring
    rw [e2] at hcap
    unfold stripCapC
    have e3 : 4 * ((sKeys R M ports).length * svSlope PT LB) = 4 * (sKeys R M ports).length * svSlope PT LB := by ring
    rw [e3] at hcap
    omega

end Pass

end SymPlGH.Evaluation.Odd.Record.EvenProg
