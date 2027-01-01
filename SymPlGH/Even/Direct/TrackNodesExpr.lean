module

public import SymPlGH.Even.Direct.Cut.CutGraph
public import SymPlGH.Even.Direct.Compile.CompileCutCapTokens
public import SymPlGH.Even.Direct.Compile.CompileProgramFresh

/-!
# The expression of a node read at windows

Lemma 14.34 (the access to the word program: each stored word has a fixed address, and for a fixed bound `b` a
word keeps its first `b` letters, its reversed last `b` letters and its length capped at `b+1`, so one forward pass
supplies all bounded local words even when the expanded length is exponential; and the readers of the strand starts).

The expression of a node with compiled caps and the readers of its strand starts (`nodeExprReadsC`) reads the word
program of the compilation only at finitely many addresses: the windows at the ports of a coupon node, at the source
and
the target of every coupon of a recipe, at the leg of a decoder, at the pieces of the spines of the source and the
target of a table of list `1` (the readers of its read inputs and of its fresh outputs, Lemmas 14.24 and 14.34), at the
letters of the cuts and at the letter pieces of the strand starts; the node at the target of a coupon;
the spines at the source and the target of a coupon; and the ends of the letter pieces of the starts. With these read
from tables at their addresses (`ExprTables`, `winAt`, `nodeAt`, `spineAt`, `cutsAtT`, `endAt`) the expression is
`nodeExprW`, and wherever the tables agree with the word program at the addresses read it is the expression of the node
(`nodeExprW_eq`). The coupon nodes of list `1` read only the windows at the ports of their rows (`NodeWindowPrograms`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.TrackW

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct
open SymPlGH.Record.Direct.CompileProg (WInfo WIB winfo boundedWord boundedWord_winfo flipL tableAddr tableB NB BB
  RB TB flagsInB NodeTablePrograms occOf_bounded occNode_bounded headD_winfo portFirstLetter portFirstLetter_eq
  windowsOf windowsOf_getD)
open PlanarCounting.Statement (ExactFieldPresentation)

variable {n : ℕ} {S : CouponSignature n}

/-! ## Tables at addresses -/

/-- The encoding of a table of windows. -/
abbrev wTB : BitEncoding (List (ℕ × WInfo)) := listBitEncoding (prodBitEncoding NB WIB)

/-- **The window at an address** of a table of windows, the window of the empty word off the table. -/
def winAt (b : ℕ) (wt : List (ℕ × WInfo)) (a : ℕ) : WInfo := (wt.lookup a).getD (winfo b [])

/-- The node at an address of a table of nodes, the empty node off the table. -/
def nodeAt (nt : List (ℕ × WordNode ℕ ℕ)) (a : ℕ) : WordNode ℕ ℕ := (nt.lookup a).getD .empty

/-- The pieces of the spine at an address of a table of spines. -/
def spineAt (st : List (ℕ × List ℕ)) (a : ℕ) : List ℕ := (st.lookup a).getD []

/-- The end of the letter piece at an address of a table of ends. -/
def endAt (et : List (ℕ × Bool)) (a : ℕ) : Bool := (et.lookup a).getD false

/-- The addresses of the pieces of the cuts of the cap word at a recipe address, from a table of cuts. -/
def cutsAtT (ct : List (ℕ × List (ℕ × ℕ × ℕ))) (w : ℕ) : List (ℕ × ℕ × ℕ) := (ct.lookup w).getD []

/-! ## Words and letters at windows -/

/-- The word of an oriented port of at most `b` letters, from its window. -/
def portBWW (i : WInfo) (d : Bool) : Option Word :=
  (boundedWord i).map fun w => if d then WordNode.dualWord w else w

/-- The first letter of the word of an oriented port, from its window: at a dual end the dual of the last letter. -/
def portFirstW (i : WInfo) (d : Bool) : Letter :=
  if d then (i.2.1.map flipL).headD (0, false) else i.1.headD (0, false)

/-- The bounded port word at a window information, in closed form. -/
theorem portBWW_winfo (b : ℕ) (ws : WordProgram) (a : ℕ) (d : Bool) :
    portBWW (winfo b (ws.word a)) d =
      if (portWordAt ws (a, d)).length ≤ b then some (portWordAt ws (a, d)) else none := by
  unfold portBWW portWordAt
  rw [boundedWord_winfo]
  by_cases h : (ws.word a).length ≤ b
  · cases d <;> simp [h, WordNode.dualWord]
  · cases d <;> simp [h, WordNode.dualWord]

/-- The first port letter at a window information is the head of the port word. -/
theorem portFirstW_winfo {b : ℕ} (hb : 1 ≤ b) (ws : WordProgram) (a : ℕ) (d : Bool) :
    portFirstW (winfo b (ws.word a)) d = (portWordAt ws (a, d)).headD (0, false) := by
  have h := portFirstLetter_eq hb ws (a, d)
  have e : portFirstLetter b (windowsOf b ws) (a, d) = portFirstW ((windowsOf b ws).getD a (winfo b [])) d := by
    cases d <;> rfl
  rw [e, windowsOf_getD] at h
  exact h

/-- `List.all` depends only on the values at members of the list. -/
theorem all_congr_mem {α : Type} {f g : α → Bool} : ∀ (l : List α), (∀ a ∈ l, f a = g a) → l.all f = l.all g
  | [], _ => rfl
  | a :: l, h => by
      rw [List.all_cons, List.all_cons, h a List.mem_cons_self,
        all_congr_mem l fun x hx => h x (List.mem_cons_of_mem _ hx)]

/-- **The word of a row of at most `b` letters, from the windows at its ports** (as `boundedRow`). -/
def boundedRowW (b : ℕ) (win : ℕ → WInfo) (addr : ℕ → ℕ) (row : List (ℕ × Bool)) : Option Word :=
  if row.all fun q => (portBWW (win (addr q.1)) q.2).isSome then
    (if ((row.map fun q => (portBWW (win (addr q.1)) q.2).getD []).flatten).length ≤ b then
      some ((row.map fun q => (portBWW (win (addr q.1)) q.2).getD []).flatten) else none)
  else none

/-- The bounded row word at window informations is the row word when short enough. -/
theorem boundedRowW_eq (b : ℕ) (ws : WordProgram) (win : ℕ → WInfo) (addr : ℕ → ℕ) (row : List (ℕ × Bool))
    (h : ∀ q ∈ row, win (addr q.1) = winfo b (ws.word (addr q.1))) :
    boundedRowW b win addr row =
      if (rowWord ws addr row).length ≤ b then some (rowWord ws addr row) else none := by
  rw [← CompileProg.boundedRow_eq b ws addr row]
  unfold boundedRowW CompileProg.boundedRow
  have e : ∀ q ∈ row, portBWW (win (addr q.1)) q.2 = CompileProg.portBW b (windowsOf b ws) (portAt addr q) := by
    intro q hq
    rw [h q hq]
    unfold CompileProg.portBW portAt
    rw [windowsOf_getD]
    rfl
  have e1 : (row.all fun q => (portBWW (win (addr q.1)) q.2).isSome) =
      row.all fun q => (CompileProg.portBW b (windowsOf b ws) (portAt addr q)).isSome := by
    exact all_congr_mem row fun q hq => by rw [e q hq]
  have e2 : (row.map fun q => (portBWW (win (addr q.1)) q.2).getD []) =
      row.map fun q => (CompileProg.portBW b (windowsOf b ws) (portAt addr q)).getD [] :=
    List.map_congr_left fun q hq => by rw [e q hq]
  rw [e1, e2]

/-! ## The coupons of a recipe at windows -/

/-- **The datum coupon of an occurrence from the windows** at its source and its target. -/
def occPairW (NT : NodeTables S) (win : ℕ → WInfo) (l s t : ℕ) : Option (Fin S.coupons) :=
  match portBWW (win s) false, portBWW (win t) false with
  | some u, some v => NT.occOf l u v
  | _, _ => none

/-- **The leg of a decoder from the node at its target and the window at the leg** (as `decoderLeg`). -/
def decLegT (NT : NodeTables S) (win : ℕ → WInfo) (nd : ℕ → WordNode ℕ ℕ) (l t : ℕ) (k : Fin S.coupons) :
    Option ℕ :=
  if NT.decoder l then
    match nd t, (S.output k).getLast? with
    | .cat c r, some x =>
        match portBWW (win r) false with
        | some w => if c < t ∧ r < t ∧ w.map NT.readLetter = [x] then some r else none
        | none => none
    | _, _ => none
  else none

/-- One piece of the target of a table at windows (as `freshPiece`). -/
def freshPieceW (rl : Letter → Fin n) (win : ℕ → WInfo) (fresh : Bool) (c : ℕ) : CExpr S :=
  if fresh then .comp (.identity (c, false)) (.read (rl (portFirstW (win c) false))) else .identity (c, false)

/-- **The readers of the fresh outputs of a table from the spines of its source and its target** and the windows at
the pieces of the target (as `freshReadOf`). -/
def freshReadW (NT : NodeTables S) (win : ℕ → WInfo) (ss ts : List ℕ) (l : ℕ) : Option (CExpr S) :=
  if (NT.freshFlags l ss.length ts.length).any id then
    tensorList (List.zipWith (freshPieceW NT.readLetter win) (NT.freshFlags l ss.length ts.length) ts)
  else none

/-- **The flags of the pieces of the source of a table** of list `1` from the spines of its source and its target (as
`pieceInFlags`). -/
def inFlagsW (NT : NodeTables S) (ss ts : List ℕ) (l : ℕ) : List Bool :=
  (List.range ss.length).map fun j => (NT.inFlags l ss.length ts.length).getD j false

/-- **The readers of the read inputs of a table from the spines of its source and its target** and the windows at the
pieces of the source (as `inReadOf`, Lemma 14.24): at a table whose outputs are read, a reader at every flagged piece
of
the source. -/
def inReadW (NT : NodeTables S) (win : ℕ → WInfo) (ss ts : List ℕ) (l : ℕ) : Option (CExpr S) :=
  match freshReadW NT win ss ts l with
  | none => none
  | some _ =>
      if (inFlagsW NT ss ts l).any id then
        tensorList (List.zipWith (freshPieceW NT.readLetter win) (inFlagsW NT ss ts l) ss)
      else none

/-- **A table of list `1` followed by the readers of its fresh outputs, at windows** (as `tableExpr`). -/
def tableExprW (NT : NodeTables S) (win : ℕ → WInfo) (sp : ℕ → List ℕ) (l s t : ℕ) : CExpr S :=
  match freshReadW NT win (sp s) (sp t) l with
  | some r => .comp (.table l (s, false) (t, false)) r
  | none => .table l (s, false) (t, false)

/-- **A coupon of a recipe read at windows** (as `couponExpr`): a table of list `1` after the readers of its read
inputs and followed by the readers of its fresh outputs, or an occurrence, in its decoder form at a decoder with its
leg. -/
def couponExprW (NT : NodeTables S) (win : ℕ → WInfo) (nd : ℕ → WordNode ℕ ℕ) (sp : ℕ → List ℕ) (l s t : ℕ) :
    CExpr S :=
  if NT.listOne l then
    match inReadW NT win (sp s) (sp t) l with
    | some ri => .comp ri (tableExprW NT win sp l s t)
    | none => tableExprW NT win sp l s t
  else match occPairW NT win l s t with
    | some k => match decLegT NT win nd l t k with
      | some r => decoderExpr k r
      | none => occExpr k
    | none => .identity (s, false)

/-- `List.zipWith` depends only on the values at members of the second list. -/
theorem zipWith_congr_right {α β γ : Type} {f g : α → β → γ} :
    ∀ (l₁ : List α) (l₂ : List β), (∀ a b, b ∈ l₂ → f a b = g a b) → List.zipWith f l₁ l₂ = List.zipWith g l₁ l₂
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | a :: l₁, b :: l₂, h => by
      rw [List.zipWith_cons_cons, List.zipWith_cons_cons, h a b List.mem_cons_self,
        zipWith_congr_right l₁ l₂ fun a' b' hb' => h a' b' (List.mem_cons_of_mem _ hb')]

/-- The fresh read at windows is the fresh read of the words. -/
theorem freshReadW_eq {b : ℕ} (hb : 1 ≤ b) (NT : NodeTables S) (ws : WordProgram) (win : ℕ → WInfo)
    (ss ts : List ℕ) (l s t : ℕ) (hs : ss.length = (spinePieces ws s).length) (ht : ts = spinePieces ws t)
    (hw : ∀ c ∈ ts, win c = winfo b (ws.word c)) :
    freshReadW NT win ss ts l = freshReadOf NT ws l s t := by
  unfold freshReadW freshReadOf pieceFlags
  rw [hs, ← ht]
  have e : List.zipWith (freshPieceW (S := S) NT.readLetter win) (NT.freshFlags l (spinePieces ws s).length ts.length)
      ts = List.zipWith (freshPiece NT.readLetter ws) (NT.freshFlags l (spinePieces ws s).length ts.length) ts :=
    zipWith_congr_right _ _ fun f c hc => by
      unfold freshPieceW freshPiece
      rw [hw c hc, portFirstW_winfo hb]
      rfl
  rw [e]

/-- **The readers of the read inputs at windows are those of the word program** where the spines and the windows agree
with it at the source and the target. -/
theorem inReadW_eq {b : ℕ} (hb : 1 ≤ b) (NT : NodeTables S) (ws : WordProgram) (win : ℕ → WInfo)
    (ss ts : List ℕ) (l s t : ℕ) (hs : ss = spinePieces ws s) (ht : ts = spinePieces ws t)
    (hws : ∀ c ∈ ss, win c = winfo b (ws.word c)) (hwt : ∀ c ∈ ts, win c = winfo b (ws.word c)) :
    inReadW NT win ss ts l = inReadOf NT ws l s t := by
  unfold inReadW inReadOf
  rw [freshReadW_eq hb NT ws win ss ts l s t (by rw [hs]) ht hwt]
  cases freshReadOf NT ws l s t with
  | none => rfl
  | some _ =>
      simp only
      have hf : inFlagsW NT ss ts l = pieceInFlags NT ws l s t := by
        unfold inFlagsW pieceInFlags
        rw [hs, ht]
      have e : List.zipWith (freshPieceW (S := S) NT.readLetter win) (inFlagsW NT ss ts l) ss =
          List.zipWith (freshPiece NT.readLetter ws) (pieceInFlags NT ws l s t) (spinePieces ws s) := by
        rw [hf, ← hs]
        exact zipWith_congr_right _ _ fun f c hc => by
          unfold freshPieceW freshPiece
          rw [hws c hc, portFirstW_winfo hb]
          rfl
      rw [e, hf]

/-- **A table with the readers of its fresh outputs at windows is that of the word program** where the spines and the
windows agree with it. -/
theorem tableExprW_eq {b : ℕ} (hb : 1 ≤ b) (NT : NodeTables S) (ws : WordProgram) (win : ℕ → WInfo)
    (sp : ℕ → List ℕ) (l s t : ℕ) (hs : (sp s).length = (spinePieces ws s).length) (ht : sp t = spinePieces ws t)
    (hwt : ∀ c ∈ spinePieces ws t, win c = winfo b (ws.word c)) :
    tableExprW NT win sp l s t = tableExpr NT ws l s t := by
  unfold tableExprW tableExpr
  rw [freshReadW_eq hb NT ws win (sp s) (sp t) l s t hs ht (ht ▸ hwt)]
  cases freshReadOf NT ws l s t <;> rfl

/-- The occurrence pair at windows is the occurrence of the words. -/
theorem occPairW_eq {NT : NodeTables S} {b : ℕ} (P : NodeTablePrograms NT b) (ws : WordProgram) (win : ℕ → WInfo)
    (l s t : ℕ) (hs : win s = winfo b (ws.word s)) (ht : win t = winfo b (ws.word t)) :
    occPairW NT win l s t = NT.occOf l (ws.word s) (ws.word t) := by
  unfold occPairW
  rw [hs, ht, portBWW_winfo, portBWW_winfo]
  simp only [portWordAt, Bool.false_eq_true, ↓reduceIte]
  exact occOf_bounded P l (ws.word s) (ws.word t)

/-- The decorated leg at windows is the decorated leg of the words. -/
theorem decLegT_eq {b : ℕ} (hb : 1 ≤ b) (NT : NodeTables S) (ws : WordProgram) (win : ℕ → WInfo)
    (nd : ℕ → WordNode ℕ ℕ) (l t : ℕ) (k : Fin S.coupons) (hn : nd t = ws.getD t .empty)
    (hr : ∀ c r, ws.getD t .empty = .cat c r → win r = winfo b (ws.word r)) :
    decLegT NT win nd l t k = decoderLeg NT ws l t k := by
  unfold decLegT decoderLeg
  by_cases hd : NT.decoder l = true
  · rw [ite_eq_left hd, ite_eq_left hd, hn]
    cases hx : (S.output k).getLast? with
    | none => cases ws.getD t .empty <;> rfl
    | some x =>
        cases hnode : ws.getD t .empty with
        | cat c r =>
            show (match portBWW (win r) false with
              | some w => if c < t ∧ r < t ∧ w.map NT.readLetter = [x] then some r else none
              | none => none) = if c < t ∧ r < t ∧ (ws.word r).map NT.readLetter = [x] then some r else none
            rw [hr c r hnode, portBWW_winfo]
            simp only [portWordAt, Bool.false_eq_true, ↓reduceIte]
            by_cases hlen : (ws.word r).length ≤ b
            · simp only [hlen, ↓reduceIte]
            · have hne : ¬ (ws.word r).map NT.readLetter = [x] := fun h => by
                have := congrArg List.length h
                simp only [List.length_map, List.length_singleton] at this
                omega
              simp [hlen, hne]
        | empty => rfl
        | letter _ _ => rfl
        | dual _ => rfl
  · rw [ite_eq_right hd, ite_eq_right hd]

/-- **The agreement of the tables with a word program at a coupon of a recipe** between the addresses `s` and `t`:
the windows at `s`, at `t`, at the leg of the node at `t` and at the pieces of the spines of `s` and `t`, the node at
`t`, and the spines of `s` and `t`. -/
structure CouponAgrees (b : ℕ) (ws : WordProgram) (win : ℕ → WInfo) (nd : ℕ → WordNode ℕ ℕ) (sp : ℕ → List ℕ)
    (s t : ℕ) : Prop where
  win_s : win s = winfo b (ws.word s)
  win_t : win t = winfo b (ws.word t)
  node_t : nd t = ws.getD t .empty
  win_leg : ∀ c r, ws.getD t .empty = .cat c r → win r = winfo b (ws.word r)
  spine_s : sp s = spinePieces ws s
  spine_t : sp t = spinePieces ws t
  win_spine : ∀ c ∈ spinePieces ws t, win c = winfo b (ws.word c)
  win_spine_s : ∀ c ∈ spinePieces ws s, win c = winfo b (ws.word c)

/-- **A coupon of a recipe read at windows is the coupon** wherever the tables agree with the word program. -/
theorem couponExprW_eq {NT : NodeTables S} {b : ℕ} (P : NodeTablePrograms NT b) (hb : 1 ≤ b) (ws : WordProgram)
    {win : ℕ → WInfo} {nd : ℕ → WordNode ℕ ℕ} {sp : ℕ → List ℕ} {s t : ℕ} (h : CouponAgrees b ws win nd sp s t)
    (l : ℕ) : couponExprW NT win nd sp l s t = couponExpr NT ws l s t := by
  unfold couponExprW couponExpr
  rw [inReadW_eq hb NT ws win (sp s) (sp t) l s t h.spine_s h.spine_t (h.spine_s ▸ h.win_spine_s)
      (h.spine_t ▸ h.win_spine),
    tableExprW_eq hb NT ws win sp l s t (by rw [h.spine_s]) h.spine_t h.win_spine,
    occPairW_eq P ws win l s t h.win_s h.win_t]
  cases NT.listOne l
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases NT.occOf l (ws.word s) (ws.word t) with
    | none => rfl
    | some k =>
        simp only
        rw [decLegT_eq hb NT ws win nd l t k h.node_t h.win_leg]
        rfl
  · rfl

/-! ## The caps and the recipes at windows -/

/-- **The compiled cap of a word at windows**: the letters of its cuts read from the windows at their letters. -/
def capW (NT : NodeTables S) (win : ℕ → WInfo) (A : ℕ) (ts : List (ℕ × ℕ × ℕ)) : CExpr S :=
  cutCap (fun q => NT.readLetter (portFirstW (win q.1) q.2)) A ts

/-- Capping the cuts depends only on the letters at the cuts. -/
theorem cutCap_congr {letter letter' : ℕ × Bool → Fin n} (A : ℕ) :
    ∀ ts : List (ℕ × ℕ × ℕ), (∀ t ∈ ts, letter (t.2.1, false) = letter' (t.2.1, false)) →
      cutCap (S := S) letter A ts = cutCap letter' A ts
  | [], _ => rfl
  | t :: ts, h => by
      simp only [cutCap]
      rw [h t List.mem_cons_self, cutCap_congr A ts fun t' ht' => h t' (List.mem_cons_of_mem _ ht')]

/-- **A compiled cap at windows is the compiled cap** wherever the windows at the letters of its cuts agree. -/
theorem capW_eq {b : ℕ} (hb : 1 ≤ b) {L : ExactFieldPresentation} {R : RecordDatum L} (NT : NodeTables R.signature)
    (ws : WordProgram) (win : ℕ → WInfo) (A : ℕ) (ts : List (ℕ × ℕ × ℕ))
    (h : ∀ t ∈ ts, win t.2.1 = winfo b (ws.word t.2.1)) :
    capW NT win A ts = cutCap (readLetterAt NT ws) A ts := by
  unfold capW
  refine cutCap_congr A ts fun t ht => ?_
  simp only [readLetterAt]
  rw [h t ht, portFirstW_winfo hb]

/-- The agreement of the translations of a recipe: the coupons at the addresses of their words and the caps. -/
def RecipeAgree (ra : ℕ → ℕ) (cpn cpn' : ℕ → ℕ → ℕ → CExpr S) (cap cap' : ℕ → CExpr S) :
    SymPlGH.Record.Direct.Expr → Prop
  | .coupon l s t => cpn l (ra s) (ra t) = cpn' l (ra s) (ra t)
  | .identity _ => True
  | .cup _ => True
  | .cap w => cap w = cap' w
  | .comp f g => RecipeAgree ra cpn cpn' cap cap' f ∧ RecipeAgree ra cpn cpn' cap cap' g
  | .tensor f g => RecipeAgree ra cpn cpn' cap cap' f ∧ RecipeAgree ra cpn cpn' cap cap' g

/-- Translating a recipe with cuts depends only on the agreeing tables. -/
theorem translateRecipeCut_congr (ra : ℕ → ℕ) {cpn cpn' : ℕ → ℕ → ℕ → CExpr S} {cap cap' : ℕ → CExpr S} :
    ∀ r : SymPlGH.Record.Direct.Expr, RecipeAgree ra cpn cpn' cap cap' r →
      translateRecipeCut ra cpn cap r = translateRecipeCut ra cpn' cap' r
  | .coupon _ _ _, h => by simp only [translateRecipeCut]; exact h
  | .identity _, _ => rfl
  | .cup _, _ => rfl
  | .cap _, h => by simp only [translateRecipeCut]; exact h
  | .comp f g, h => by
      simp only [translateRecipeCut]
      rw [translateRecipeCut_congr ra f h.1, translateRecipeCut_congr ra g h.2]
  | .tensor f g, h => by
      simp only [translateRecipeCut]
      rw [translateRecipeCut_congr ra f h.1, translateRecipeCut_congr ra g h.2]

/-! ## The node tables at windows -/

/-- **The coupon nodes of list `1` and the flags of the fresh outputs and of the read inputs at
windows** (Lemmas 14.24 and 14.34): the expression of a coupon node of list `1` reads only the
windows at the addresses of the ports
of its row, as a program on a table of windows, and the flags of the fresh outputs and of the read inputs of the tables
are programs, the flags of the inputs on `(l, (pieces of the target, pieces of the source))`, one per piece of the
source. -/
structure NodeWindowPrograms (NT : NodeTables S) (b : ℕ) where
  listOneW : (ℕ → WInfo) → (ℕ → ℕ) → ℕ → List (ℕ × Bool) → CExpr S
  listOneW_eq : ∀ (ws : WordProgram) (win : ℕ → WInfo) (addr : ℕ → ℕ) (l : ℕ) (row : List (ℕ × Bool)),
    (∀ q ∈ row, win (addr q.1) = winfo b (ws.word (addr q.1))) → NT.listOneNode ws addr l row = listOneW win addr l row
  listOneWP : Program ((List (ℕ × WInfo) × List (ℕ × ℕ)) × (ℕ × List (ℕ × Bool))) (List CToken)
    (prodBitEncoding (prodBitEncoding wTB tableB) (prodBitEncoding NB RB)) TB
  listOneWP_run : ∀ wt tbl l row,
    listOneWP.run ((wt, tbl), (l, row)) = (listOneW (winAt b wt) (tableAddr tbl) l row).tokens
  flags : Program (ℕ × (List ℕ × List ℕ)) (List Bool) flagsInB (listBitEncoding BB)
  flags_run : ∀ l ss ts, flags.run (l, (ss, ts)) = NT.freshFlags l ss.length ts.length
  inFlags : Program (ℕ × (List ℕ × List ℕ)) (List Bool) flagsInB (listBitEncoding BB)
  inFlags_run : ∀ l ss ts, inFlags.run (l, (ss, ts)) =
    (List.range ts.length).map fun j => (NT.inFlags l ts.length ss.length).getD j false

/-! ## The tables of the expressions -/

/-- **The tables the expressions of the nodes read** (Lemma 14.34): the address of the empty word after the program, the
address tables of the ribbons and of the recipe words, the windows, the nodes, the spines, the pieces of the cuts at
the recipe addresses, the strand starts with the addresses of their pieces and the ends of the letter pieces. -/
structure ExprTables where
  e0 : ℕ
  addr : List (ℕ × ℕ)
  ra : List (ℕ × ℕ)
  wins : List (ℕ × WInfo)
  nodes : List (ℕ × WordNode ℕ ℕ)
  spines : List (ℕ × List ℕ)
  cuts : List (ℕ × List (ℕ × ℕ × ℕ))
  starts : List (StrandStart × (ℕ × ℕ × ℕ))
  ends : List (ℕ × Bool)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **A coupon node at windows** (as `nodeExpr` at a coupon node): of list `1` at the windows of its ports, else by
the datum coupon of the word of its row. -/
def couponNodeW (NT : NodeTables S) {b : ℕ} (Q : NodeWindowPrograms NT b) (win : ℕ → WInfo) (addr : ℕ → ℕ) (l : ℕ)
    (row : List (ℕ × Bool)) : CExpr S :=
  if NT.listOne l then Q.listOneW win addr l row
  else match (boundedRowW b win addr row).bind (NT.occNode l) with
    | some k => occExpr k
    | none => .identity (0, false)

/-- **The expression of a node at the tables, before its reads** (as `nodeExprC`): a coupon node of list `1` at the
windows of its ports, another coupon node by the datum coupon of the word of its row, an owner by its recipe with the
coupons and the compiled caps read at the tables. -/
def nodeExprCW (NT : NodeTables R.signature) {b : ℕ} (Q : NodeWindowPrograms NT b) (et : ExprTables)
    (v : MacroVertex) : CExpr R.signature :=
  match v.1 with
  | .inl l => couponNodeW NT Q (winAt b et.wins) (tableAddr et.addr) l v.2
  | .inr recipe =>
      translateRecipeCut (tableAddr et.ra)
        (couponExprW NT (winAt b et.wins) (nodeAt et.nodes) (spineAt et.spines))
        (fun w => capW NT (winAt b et.wins) (tableAddr et.ra w) (cutsAtT et.cuts w)) recipe

/-- **The expression of a node at the tables** (as `nodeExprReadsC`): its expression followed by the readers of its
strand starts, their letters read from the windows at the letter pieces and their ends from the table of ends. -/
def nodeExprW (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) {b : ℕ}
    (Q : NodeWindowPrograms NT b) (et : ExprTables) (v : MacroVertex) : CExpr R.signature :=
  withReads (fun q => X.letterOf (portFirstW (winAt b et.wins q.1) q.2)) (endAt et.ends) et.e0 (tableAddr et.addr)
    v.2 et.starts (nodeExprCW NT Q et v)

section Agreement

variable (NT : NodeTables R.signature) (b : ℕ) (Dd : ReplayDeco) (p : MacroState)

/-- **The tables agree with the decorated replay on its addresses and strand starts**: the address of the empty word,
the address maps of the ribbons and of the recipe words, the strand starts with their pieces, and at the letter piece
of every start its end and its window. -/
structure ExprTables.Of (et : ExprTables) : Prop where
  e0 : et.e0 = (Dd.progOf p).length
  addr : tableAddr et.addr = Dd.addrOf p
  ra : tableAddr et.ra = Dd.raOf p
  starts : et.starts = startPieces Dd.progOf Dd.addrOf p
  ends : ∀ st ∈ et.starts, endAt et.ends st.2.2.1 = readEnd (Dd.prog p) st.2.2.1
  win_starts : ∀ st ∈ et.starts, winAt b et.wins st.2.2.1 = winfo b ((Dd.words p).word st.2.2.1)

/-- The agreement of the tables with the decorated replay along a recipe: at every coupon, at its addresses; at every
cap, its cuts and the windows at their letters. -/
def RecipeTablesOK (et : ExprTables) : SymPlGH.Record.Direct.Expr → Prop
  | .coupon _ s t => CouponAgrees b (Dd.words p) (winAt b et.wins) (nodeAt et.nodes) (spineAt et.spines)
      (Dd.raOf p s) (Dd.raOf p t)
  | .identity _ => True
  | .cup _ => True
  | .cap w => cutsAtT et.cuts w = (Dd.cutsAt p w).map Prod.snd ∧
      ∀ c ∈ Dd.cutsAt p w, winAt b et.wins c.2.2.1 = winfo b ((Dd.words p).word c.2.2.1)
  | .comp f g => RecipeTablesOK et f ∧ RecipeTablesOK et g
  | .tensor f g => RecipeTablesOK et f ∧ RecipeTablesOK et g

/-- **The tables agree with the decorated replay at a node**: at a coupon node the windows at the ports of its row,
at an owner along its recipe. -/
def ExprTables.VertexOK (et : ExprTables) (v : MacroVertex) : Prop :=
  match v.1 with
  | .inl _ => ∀ q ∈ v.2, winAt b et.wins (Dd.addrOf p q.1) = winfo b ((Dd.words p).word (Dd.addrOf p q.1))
  | .inr recipe => RecipeTablesOK b Dd p et recipe

end Agreement

/-- Adding reads depends only on the ends and letters of the pieces. -/
theorem withReads_congr {letter letter' : ℕ × Bool → Fin R.letters} {endOf endOf' : ℕ → Bool} (e0 : ℕ)
    (addr : ℕ → ℕ) (row : List (ℕ × Bool)) :
    ∀ (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) (c : CExpr R.signature),
      (∀ st ∈ pieces, endOf st.2.2.1 = endOf' st.2.2.1 ∧
        letter (st.2.2.1, endOf st.2.2.1) = letter' (st.2.2.1, endOf st.2.2.1)) →
      withReads letter endOf e0 addr row pieces c = withReads letter' endOf' e0 addr row pieces c
  | [], _, _ => rfl
  | st :: pieces, c, h => by
      unfold withReads
      rw [List.foldl_cons, List.foldl_cons]
      have h1 := h st List.mem_cons_self
      have hp : readPort endOf st = readPort endOf' st := by simp only [readPort, h1.1]
      have hr : readPieceOf (S := R.signature) letter endOf st = readPieceOf letter' endOf' st := by
        simp only [readPieceOf]
        rw [h1.2, h1.1]
      rw [hp, hr]
      exact withReads_congr e0 addr row pieces _ fun st' hst' => h st' (List.mem_cons_of_mem _ hst')

variable {NT : NodeTables R.signature} {b : ℕ} (P : NodeTablePrograms NT b) (hb : 1 ≤ b)
  (Q : NodeWindowPrograms NT b) (Dd : ReplayDeco) (p : MacroState) (et : ExprTables)

include P hb in
/-- Tables that are correct for a recipe agree with the window tables. -/
theorem recipeAgree_of_ok :
    ∀ r : SymPlGH.Record.Direct.Expr, RecipeTablesOK b Dd p et r →
      RecipeAgree (Dd.raOf p) (couponExprW NT (winAt b et.wins) (nodeAt et.nodes) (spineAt et.spines))
        (couponExpr NT (Dd.words p)) (fun w => capW NT (winAt b et.wins) (Dd.raOf p w) (cutsAtT et.cuts w))
        (decoCapOf NT Dd p) r
  | .coupon l s t, hr => couponExprW_eq P hb (Dd.words p) hr l
  | .identity _, _ => trivial
  | .cup _, _ => trivial
  | .cap w, hr => by
      show capW NT (winAt b et.wins) (Dd.raOf p w) (cutsAtT et.cuts w) =
        cutCap (readLetterAt NT (Dd.words p)) (Dd.raOf p w) ((Dd.cutsAt p w).map Prod.snd)
      rw [hr.1]
      refine capW_eq hb NT (Dd.words p) _ _ _ fun t ht => ?_
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ht
      exact hr.2 c hc
  | .comp f g, hr => ⟨recipeAgree_of_ok f hr.1, recipeAgree_of_ok g hr.2⟩
  | .tensor f g, hr => ⟨recipeAgree_of_ok f hr.1, recipeAgree_of_ok g hr.2⟩

include P hb in
/-- **The expression of a node at the tables, before its reads, is the expression of the node** wherever the tables
agree with the decorated replay. -/
theorem nodeExprCW_eq {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (hg : et.Of b Dd p) (v : MacroVertex)
    (hv : et.VertexOK b Dd p v) :
    nodeExprCW NT Q et v = nodeExprC NT T p.1.1 (Dd.words p) (Dd.addrOf p) (Dd.raOf p) (decoCapOf NT Dd p) v := by
  obtain ⟨kind, row⟩ := v
  cases kind with
  | inl l =>
      have hv' : ∀ q ∈ row, winAt b et.wins (Dd.addrOf p q.1) = winfo b ((Dd.words p).word (Dd.addrOf p q.1)) := hv
      simp only [nodeExprCW, couponNodeW, nodeExprC, nodeExpr]
      rw [hg.addr]
      by_cases hl : NT.listOne l = true
      · rw [ite_eq_left hl, ite_eq_left hl]
        exact (Q.listOneW_eq _ _ _ l row hv').symm
      · rw [ite_eq_right hl, ite_eq_right hl, boundedRowW_eq b (Dd.words p) _ _ row hv']
        have hb' := occNode_bounded P l (rowWord (Dd.words p) (Dd.addrOf p) row)
        by_cases hlen : (rowWord (Dd.words p) (Dd.addrOf p) row).length ≤ b
        · simp only [hlen, ↓reduceIte, Option.bind_some]
          rcases NT.occNode l (rowWord (Dd.words p) (Dd.addrOf p) row) with _ | k <;> rfl
        · simp only [hlen, ↓reduceIte] at hb' ⊢
          rw [← hb']
          rfl
  | inr recipe =>
      simp only [nodeExprCW, nodeExprC]
      rw [hg.ra]
      exact translateRecipeCut_congr _ recipe (recipeAgree_of_ok P hb Dd p et recipe hv)

include P hb in
/-- **The expression of a node at the tables is the expression of the node with its reads** (`nodeExprReadsC`)
wherever the tables agree with the decorated replay: on its addresses and strand starts, and at the node. -/
theorem nodeExprW_eq (X : CompressedExpansion R.signature) {K : Type} [Field K] [StarRing K] (T : ReplayTable K)
    (hg : et.Of b Dd p) (v : MacroVertex) (hv : et.VertexOK b Dd p v) :
    nodeExprW X NT Q et v = nodeExprReadsC X NT T Dd.progOf Dd.addrOf Dd.raOf (decoCapOf NT Dd) p v := by
  unfold nodeExprW nodeExprReadsC
  rw [nodeExprCW_eq P hb Q Dd p et T hg v hv, hg.e0, hg.addr]
  have hs := hg.starts
  rw [hs]
  apply withReads_congr
  intro st hst
  have hst' : st ∈ et.starts := hs ▸ hst
  refine ⟨hg.ends st hst', ?_⟩
  rw [hg.win_starts st hst', portFirstW_winfo hb]


end SymPlGH.Record.Direct.TrackW
