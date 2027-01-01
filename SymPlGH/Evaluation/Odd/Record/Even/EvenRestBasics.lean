module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenRestFallback

/-!
# The context and the readings of the pass of the other line keys

Lemma 14.37. The step at a read cup, a read cap or a transport of the memo table reads
the tables of the children (`restColL`, `restColR`), the identities along terms obtained from the selected words of
the keys by prefixes, suffixes, moves and concatenations (`idColProgram`, on the programs of the terms), and the expansions
of short terms (`denProgram`). The terms involved have no slots of the duplications of COPY (`noDupRef_take`,
`noDupRef_drop`, `noDupRef_move`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (DecoProgram DecoNode Letter decoNodeBits)
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run decoCodeProgram decoCodeProgram_run)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

/-! ## Prefixes, suffixes and moves keep the terms without duplications -/

section NoDup

variable (P : DecoProgram) (D : DecoReading R)

/-- The prefix of a reference has no duplicated references. -/
theorem noDupRef_refTake : ∀ (i : ℕ) (g : R.Perms) (b : Bool) (n : ℕ), NoDupRef (DecoSel.refTake P D i g b n) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro g b n
  rw [DecoSel.refTake]
  by_cases hle : P.len i ≤ n
  · simp only [hle, ↓reduceIte]
    trivial
  · simp only [hle, ↓reduceIte]
    generalize P.node i = nd
    cases nd <;> simp only <;> (try split_ifs) <;>
      first
      | trivial
      | exact ih _ (by assumption) _ _ _
      | exact ⟨trivial, ih _ (by assumption) _ _ _⟩

/-- The suffix of a reference has no duplicated references. -/
theorem noDupRef_refDrop : ∀ (i : ℕ) (g : R.Perms) (b : Bool) (n : ℕ), NoDupRef (DecoSel.refDrop P D i g b n) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro g b n
  rw [DecoSel.refDrop]
  by_cases h0 : n = 0
  · simp only [h0, ↓reduceIte]
    trivial
  · by_cases hle : P.len i ≤ n
    · simp only [h0, hle, ↓reduceIte]
      trivial
    · simp only [h0, hle, ↓reduceIte]
      generalize P.node i = nd
      cases nd <;> simp only <;> (try split_ifs) <;>
        first
        | trivial
        | exact ih _ (by assumption) _ _ _
        | exact ⟨ih _ (by assumption) _ _ _, trivial⟩

/-- Taking a prefix of a decorated selection keeps it free of duplicated references. -/
theorem noDupRef_take (c : ℕ) : ∀ σ : DecoSel R R.Perms, NoDupRef σ → NoDupRef (DecoSel.take P D c σ)
  | .lit _, _ => trivial
  | .ref i g b, _ => noDupRef_refTake P D i g b c
  | .cat x y, ⟨hx, hy⟩ => by
      simp only [DecoSel.take]
      split_ifs
      · exact noDupRef_take c x hx
      · exact ⟨hx, noDupRef_take _ y hy⟩
  | .dupRef _ _ _ _, h => absurd h id

/-- Dropping a prefix of a decorated selection keeps it free of duplicated references. -/
theorem noDupRef_drop (c : ℕ) : ∀ σ : DecoSel R R.Perms, NoDupRef σ → NoDupRef (DecoSel.drop P D c σ)
  | .lit _, _ => trivial
  | .ref i g b, _ => noDupRef_refDrop P D i g b c
  | .cat x y, ⟨hx, hy⟩ => by
      simp only [DecoSel.drop]
      split_ifs
      · exact noDupRef_drop _ y hy
      · exact ⟨noDupRef_drop c x hx, hy⟩
  | .dupRef _ _ _ _, h => absurd h id

/-- Moving a decorated selection by a label keeps it free of duplicated references. -/
theorem noDupRef_move (h : R.Perms) : ∀ σ : DecoSel R R.Perms, NoDupRef σ → NoDupRef (DecoSel.move h σ)
  | .lit _, _ => trivial
  | .ref _ _ _, _ => trivial
  | .cat x y, ⟨hx, hy⟩ => ⟨noDupRef_move h x hx, noDupRef_move h y hy⟩
  | .dupRef _ _ _ _, hd => absurd hd id

/-- The selection of a cup has no duplicated references. -/
theorem noDupRef_cupSel (q : ℕ × Bool) (g : R.Perms) : NoDupRef (cupSel q g : DecoSel R R.Perms) := ⟨trivial, trivial⟩

/-- The selection of a cap has no duplicated references. -/
theorem noDupRef_capSel (q : ℕ × Bool) (g : R.Perms) : NoDupRef (capSel q g : DecoSel R R.Perms) := ⟨trivial, trivial⟩

end NoDup

/-! ## The context of the pass -/

section Context

variable (T : EvenTables M hsize Λ val) (LB : LedgerOps Λ) (Gl : List ℕ)

/-- **The context of the pass of the other line keys**: the decorated program with the lengths and the values of
its decorations, the slot data and the tables of the data of the nodes, and the tables of the identities. -/
abbrev RCtx (T : EvenTables M hsize Λ val) :=
  DCtx R × List (NodeSlots R) × List (NodeTab R) × List (IdTab T)

/-- The encoding of the context of the pass. -/
abbrev rctxBits : BitEncoding (RCtx T) :=
  prodBitEncoding (dctxBits R) (prodBitEncoding (listBitEncoding nodeSlotsBits)
    (prodBitEncoding (listBitEncoding (nodeTabBits R)) (listBitEncoding (tabBits T LB (idKeyCard R)))))

/-- The input of a cell of the pass. -/
abbrev RIn := CellIn (RCtx T) DecoNode T (restKeyCard R Gl.length)

/-- The encoding of the input of a cell of the pass. -/
abbrev rinBits : BitEncoding (RIn T Gl) := cellInBits T LB (rctxBits T LB) decoNodeBits (restKeyCard R Gl.length)

/-- The fields of the input of a cell. -/
def xCtx : Program (RIn T Gl) (RCtx T) (rinBits T LB Gl) (rctxBits T LB) := (projectFirst _ _).comp (projectFirst _ _)
/-- The decorated program context of the input of a cell. -/
def xC : Program (RIn T Gl) (DCtx R) (rinBits T LB Gl) (dctxBits R) := (projectFirst _ _).comp (xCtx T LB Gl)
/-- The node slots of the input of a cell. -/
def xSl : Program (RIn T Gl) (List (NodeSlots R)) (rinBits T LB Gl) (listBitEncoding nodeSlotsBits) :=
  (projectFirst _ _).comp ((projectSecond _ _).comp (xCtx T LB Gl))
/-- The node tables of the input of a cell. -/
def xNt : Program (RIn T Gl) (List (NodeTab R)) (rinBits T LB Gl) (listBitEncoding (nodeTabBits R)) :=
  (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp (xCtx T LB Gl)))
/-- The identity tables of the input of a cell. -/
def xId : Program (RIn T Gl) (List (IdTab T)) (rinBits T LB Gl) (listBitEncoding (tabBits T LB (idKeyCard R))) :=
  (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp (xCtx T LB Gl)))
/-- The tables of the other line keys computed so far, in the input of a cell. -/
def xRt : Program (RIn T Gl) (List (RestTab T Gl)) (rinBits T LB Gl)
    (listBitEncoding (tabBits T LB (restKeyCard R Gl.length))) :=
  (projectSecond _ _).comp (projectFirst _ _)
/-- The index of the current node: the number of tables of the other line keys computed so far. -/
def xJ : Program (RIn T Gl) ℕ (rinBits T LB Gl) NB := (lengthFramedList _).comp (xRt T LB Gl)
/-- The current node of the input of a cell. -/
def xNode : Program (RIn T Gl) DecoNode (rinBits T LB Gl) decoNodeBits := projectSecond _ _
/-- The tag of the code of the current node. -/
def xTag : Program (RIn T Gl) ℕ (rinBits T LB Gl) NB :=
  (projectFirst NB _).comp (decoCodeProgram.comp (xNode T LB Gl))
/-- The first argument of the code of the current node. -/
def xA1 : Program (RIn T Gl) ℕ (rinBits T LB Gl) NB :=
  (projectFirst NB _).comp ((projectSecond NB _).comp (decoCodeProgram.comp (xNode T LB Gl)))
/-- The second argument of the code of the current node. -/
def xA2 : Program (RIn T Gl) ℕ (rinBits T LB Gl) NB :=
  (projectFirst NB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp (decoCodeProgram.comp (xNode T LB Gl))))

/-- The length of a node. -/
def xLen (i : Program (RIn T Gl) ℕ (rinBits T LB Gl) NB) : Program (RIn T Gl) ℕ (rinBits T LB Gl) NB :=
  getDP i ((projectFirst _ _).comp ((projectSecond _ _).comp (xC T LB Gl))) 0

/-- The value of a decoration. -/
def xVal (k : Program (RIn T Gl) ℕ (rinBits T LB Gl) NB) : Program (RIn T Gl) R.Perms (rinBits T LB Gl) permsBits :=
  getDP k ((projectSecond _ _).comp ((projectSecond _ _).comp (xC T LB Gl))) 1

/-- The context program returns the context of the cell input. -/
@[simp] theorem xCtx_run (x : RIn T Gl) : (xCtx T LB Gl).run x = x.1.1 := rfl
/-- The program context program returns the decorated program context of the cell input. -/
@[simp] theorem xC_run (x : RIn T Gl) : (xC T LB Gl).run x = x.1.1.1 := rfl
/-- The node slots program returns the node slots of the cell input. -/
@[simp] theorem xSl_run (x : RIn T Gl) : (xSl T LB Gl).run x = x.1.1.2.1 := rfl
/-- The node tables program returns the node tables of the cell input. -/
@[simp] theorem xNt_run (x : RIn T Gl) : (xNt T LB Gl).run x = x.1.1.2.2.1 := rfl
/-- The identity tables program returns the identity tables of the cell input. -/
@[simp] theorem xId_run (x : RIn T Gl) : (xId T LB Gl).run x = x.1.1.2.2.2 := rfl
/-- The tables program returns the tables computed so far. -/
@[simp] theorem xRt_run (x : RIn T Gl) : (xRt T LB Gl).run x = x.1.2 := rfl
/-- The node index program returns the number of tables computed so far. -/
@[simp] theorem xJ_run (x : RIn T Gl) : (xJ T LB Gl).run x = x.1.2.length := by simp [xJ]
/-- The node program returns the current node. -/
@[simp] theorem xNode_run (x : RIn T Gl) : (xNode T LB Gl).run x = x.2 := rfl
/-- The tag program returns the tag of the code of the current node. -/
@[simp] theorem xTag_run (x : RIn T Gl) : (xTag T LB Gl).run x = (SymPlGH.Record.Direct.decoNodeCode x.2).1 := rfl
/-- The first argument program returns the first argument of the code of the current node. -/
@[simp] theorem xA1_run (x : RIn T Gl) : (xA1 T LB Gl).run x = (SymPlGH.Record.Direct.decoNodeCode x.2).2.1 := rfl
/-- The second argument program returns the second argument of the code of the current node. -/
@[simp] theorem xA2_run (x : RIn T Gl) : (xA2 T LB Gl).run x = (SymPlGH.Record.Direct.decoNodeCode x.2).2.2.1 := rfl
/-- The length program returns the length of the node at the given index, or `0`. -/
@[simp] theorem xLen_run (i : Program (RIn T Gl) ℕ (rinBits T LB Gl) NB) (x : RIn T Gl) :
    (xLen T LB Gl i).run x = x.1.1.1.2.1.getD (i.run x) 0 := by simp [xLen]
/-- The value program returns the value of the decoration at the given index, or `1`. -/
@[simp] theorem xVal_run (k : Program (RIn T Gl) ℕ (rinBits T LB Gl) NB) (x : RIn T Gl) :
    (xVal T LB Gl k).run x = x.1.1.1.2.2.getD (k.run x) 1 := by simp [xVal]

/-- The keys of the read cups, read caps and transports of the last letter, and their encoding. -/
abbrev keyLBits : BitEncoding (Fin 3 × (Bool × R.Perms × R.Perms)) :=
  prodBitEncoding (finBitEncoding 3) (prodBitEncoding BB (prodBitEncoding permsBits permsBits))

/-- The keys of the transports of a current, and their encoding. -/
abbrev keyRBits : BitEncoding (Bool × Fin Gl.length × R.Perms × Slot R × R.Perms) :=
  prodBitEncoding BB (prodBitEncoding (finBitEncoding Gl.length) (prodBitEncoding permsBits
    (prodBitEncoding slotBits permsBits)))

/-- **The column of a read cup, read cap or transport of the last letter of a node in the tables.** -/
def restColL (i : Program (RIn T Gl) ℕ (rinBits T LB Gl) NB)
    (key : Program (RIn T Gl) (Fin 3 × (Bool × R.Perms × R.Perms)) (rinBits T LB Gl) keyLBits) :
    Program (RIn T Gl) (Fin M.blocks → T.Entry) (rinBits T LB Gl) (colBits T LB) :=
  let tab : Program _ (RestTab T Gl) (rinBits T LB Gl) (tabBits T LB (restKeyCard R Gl.length)) :=
    getDP i (xRt T LB Gl) fun _ => noneCol T
  let idx : Program _ (Fin (restKeyCard R Gl.length)) (rinBits T LB Gl) (finBitEncoding _) :=
    (ofFiniteDomain keyLBits (finBitEncoding (restKeyCard R Gl.length))
      (fun k => restKeyEquiv Gl.length (.inl k))).comp key
  (selectFiniteProgram (finBitEncoding (restKeyCard R Gl.length)) (tabBits T LB (restKeyCard R Gl.length))
    (colBits T LB) (fun k => finitePiGet (fun _ => colBits T LB) k) (noneCol T)).comp (idx.fanout tab)

/-- The program of the column at a left line key returns the column of the table of the given node at that key. -/
@[simp] theorem restColL_run (i : Program (RIn T Gl) ℕ (rinBits T LB Gl) NB)
    (key : Program (RIn T Gl) (Fin 3 × (Bool × R.Perms × R.Perms)) (rinBits T LB Gl) keyLBits) (x : RIn T Gl) :
    (restColL T LB Gl i key).run x = restAt T Gl x.1.2 (i.run x) (.inl (key.run x)) := by
  funext col
  simp [restColL, restAt]

/-- **The column of a transport of a current through a node in the tables.** -/
def restColR (i : Program (RIn T Gl) ℕ (rinBits T LB Gl) NB)
    (key : Program (RIn T Gl) (Bool × Fin Gl.length × R.Perms × Slot R × R.Perms) (rinBits T LB Gl) (keyRBits Gl)) :
    Program (RIn T Gl) (Fin M.blocks → T.Entry) (rinBits T LB Gl) (colBits T LB) :=
  let tab : Program _ (RestTab T Gl) (rinBits T LB Gl) (tabBits T LB (restKeyCard R Gl.length)) :=
    getDP i (xRt T LB Gl) fun _ => noneCol T
  let idx : Program _ (Fin (restKeyCard R Gl.length)) (rinBits T LB Gl) (finBitEncoding _) :=
    (ofFiniteDomain (keyRBits Gl) (finBitEncoding (restKeyCard R Gl.length))
      (fun k => restKeyEquiv Gl.length (.inr k))).comp key
  (selectFiniteProgram (finBitEncoding (restKeyCard R Gl.length)) (tabBits T LB (restKeyCard R Gl.length))
    (colBits T LB) (fun k => finitePiGet (fun _ => colBits T LB) k) (noneCol T)).comp (idx.fanout tab)

/-- The program of the column at a right line key returns the column of the table of the given node at that key. -/
@[simp] theorem restColR_run (i : Program (RIn T Gl) ℕ (rinBits T LB Gl) NB)
    (key : Program (RIn T Gl) (Bool × Fin Gl.length × R.Perms × Slot R × R.Perms) (rinBits T LB Gl) (keyRBits Gl))
    (x : RIn T Gl) :
    (restColR T LB Gl i key).run x = restAt T Gl x.1.2 (i.run x) (.inr (key.run x)) := by
  funext col
  simp [restColR, restAt]

/-! ### Terms -/

/-- The prefix of the tokens of a term. -/
def takeTP (ts : Program (RIn T Gl) (List (Tok R)) (rinBits T LB Gl) (termBits R))
    (c : Program (RIn T Gl) ℕ (rinBits T LB Gl) NB) : Program (RIn T Gl) (List (Tok R)) (rinBits T LB Gl) (termBits R) :=
  (termTakeProgram R).comp ((xC T LB Gl).fanout (ts.fanout c))

/-- The suffix of the tokens of a term. -/
def dropTP (ts : Program (RIn T Gl) (List (Tok R)) (rinBits T LB Gl) (termBits R))
    (c : Program (RIn T Gl) ℕ (rinBits T LB Gl) NB) : Program (RIn T Gl) (List (Tok R)) (rinBits T LB Gl) (termBits R) :=
  (termDropProgram R).comp ((xC T LB Gl).fanout (ts.fanout c))

/-- The move of the tokens of a term. -/
def moveTP (h : Program (RIn T Gl) R.Perms (rinBits T LB Gl) permsBits)
    (ts : Program (RIn T Gl) (List (Tok R)) (rinBits T LB Gl) (termBits R)) :
    Program (RIn T Gl) (List (Tok R)) (rinBits T LB Gl) (termBits R) :=
  termMoveProgram.comp (h.fanout ts)

/-- The concatenation of two terms on their tokens. -/
def catTP (x y : Program (RIn T Gl) (List (Tok R)) (rinBits T LB Gl) (termBits R)) :
    Program (RIn T Gl) (List (Tok R)) (rinBits T LB Gl) (termBits R) :=
  appP (appP x y) (singleProgram (constant _ _ catTok))

/-- The selected word of a short term from its tokens. -/
def denProgram (ts : Program (RIn T Gl) (List (Tok R)) (rinBits T LB Gl) (termBits R)) :
    Program (RIn T Gl) (SelWord R) (rinBits T LB Gl) swBits :=
  denToksProgram.comp (ts.fanout (xSl T LB Gl))

/-- The prefix program returns the prefix of the term at the given length in the program context. -/
@[simp] theorem takeTP_run (ts c) (x : RIn T Gl) :
    (takeTP T LB Gl ts c).run x = (termTakeProgram R).run (x.1.1.1, (ts.run x, c.run x)) := rfl
/-- The suffix program returns the suffix of the term after the given length in the program context. -/
@[simp] theorem dropTP_run (ts c) (x : RIn T Gl) :
    (dropTP T LB Gl ts c).run x = (termDropProgram R).run (x.1.1.1, (ts.run x, c.run x)) := rfl
/-- The move program moves every token of the term by the label. -/
@[simp] theorem moveTP_run (h ts) (x : RIn T Gl) : (moveTP T LB Gl h ts).run x = (ts.run x).map (moveTok (h.run x)) := by
  simp [moveTP]
/-- The concatenation program joins the two terms followed by a concatenation token. -/
@[simp] theorem catTP_run (x y) (i : RIn T Gl) : (catTP T LB Gl x y).run i = x.run i ++ y.run i ++ [catTok] := by
  simp [catTP]
/-- The denotation program returns the selected word of the term at the node slots. -/
@[simp] theorem denProgram_run (ts) (x : RIn T Gl) : (denProgram T LB Gl ts).run x = denToks x.1.1.2.1 (ts.run x) := by
  simp [denProgram]

/-- The tokens of a reference as a program. -/
def refTP (i : Program (RIn T Gl) ℕ (rinBits T LB Gl) NB) (g : Program (RIn T Gl) R.Perms (rinBits T LB Gl) permsBits)
    (b : Program (RIn T Gl) Bool (rinBits T LB Gl) BB) : Program (RIn T Gl) (List (Tok R)) (rinBits T LB Gl) (termBits R) :=
  singleProgram (mkTok (constant _ NB 1) (constant _ _ []) i g b)

/-- The reference program returns the one-token term of the reference. -/
@[simp] theorem refTP_run (i g b) (x : RIn T Gl) : (refTP T LB Gl i g b).run x = [refTok (i.run x) (g.run x) (b.run x)] := by
  simp [refTP, refTok]

variable (leafP : Program (R.Perms × SelWord R) (Fin M.blocks → T.Entry) (prodBitEncoding permsBits swBits)
  (colBits T LB)) (LK : ℕ)

/-- **The identity along a term**, from its tokens, at a twist. -/
def idColProgram (ts : Program (RIn T Gl) (List (Tok R)) (rinBits T LB Gl) (termBits R))
    (h : Program (RIn T Gl) R.Perms (rinBits T LB Gl) permsBits) :
    Program (RIn T Gl) (Fin M.blocks → T.Entry) (rinBits T LB Gl) (colBits T LB) :=
  (idFoldProgram T LB leafP LK).comp (((xId T LB Gl).fanout h).fanout ts)

/-- The identity column program returns the identity fold of the term at the label, at the identity tables. -/
theorem idColProgram_run {leafCol : R.Perms → SelWord R → Fin M.blocks → T.Entry}
    (hleafP : ∀ h s, leafP.run (h, s) = leafCol h s)
    (hleafW : ∀ h s, cw T LB (leafCol h s) ≤ LK * ((swBits (R := R)).size s + 1)) (ts h) (x : RIn T Gl) :
    (idColProgram T LB Gl leafP LK ts h).run x = idFold T leafCol x.1.1.2.2.2 (h.run x) (ts.run x) := by
  simp only [idColProgram, Program.comp_run, Program.fanout_run, xId_run]
  exact idFoldProgram_run T LB leafP hleafP hleafW _ _ _

end Context

end SymPlGH.Evaluation.Odd.Record.EvenProg
