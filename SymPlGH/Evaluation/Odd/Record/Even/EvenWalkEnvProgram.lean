module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkPass

/-!
# The environment of the walk as a program

Lemma 14.37: the walk reads its
environment: the tokens of the term with their records, the tuple of variables, the decorated program with the lengths
of its nodes and the values of its decorations, the slot data, the tables of the nodes, of the identities and of the
other line keys, the windows of the port words, and the oracle values. The environment program builds it from the term,
the program, the tuple of variables, the values of the decorations, the nodes with the selected letters of their letter
nodes and the two oracle tables (`envProgram`, `envProgram_run`), by the passes of the earlier sections. At a reading whose values
and selected letters are those given, the environment satisfies the conditions of the blocks of the walk (`envProgram_base`,
`envP_tabs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CToken ctokenBits DecoNode decoNodeBits DecoProgram Letter Word WordProgram
  compressBits compressBits_encode eraseDecorated decoProgramBits CompressedExpansion OExpr Forced dualLetter)
open SymPlGH.Record.Direct.CompileProg (NB BB WInfo wIsB lensOf lensProgram lensProgram_run
  eraseProgram eraseProgram_run windowsProgram windowsProgram_run windowsOf)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

/-- **The tokens of a compressed expression**, read off its encoding. -/
def tokensP : Program (CExpr R.signature) (List CToken) compressBits (listBitEncoding ctokenBits) :=
  Program.ofEncodedWord (listBitEncoding ctokenBits) (encodeAsBits compressBits) (fun e => e.tokens)
    fun e => by simp [encodeAsBits_run, compressBits_encode]

/-- The token program returns the postfix tokens of the node. -/
@[simp] theorem tokensP_run (e : CExpr R.signature) : (tokensP (R := R)).run e = e.tokens := rfl

section Env

variable (T : EvenTables M hsize Λ val) (LB : LedgerOps Λ) (Gl : List ℕ) {d : ℕ} (code : R.Perms ↪ Fin d)
  (leaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.Labels R.Perms R.readerCount e →
    R.Perms → SelWord R → Fin M.blocks → T.Entry)
  (trProgram : Program (Letter × ℕ) ℕ (prodBitEncoding letterBits NB) NB)
  (leafP : Program (R.Perms × SelWord R) (Fin M.blocks → T.Entry) (prodBitEncoding permsBits swBits)
    (colBits T LB)) (LK : ℕ)
  (cupFbP : Program (Word × R.Perms × SelWord R × Fin M.blocks) T.Entry
      (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
        (finBitEncoding M.blocks)))) (eBits T LB))
  (capFbP : Program (Word × R.Perms × SelWord R × SelWord R × Fin M.blocks) T.Entry
      (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
        (prodBitEncoding swBits (finBitEncoding M.blocks))))) (eBits T LB))
  (clP : Program ℕ (Fin R.letters) NB (finBitEncoding R.letters))
  (trFbP : Program (Word × ℕ × R.Perms × SelWord R × Fin M.blocks) T.Entry
    (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding NB (prodBitEncoding permsBits (prodBitEncoding swBits
      (finBitEncoding M.blocks))))) (eBits T LB)) (FbW Ks K : ℕ)

variable (R d) in
/-- **The data of the environment**: the term and the program, the tuple of variables, the values of the
decorations, the nodes with the selected letters of their letter nodes, the oracle values of the turn slots and of
the inputs. -/
abbrev EIn := ((CExpr R.signature × DecoProgram) × List (Fin d)) ×
  (List R.Perms × (List (DecoNode × Option (Slot R × Slot R)) × (OTab R × OTab R)))

variable (R d) in
/-- The encoding of the data of the environment. -/
abbrev einBits : BitEncoding (EIn R d) :=
  prodBitEncoding (prodBitEncoding (prodBitEncoding compressBits decoProgramBits) (listBitEncoding (finBitEncoding d)))
    (prodBitEncoding (listBitEncoding permsBits) (prodBitEncoding (listBitEncoding (prodBitEncoding decoNodeBits lsBits))
      (prodBitEncoding (otabBits R) (otabBits R))))

local notation "EI" => EIn R d
local notation "EB" => einBits R d

/-- The term. -/
def eC : Program EI (CExpr R.signature) EB compressBits :=
  (projectFirst _ _).comp ((projectFirst _ _).comp (projectFirst _ _))
/-- The decorated program. -/
def eP : Program EI DecoProgram EB decoProgramBits :=
  (projectSecond _ _).comp ((projectFirst _ _).comp (projectFirst _ _))
/-- The tuple of variables. -/
def eY : Program EI (List (Fin d)) EB (listBitEncoding (finBitEncoding d)) :=
  (projectSecond _ _).comp (projectFirst _ _)
/-- The values of the decorations. -/
def eVals : Program EI (List R.Perms) EB (listBitEncoding permsBits) :=
  (projectFirst _ _).comp (projectSecond _ _)
/-- The nodes with the selected letters of their letter nodes. -/
def eXs : Program EI (List (DecoNode × Option (Slot R × Slot R))) EB
    (listBitEncoding (prodBitEncoding decoNodeBits lsBits)) :=
  (projectFirst _ _).comp ((projectSecond _ _).comp (projectSecond _ _))
/-- The oracle values of the turn slots. -/
def eOr : Program EI (OTab R) EB (otabBits R) :=
  (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp (projectSecond _ _)))
/-- The oracle values of the inputs. -/
def eIr : Program EI (OTab R) EB (otabBits R) :=
  (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp (projectSecond _ _)))

/-- The lengths of the nodes. -/
def eLens : Program EI (List ℕ) EB (listBitEncoding NB) := lensProgram.comp (eP (R := R) (d := d))

/-- The tokens of the term. -/
def eToks : Program EI (List CToken) EB (listBitEncoding ctokenBits) := tokensP.comp (eC (R := R) (d := d))

/-- The records of the tokens. -/
def eRecs : Program EI (List (ARec R.Perms)) EB (listBitEncoding (arecBits R)) :=
  (recsProgram code).comp (((eLens (R := R) (d := d)).fanout eY).fanout eToks)

/-- The slot data of the nodes. -/
def eSl : Program EI (List (NodeSlots R)) EB (listBitEncoding nodeSlotsBits) :=
  slotPassProgram.comp ((constant _ unaryNatBitEncoding Ks).fanout ((eVals (R := R) (d := d)).fanout eXs))

/-- The tables of the data of the nodes. -/
def eNt : Program EI (List (NodeTab R)) EB (listBitEncoding (nodeTabBits R)) :=
  (nodeTabsProgram Gl trProgram).comp ((eVals (R := R) (d := d)).fanout eP)

/-- The tables of the identities. -/
def eId : Program EI (List (IdTab T)) EB (listBitEncoding (tabBits T LB (idKeyCard R))) :=
  (idPassProgram T LB leafP LK).comp (((eVals (R := R) (d := d)).fanout (eSl Ks)).fanout eP)

/-- The context of the pass of the other line keys. -/
def eCtx : Program EI (RCtx T) EB (rctxBits T LB) :=
  ((eP (R := R) (d := d)).fanout (eLens.fanout eVals)).fanout ((eSl Ks).fanout ((eNt Gl trProgram).fanout
    (eId T LB leafP LK Ks)))

/-- The tables of the other line keys. -/
def eRt : Program EI (List (RestTab T Gl)) EB (listBitEncoding (tabBits T LB (restKeyCard R Gl.length))) :=
  (restPassProgram T LB Gl leafP LK cupFbP capFbP clP trFbP FbW).comp
    ((eCtx T LB Gl trProgram leafP LK Ks).fanout (eP (R := R) (d := d)))

/-- The windows of the port words. -/
def eWins : Program EI (List WInfo) EB wIsB := ((windowsProgram K).comp eraseProgram).comp (eP (R := R) (d := d))

/-- **The environment of the walk as a program.** -/
def envProgram : Program EI (WEnv T Gl d) EB (wenvBits T LB Gl d) :=
  (((eToks (R := R) (d := d)).fanout (eRecs code)).fanout eY).fanout
    (((eCtx T LB Gl trProgram leafP LK Ks).fanout (eRt T LB Gl trProgram leafP LK cupFbP capFbP clP trFbP FbW Ks)).fanout
      ((eWins K).fanout (eOr.fanout eIr)))

/-- **The run of the environment program**: the tokens and records of the term, the variables, the context with the
passes over the program, the windows and the oracle tables. -/
theorem envProgram_run (c : CExpr R.signature) (P : DecoProgram) (y : List (Fin d)) (vals : List R.Perms)
    (xs : List (DecoNode × Option (Slot R × Slot R))) (o i : OTab R) :
    (envProgram T LB Gl code trProgram leafP LK cupFbP capFbP clP trFbP FbW Ks K).run (((c, P), y), (vals, (xs, (o, i)))) =
      (((c.tokens, (recsProgram code).run ((lensOf P, y), c.tokens)), y),
        ((((P, lensOf P, vals), (slotPassProgram (R := R)).run (Ks, vals, xs), (nodeTabsProgram Gl trProgram).run (vals, P),
          (idPassProgram T LB leafP LK).run ((vals, (slotPassProgram (R := R)).run (Ks, vals, xs)), P)),
          (restPassProgram T LB Gl leafP LK cupFbP capFbP clP trFbP FbW).run
            (((P, lensOf P, vals), (slotPassProgram (R := R)).run (Ks, vals, xs), (nodeTabsProgram Gl trProgram).run (vals, P),
              (idPassProgram T LB leafP LK).run ((vals, (slotPassProgram (R := R)).run (Ks, vals, xs)), P)), P)),
          (windowsOf K (eraseDecorated P), (o, i)))) := by
  simp [envProgram, eToks, eRecs, eLens, eCtx, eRt, eSl, eNt, eId, eWins, eC, eP, eY, eVals, eXs, eOr, eIr,
    lensProgram_run, eraseProgram_run, windowsProgram_run]

/-- Folding the step of the sums over the nodes adds one entry per node. -/
theorem length_foldl_sumStep {α : Type} (sRead : (ℕ → α) → DecoNode → α) (dflt : α) :
    ∀ (ns : List DecoNode) (acc : List α), (ns.foldl (sumStep sRead dflt) acc).length = acc.length + ns.length
  | [], acc => by simp
  | n :: ns, acc => by
      rw [List.foldl_cons, length_foldl_sumStep sRead dflt ns, sumStep, List.length_append, List.length_singleton,
        List.length_cons]
      omega

/-- The sums of a program have one entry per node. -/
theorem length_sumOf {α : Type} (sRead : (ℕ → α) → DecoNode → α) (dflt : α) (P : DecoProgram) :
    (sumOf sRead dflt P).length = P.length := by
  unfold sumOf
  rw [length_foldl_sumStep]
  simp

/-- **The environment program gives the base of the environment** at a reading whose values of the decorations
and selected letters of the letter nodes are those given. -/
theorem envProgram_base (c : CExpr R.signature) (P : DecoProgram) (y : List (Fin d)) (vals : List R.Perms)
    (xs : List (DecoNode × Option (Slot R × Slot R))) (o i : OTab R) (D : DecoReading R)
    (hvals : ∀ k, D.decoVal k = vals.getD k 1) (hxs1 : xs.map Prod.fst = P)
    (hxs2 : ∀ x ∈ xs, x.2 = letterSlots D x.1) (hKs : 1 ≤ Ks) :
    EnvBase T Gl code y c P D (lensOf P) vals Ks
      ((envProgram T LB Gl code trProgram leafP LK cupFbP capFbP clP trFbP FbW Ks K).run (((c, P), y), (vals, (xs, (o, i))))) where
  toks := by rw [envProgram_run]
  recs := by
    rw [envProgram_run]
    exact recsProgram_recsOf code P y c
  vars := by rw [envProgram_run]
  ctx := by rw [envProgram_run]
  fits := ⟨rfl, hvals⟩
  slots j := by
    rw [envProgram_run]
    show ((slotPassProgram (R := R)).run (Ks, vals, xs)).getD j emptySlots = _
    rw [slotPassProgram_run, slotStep_foldl Ks D vals xs hxs2 [], hxs1]
    exact slotsOf_getD Ks D vals hvals P j
  ks := hKs

end Env

end SymPlGH.Evaluation.Odd.Record.EvenProg
