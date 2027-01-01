module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeReadOff
public import SymPlGH.Evaluation.Odd.Record.Even.EvenStripHandle
public import SymPlGH.Evaluation.Odd.Record.Even.EvenReadSlots
public import SymPlGH.Evaluation.Odd.Record.StrandTurnCoords
public import SymPlGH.Evaluation.Odd.Record.LiftedStrandLive
/-!
# The handle tables of the probe evaluator

Lemma 14.37 (the transition tables: for every node of kind F, for the letter updates of a strip and for every
tuple of representatives realised together at one node of some instance, the value of its local multilinear map as
`0` or `c v'` with `c` a nonzero number and `v'` a representative).

The handles of the probe evaluator read fixed finite tables:

* `localH`: the local matrix of a closure or local coupon;
* `leafH`: the probe row of a leaf coupon at an output selected word and an output column;
* `gateH`: the local matrix of the one-letter gate of a word subdivision;
* `idProbeH`: the probe row of the identity of one selected letter.

Each is the entry of least weight (`choiceEntryW`, the weight of a ledger given by `wt`) among the entries of the
tables representing its value at every labelling admitted by the evaluator (`ProbeAdmits`: consistent, the selected
labels the tuple of variables, the labels at the word coordinates the turn tuple read from the oracle); the gate
handle is read at the ports of length at most `K`. At a table node the admitted labelling is unique
(`admits_table_unique`): its expansion is forced up to reader layers and the word coordinates of a table node are the
slots of its readers. At every node it is unique when the word coordinates are the turn coordinates
(`admits_unique_of_turnCoords`): the occurrences, as the decoder of an enlarged decoder leaf, carry their labels in the
tuple. So the handles satisfy the specifications of `ProbeHyps` and of the strip handle (`localH_rep`, `leafH_rep`,
`gateH_rep`, `idProbeH_rep`) as soon as the values are representatives of the tables or zero, and the leaf and identity
handles as soon as the values are represented by entries of the tables (`leafH_rep_of_represents`,
`idProbeH_rep_of_represents`: zero or a ledger value times a representative, Lemma 14.37). The outputs of the local
maps are bounded by the bound of their table entries (`localOut_of_table`). Under the same coverage every handle weighs
at most the weight of the unit ledger (`plw_localH_le`, `pew_leafH_le`, `plw_gateH_le`, `pew_idProbeH_le`): a
representative itself, with the ledger `1`, or the zero entry is among the entries it is chosen from.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion OExpr portWordAt Letter dualLetter WordProgram Forced readCup
  readCap)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

section Choice

open Classical in
/-- **The entry of least weight** among those satisfying a specification, `none` when there is none. -/
def choiceEntryW {α : Type} (w : Option α → ℕ) (Good : Option α → Prop) : Option α :=
  if h : ∃ n, ∃ x, Good x ∧ w x = n then (Nat.find_spec h).choose else none

open Classical in
/-- The chosen entry satisfies the property when some entry does. -/
theorem choiceEntryW_spec {α : Type} {w : Option α → ℕ} {Good : Option α → Prop} (h : ∃ x, Good x) :
    Good (choiceEntryW w Good) := by
  obtain ⟨x, hx⟩ := h
  have h' : ∃ n, ∃ x, Good x ∧ w x = n := ⟨w x, x, hx, rfl⟩
  unfold choiceEntryW
  rw [dite_eq_left h']
  exact (Nat.find_spec h').choose_spec.1

end Choice

namespace ProbeTables

variable (P : ProbeTables M hsize Λ val)

/-- A probe row that is zero or a representative is represented by an entry. -/
theorem exists_represents {v : M.PRow} (h : v = 0 ∨ ∃ r, P.rep r = v) : ∃ x, P.Represents x v := by
  rcases h with h | ⟨r, rfl⟩
  · refine ⟨some none, by simp, ?_⟩
    rw [h]
    rfl
  · exact ⟨some (some (1, r)), by simp, by simp [entryVal]⟩

/-- A local matrix that is a representative is represented by a local entry. -/
theorem exists_lrepresents {A : M.LMat} {w : List (Fin R.letters)} (h : ∃ a, P.lrep a = A ∧ P.lout a = w) :
    ∃ x, P.LRepresents x w A := by
  obtain ⟨a, rfl, hw⟩ := h
  exact ⟨some (some (1, a)), Or.inr ⟨1, a, rfl, hw, by simp⟩⟩

/-- **The weight of a probe entry** under a weight `wt` of the ledgers: the weight of its ledger. -/
def pew (wt : Λ → ℕ) : P.Entry → ℕ
  | some (some a) => wt a.1
  | _ => 0

/-- The weight of an entry of a local matrix under a weight of the ledgers. -/
def plw (wt : Λ → ℕ) : P.LEntry → ℕ
  | some (some a) => wt a.1
  | _ => 0

end ProbeTables

namespace MultLines

variable (ML : MultLines M hsize)

/-- **The local matrix of a map depends only on its term.** -/
theorem lmat_congr_termOf {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ ℓ' : Expr.Labels R.Perms R.readerCount e) (he : R.termOf laws e ℓ = R.termOf laws e ℓ') (h : R.Perms) :
    ML.lmat e ℓ h = ML.lmat e ℓ' h := by
  have hu : R.unitOf laws e ℓ = R.unitOf laws e ℓ' := by
    show atUnit (R.regAlgebra laws) (R.termOf laws e ℓ) = atUnit (R.regAlgebra laws) (R.termOf laws e ℓ')
    rw [he]
  funext p r
  unfold MultLines.lmat MultLines.trow
  rw [hu]

end MultLines

section ProbeAdmits

variable (laws) {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d)
  (ws : SymPlGH.Record.Direct.WordProgram) (wp : CExpr R.signature → List ℕ) (A : SelAlg R)
  (X : CompressedExpansion R.signature) (O : ℕ → A.Sel) (Q : CExpr R.signature → A.Sel → Prop)

/-- **The labellings admitted by the evaluator** at a node of the compressed expression (Lemma 14.34): consistent, the
selected labels the tuple of variables, the labels at the word coordinates the turn tuple read from the oracle. -/
def ProbeAdmits (c : CExpr R.signature) (y : List (Fin d)) (off : ℕ) (E : Σ u v, OExpr R.signature u v) (ps : List ℕ)
    (ℓ : Expr.Labels R.Perms R.readerCount E.2.2) : Prop :=
  R.ConsistentNode laws E.2.2 ℓ ∧ Agrees code hr E.2.2 ℓ ps y ∧ OracleFits wp A O Q c off ∧
    Agrees code hr E.2.2 ℓ (wordCoords ws X wp c) (oracleTurns hr A O c off)

variable {laws code hr ws wp A X O Q}

/-- **At a table node the admitted labelling is unique** (Lemma 14.34): the entry is forced up to reader layers and
its reader slots are the word coordinates of the node. -/
theorem admits_table_unique (forced : X.ForcedLists R laws)
    (hwp : ∀ l s t e, X.table l (portWordAt ws s) (portWordAt ws t) = some e → wp (.table l s t) = readSlots e)
    (l : ℕ) (s t : ℕ × Bool) (y : List (Fin d)) (off : ℕ) {E : Σ u v, OExpr R.signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars X ws (.table l s t) = some (E, ps)) (ℓ ℓ' : Expr.Labels R.Perms R.readerCount E.2.2)
    (h : ProbeAdmits laws code hr ws wp A X O Q (.table l s t) y off E ps ℓ)
    (h' : ProbeAdmits laws code hr ws wp A X O Q (.table l s t) y off E ps ℓ') : ℓ = ℓ' := by
  simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at hE
  obtain ⟨e, he, rfl, rfl⟩ := hE
  have hw := h.2.2.2
  have hw' := h'.2.2.2
  simp only [wordCoords, hwp l s t e he] at hw hw'
  exact labels_eq_of_readSlots code hr e (forced.table _ _ _ e he) ℓ ℓ' _ h.1 h'.1 hw hw'

end ProbeAdmits

section Handles

variable {d : ℕ} (ML : MultLines M hsize) (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d)
  (ws : SymPlGH.Record.Direct.WordProgram) (wp : CExpr R.signature → List ℕ) (A : SelAlg R)
  (P : ProbeTables M hsize Λ val) (X : CompressedExpansion R.signature) (O : ℕ → A.Sel)
  (Q : CExpr R.signature → A.Sel → Prop) (wt : Λ → ℕ)

/-- **The handle of a local map** (Lemma 14.37): the entry of least weight representing its local matrix
at every admitted labelling. -/
def localH (f : CExpr R.signature) (y : List (Fin d)) (off : ℕ) (h : R.Perms) : P.LEntry :=
  choiceEntryW (P.plw wt) fun x => ∀ (E : Σ u v, OExpr R.signature u v) (ps : List ℕ),
    CExpr.expandVars X ws f = some (E, ps) →
    ∀ ℓ, ProbeAdmits laws code hr ws wp A X O Q f y off E ps ℓ → P.LRepresents x E.2.1 (ML.lmat E.2.2 ℓ h)

/-- **The handle of a leaf** (Lemma 14.37): the entry of least weight representing its probe row at the
output selected word and the output column, at every admitted labelling, when its leg words are tied (`LeafTie`). -/
def leafH (c : CExpr R.signature) (y : List (Fin d)) (off : ℕ) (h : R.Perms) (sv : A.Sel) (col : Fin M.blocks) :
    P.Entry :=
  choiceEntryW (P.pew wt) fun x => LeafTie ws c → ∀ (E : Σ u v, OExpr R.signature u v) (ps : List ℕ),
    CExpr.expandVars X ws c = some (E, ps) →
    ∀ ℓ, ProbeAdmits laws code hr ws wp A X O Q c y off E ps ℓ → ∀ ev : (A.den sv).letters = E.2.1,
      P.Represents x (ML.prow E.2.2 ℓ h (A.den sv) ev col)

variable {ML code hr ws wp A P X O Q wt}

/-- **The local handle represents the local matrix** (`ProbeHyps.localRep` for the closure and local coupons), when the
local matrices of their table entries are representatives of the tables. -/
theorem localH_rep (closeL localL : ℕ → Bool) (forced : X.ForcedLists R laws)
    (hwp : ∀ l s t e, X.table l (portWordAt ws s) (portWordAt ws t) = some e → wp (.table l s t) = readSlots e)
    (hcov : ∀ l us vs e, (closeL l || localL l) = true → X.table l us vs = some e →
      ∀ (ℓ : Expr.Labels R.Perms R.readerCount e) (h : R.Perms),
        ∃ a, P.lrep a = ML.lmat e ℓ h ∧ P.lout a = vs.map X.letterOf) :
    ∀ f : CExpr R.signature, isLocalC closeL localL f = true → ∀ {E : Σ u v, OExpr R.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws f = some (E, ps) → ∀ (ℓ : Expr.Labels R.Perms R.readerCount E.2.2) (y : List (Fin d))
        (off : ℕ), R.ConsistentNode laws E.2.2 ℓ → Agrees code hr E.2.2 ℓ ps y → OracleFits wp A O Q f off →
        Agrees code hr E.2.2 ℓ (wordCoords ws X wp f) (oracleTurns hr A O f off) →
        ∀ h : R.Perms, P.LRepresents (localH ML code hr ws wp A P X O Q wt f y off h) E.2.1 (ML.lmat E.2.2 ℓ h) := by
  intro f hf E ps hE ℓ y off hc hy hfit hw h
  cases f with
  | table l s t =>
      have hl : (closeL l || localL l) = true := hf
      have hadm : ProbeAdmits laws code hr ws wp A X O Q (.table l s t) y off E ps ℓ := ⟨hc, hy, hfit, hw⟩
      have hex : ∃ x : P.LEntry, ∀ (E' : Σ u v, OExpr R.signature u v) (ps' : List ℕ),
          CExpr.expandVars X ws (.table l s t) = some (E', ps') →
          ∀ ℓ', ProbeAdmits laws code hr ws wp A X O Q (.table l s t) y off E' ps' ℓ' →
            P.LRepresents x E'.2.1 (ML.lmat E'.2.2 ℓ' h) := by
        have hE₀ := hE
        simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at hE₀
        obtain ⟨e, he, rfl, rfl⟩ := hE₀
        obtain ⟨x, hx⟩ := P.exists_lrepresents (hcov l _ _ e hl he ℓ h)
        refine ⟨x, fun E' ps' hE' ℓ' hadm' => ?_⟩
        have e' := hE.symm.trans hE'
        simp only [Option.some.injEq, Prod.mk.injEq] at e'
        obtain ⟨rfl, rfl⟩ := e'
        rw [← admits_table_unique forced hwp l s t y off hE ℓ ℓ' hadm hadm']
        exact hx
      exact choiceEntryW_spec hex E ps hE ℓ hadm
  | _ => simp [isLocalC] at hf

/-- **The leaf handle represents the probe row** (`ProbeHyps.leafRep` for the leaf coupons), when the probe rows of
their table entries are represented by entries of the tables (Lemma 14.37: zero or `c v'`, `c` a ledger value and `v'`
a representative). -/
theorem leafH_rep_of_represents (leafL : ℕ → Bool) (isLocal isStripP : CExpr R.signature → Bool)
    (hcov : ∀ c : CExpr R.signature, isLeafC leafL c = true → LeafTie ws c →
      ∀ {E : Σ u v, OExpr R.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → ∀ (ℓ : Expr.Labels R.Perms R.readerCount E.2.2) (h : R.Perms)
        (svw : SelWord R) (ev : svw.letters = E.2.1) (col : Fin M.blocks),
        ∃ x : P.Entry, P.Represents x (ML.prow E.2.2 ℓ h svw ev col))
    (huniq : ∀ c : CExpr R.signature, isLeafC leafL c = true → ∀ (y : List (Fin d)) (off : ℕ)
      {E : Σ u v, OExpr R.signature u v} {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) →
      ∀ ℓ ℓ' : Expr.Labels R.Perms R.readerCount E.2.2, ProbeAdmits laws code hr ws wp A X O Q c y off E ps ℓ →
        ProbeAdmits laws code hr ws wp A X O Q c y off E ps ℓ' → ℓ = ℓ') :
    ∀ c : CExpr R.signature, ProbeLeaf isLocal isStripP c → isLeafC leafL c = true → LeafTie ws c →
      ∀ {E : Σ u v, OExpr R.signature u v} {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) →
      ∀ (ℓ : Expr.Labels R.Perms R.readerCount E.2.2) (y : List (Fin d)) (off : ℕ), R.ConsistentNode laws E.2.2 ℓ →
      Agrees code hr E.2.2 ℓ ps y → OracleFits wp A O Q c off →
      Agrees code hr E.2.2 ℓ (wordCoords ws X wp c) (oracleTurns hr A O c off) →
      ∀ (h : R.Perms) (sv : A.Sel) (svw : SelWord R), A.den sv = svw → ∀ (ev : svw.letters = E.2.1),
      (∀ s ∈ svw, M.isLine s.1) → ∀ col : Fin M.blocks,
      P.Represents (leafH ML code hr ws wp A P X O Q wt c y off h sv col) (ML.prow E.2.2 ℓ h svw ev col) := by
  intro c _ hlf htie E ps hE ℓ y off hc hy hfit hw h sv svw hsv ev _ col
  subst hsv
  have hadm : ProbeAdmits laws code hr ws wp A X O Q c y off E ps ℓ := ⟨hc, hy, hfit, hw⟩
  have hex : ∃ x : P.Entry, LeafTie ws c → ∀ (E' : Σ u v, OExpr R.signature u v) (ps' : List ℕ),
      CExpr.expandVars X ws c = some (E', ps') →
      ∀ ℓ', ProbeAdmits laws code hr ws wp A X O Q c y off E' ps' ℓ' →
        ∀ ev' : (A.den sv).letters = E'.2.1, P.Represents x (ML.prow E'.2.2 ℓ' h (A.den sv) ev' col) := by
    obtain ⟨x, hx⟩ := hcov c hlf htie hE ℓ h (A.den sv) ev col
    refine ⟨x, fun _ E' ps' hE' ℓ' hadm' ev' => ?_⟩
    have e' := hE.symm.trans hE'
    simp only [Option.some.injEq, Prod.mk.injEq] at e'
    obtain ⟨rfl, rfl⟩ := e'
    rw [← huniq c hlf y off hE ℓ ℓ' hadm hadm']
    exact hx
  exact choiceEntryW_spec hex htie E ps hE ℓ hadm ev

end Handles

section Outputs

variable {n : ℕ} {S : CouponSignature n} {ws : SymPlGH.Record.Direct.WordProgram} {X : CompressedExpansion S}

/-- **The outputs of the local maps are bounded** (`ProbeHyps.localOut`, `ProbeHypsL.localOut`) when the outputs of the
table entries of the closure and local coupons are. -/
theorem localOut_of_table (closeL localL : ℕ → Bool) (K : ℕ)
    (hout : ∀ l us vs e, (closeL l || localL l) = true → X.table l us vs = some e → vs.length ≤ K) :
    ∀ f : CExpr S, isLocalC closeL localL f = true → ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ},
      CExpr.expandVars X ws f = some (E, ps) → E.2.1.length ≤ K := by
  intro f hf E ps hE
  cases f with
  | table l s t =>
      simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at hE
      obtain ⟨e, he, rfl, rfl⟩ := hE
      change ((portWordAt ws t).map X.letterOf).length ≤ K
      rw [List.length_map]
      exact hout l _ _ e hf he
  | _ => simp [isLocalC] at hf

end Outputs

/-! ## The handles at the lifts -/

section HandlesL

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {readers : Fin n → ℕ}
variable {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d) (hrL : ∀ a, readers a ≤ d)
  (ws : SymPlGH.Record.Direct.WordProgram) (wp : CExpr S → List ℕ) (A : SelAlg R)
  (X : CompressedExpansion S) (O : ℕ → A.Sel) (Q : CExpr S → A.Sel → Prop)
  (Cons : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels R.Perms readers e → Prop)

/-- **The labellings admitted by the evaluator at the lifts** at a node and a right lift
Lemmas 13.25, 14.24 and 14.34: consistent at the lift, the selected labels the tuple of variables,
the labels at the word coordinates the turn
tuple read from the oracle. -/
def ProbeAdmitsL (ρ : H) (c : CExpr S) (y : List (Fin d)) (off : ℕ) (E : Σ u v, OExpr S u v) (ps : List ℕ)
    (ℓ : Expr.Labels R.Perms readers E.2.2) : Prop :=
  Cons ρ E.2.2 ℓ ∧ Agrees code hrL E.2.2 ℓ ps y ∧ OracleFits wp A O Q c off ∧
    Agrees code hrL E.2.2 ℓ (wordCoords ws X wp c) (oracleTurns hr A O c off)

variable (P : ProbeTables M hsize Λ val) (wt : Λ → ℕ) (lift : Fin n → H)
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  (AL : LiftSelAlg n readers R.Perms H mv) (ty : List (Fin n) → H → List (Fin R.letters))
  (prowL : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels R.Perms readers e → R.Perms → H →
    ∀ tv : List (Σ a : Fin n, Fin (readers a)), tv.map Sigma.fst = v → Fin M.blocks → M.PRow)
  (lmatL : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels R.Perms readers e → R.Perms → H → M.LMat)

/-- **The handle of a local map at the lifts** (Lemmas 13.25, 14.24 and 14.37): the entry of least weight
representing its local matrix at the lifts, into the typed output word at its left lift, at every labelling admitted
at the lift. -/
def localHL (f : CExpr S) (y : List (Fin d)) (off : ℕ) (ρ : H) (h : R.Perms) (s : H) : P.LEntry :=
  choiceEntryW (P.plw wt) fun x => ∀ (E : Σ u v, OExpr S u v) (ps : List ℕ), CExpr.expandVars X ws f = some (E, ps) →
    ∀ ℓ, ProbeAdmitsL code hr hrL ws wp A X O Q Cons ρ f y off E ps ℓ →
      P.LRepresents x (ty E.2.1 (leftLift lift E.2.1 ρ)) (lmatL ρ E.2.2 ℓ h s)

/-- **The handle of a leaf at the lifts** (Lemmas 13.25, 14.24 and 14.37): the entry of least weight
representing its probe row at the lifts at the output selected word and the output column, at every labelling
admitted at the lift, when its leg words are tied (`LeafTie`). -/
def leafHL (c : CExpr S) (y : List (Fin d)) (off : ℕ) (ρ : H) (h : R.Perms) (s : H) (sv : AL.Sel)
    (col : Fin M.blocks) : P.Entry :=
  choiceEntryW (P.pew wt) fun x => LeafTie ws c → ∀ (E : Σ u v, OExpr S u v) (ps : List ℕ),
    CExpr.expandVars X ws c = some (E, ps) → ∀ ℓ, ProbeAdmitsL code hr hrL ws wp A X O Q Cons ρ c y off E ps ℓ →
      ∀ ev : (AL.den sv).map Sigma.fst = E.2.1, P.Represents x (prowL ρ E.2.2 ℓ h s (AL.den sv) ev col)

variable {code hr hrL ws wp A X O Q Cons P wt lift AL ty prowL lmatL}

/-- **The local handle at the lifts represents the local matrix at the lifts** (`ProbeHypsL.localRep` for the closure
and local coupons), when the local matrices at the lifts of their table entries are representatives of the tables
into the typed output words and the labelling admitted at a table node is unique at every lift. -/
theorem localHL_rep (closeL localL : ℕ → Bool)
    (huniq : ∀ (l : ℕ) (s₀ t : ℕ × Bool), (closeL l || localL l) = true → ∀ (ρ : H) (y : List (Fin d)) (off : ℕ)
      {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws (.table l s₀ t) = some (E, ps) →
      ∀ ℓ ℓ' : Expr.Labels R.Perms readers E.2.2,
        ProbeAdmitsL code hr hrL ws wp A X O Q Cons ρ (.table l s₀ t) y off E ps ℓ →
        ProbeAdmitsL code hr hrL ws wp A X O Q Cons ρ (.table l s₀ t) y off E ps ℓ' → ℓ = ℓ')
    (hcov : ∀ l us vs e, (closeL l || localL l) = true → X.table l us vs = some e →
      ∀ (ρ : H) (ℓ : Expr.Labels R.Perms readers e) (h : R.Perms) (s : H),
        ∃ a, P.lrep a = lmatL ρ e ℓ h s ∧ P.lout a = ty (vs.map X.letterOf) (leftLift lift (vs.map X.letterOf) ρ)) :
    ∀ f : CExpr S, isLocalC closeL localL f = true → ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ},
      CExpr.expandVars X ws f = some (E, ps) → ∀ (ρ : H) (ℓ : Expr.Labels R.Perms readers E.2.2)
        (y : List (Fin d)) (off : ℕ), Cons ρ E.2.2 ℓ → Agrees code hrL E.2.2 ℓ ps y → OracleFits wp A O Q f off →
        Agrees code hrL E.2.2 ℓ (wordCoords ws X wp f) (oracleTurns hr A O f off) →
        ∀ (h : R.Perms) (s : H),
          P.LRepresents (localHL code hr hrL ws wp A X O Q Cons P wt lift ty lmatL f y off ρ h s)
            (ty E.2.1 (leftLift lift E.2.1 ρ)) (lmatL ρ E.2.2 ℓ h s) := by
  intro f hf E ps hE ρ ℓ y off hc hy hfit hw h s
  cases f with
  | table l s₀ t =>
      have hl : (closeL l || localL l) = true := hf
      have hadm : ProbeAdmitsL code hr hrL ws wp A X O Q Cons ρ (.table l s₀ t) y off E ps ℓ := ⟨hc, hy, hfit, hw⟩
      have hex : ∃ x : P.LEntry, ∀ (E' : Σ u v, OExpr S u v) (ps' : List ℕ),
          CExpr.expandVars X ws (.table l s₀ t) = some (E', ps') →
          ∀ ℓ', ProbeAdmitsL code hr hrL ws wp A X O Q Cons ρ (.table l s₀ t) y off E' ps' ℓ' →
            P.LRepresents x (ty E'.2.1 (leftLift lift E'.2.1 ρ)) (lmatL ρ E'.2.2 ℓ' h s) := by
        have hE₀ := hE
        simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at hE₀
        obtain ⟨e, he, rfl, rfl⟩ := hE₀
        obtain ⟨x, hx⟩ := P.exists_lrepresents (hcov l _ _ e hl he ρ ℓ h s)
        refine ⟨x, fun E' ps' hE' ℓ' hadm' => ?_⟩
        have e' := hE.symm.trans hE'
        simp only [Option.some.injEq, Prod.mk.injEq] at e'
        obtain ⟨rfl, rfl⟩ := e'
        rw [← huniq l s₀ t hl ρ y off hE ℓ ℓ' hadm hadm']
        exact hx
      exact choiceEntryW_spec hex E ps hE ℓ hadm
  | _ => simp [isLocalC] at hf

end HandlesL

section Gates

variable (ML : MultLines M hsize) (P : ProbeTables M hsize Λ val) (far dualL : Fin R.letters → Fin R.letters)
  (nextPort : Fin R.letters → List (Fin R.letters) → List (Fin R.letters))
  (gate : ∀ (a : Fin R.letters) (Q : List (Fin R.letters)),
    Expr R.signature Q ([far a] ++ (nextPort a Q ++ [dualL a])))

/-- **The handle of a one-letter gate** (Lemma 14.37): at a port of length at most `K`, the entry of least
weight representing its local matrix at every consistent labelling. -/
def gateH (K : ℕ) (wt : Λ → ℕ) (a : Fin R.letters) (Q : List (Fin R.letters)) (h : R.Perms) : P.LEntry :=
  if Q.length ≤ K then
    choiceEntryW (P.plw wt) fun x => ∀ ℓg : Expr.Labels R.Perms R.readerCount (gate a Q),
      R.ConsistentNode laws (gate a Q) ℓg →
        P.LRepresents x ([far a] ++ (nextPort a Q ++ [dualL a])) (ML.lmat (gate a Q) ℓg h)
  else none

/-- **The handle of the identity of one selected letter** (Lemma 14.37): the entry of least weight
representing its probe row. -/
def idProbeH (wt : Λ → ℕ) (s : Σ a : Fin R.letters, Fin (R.readerCount a)) (t : R.Perms) (c : Fin M.blocks) :
    P.Entry :=
  choiceEntryW (P.pew wt) fun x => P.Represents x (ML.prow (Expr.id [s.1]) 1 t [s] rfl c)

/-- **The handle of the identity of a port at a twist** (Lemma 14.37): at a port of length at most `K`, the
entry of least weight representing the local matrix of its identity at the twist. A word subdivision on the empty word
reads its child after it (`MultLines.prow_split`). -/
def idLH (K : ℕ) (wt : Λ → ℕ) (Q : List (Fin R.letters)) (h : R.Perms) : P.LEntry :=
  if Q.length ≤ K then choiceEntryW (P.plw wt) fun x => P.LRepresents x Q (ML.lmat (Expr.id Q) 1 h) else none

variable {ML P far dualL nextPort gate}

/-- **The gate handle represents the local matrix of the gate** (the hypothesis `hgateE` of the strip handle) at the
ports of length at most `K`, when the gates have canonical terms and the local matrices at fixed consistent labels are
representatives of the tables. -/
theorem gateH_rep {wt : Λ → ℕ}
    (GT : ∀ (a : Fin R.letters) (Q : List (Fin R.letters)), R.OMap Q ([far a] ++ (nextPort a Q ++ [dualL a])))
    (gl : ∀ a Q, Expr.Labels R.Perms R.readerCount (gate a Q))
    (hgate : ∀ a Q (ℓ : Expr.Labels R.Perms R.readerCount (gate a Q)), R.ConsistentNode laws (gate a Q) ℓ →
      R.termOf laws (gate a Q) ℓ = GT a Q)
    (hgl : ∀ a Q, R.ConsistentNode laws (gate a Q) (gl a Q)) (K : ℕ)
    (hcov : ∀ a Q, Q.length ≤ K → ∀ h, ∃ a', P.lrep a' = ML.lmat (gate a Q) (gl a Q) h ∧
      P.lout a' = [far a] ++ (nextPort a Q ++ [dualL a])) :
    ∀ a Q h (ℓg : Expr.Labels R.Perms R.readerCount (gate a Q)), Q.length ≤ K → R.ConsistentNode laws (gate a Q) ℓg →
      P.LRepresents (gateH ML P far dualL nextPort gate K wt a Q h) ([far a] ++ (nextPort a Q ++ [dualL a]))
        (ML.lmat (gate a Q) ℓg h) := by
  intro a Q h ℓg hQ hc
  obtain ⟨x, hx⟩ := P.exists_lrepresents (hcov a Q hQ h)
  have hex : ∃ x : P.LEntry, ∀ ℓg' : Expr.Labels R.Perms R.readerCount (gate a Q),
      R.ConsistentNode laws (gate a Q) ℓg' →
      P.LRepresents x ([far a] ++ (nextPort a Q ++ [dualL a])) (ML.lmat (gate a Q) ℓg' h) := by
    refine ⟨x, fun ℓg' hc' => ?_⟩
    rw [ML.lmat_congr_termOf _ ℓg' (gl a Q) ((hgate a Q ℓg' hc').trans (hgate a Q (gl a Q) (hgl a Q)).symm) h]
    exact hx
  unfold gateH
  simp only [hQ, ↓reduceIte]
  exact choiceEntryW_spec hex ℓg hc

/-- **The identity handle represents the probe row of the identity** (the hypothesis `hidE` of the strip handle), when
these probe rows are represented by entries of the tables (Lemma 14.37: zero or `c v'`, `c` a ledger value and `v'` a
representative). -/
theorem idProbeH_rep_of_represents {wt : Λ → ℕ}
    (hcov : ∀ (s : Σ a : Fin R.letters, Fin (R.readerCount a)) (t : R.Perms) (c : Fin M.blocks),
      ∃ x : P.Entry, P.Represents x (ML.prow (Expr.id [s.1]) 1 t [s] rfl c)) :
    ∀ (s : Σ a : Fin R.letters, Fin (R.readerCount a)) (t : R.Perms) (c : Fin M.blocks),
      P.Represents (idProbeH ML P wt s t c) (ML.prow (Expr.id [s.1]) 1 t [s] rfl c) := by
  intro s t c
  exact choiceEntryW_spec (hcov s t c)

/-- **The identity handle of a port represents the local matrix of its identity** at the ports of length at most `K`,
when these local matrices are representatives of the tables. -/
theorem idLH_rep {wt : Λ → ℕ} (K : ℕ)
    (hcov : ∀ Q : List (Fin R.letters), Q.length ≤ K → ∀ h, ∃ a, P.lrep a = ML.lmat (Expr.id Q) 1 h ∧ P.lout a = Q) :
    ∀ Q h, Q.length ≤ K → P.LRepresents (idLH ML P K wt Q h) Q (ML.lmat (Expr.id Q) 1 h) := by
  intro Q h hQ
  unfold idLH
  simp only [hQ, ↓reduceIte]
  exact choiceEntryW_spec (P.exists_lrepresents (hcov Q hQ h))

end Gates

end SymPlGH.Evaluation.Odd.Record
