module

public import SymPlGH.Even.Direct.NodeTurnsKinds

/-!
# The nodes of a terminal state in order

See Section 14. Every node of a terminal state is started by the
instrumented elimination with its expression read through its reads, the caps of its recipe compiled with the readers of
their cuts (`nodeExprReadsC` with `cutCapsOf`), the members of its runs
(`nodePortsOf`), its oracle values (`nodeTurnsOf`) and its carried positions (`nodeCarriedOf`): a coupon node by
`stateOK_coupon`, an owner by `stateOK_owner`. The ports of a node read the stored words of their ribbons, each the
concatenation of the decorated words of its segments (`letters_ports`). At a terminal state whose coupon nodes are
occurrences of empty input on their port words and whose owners are typed by segments, every node is in order and
reads no input (`nodes_stateOK`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-! ## The ports read the words of their ribbons -/

section Ports

variable (ws : WordProgram) (P : DecoProgram) (X : CompressedExpansion R.signature) (D : DecoReading R)
  (segsAt : ℕ → List (ℕ × Bool × Bool × ℕ)) (addr : ℕ → ℕ)
  (hws : ∀ a, (P.word a).map Prod.fst = ws.word a) (hlo : D.lo = X.letterOf)

end Ports

/-- Adding reads keeps the input length. -/
theorem inLen_withReads {n : ℕ} {S : CouponSignature n} (ws : WordProgram) (letter : ℕ × Bool → Fin n)
    (endOf : ℕ → Bool) (e0 : ℕ) (addr : ℕ → ℕ) (row : List (ℕ × Bool)) :
    ∀ (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) (c : CExpr S),
      inLen ws (withReads letter endOf e0 addr row pieces c) = inLen ws c
  | [], _ => rfl
  | st :: rest, c => by
      have hW : withReads letter endOf e0 addr row (st :: rest) c = withReads letter endOf e0 addr row rest
          (if readPort endOf st ∈ row then
            .comp c (readLayer e0 addr (readPort endOf st) (readPieceOf letter endOf st) row) else c) := by
        simp only [withReads, List.foldl_cons]
      rw [hW, inLen_withReads ws letter endOf e0 addr row rest]
      split_ifs
      · rfl
      · rfl

/-! ## The node data of a state -/

section State

variable {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K)
  (progOf : MacroState → DecoProgram) (addrOf raOf : MacroState → ℕ → ℕ)
  (cutsAtOf : MacroState → ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segsAt : MacroState → ℕ → List (ℕ × Bool × Bool × ℕ)) (cwOf cvOf : MacroState → MacroVertex → ℕ → List AccTerm)
  (rdOf : MacroState → ℕ × Bool → List Bool)
  (tabVOf : MacroState → MacroVertex → ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R AccTerm))
  (rail : Letter → Bool)

/-- The letter read at a strand start at a port, as `nodeExprReads` reads it. -/
def readLetterOf (p : MacroState) : ℕ × Bool → Fin R.letters :=
  fun q => X.letterOf ((portWordAt (compressWords progOf addrOf p) q).headD (0, false))

/-- **The compiled caps of a state** (Lemma 14.34): the cap of the word at `w` with the readers of its cuts
`cutsAtOf p w`. -/
def cutCapsOf (p : MacroState) (w : ℕ) : CExpr R.signature :=
  cutCap (readLetterAt NT (compressWords progOf addrOf p)) (raOf p w) ((cutsAtOf p w).map Prod.snd)

/-- **The members of the runs of a node** (Lemma 14.34): at a coupon node the unit, at an owner the members
threaded through its recipe; every entering run is its own frame, or the unit at a read run (`rdOf`). -/
def nodePortsOf (p : MacroState) (v : MacroVertex) : List (List AccTerm) :=
  match v.1 with
  | .inl _ => couponMembers (segsAt p) (addrOf p) (rdOf p) v.2
  | .inr recipe => ownerMembers NT (compressWords progOf addrOf p) (raOf p) (cutsAtOf p)
      (segsAt p) (cwOf p v) (cvOf p v) (addrOf p) (rdOf p) recipe v.2

/-- **The oracle values of a node**: none at a coupon node, those of the word nodes of its recipe at an owner, none at
the caps of the words of the rail letters `rail`. -/
def nodeTurnsOf (p : MacroState) (v : MacroVertex) : List (ℕ × DecoSel R AccTerm) :=
  match v.1 with
  | .inl _ => []
  | .inr recipe => passTurns NT (compressWords progOf addrOf p) (raOf p) (cutsAtOf p)
      (segsAt p) (cwOf p v) (cvOf p v) (tabVOf p v) rail recipe 0 0 []

/-- **The carried positions of a node**: those of the output reader layer of a coupon node, or of the reader layers of
the occurrences of the recipe of an owner, then those of the reads of the node. -/
def nodeCarriedOf (p : MacroState) (v : MacroVertex) : List (AccTerm × (ℕ × ℕ × Bool) × ℕ) :=
  (match v.1 with
    | .inl _ => carriedAt (compressDeco progOf addrOf p) 1 (v.2.flatMap (portSegsAt (segsAt p) (addrOf p)))
        (nodePortsOf NT progOf addrOf raOf cutsAtOf segsAt cwOf cvOf rdOf p v).flatten
    | .inr recipe => passCarried NT (compressWords progOf addrOf p) (raOf p) (cutsAtOf p)
        (segsAt p) (cwOf p v) (cvOf p v) (compressDeco progOf addrOf p) recipe 0 0
        []) ++
    readsCarried (compressDeco progOf addrOf p) (portSegsAt (segsAt p) (addrOf p)) (compressWords progOf addrOf p)
      (readLetterOf X progOf addrOf p) (readEnd (compressDeco progOf addrOf p)) (progOf p).length (addrOf p) v.2
      (nodePortsOf NT progOf addrOf raOf cutsAtOf segsAt cwOf cvOf rdOf p v) (startPieces progOf addrOf p)
      (nodeExprC NT T p.1.1 (compressWords progOf addrOf p) (addrOf p) (raOf p)
        (cutCapsOf NT progOf addrOf raOf cutsAtOf p) v)

variable (segsOf : MacroState → ℕ → List (ℕ × Bool))
  {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d) (laws : R.Laws)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool) (isStrip : ℕ → Bool) (D : DecoReading R)
  (Rd : (ℕ → R.Perms) → CExpr R.signature → List (Fin d) → Prop)
  (Cr : CExpr R.signature → List (Fin d) → (ℕ × ℕ × Bool) → ℕ → R.Perms → Prop)

end State

end SymPlGH.Record.Direct
